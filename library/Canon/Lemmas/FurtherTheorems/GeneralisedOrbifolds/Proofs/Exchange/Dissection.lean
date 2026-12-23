/-
Dissected balls, their coloured pictures and their copies in systems with any colours.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Replace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ReplaceOriented
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.PlacementRelation

/-!
# Dissected balls with any colours

A dissected ball is a compact set in space with several systems of tetrahedra that have the same
free faces.  Copies of it are systems of one space that contain these systems in one place and agree
elsewhere.  Colours of one of them with those of a picture of the ball inside extend to the others,
and their maps are in the ratio of the drawings of the picture.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.Dissection`: dissected balls.
* `FurtherTheorems.GeneralisedOrbifolds.Dissection.Picture`: their coloured pictures.
* `FurtherTheorems.GeneralisedOrbifolds.Dissection.Copies`: their copies in systems.
* `FurtherTheorems.GeneralisedOrbifolds.Dissection.Copies.IsColoured`: the colours of a picture.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_dualData`: coloured systems from any morphisms.
* `FurtherTheorems.GeneralisedOrbifolds.Dissection.Copies.exists_isColoured`: colours extend.
* `FurtherTheorems.GeneralisedOrbifolds.Dissection.Copies.IsColoured.exists_isGraphMap`: the maps.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set Filter RibbonGraphB
open DefectTQFT DefectTQFT.ModelBall FieldTheoryResults.Orbifold
open DGGPR.Spanning (column columnSlab)
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Data

variable {W : Type} [TopologicalSpace W] {B : Set W} {C : Type u} [Category.{v} C]
  [MonoidalCategory C]

/-- **A coloured system from morphisms given as arrows.** -/
theorem exists_dualData (T : TetraSystem W B) (X : Fin T.card × Fin 4 → C)
    (hX : ∀ a b, T.mate a = some b → X a = X b) (g : Fin T.card → Arrow C)
    (hs : ∀ t, (g t).left = X (t, T.port t false 0) ⊗ X (t, T.port t false 1))
    (ht : ∀ t, (g t).right = X (t, T.port t true 0) ⊗ X (t, T.port t true 1)) :
    ∃ d : T.DualData C, d.obj = X ∧ ∀ t, Arrow.mk (d.coupon t) = g t := by
  refine ⟨⟨X, hX, fun t => eqToHom (hs t).symm ≫ (g t).hom ≫ eqToHom (ht t)⟩, rfl, fun t => ?_⟩
  exact (Arrow.arrow_mk_eqToHom_comp _ _).trans (Arrow.arrow_mk_comp_eqToHom _ _)

end Data

/-- **A dissected ball**: systems of tetrahedra on one compact set of space with the same `n` free
faces. -/
structure Dissection (ι : Type) (n : ℕ) where
  /-- The set in space. -/
  space : Set (ℝ × ℝ × ℝ)
  isCompact_space : IsCompact space
  /-- The systems. -/
  system : ι → TetraSystem space (Subtype.val ⁻¹' frontier space)
  /-- The numbering of the free faces. -/
  outer : ∀ i, Fin n → Fin (system i).card × Fin 4
  outer_injective : ∀ i, Function.Injective (outer i)
  mate_eq_none_iff : ∀ i a, (system i).mate a = none ↔ ∃ k, outer i k = a
  cell_outer : ∀ i i' k (q : stdSimplex ℝ (Fin 3)),
    (system i).cell (outer i k).1 (stdSimplex.map (outer i k).2.succAbove q) =
      (system i').cell (outer i' k).1 (stdSimplex.map (outer i' k).2.succAbove q)
  germ_outer : ∀ i i' k, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
    (system i).spaceChart (outer i k).1 (TetraSystem.inward (outer i k).2 w.1 w.2.1 w.2.2) =
      (system i').spaceChart (outer i' k).1 (TetraSystem.inward (outer i' k).2 w.1 w.2.1 w.2.2)
  outgoing_outer : ∀ i i' k, (system i).outgoing (outer i k) = (system i').outgoing (outer i' k)
  isInnerRegular : ∀ i, (system i).IsInnerRegular

namespace Dissection

variable {ι : Type} {n : ℕ} (B : Dissection ι n)

/-- **A picture of a dissected ball**: colours of its systems that agree at the free faces, and one
column that shows all of them up to a common part. -/
structure Picture (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] where
  /-- The colours. -/
  data : ∀ i, (B.system i).DualData C
  obj_outer : ∀ i i' k, (data i).obj (B.outer i k) = (data i').obj (B.outer i' k)
  /-- The points at the bottom of the drawings. -/
  bottom : Boundary C
  /-- The points at the top of the drawings. -/
  top : Boundary C
  isCentred_bottom : bottom.IsCentred
  isCentred_top : top.IsCentred
  /-- The drawings. -/
  drawing : ι → Diagram bottom top
  drawing_upright : ∀ i c, ∀ q ∈ unitSquare, ((drawing i).plaque c q).1 = 1 / 2 ∧
    ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((drawing i).plaque c) q (0, 1) = (0, 0, s)
  /-- The column. -/
  chart : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The domain of the column. -/
  domain : Set (ℝ × ℝ × ℝ)
  isSpaceChart : IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
    chart domain
  column_subset : column ⊆ domain
  mapsTo_chart : MapsTo chart domain (interior B.space)
  /-- The common part of the dual graphs. -/
  rest : Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) × Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)
  rest_strands : ∀ z ∈ rest.1, z.1 ∉ chart '' columnSlab
  rest_coupons : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ chart '' column
  figure_eq : ∀ i, Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (data i).spaceFigure =
    rest ⊔ Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) chart (RT.drawingColumn bottom top (drawing i).figure)

section Picture

variable {B} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (D : B.Picture C)

/-- The model ball of a picture. -/
abbrev Picture.ball : ModelBall C ι n :=
  { B, D with }

/-- The drawings of the two systems are in the ratio `r₀ : r₁`. -/
def Picture.HasRatio [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {k : Type w}
    [Semiring k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {B : Dissection Bool n}
    (D : B.Picture C) (r₀ r₁ : k) : Prop :=
  r₁ • (D.drawing true).presentedVal hθ D.isCentred_bottom D.isCentred_top =
    r₀ • (D.drawing false).presentedVal hθ D.isCentred_bottom D.isCentred_top

end Picture

/-- **Copies of a dissected ball**: systems of tetrahedra that contain the systems of the ball,
carried by one map, and have the `m` other tetrahedra in common. -/
structure Copies (B : Dissection ι n) (W : Type) [TopologicalSpace W] (R : Set W) (m : ℕ) where
  /-- The systems. -/
  system : ι → TetraSystem W R
  /-- The copy of the ball. -/
  embed : C(B.space, W)
  embed_injective : ∀ x y : B.space, (x : ℝ × ℝ × ℝ) ∈ interior B.space → embed x = embed y → x = y
  embed_notMem : ∀ x : B.space, (x : ℝ × ℝ × ℝ) ∈ interior B.space → embed x ∉ R
  /-- The tetrahedra of the ball. -/
  inner : ∀ i, Fin (B.system i).card ↪ Fin (system i).card
  /-- The other tetrahedra. -/
  outside : ∀ i, Fin m ↪ Fin (system i).card
  range_outside : ∀ i, range (outside i) = (range (inner i))ᶜ
  cell_inner : ∀ i t y, (system i).cell (inner i t) y = embed ((B.system i).cell t y)
  cell_outside : ∀ i i' o, (system i).cell (outside i o) = (system i').cell (outside i' o)
  cell_ne : ∀ x : B.space, (x : ℝ × ℝ × ℝ) ∈ interior B.space →
    ∀ i o y, (system i).cell (outside i o) y ≠ embed x
  positive_inner : ∀ i t, (system i).positive (inner i t) = (B.system i).positive t
  positive_outside : ∀ i i' o,
    (system i).positive (outside i o) = (system i').positive (outside i' o)

namespace Copies

variable {B} {W : Type} [TopologicalSpace W] {R : Set W} {m : ℕ} (P : B.Copies W R m)

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Colours of the systems that are those of the picture `D` on the copies of the ball and agree on
the other tetrahedra. -/
structure IsColoured (D : B.Picture C) (d : ∀ i, (P.system i).DualData C) : Prop where
  obj_inner : ∀ i t j, (d i).obj (P.inner i t, j) = (D.data i).obj (t, j)
  coupon_inner : ∀ i t, Arrow.mk ((d i).coupon (P.inner i t)) = Arrow.mk ((D.data i).coupon t)
  obj_outside : ∀ i i' o j, (d i).obj (P.outside i o, j) = (d i').obj (P.outside i' o, j)
  coupon_outside : ∀ i i' o,
    Arrow.mk ((d i).coupon (P.outside i o)) = Arrow.mk ((d i').coupon (P.outside i' o))

variable {P} in
/-- The copies with their colours. -/
def IsColoured.placement {D : B.Picture C} {d : ∀ i, (P.system i).DualData C} (h : P.IsColoured D d)
    (i₀ : ι) : D.ball.Placement W R m :=
  Placement.ofCells D.ball P.system P.embed P.inner P.outside P.range_outside P.cell_inner
    P.cell_outside i₀ (fun x hx y _ e => P.embed_injective x y hx e) P.embed_notMem P.positive_inner
    P.positive_outside d h.obj_inner h.coupon_inner h.obj_outside h.coupon_outside

/-- **Colours of one system with those of a picture inside extend to all systems.** -/
theorem exists_isColoured (D : B.Picture C) {i₀ : ι} {d₀ : (P.system i₀).DualData C}
    (hobj : ∀ t j, d₀.obj (P.inner i₀ t, j) = (D.data i₀).obj (t, j))
    (hcoupon : ∀ t, Arrow.mk (d₀.coupon (P.inner i₀ t)) = Arrow.mk ((D.data i₀).coupon t)) :
    ∃ d, d i₀ = d₀ ∧ P.IsColoured D d := by
  classical
  have hdata : ∀ i, ∃ d : (P.system i).DualData C,
      (∀ t j, d.obj (P.inner i t, j) = (D.data i).obj (t, j)) ∧
      (∀ t, Arrow.mk (d.coupon (P.inner i t)) = Arrow.mk ((D.data i).coupon t)) ∧
      (∀ o j, d.obj (P.outside i o, j) = d₀.obj (P.outside i₀ o, j)) ∧
      ∀ o, Arrow.mk (d.coupon (P.outside i o)) = Arrow.mk (d₀.coupon (P.outside i₀ o)) := by
    intro i
    let e : Fin (B.system i).card ⊕ Fin m ≃ Fin (P.system i).card :=
      Equiv.ofBijective (Sum.elim (P.inner i) (P.outside i))
        ⟨(P.inner i).injective.sumElim (P.outside i).injective fun t o h =>
          (P.range_outside i).subset ⟨o, rfl⟩ ⟨t, h⟩, fun t => by
            by_cases h : t ∈ range (P.inner i)
            · exact h.elim fun s hs => ⟨Sum.inl s, hs⟩
            · exact ((P.range_outside i).symm.subset h).elim fun o ho => ⟨Sum.inr o, ho⟩⟩
    have hin : ∀ t, e.symm (P.inner i t) = Sum.inl t := fun t => e.symm_apply_apply (Sum.inl t)
    have hout : ∀ o, e.symm (P.outside i o) = Sum.inr o := fun o => e.symm_apply_apply (Sum.inr o)
    let X : Fin (P.system i).card × Fin 4 → C := fun a =>
      Sum.elim (fun t => (D.data i).obj (t, a.2)) (fun o => d₀.obj (P.outside i₀ o, a.2))
        (e.symm a.1)
    have hXi : ∀ t j, X (P.inner i t, j) = (D.data i).obj (t, j) := fun t j => by
      simp only [X, hin, Sum.elim_inl]
    have hXo : ∀ o j, X (P.outside i o, j) = d₀.obj (P.outside i₀ o, j) := fun o j => by
      simp only [X, hout, Sum.elim_inr]
    let g : Fin (P.system i).card → Arrow C := fun t =>
      Sum.elim (fun t => Arrow.mk ((D.data i).coupon t))
        (fun o => Arrow.mk (d₀.coupon (P.outside i₀ o))) (e.symm t)
    have hgi : ∀ t, g (P.inner i t) = Arrow.mk ((D.data i).coupon t) := fun t => by
      simp only [g, hin, Sum.elim_inl]
    have hgo : ∀ o, g (P.outside i o) = Arrow.mk (d₀.coupon (P.outside i₀ o)) := fun o => by
      simp only [g, hout, Sum.elim_inr]
    have hplace : ∀ x, X (D.ball.placeFace i (P.inner i) (P.outside i) x) =
        d₀.obj (D.ball.placeFace i₀ (P.inner i₀) (P.outside i₀) x) := by
      rintro (q | x)
      · exact (hXi _ _).trans ((D.obj_outer i i₀ q).trans (hobj _ _).symm)
      · exact hXo _ _
    have hmate : ∀ a b, (P.system i).mate a = some b → X a = X b := by
      intro a b hab
      rcases D.ball.exists_placeFace_or_inner P.system P.inner P.outside P.range_outside i a with
        ⟨x, rfl⟩ | ⟨a', b', h, rfl⟩
      · have key := fun i => D.ball.mate_placeFace P.system P.embed P.inner P.outside
          P.range_outside P.cell_inner P.cell_outside i₀ i x
        rw [key i, Option.map_eq_some_iff] at hab
        obtain ⟨y, hy, rfl⟩ := hab
        rw [hplace, hplace]
        exact d₀.obj_mate _ _ ((key i₀).trans (congrArg (Option.map _) hy))
      · rw [D.ball.mate_inner_of_cells P.system P.embed P.inner P.cell_inner i a' b' h] at hab
        obtain rfl := Option.some.inj hab
        rw [hXi, hXi]
        exact (D.data i).obj_mate _ _ h
    have hport : ∀ top, (∀ t l, (P.system i).port (P.inner i t) top l = (B.system i).port t top l) ∧
        ∀ o l, (P.system i).port (P.outside i o) top l =
          (P.system i₀).port (P.outside i₀ o) top l := fun top =>
      ⟨fun t l => by rw [TetraSystem.port, P.positive_inner, TetraSystem.port],
        fun o l => by rw [TetraSystem.port, P.positive_outside i i₀, TetraSystem.port]⟩
    have hends : ∀ top t, (bif top then (g t).right else (g t).left) =
        X (t, (P.system i).port t top 0) ⊗ X (t, (P.system i).port t top 1) := by
      intro top t
      obtain ⟨t | o, rfl⟩ := e.surjective t
      · rw [show e (Sum.inl t) = P.inner i t from rfl, hgi, (hport top).1, (hport top).1, hXi, hXi]
        cases top <;> rfl
      · rw [show e (Sum.inr o) = P.outside i o from rfl, hgo, (hport top).2, (hport top).2, hXo,
          hXo]
        cases top <;> rfl
    obtain ⟨d, hX, hd⟩ := exists_dualData (P.system i) X hmate g (hends false) (hends true)
    exact ⟨d, fun t j => (congrFun hX _).trans (hXi t j), fun t => (hd _).trans (hgi t),
      fun o j => (congrFun hX _).trans (hXo o j), fun o => (hd _).trans (hgo o)⟩
  choose d h₁ h₂ h₃ h₄ using hdata
  have key : ∀ i, (∀ t j, (update d i₀ d₀ i).obj (P.inner i t, j) = (D.data i).obj (t, j)) ∧
      (∀ t, Arrow.mk ((update d i₀ d₀ i).coupon (P.inner i t)) = Arrow.mk ((D.data i).coupon t)) ∧
      (∀ o j, (update d i₀ d₀ i).obj (P.outside i o, j) = d₀.obj (P.outside i₀ o, j)) ∧
      ∀ o, Arrow.mk ((update d i₀ d₀ i).coupon (P.outside i o)) =
        Arrow.mk (d₀.coupon (P.outside i₀ o)) := fun i => by
    by_cases hi : i = i₀
    · subst hi
      rw [update_self]
      exact ⟨hobj, hcoupon, fun _ _ => rfl, fun _ => rfl⟩
    · rw [update_of_ne hi]
      exact ⟨h₁ i, h₂ i, h₃ i, h₄ i⟩
  exact ⟨update d i₀ d₀, update_self _ _ _, fun i => (key i).1, fun i => (key i).2.1,
    fun i i' o j => ((key i).2.2.1 o j).trans ((key i').2.2.1 o j).symm,
    fun i i' o => ((key i).2.2.2 o).trans ((key i').2.2.2 o).symm⟩

end Colours

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface} {l : ℕ}

/-- **The maps of two systems with the two sides of a ball** are in the ratio of the drawings. -/
theorem IsColoured.exists_isGraphMap (Z : RTTheory k θ D₀) (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ) {B : Dissection Bool l}
    {P : B.Copies V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m} {D : B.Picture C}
    {d : ∀ i, (P.system i).DualData C} (h : P.IsColoured D d)
    (hor : ∀ i, (P.system i).IsOriented V.orientation) {r₀ r₁ : k}
    (hrel : D.HasRatio hθ.1.2 r₀ r₁) :
    (HasSmoothEnds (d true) ↔ HasSmoothEnds (d false)) ∧
      (HasSmoothEnds (d false) → ∀ n, ∃ a a' : Z.obj S ⟶ Z.obj S',
        (d false).IsGraphMap Z.map n a ∧ (d true).IsGraphMap Z.map n a' ∧ r₁ • a' = r₀ • a) := by
  refine ⟨⟨fun hd => HasSmoothEnds.of_placement (h.placement true) (i := true) hd false,
    fun hd => HasSmoothEnds.of_placement (h.placement false) (i := false) hd true⟩, fun hd n => ?_⟩
  obtain ⟨a, ha, hsum⟩ := exists_isGraphMap_relation Z hθ hD (fun i => bif i then r₁ else -r₀)
    (by rw [Fintype.sum_bool]; simp [show _ = _ from hrel]) (h.placement false) hor (i₀ := false) hd
    n
  refine ⟨a false, a true, ha false, ha true, ?_⟩
  rw [Fintype.sum_bool] at hsum
  simpa [add_neg_eq_zero] using hsum

end Copies

end Dissection

end FurtherTheorems.GeneralisedOrbifolds

end
