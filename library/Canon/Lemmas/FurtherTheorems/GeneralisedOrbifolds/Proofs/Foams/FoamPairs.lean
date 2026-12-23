/-
The pairs of a foam.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Drawn
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.FoamValue
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.SystemSpanning
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.GluedPairs

/-!
# The pairs of a foam

The value of a foam of a bordism with a graph coloured by `C_A` and the map of this graph in a
theory of `C_A` are, up to maps at the ends, a pair of a coloured system.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.Skeleton.coloured`: a skeleton with the unit colour at the
  triangles without a puncture.
* `FurtherTheorems.GeneralisedOrbifolds.FoamMaps`: maps at the ends of foams.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.nonempty_foamMaps`: they exist.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR FieldTheoryResults.Orbifold
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open Supplements (surfaceWithPunctures)
open MonoidalCategory hiding tensorList
open RibbonGraphB (tensorList)
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Coupon

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')
  (M : t.toTriangulation.Simplex 2 → V)

/-- The coupons of a system are labels of the points of a coloured graph along the dual of a
triangulation. -/
theorem exists_labels (c : Coupons t M) :
    ∃ f : ∀ s, tensorList ((legFaces (t.sign s) false).map fun i => M (s.face i)) ⟶
      tensorList ((legFaces (t.sign s) true).map fun i => M (s.face i)),
      ∀ a, Arrow.mk (f (orbifoldTet t a)) = Arrow.mk (c a) := by
  have h₀ : ∀ a, ∃ f : tensorList ((legFaces (t.sign (orbifoldTet t a)) false).map fun i =>
      M ((orbifoldTet t a).face i)) ⟶ tensorList ((legFaces (t.sign (orbifoldTet t a)) true).map
        fun i => M ((orbifoldTet t a).face i)), Arrow.mk f = Arrow.mk (c a) := fun a => by
    generalize c a = g
    revert g
    rw [rev_port, rev_port, rev_port, rev_port]
    generalize orbifoldTet t a = s
    rcases Int.units_eq_one_or (t.sign s) with h | h <;> rw [h] <;> exact fun g => ⟨g, rfl⟩
  have h : ∀ s, ∃ f : tensorList ((legFaces (t.sign s) false).map fun i => M (s.face i)) ⟶
      tensorList ((legFaces (t.sign s) true).map fun i => M (s.face i)),
      ∀ a, orbifoldTet t a = s → Arrow.mk f = Arrow.mk (c a) := fun s => by
    obtain ⟨b, rfl⟩ := (orbifoldTet t).surjective s
    obtain ⟨f, hf⟩ := h₀ b
    exact ⟨f, fun a ha => by rwa [(orbifoldTet t).injective ha]⟩
  choose f hf using h
  exact ⟨f, fun a => hf _ a rfl⟩

end Coupon

section Cast

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- The map of a coloured system does not change when the marked points of the ends are written
differently. -/
theorem isGraphMap_cast (Z : RTTheory k θ r) {E E' : BordismB.ExtendedSurface}
    {V : BordismB E.surface E'.surface}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C} {n : ℤ}
    {A B : Set (MarkedPoint C E.surface)} {A' B' : Set (MarkedPoint C E'.surface)} (h : A = B)
    (h' : A' = B') (hA : A.Finite) (iA : A.InjOn MarkedPoint.pt) (hB : B.Finite)
    (iB : B.InjOn MarkedPoint.pt) (hA' : A'.Finite) (iA' : A'.InjOn MarkedPoint.pt)
    (hB' : B'.Finite) (iB' : B'.InjOn MarkedPoint.pt)
    {g : Z.obj ⟨E, B, hB, iB⟩ ⟶ Z.obj ⟨E', B', hB', iB'⟩}
    (e : (⟨E, A, hA, iA⟩ : DecoratedSurface C) = ⟨E, B, hB, iB⟩)
    (e' : (⟨E', A', hA', iA'⟩ : DecoratedSurface C) = ⟨E', B', hB', iB'⟩)
    (hg : d.IsGraphMap (S := ⟨E, B, hB, iB⟩) (S' := ⟨E', B', hB', iB'⟩) Z.map n g) :
    d.IsGraphMap (S := ⟨E, A, hA, iA⟩) (S' := ⟨E', A', hA', iA'⟩) Z.map n
      (eqToHom (congrArg Z.obj e) ≫ g ≫ eqToHom (congrArg Z.obj e'.symm)) := by
  subst h h'
  simpa using hg

end Cast

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] in
/-- Points with strands are points of the colours of the lines with strands. -/
theorem strandSurface_halfMarked (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (X : τ.toTriangulation.Simplex 2 → D.CrossingObject) :
    strandSurface D (halfMarked S τ X) = halfMarked S τ fun F => (strandLine D).obj (X F) :=
  (RT.Recolour.surfaceWith_eq (strandLine D) (halfMarked S τ X)
    (A := Set.range (halfMark τ fun F => (strandLine D).obj (X F)))
    (Set.range_comp (RT.Recolour.mark (strandLine D)) (halfMark τ X))).symm

/-- The surface of a skeleton with the unit colour at the triangles without a puncture. -/
def Skeleton.coloured {S : DecoratedSurface D.CrossingObject} (G : Skeleton S) :
    ColouredSurface D.CrossingObject S.surface where
  lagrangian := S.lagrangian
  isLagrangian := S.isLagrangian
  triangulation := G.triangulation
  colour F := (G.puncture F).getD (𝟙_ _)

section Recoloured

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The coupons of a system between bigger colours. -/
theorem isRecoloured_coupon {M N : t.toTriangulation.Simplex 2 → V} (h : ∀ F, M F ⟶ N F)
    (p : ∀ F, N F ⟶ M F) (a : Fin (orbifoldSystem t).card)
    (b : M ((orbifoldTet t a).face ((orbifoldSystem t).port a false 0).rev) ⊗
        M ((orbifoldTet t a).face ((orbifoldSystem t).port a false 1).rev) ⟶
      M ((orbifoldTet t a).face ((orbifoldSystem t).port a true 0).rev) ⊗
        M ((orbifoldTet t a).face ((orbifoldSystem t).port a true 1).rev)) :
    IsRecoloured (t.sign (orbifoldTet t a)) (fun i => some (M ((orbifoldTet t a).face i)))
      (fun i => N ((orbifoldTet t a).face i)) (fun i => h ((orbifoldTet t a).face i))
      (fun i => p ((orbifoldTet t a).face i)) (Arrow.mk b)
      (Arrow.mk ((p _ ⊗ₘ p _) ≫ b ≫ (h _ ⊗ₘ h _))) := by
  have e₁ := rev_port t a false 0
  have e₂ := rev_port t a false 1
  have e₃ := rev_port t a true 0
  have e₄ := rev_port t a true 1
  revert b
  generalize ((orbifoldSystem t).port a false 0).rev = j₁ at *
  generalize ((orbifoldSystem t).port a false 1).rev = j₂ at *
  generalize ((orbifoldSystem t).port a true 0).rev = j₃ at *
  generalize ((orbifoldSystem t).port a true 1).rev = j₄ at *
  generalize orbifoldTet t a = s at *
  subst e₁ e₂ e₃ e₄
  rcases Int.units_eq_one_or (t.sign s) with h | h <;> rw [h] <;>
    exact fun b =>
      ⟨b, (congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id b))).symm, rfl⟩

end Recoloured

section Main

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

/-- The marked points of a surface with dual points, as colours at the triangles. -/
theorem marks_surfaceWithPunctures {V : Type*} [Category* V] [MonoidalCategory V]
    (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (M : τ.toTriangulation.Simplex 2 → V) : (surfaceWithPunctures S τ M).marks =
      {p | ∃ F, ∃ X ∈ some (M F), p = dualPuncture τ F X} :=
  Set.ext fun p =>
    ⟨fun ⟨s, hs⟩ => ⟨s, M s, rfl, hs.symm⟩, by rintro ⟨s, _, ⟨⟩, rfl⟩; exact ⟨s, rfl⟩⟩

attribute [local instance] RelationModel.braided RelationModel.rightRigid in
/-- **Graphs with missing lines have the maps of coloured systems**: at the ends the missing points
are drawn as points of the unit colour. -/
theorem exists_unitMaps {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    [RigidCategory V] [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V]
    {θ : 𝟭 V ≅ 𝟭 V} {r : k} (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) :
    ∃ e : ∀ (S : DecoratedSurface V) (τ : OrderedTriangulation S.surface)
        {x : τ.toTriangulation.Simplex 2 → Option V},
        S.marks = {p | ∃ F, ∃ X ∈ x F, p = dualPuncture τ F X} →
          (Z.obj (halfMarked S.toExtendedSurface τ fun F => (x F).getD (𝟙_ V)) ≅ Z.obj S),
      ∀ {S S' : DecoratedSurface V} {τ : OrderedTriangulation S.surface}
        {τ' : OrderedTriangulation S'.surface} {W : BordismB S.surface S'.surface}
        (t : BordismTriangulation W τ τ') {x : t.toTriangulation.Simplex 2 → Option V}
        {x₀ : τ.toTriangulation.Simplex 2 → Option V}
        {x₁ : τ'.toTriangulation.Simplex 2 → Option V}
        (_ : ∀ F G, F.1 = G.1.image t.inVertex → x F = x₀ G)
        (_ : ∀ F G, F.1 = G.1.image t.outVertex → x F = x₁ G)
        (hS : S.marks = {p | ∃ F, ∃ X ∈ x₀ F, p = dualPuncture τ F X})
        (hS' : S'.marks = {p | ∃ F, ∃ X ∈ x₁ F, p = dualPuncture τ' F X})
        (R : CobordismGraph (S := S) (S' := S') W)
        (line : Fin R.diagram.graph.ribbons ↪ t.toTriangulation.Simplex 2)
        (point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3) (n : ℤ)
        (c : Coupons t fun F => (x F).getD (𝟙_ V)), IsAlongDual t R line point →
        (∀ ρ, x (line ρ) = some (R.diagram.colouring.ribbon ρ)) →
        (∀ F ∉ Set.range line, x F = none) →
        (∀ p a, point p = orbifoldTet t a →
          IsUnitFilling (t.sign (orbifoldTet t a)) (fun i => x ((orbifoldTet t a).face i))
            (Arrow.mk (R.diagram.colouring.coupon p)) (Arrow.mk (c a))) →
        (facesData t _ c).IsGraphMap
          (S := halfMarked S.toExtendedSurface τ fun F => (x₀ F).getD (𝟙_ V))
          (S' := halfMarked S'.toExtendedSurface τ' fun F => (x₁ F).getD (𝟙_ V)) Z.map n
          ((e S τ hS).hom ≫ Z.map (⟨W, R, n⟩ : DecoratedCobordism S S') ≫ (e S' τ' hS').inv) := by
  obtain ⟨Θ, -, hΘ⟩ := exists_readsGraphs Z hθ hr
  obtain ⟨i, q, hiq, hmap⟩ := exists_recolourMaps hθ hr Z
  refine ⟨fun S τ x hS => Θ S.toExtendedSurface τ _ ≪≫
    have h := hiq S τ (x := x) (Y := fun F => (x F).getD (𝟙_ V)) (fun F => 𝟙 _) (fun F => 𝟙 _) hS
    ⟨_, _, h.2 fun _ => Category.comp_id _, h.1 fun _ => Category.comp_id _⟩, ?_⟩
  intro S S' τ τ' W t x x₀ x₁ h₀ h₁ hS hS' R line point n c hR hx hx' hc
  obtain ⟨R₀, line₀, point₀, hR₀, -⟩ :=
    FurtherNotions.DualGraph.exists_isAlongDual RelationModel.pointDatum t
  -- the complete graph with the unit at the missing lines
  obtain ⟨f, hf⟩ := exists_labels t (fun F => (x F).getD (𝟙_ V)) c
  obtain ⟨R', line', point', hR', hl', hp'⟩ :=
    exists_isAlongDual_of_colours hR₀ (fun F => (x F).getD (𝟙_ V)) f
      (m := fun F => (x₀ F).getD (𝟙_ V)) (m' := fun F => (x₁ F).getD (𝟙_ V))
      (fun s F h => congrArg (fun o => o.getD (𝟙_ V)) (h₀ F s h).symm)
      (fun s F h => congrArg (fun o => o.getD (𝟙_ V)) (h₁ F s h).symm)
  have hc' : ∀ p a, point' p = orbifoldTet t a →
      Arrow.mk (R'.diagram.colouring.coupon p) = Arrow.mk (c a) := fun p a hpa =>
    (hp' p).trans ((congrArg (fun s => Arrow.mk (f s)) hpa).trans (hf a))
  obtain ⟨g, hg, hZ⟩ := hΘ t (fun F s h => congrArg (fun o => o.getD (𝟙_ V)) (h₀ F s h))
    (fun F s h => congrArg (fun o => o.getD (𝟙_ V)) (h₁ F s h)) c R' line' point' n hR' hl' hc'
  have hm := hmap t (x := x) (Y := fun F => (x F).getD (𝟙_ V)) (fun F => 𝟙 _) (fun F => 𝟙 _)
    (fun F => 𝟙 _) (fun F => 𝟙 _) (fun F => 𝟙 _) (fun F => 𝟙 _) hS hS' R line point R' line' point'
    n (fun _ => Category.comp_id _) (fun F s h => ⟨h₀ F s h, by rw [h₀ F s h], by rw [h₀ F s h]⟩)
    (fun F s h => ⟨h₁ F s h, by rw [h₁ F s h], by rw [h₁ F s h]⟩) hR hR' hx hx' hl'
    fun p p' hpp => by
      obtain ⟨a, ha⟩ := (orbifoldTet t).surjective (point p)
      rw [hc' p' a (hpp.symm.trans ha.symm), ← ha]
      exact (hc p a ha.symm).isRecoloured
  rw [hZ] at hm
  have hg' := congrArg (fun y => (Θ S.toExtendedSurface τ _).hom ≫ y ≫
    (Θ S'.toExtendedSurface τ' _).inv) hm
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at hg'
  rw [hg'] at hg
  simpa only [Iso.trans_hom, Iso.trans_inv, Category.assoc] using hg

/-- **The maps of foams are those of coloured systems with strands**: missing strands are drawn as
strands of the unit colour, which the lines absorb. -/
theorem exists_strandMaps (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ r) (D : SpecialOrbifoldDatum k θ) :
    ∃ (I : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
          (x : τ.toTriangulation.Simplex 2 → Option D.CrossingObject),
          Z.obj (surfaceWithPunctures S τ fun F => lineWith (x F)) ⟶
            Z.obj (halfMarked S τ fun F => (strandLine D).obj ((x F).getD (𝟙_ _))))
      (Q : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
          (x : τ.toTriangulation.Simplex 2 → Option D.CrossingObject),
          Z.obj (halfMarked S τ fun F => (strandLine D).obj ((x F).getD (𝟙_ _))) ⟶
            Z.obj (surfaceWithPunctures S τ fun F => lineWith (x F))),
      (∀ S τ x, I S τ x ≫ Q S τ x = 𝟙 _) ∧
      ∀ {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
        {τ' : OrderedTriangulation S'.surface} {W : BordismB S.surface S'.surface}
        (t : BordismTriangulation W τ τ')
        {x : t.toTriangulation.Simplex 2 → Option D.CrossingObject}
        {x₀ : τ.toTriangulation.Simplex 2 → Option D.CrossingObject}
        {x₁ : τ'.toTriangulation.Simplex 2 → Option D.CrossingObject}
        (_ : ∀ F G, F.1 = G.1.image t.inVertex → x F = x₀ G)
        (_ : ∀ F G, F.1 = G.1.image t.outVertex → x F = x₁ G)
        {f : t.toTriangulation.Simplex 3 → Arrow D.CrossingObject}
        {a : t.toTriangulation.Simplex 3 → Arrow C}
        (_ : ∀ s, IsPointLabel laxForget (t.sign s) (fun i => x (s.face i)) (f s) (a s))
        {Γ : CobordismGraph (S := surfaceWithPunctures S τ fun F => lineWith (x₀ F))
          (S' := surfaceWithPunctures S' τ' fun F => lineWith (x₁ F)) W}
        (_ : D.IsRibbonisation (R := surfaceWithPunctures S τ fun F => lineWith (x₀ F))
          (R' := surfaceWithPunctures S' τ' fun F => lineWith (x₁ F)) t (fun F => lineLabel (x F))
          (D.discLabel t) a Γ) (n : ℤ),
        ∃ (c : Coupons t fun F => (x F).getD (𝟙_ D.CrossingObject))
          (w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ),
          (∀ s, IsUnitFilling (t.sign (orbifoldTet t s)) (fun i => x ((orbifoldTet t s).face i))
            (f (orbifoldTet t s)) (Arrow.mk (c s))) ∧
          IsCentreWeighting (orbifoldSystem t) w ∧
          (strandData (facesData t _ c) w).IsGraphMap
            (S := halfMarked S τ fun F => (strandLine D).obj ((x₀ F).getD (𝟙_ _)))
            (S' := halfMarked S' τ' fun F => (strandLine D).obj ((x₁ F).getD (𝟙_ _))) Z.map n
            (Q S τ x₀ ≫ Z.map (⟨W, Γ, n⟩ : DecoratedCobordism
              (surfaceWithPunctures S τ fun F => lineWith (x₀ F))
              (surfaceWithPunctures S' τ' fun F => lineWith (x₁ F))) ≫ I S' τ' x₁) := by
  obtain ⟨Θ, -, hΘ⟩ := exists_readsGraphs Z hθ hr
  obtain ⟨i, q, hiq, hmap⟩ := exists_recolourMaps hθ hr Z
  refine ⟨fun S τ x => i (surfaceWithPunctures S τ fun F => lineWith (x F)) τ
      (x := fun F => some (lineWith (x F))) (Y := fun F => (strandLine D).obj ((x F).getD (𝟙_ _)))
      (fun F => addStrand laxForget (x F)) (fun F => dropStrand (x F))
      (marks_surfaceWithPunctures _ _ _) ≫ (Θ S τ _).inv,
    fun S τ x => (Θ S τ _).hom ≫ q (surfaceWithPunctures S τ fun F => lineWith (x F)) τ
      (x := fun F => some (lineWith (x F))) (Y := fun F => (strandLine D).obj ((x F).getD (𝟙_ _)))
      (fun F => addStrand laxForget (x F)) (fun F => dropStrand (x F))
      (marks_surfaceWithPunctures _ _ _), fun S τ x => ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id_assoc _ _)).trans
      ((hiq _ _ _ _ _).1 fun F => addStrand_dropStrand _))
  intro S S' τ τ' W t x x₀ x₁ h₀ h₁ f a hlabel Γ hΓ n
  obtain ⟨c, b, w, g, hc, hw, hb, hg, hZ⟩ := exists_systems_of_foam hθ hr hΘ h₀ h₁ hlabel hΓ n
  obtain ⟨G₀, line₀, point₀, -, -, -, hG₀, -⟩ := hΓ
  let T₁ (x : Option D.CrossingObject) : C := (strandLine D).obj (x.getD (𝟙_ _))
  -- the complete graphs with the colours of the systems
  obtain ⟨fb, hfb⟩ := exists_labels t (fun F => lineWith (x F)) b
  obtain ⟨Rb, lb, pb, hRb, hlb, hpb⟩ :=
    exists_isAlongDual_of_colours hG₀ (fun F => lineWith (x F)) fb
      (m := fun F => lineWith (x₀ F)) (m' := fun F => lineWith (x₁ F))
      (fun s F h => congrArg lineWith (h₀ F s h).symm)
      (fun s F h => congrArg lineWith (h₁ F s h).symm)
  let b' : Coupons t fun F => T₁ (x F) := fun s => (strandData (facesData t _ c) w).coupon s
  obtain ⟨fs, hfs⟩ := exists_labels t (fun F => T₁ (x F)) b'
  obtain ⟨Rs, ls, ps, hRs, hls, hps⟩ := exists_isAlongDual_of_colours hG₀ (fun F => T₁ (x F)) fs
    (m := fun F => T₁ (x₀ F)) (m' := fun F => T₁ (x₁ F))
    (fun s F h => congrArg T₁ (h₀ F s h).symm) (fun s F h => congrArg T₁ (h₁ F s h).symm)
  have hbc : ∀ p a, pb p = orbifoldTet t a →
      Arrow.mk (Rb.diagram.colouring.coupon p) = Arrow.mk (b a) := fun p a hpa =>
    (hpb p).trans ((congrArg (fun s => Arrow.mk (fb s)) hpa).trans (hfb a))
  have hsc : ∀ p a, ps p = orbifoldTet t a →
      Arrow.mk (Rs.diagram.colouring.coupon p) = Arrow.mk (b' a) := fun p a hpa =>
    (hps p).trans ((congrArg (fun s => Arrow.mk (fs s)) hpa).trans (hfs a))
  -- their maps
  obtain ⟨g₁, hg₁, hZ₁⟩ := hΘ t (fun F s h => congrArg lineWith (h₀ F s h))
    (fun F s h => congrArg lineWith (h₁ F s h)) b Rb lb pb n hRb hlb hbc
  obtain ⟨g₂, hg₂, hZ₂⟩ := hΘ t (fun F s h => congrArg T₁ (h₀ F s h))
    (fun F s h => congrArg T₁ (h₁ F s h)) b' Rs ls ps n hRs hls hsc
  obtain rfl : g₁ = g := hg₁.eq Z.isGraphTQFT.1 hg
  let y : t.toTriangulation.Simplex 2 → Option C := fun F => some (lineWith (x F))
  let y₀ : τ.toTriangulation.Simplex 2 → Option C := fun F => some (lineWith (x₀ F))
  let y₁ : τ'.toTriangulation.Simplex 2 → Option C := fun F => some (lineWith (x₁ F))
  let h (F : t.toTriangulation.Simplex 2) : (y F).getD (𝟙_ C) ⟶ T₁ (x F) :=
    addStrand laxForget (x F)
  let p (F : t.toTriangulation.Simplex 2) : T₁ (x F) ⟶ (y F).getD (𝟙_ C) := dropStrand (x F)
  have hm := hmap t (x := y) (x₀ := y₀) (x₁ := y₁) h p
    (fun F => addStrand laxForget (x₀ F)) (fun F => dropStrand (x₀ F))
    (fun F => addStrand laxForget (x₁ F)) (fun F => dropStrand (x₁ F))
    (marks_surfaceWithPunctures _ _ _) (marks_surfaceWithPunctures _ _ _) Rb lb.toEmbedding pb
    Rs ls ps n (fun F => addStrand_dropStrand _)
    (fun F s h => ⟨congrArg (fun o => some (lineWith o)) (h₀ F s h),
      congrArg (fun o => Arrow.mk (addStrand laxForget o)) (h₀ F s h),
      congrArg (fun o => Arrow.mk (dropStrand o)) (h₀ F s h)⟩)
    (fun F s h => ⟨congrArg (fun o => some (lineWith o)) (h₁ F s h),
      congrArg (fun o => Arrow.mk (addStrand laxForget o)) (h₁ F s h),
      congrArg (fun o => Arrow.mk (dropStrand o)) (h₁ F s h)⟩) hRb hRs
    (fun ρ => congrArg some (hlb ρ).symm)
    (fun F hF => absurd ⟨lb.symm F, lb.apply_symm_apply F⟩ hF) hls
    fun p p' hpp => by
      obtain ⟨a, ha⟩ := (orbifoldTet t).surjective (pb p)
      rw [hbc p a ha.symm, hsc p' a (hpp.symm.trans ha.symm), ← ha]
      have h := isRecoloured_coupon t (fun F => addStrand laxForget (x F))
        (fun F => dropStrand (x F)) a (b a)
      rwa [← hb a] at h
  have key {A₀ A₁ A₂ B₀ B₁ B₂ : ModuleCat.{v} k} (Θ₀ : A₀ ≅ A₁) (Θ₁ : B₀ ≅ B₁) {g : A₀ ⟶ B₀}
      {m : A₁ ⟶ B₁} (h : m = CategoryStruct.comp Θ₀.inv (g ≫ Θ₁.hom)) {q : A₁ ⟶ A₂} {m' : A₂ ⟶ B₂}
      {i : B₂ ⟶ B₁} (h' : m = CategoryStruct.comp q (m' ≫ i)) :
      g = CategoryStruct.comp (CategoryStruct.comp Θ₀.hom q)
        (CategoryStruct.comp m' (i ≫ Θ₁.inv)) := by
    have h₂ := congrArg (fun y => CategoryStruct.comp Θ₀.hom (y ≫ Θ₁.inv)) (h.symm.trans h')
    simpa using h₂
  rw [hZ₁.trans hZ.symm] at hm
  refine ⟨c, w, hc, hw, ?_⟩
  rw [key _ _ hZ₂ hm] at hg₂
  exact hg₂

omit [IsAlgClosed k] in
/-- The pair of a coloured system along a triangulation. -/
theorem mem_strandPairs_facesData (Z : RTTheory k θ r)
    (Z' : RTTheory k (orbifoldTwist D) r')
    {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} {W : BordismB S.surface S'.surface}
    (t : BordismTriangulation W τ τ') {X : t.toTriangulation.Simplex 2 → D.CrossingObject}
    {X₀ : τ.toTriangulation.Simplex 2 → D.CrossingObject}
    {X₁ : τ'.toTriangulation.Simplex 2 → D.CrossingObject}
    (h₀ : ∀ F G, F.1 = G.1.image t.inVertex → X F = X₀ G)
    (h₁ : ∀ F G, F.1 = G.1.image t.outVertex → X F = X₁ G) (c : Coupons t X)
    {w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ}
    (hw : IsCentreWeighting (orbifoldSystem t) w)
    {n : ℤ} {g : Z.obj (halfMarked S τ fun F => (strandLine D).obj (X₀ F)) ⟶
      Z.obj (halfMarked S' τ' fun F => (strandLine D).obj (X₁ F))}
    (hg : (strandData (facesData t X c) w).IsGraphMap
      (S := halfMarked S τ fun F => (strandLine D).obj (X₀ F))
      (S' := halfMarked S' τ' fun F => (strandLine D).obj (X₁ F)) Z.map n g)
    {g' : Z'.obj (halfMarked S τ X₀) ⟶ Z'.obj (halfMarked S' τ' X₁)}
    (hg' : (facesData t X c).IsGraphMap (S := halfMarked S τ X₀) (S' := halfMarked S' τ' X₁)
      Z'.map n g') :
    (eqToHom (congrArg Z.obj (strandSurface_halfMarked S τ X₀)) ≫ (D.volumeFactor t • g) ≫
      eqToHom (congrArg Z.obj (strandSurface_halfMarked S' τ' X₁).symm), g') ∈
      strandPairs (S := halfMarked S τ X₀) (S' := halfMarked S' τ' X₁) (V := W) Z Z' n
        (orbifoldSystem t) := by
  have hS := strandSurface_halfMarked (D := D) S τ X₀
  have hS' := strandSurface_halfMarked (D := D) S' τ' X₁
  refine ⟨facesData t X c, w, hw, hasSmoothEnds_facesData t h₀ h₁ c, hg',
    eqToHom (congrArg Z.obj hS) ≫ g ≫ eqToHom (congrArg Z.obj hS'.symm),
    isGraphMap_cast (E := S) (E' := S') (V := W) Z
      (Set.range_comp (RT.Recolour.mark (strandLine D)) (halfMark τ X₀)).symm
      (Set.range_comp (RT.Recolour.mark (strandLine D)) (halfMark τ' X₁)).symm
      (strandSurface D (halfMarked S τ X₀)).finite_marks
      (strandSurface D (halfMarked S τ X₀)).injOn_pt
      (halfMarked S τ fun F => (strandLine D).obj (X₀ F)).finite_marks
      (halfMarked S τ fun F => (strandLine D).obj (X₀ F)).injOn_pt
      (strandSurface D (halfMarked S' τ' X₁)).finite_marks
      (strandSurface D (halfMarked S' τ' X₁)).injOn_pt
      (halfMarked S' τ' fun F => (strandLine D).obj (X₁ F)).finite_marks
      (halfMarked S' τ' fun F => (strandLine D).obj (X₁ F)).injOn_pt hS hS' hg, ?_⟩
  have key {A A' B B' : ModuleCat.{v} k} (i : A ⟶ A') (f : A' ⟶ B') (j : B' ⟶ B) {x y : k}
      (h : x = y) : i ≫ (y • f) ≫ j = x • (i ≫ f ≫ j) := by
    rw [h, Linear.smul_comp, Linear.comp_smul]
  exact key _ _ _ (systemFactor_orbifoldSystem t D)

/-- Maps at the ends of foams, with which the value of a foam and the map of its graph are a pair of
a coloured system. -/
structure FoamMaps (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r') where
  /-- Missing strands are put in as strands of the unit colour. -/
  add : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S),
    Z.obj G.surface ⟶ Z.obj (strandSurface D G.coloured.marked)
  /-- They are left out. -/
  drop : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S),
    Z.obj (strandSurface D G.coloured.marked) ⟶ Z.obj G.surface
  /-- The same in the theory of the bimodules with crossings. -/
  iso : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S),
    Z'.obj G.coloured.marked ≅ Z'.obj S
  add_drop : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), add G ≫ drop G = 𝟙 _
  mem_strandPairs : ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S')
    (G : Skeleton S) (G' : Skeleton S')
    (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
    (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
    IsFoamification (orbifoldTwist D) laxForget M t Γ →
      (drop G ≫ (D.volumeFactor t • Z.map
          (⟨M.toBordismB, Γ, M.weight⟩ : DecoratedCobordism G.surface G'.surface)) ≫ add G',
        (iso G).hom ≫ Z'.map M ≫ (iso G').inv) ∈
          strandPairs (S := G.coloured.marked) (S' := G'.coloured.marked) (V := M.toBordismB)
            Z Z' M.weight (orbifoldSystem t)

attribute [local instance] CrossingObject.monoidalPreadditive CrossingObject.monoidalLinear in
/-- **The value of a foam and the map of its graph are a pair**, up to maps at the ends. -/
theorem nonempty_foamMaps (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hθ' : TensorCat.IsModular k (orbifoldTwist D))
    (hr' : r' ^ 2 = TensorCat.premodularDim k (orbifoldTwist D)) (Z : RTTheory k θ r)
    (Z' : RTTheory k (orbifoldTwist D) r') : Nonempty (FoamMaps Z Z') := by
  obtain ⟨I, Q, hIQ, hmap⟩ := exists_strandMaps hθ hr Z D
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨e, he⟩ := exists_unitMaps (V := D.CrossingObject) hθ' hr' Z'
  have hS {S : DecoratedSurface D.CrossingObject} (G : Skeleton S) :=
    strandSurface_halfMarked (D := D) S.toExtendedSurface G.triangulation
      fun F => (G.puncture F).getD (𝟙_ _)
  refine ⟨{
    add := fun {S} G => I S.toExtendedSurface G.triangulation G.puncture ≫
      eqToHom (congrArg Z.obj (hS G).symm)
    drop := fun {S} G => eqToHom (congrArg Z.obj (hS G)) ≫
      Q S.toExtendedSurface G.triangulation G.puncture
    iso := fun {S} G => e S G.triangulation G.marks_eq
    add_drop := fun {S} G => ?_
    mem_strandPairs := fun {S S'} M G G' t Γ hΓ => ?_ }⟩
  · have key {A B B' : ModuleCat.{v} k} (i : A ⟶ B) (q : B ⟶ A) (h : B' = B) (hi : i ≫ q = 𝟙 _) :
        (i ≫ eqToHom h.symm) ≫ eqToHom h ≫ q = 𝟙 _ := by
      subst h
      simpa using hi
    exact key _ _ _ (hIQ _ _ _)
  · obtain ⟨-, R, hcalc, line, point, x, f, a, hR, hx, hx', hf, hlabel, hΓ⟩ :=
      isFoamification_iff.1 hΓ
    obtain ⟨h₀, h₁⟩ := colour_eq_of_marks hR line.injective G.marks_eq G'.marks_eq hx hx'
    have h₀' : ∀ F s, F.1 = s.1.image t.inVertex → x F = G.puncture s := fun F s h =>
      (h₀ s F h).symm
    have h₁' : ∀ F s, F.1 = s.1.image t.outVertex → x F = G'.puncture s := fun F s h =>
      (h₁ s F h).symm
    obtain ⟨c, w, hc, hw, hg⟩ := hmap t h₀' h₁' hlabel hΓ M.weight
    have hg' := he t h₀' h₁' G.marks_eq G'.marks_eq R line point M.weight c hR hx hx'
      fun p a hpa => by
        have h := hc a
        rwa [← congrArg f hpa, hf p] at h
    rw [← Z'.map_eq_of_isEqualInCalculus hθ' hr' hcalc] at hg'
    have hmem := mem_strandPairs_facesData Z Z' t
      (fun F s h => congrArg (fun o => o.getD (𝟙_ _)) (h₀' F s h))
      (fun F s h => congrArg (fun o => o.getD (𝟙_ _)) (h₁' F s h)) c hw hg hg'
    have key {A A' B B' P P' : ModuleCat.{v} k} (i : A ⟶ A') (q : A' ⟶ P) (z : P ⟶ P') (y : k)
        (i' : P' ⟶ B') (j : B' ⟶ B) :
        i ≫ (y • (q ≫ z ≫ i')) ≫ j = (i ≫ q) ≫ (y • z) ≫ i' ≫ j := by
      simp
    refine Set.mem_of_eq_of_mem ?_ hmem
    exact Prod.ext (key _ _ _ _ _ _).symm rfl

end Main

end FurtherTheorems.GeneralisedOrbifolds

end
