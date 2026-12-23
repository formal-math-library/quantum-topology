/-
Numbers on the coupons of graphs that graphical calculus keeps.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Calculus
import Canon.Lemmas.RibbonDiagram.PointedEval
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Numbers on coupons

Let every morphism of a ribbon category over `ℤ/2` have a number in `ℤ/2`, that of a composite or a
product being the product.  Then a graph whose coupons all have the number `1` is equal by graphical
calculus only to graphs of this kind.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsNumbering n`: the numbers `n` are of this kind.
* `FurtherTheorems.GeneralisedOrbifolds.isOne_of_isEqualInCalculus`: what graphical calculus keeps.
-/

noncomputable section

open BordismB CategoryTheory DGGPR MonoidalCategory RibbonGraphB Set
open scoped Manifold

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Figures

variable {V : Type u} [Category.{v} V] {n : Arrow V → ZMod 2} {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

variable (n) in
/-- All coupons of a figure in a manifold have the number `1`. -/
def IsOne (F : ManifoldFigure V I M) : Prop :=
  ∀ w ∈ F.2, n w.2 = 1

/-- A figure has this property exactly when its parts in a set and outside have it. -/
theorem isOne_iff_part (F : ManifoldFigure V I M) (K : Set M) :
    IsOne n F ↔ IsOne n (F.part K) ∧ IsOne n (F.part Kᶜ) := by
  refine ⟨fun h => ⟨fun w hw => h w hw.1, fun w hw => h w hw.1⟩, fun h w hw => ?_⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  by_cases hK : w.1 ⟨(0, 0), h0⟩ ∈ K
  · exact h.1 w ⟨hw, _, mem_range_self _, hK⟩
  · exact h.2 w ⟨hw, _, mem_range_self _, hK⟩

/-- The coupons of the image of a figure of space are its own. -/
theorem isOne_image_iff (ψ : ℝ × ℝ × ℝ → M) (F : Figure V) :
    IsOne n (Figure.image I ψ F) ↔ ∀ a ∈ F.arrows, n a = 1 := by
  constructor
  · rintro h _ ⟨w₀, hw₀, rfl⟩
    exact h (ψ ∘ w₀.1, w₀.2) ⟨w₀, hw₀, rfl, IsSameCoupon.refl _⟩
  · rintro h w ⟨w₀, hw₀, hw, -⟩
    rw [hw]
    exact h _ ⟨w₀, hw₀, rfl⟩

variable [MonoidalCategory V] [RightRigidCategory V] {S S' : DecoratedSurface V}

/-- The coupons of the figure of a graph in a bordism are those of the graph. -/
theorem isOne_figure_iff {W : BordismB S.surface S'.surface}
    {R : CobordismGraph (S := S) (S' := S') W} :
    IsOne n R.figure ↔ ∀ c, n (Arrow.mk (R.diagram.colouring.coupon c)) = 1 := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hn (c) : R.nhd.Nonempty := ⟨_, R.support_subset_nhd
    ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ h0⟩), R.diagram.plaque_mem_openCube c _ h0⟩⟩
  by_cases h : R.nhd.Nonempty
  · have h1 : R.figure = _ := iSup_pos h
    rw [h1, isOne_image_iff]
    exact ⟨fun h c => h _ ⟨_, ⟨c, rfl⟩, rfl⟩, by rintro h _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact h c⟩
  · have h1 : R.figure = ⊥ := iSup_neg h
    rw [h1]
    exact iff_of_true (fun w hw => hw.elim) fun c => (h (hn c)).elim

end Figures

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]

/-- Every morphism of `V`, a category over `ℤ/2`, has a number `n` in `ℤ/2`, that of a sum being
the sum and that of a composite or a product the product.  Over a field in which `2` is not zero
there are no such numbers, as every identity is twice a morphism. -/
structure IsNumbering (n : Arrow V → ZMod 2) : Prop where
  id (X : V) : n (Arrow.mk (𝟙 X)) = 1
  comp {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) :
    n (Arrow.mk (f ≫ g)) = n (Arrow.mk f) * n (Arrow.mk g)
  tensor {X Y X' Y' : V} (f : X ⟶ Y) (g : X' ⟶ Y') :
    n (Arrow.mk (f ⊗ₘ g)) = n (Arrow.mk f) * n (Arrow.mk g)
  add {X Y : V} (f g : X ⟶ Y) : n (Arrow.mk (f + g)) = n (Arrow.mk f) + n (Arrow.mk g)

variable {n : Arrow V → ZMod 2}

namespace IsNumbering

variable (hn : IsNumbering n)

include hn

/-- An isomorphism has the number `1`. -/
theorem iso {X Y : V} (f : X ⟶ Y) [IsIso f] : n (Arrow.mk f) = 1 :=
  ((RibbonDiagramB.zmodTwo_mul_eq_one_iff _ _).1 ((hn.comp f (inv f)).symm.trans
    ((congrArg (fun f => n (Arrow.mk f)) (IsIso.hom_inv_id f)).trans (hn.id X)))).1

theorem zero {X Y : V} : n (Arrow.mk (0 : X ⟶ Y)) = 0 := by
  simpa using hn.add (0 : X ⟶ Y) 0

theorem sum_smul [Linear (ZMod 2) V] {X Y : V} {ι : Type*} (s : Finset ι) (c : ι → ZMod 2)
    (f : ι → (X ⟶ Y)) :
    n (Arrow.mk (∑ i ∈ s, c i • f i)) = ∑ i ∈ s, c i * n (Arrow.mk (f i)) := by
  have h1 : ∀ (c : ZMod 2) (f : X ⟶ Y), n (Arrow.mk (c • f)) = c * n (Arrow.mk f) := by
    intro c f
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · rw [zero_smul, zero_mul, hn.zero]
    · rw [one_smul, one_mul]
  induction s using Finset.cons_induction with
  | empty => exact hn.zero
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, hn.add, h1, ih]

variable [RightRigidCategory V]

/-- The two morphisms of a duality have the number `1`. -/
theorem duality (X : V) : n (Arrow.mk (η_ X Xᘁ)) = 1 ∧ n (Arrow.mk (ε_ X Xᘁ)) = 1 := by
  have h := congrArg (fun f => n (Arrow.mk f)) (ExactPairing.evaluation_coevaluation X Xᘁ)
  simp only [hn.comp, hn.iso, ← id_tensorHom, ← tensorHom_id, hn.tensor, one_mul, mul_one] at h
  exact (RibbonDiagramB.zmodTwo_mul_eq_one_iff _ _).1 h

variable [BraidedCategory V] (θ : 𝟭 V ≅ 𝟭 V)

open RibbonDiagramB in
/-- The value of a diagram has the number `1` exactly when all its coupons have. -/
theorem eval_eq_one_iff : ∀ {X Y : FreeMonoidalCategory (V × Bool)} (T : RibbonDiagramB V X Y),
    n (Arrow.mk (eval θ T)) = 1 ↔ ∀ a ∈ couponArrows T, n a = 1
  | _, _, RibbonDiagramB.comp f g => by
    have h : n (Arrow.mk (eval θ (f.comp g))) =
        n (Arrow.mk (eval θ f)) * n (Arrow.mk (eval θ g)) := hn.comp _ _
    rw [h, zmodTwo_mul_eq_one_iff, eval_eq_one_iff f, eval_eq_one_iff g, couponArrows]
    simp only [Set.mem_union, or_imp, forall_and]
  | _, _, RibbonDiagramB.tensor f g => by
    have h : n (Arrow.mk (eval θ (f.tensor g))) =
        n (Arrow.mk (eval θ f)) * n (Arrow.mk (eval θ g)) := hn.tensor _ _
    rw [h, zmodTwo_mul_eq_one_iff, eval_eq_one_iff f, eval_eq_one_iff g, couponArrows]
    simp only [Set.mem_union, or_imp, forall_and]
  | X, Y, RibbonDiagramB.coupon _ _ f => by
    have h : eval θ (RibbonDiagramB.coupon X Y f) = f := rfl
    rw [h, couponArrows]
    simp only [Set.mem_singleton_iff, forall_eq]
    rw [hn.comp, hn.comp, hn.iso (rowIso X).hom, hn.iso (rowIso Y).inv, one_mul, mul_one]
  | _, _, RibbonDiagramB.id _ => iff_of_true (hn.id _) fun _ h => h.elim
  | _, _, RibbonDiagramB.struct s =>
    haveI : IsIso s := IsIso.of_groupoid s
    iff_of_true (hn.iso ((FreeMonoidalCategory.project signedObj).map s)) fun _ h => h.elim
  | _, _, RibbonDiagramB.crossing X Y =>
    iff_of_true (hn.iso (β_ (obj X) (obj Y)).hom) fun _ h => h.elim
  | _, _, RibbonDiagramB.crossingInv X Y =>
    iff_of_true (hn.iso (β_ (obj X) (obj Y)).inv) fun _ h => h.elim
  | _, _, RibbonDiagramB.twist X => iff_of_true (hn.iso (θ.hom.app (obj X))) fun _ h => h.elim
  | _, _, RibbonDiagramB.twistInv X => iff_of_true (hn.iso (θ.inv.app (obj X))) fun _ h => h.elim
  | _, _, RibbonDiagramB.cup X => iff_of_true (hn.duality X).1 fun _ h => h.elim
  | _, _, RibbonDiagramB.cap X => iff_of_true (hn.duality X).2 fun _ h => h.elim

end IsNumbering

variable [RightRigidCategory V] [BraidedCategory V] [Linear (ZMod 2) V] {θ : 𝟭 V ≅ 𝟭 V}
  {S S' : DecoratedSurface V}

open Classical in
/-- In a skein relation the coefficients of the graphs whose coupons all have the number `1` add up
to zero. -/
theorem sum_isOne (hn : IsNumbering n) {W : BordismB S.surface S'.surface} {m : ℕ}
    {c : Fin m → ZMod 2} {R : Fin m → CobordismGraph (S := S) (S' := S') W}
    (h : IsSkeinRelation θ c R) :
    ∑ i, c i * (if IsOne n (R i).figure then 1 else 0 : ZMod 2) = 0 := by
  obtain ⟨β, X, Y, D, E, -, hout, hin, hdef, hsum⟩ := h
  have key : ∀ i, (if IsOne n (R i).figure then 1 else 0 : ZMod 2) =
      (if ∀ j, IsOne n (ManifoldFigure.part (R j).figure (β '' Icc 0 1)ᶜ) then 1 else 0) *
        n (Arrow.mk ((E i).eval θ)) := by
    intro i
    have h0 : (D i).figure.arrows = (E i).figure.arrows := by
      obtain ⟨D', hD', hE⟩ := hdef i
      rw [← hE]
      exact hD'.couponColours_eq
    have h1 : IsOne n (R i).figure ↔ n (Arrow.mk ((E i).eval θ)) = 1 ∧
        ∀ j, IsOne n (ManifoldFigure.part (R j).figure (β '' Icc 0 1)ᶜ) := by
      rw [isOne_iff_part _ (β '' Icc 0 1), hin i, isOne_image_iff, h0,
        RibbonDiagramB.arrows_figure, ← hn.eval_eq_one_iff θ (E i)]
      exact and_congr_right fun _ => ⟨fun h j => hout i j ▸ h, fun h => h i⟩
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    by_cases hA : n (Arrow.mk ((E i).eval θ)) = 1
    · by_cases hB : ∀ j, IsOne n (ManifoldFigure.part (R j).figure (β '' Icc 0 1)ᶜ)
      · rw [if_pos (h1.mpr ⟨hA, hB⟩), if_pos hB, hA, mul_one]
      · rw [if_neg fun h => hB (h1.mp h).2, if_neg hB, zero_mul]
    · rw [if_neg fun h => hA (h1.mp h).1, (h2 _).resolve_right hA, mul_zero]
  have h3 := congrArg (fun f => n (Arrow.mk f)) hsum
  rw [hn.sum_smul, hn.zero] at h3
  refine (Finset.sum_congr rfl fun i _ => (congrArg (c i * ·) (key i)).trans
    (mul_left_comm _ _ _)).trans ?_
  rw [← Finset.mul_sum, h3, mul_zero]

/-- **A graph whose coupons all have the number `1`** is equal by graphical calculus only to graphs
of this kind. -/
theorem isOne_of_isEqualInCalculus (hn : IsNumbering n) {M M' : DecoratedCobordism S S'}
    (h : IsEqualInCalculus (ZMod 2) θ M M') (hM : IsOne n M.graph.figure) :
    IsOne n M'.graph.figure := by
  classical
  let v (N : DecoratedCobordism S S') : ZMod 2 := if IsOne n N.graph.figure then 1 else 0
  have hv : skeinRelations (ZMod 2) θ S S' ≤
      LinearMap.ker (Finsupp.linearCombination (ZMod 2) v) := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨N, N', ⟨ψ, -, hψ, hw⟩, rfl⟩ | ⟨W, w, m, c, R, hR, rfl⟩)
    · have hu : IsOne n N'.graph.figure ↔ IsOne n N.graph.figure := hψ ▸ Set.forall_mem_image
      have : v N = v N' := if_congr hu.symm rfl rfl
      simp [this]
    · simpa [v] using sum_isOne hn hR
  have h1 := hv h.2
  by_contra hM'
  have e1 : v M = 1 := if_pos hM
  have e2 : v M' = 0 := if_neg hM'
  simp [e1, e2] at h1

end FurtherTheorems.GeneralisedOrbifolds

end
