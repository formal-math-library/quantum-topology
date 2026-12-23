/-
The product of two lasagna algebras.
-/
import Canon.Lasagna.Theory
import Mathlib.LinearAlgebra.Prod

/-!
# Products of lasagna algebras

Two lasagna algebras over one ring and level have a product: the module of a link is the product
of the two modules, and a diagram acts on each factor by the map of that factor.

## Main definitions and results

* `KhovanovStudies.ProductTheory.prodTheory A B`: the product.
* `KhovanovStudies.ProductTheory.of_eq_of_iff`: equality in the sum of all bidegrees is equality of
  both components.
-/

open scoped Manifold DirectSum
open Lasagna

noncomputable section

namespace KhovanovStudies.ProductTheory

universe v w

/-- Elements of different summands are equal in the direct sum only if both are zero. -/
theorem eq_zero_of_of_eq {I : Type*} [DecidableEq I] {P : I → Type*} [∀ i, AddCommGroup (P i)]
    {a b : I} (hab : a ≠ b) {u : P a} {w : P b} (h : DirectSum.of P a u = DirectSum.of P b w) :
    u = 0 ∧ w = 0 := by
  have ha := congrArg (fun z : ⨁ i, P i => z a) h
  have hb := congrArg (fun z : ⨁ i, P i => z b) h
  simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hab,
    DirectSum.of_eq_of_ne _ _ _ hab.symm] at ha hb
  exact ⟨ha, hb.symm⟩

/-- Elements of two families of products are equal in the direct sum exactly if both components
are. -/
theorem of_eq_of_iff {I : Type*} [DecidableEq I] {M M' : I → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, AddCommGroup (M' i)] {a b : I}
    {x : M a × M' a} {y : M b × M' b} :
    DirectSum.of (fun i => M i × M' i) a x = DirectSum.of (fun i => M i × M' i) b y ↔
      DirectSum.of M a x.1 = DirectSum.of M b y.1 ∧
        DirectSum.of M' a x.2 = DirectSum.of M' b y.2 := by
  rcases eq_or_ne a b with rfl | hab
  · simp only [(DirectSum.of_injective _).eq_iff]
    exact Prod.ext_iff
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := eq_zero_of_of_eq (P := fun i => M i × M' i) hab h
    simp [hx, hy]
  · rintro ⟨h, h'⟩
    obtain ⟨hx, hy⟩ := eq_zero_of_of_eq hab h
    obtain ⟨hx', hy'⟩ := eq_zero_of_of_eq hab h'
    rw [show x = 0 from Prod.ext hx hx', show y = 0 from Prod.ext hy hy', map_zero, map_zero]

attribute [local instance] sumOrder optionOrder

variable {R : Type w} [CommRing R] {N : ℕ}

/-- The product of two lasagna algebras: pairs of classes, every diagram acting on each
component separately. -/
def prodTheory (A B : Theory.{v} R N) : Theory.{v} R N where
  space K p := ModuleCat.of R (A.space K p × B.space K p)
  transport g hg K K' hK p :=
    LinearEquiv.prodCongr (A.transport g hg K K' hK p) (B.transport g hg K K' hK p)
  transport_refl' h K hK p x :=
    Prod.ext (A.transport_refl' h K hK p _) (B.transport_refl' h K hK p _)
  transport_trans' g g' hg hg' hgg' K K' K'' hK hK' hK'' p x :=
    Prod.ext (A.transport_trans' g g' hg hg' hgg' K K' K'' hK hK' hK'' p _)
      (B.transport_trans' g g' hg hg' hgg' K K' K'' hK hK' hK'' p _)
  evaluate D d :=
    ((A.evaluate D d).compLinearMap fun _ => LinearMap.fst R _ _).prod
      ((B.evaluate D d).compLinearMap fun _ => LinearMap.snd R _ _)
  evaluate_isotopic' D D' h d v :=
    of_eq_of_iff.2 ⟨A.evaluate_isotopic' D D' h d _, B.evaluate_isotopic' D D' h d _⟩
  evaluate_natural' D D' f e g g₀ hG hf hball hfg hg₀ hT d d' v v' h := by
    refine Eq.trans ?_ (map_zsmul _ _ _)
    refine of_eq_of_iff.2 ⟨?_, ?_⟩
    · exact (A.evaluate_natural' D D' f e g g₀ hG hf hball hfg hg₀ hT d d' _ _
        fun i => (of_eq_of_iff.1 (h i)).1).trans (map_zsmul _ _ _).symm
    · exact (B.evaluate_natural' D D' f e g g₀ hG hf hball hfg hg₀ hT d d' _ _
        fun i => (of_eq_of_iff.1 (h i)).2).trans (map_zsmul _ _ _).symm
  evaluate_radial' D hD p x :=
    of_eq_of_iff.2 ⟨A.evaluate_radial' D hD p _, B.evaluate_radial' D hD p _⟩
  evaluate_comp' D₁ D₂ D hI d₁ d₂ v₁ v₂ := by
    refine of_eq_of_iff.2 ⟨?_, ?_⟩
    · refine Eq.trans ?_ ((A.evaluate_comp' D₁ D₂ D hI d₁ d₂ (fun i => (v₁ i).1)
        fun i => (v₂ i).1).trans ?_)
      · refine congrArg _ (congrArg (A.evaluate D _) (funext fun i => ?_))
        rcases i with i | i <;> rfl
      · refine congrArg _ (congrArg (A.evaluate D₂ _) (funext fun i => ?_))
        rcases i with _ | i <;> rfl
    · refine Eq.trans ?_ ((B.evaluate_comp' D₁ D₂ D hI d₁ d₂ (fun i => (v₁ i).2)
        fun i => (v₂ i).2).trans ?_)
      · refine congrArg _ (congrArg (B.evaluate D _) (funext fun i => ?_))
        rcases i with i | i <;> rfl
      · refine congrArg _ (congrArg (B.evaluate D₂ _) (funext fun i => ?_))
        rcases i with _ | i <;> rfl

end KhovanovStudies.ProductTheory

end
