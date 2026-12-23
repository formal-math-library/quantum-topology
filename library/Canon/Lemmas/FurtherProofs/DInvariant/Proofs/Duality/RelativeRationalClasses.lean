import Canon.Lemmas.Duality.SmallCochains
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# Rational representatives of real relative classes

Let `(X, S)` be a pair of spaces whose integral homology is finitely generated.  The real relative
cohomology of a positive degree has finite dimension and every class is a real combination of
classes of rational relative cocycles.  If `S` has a neighbourhood `N` deforming onto it and `X`
is compact, embedded in `V` with the complement of `S` open in `V`, every rational relative
cocycle is, up to a relative coboundary, the restriction of a cocycle of `V` with compact support
off the image of `S`.
-/

open Set Module CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

section Coefficients

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {q : ℕ}

/-- An additive map of coefficients commutes with the evaluation on chains. -/
theorem linearCombination_comp_addMonoidHom (h : A →+ B) (φ : singularCochain X A q)
    (c : singularChain X q) :
    Finsupp.linearCombination ℤ (h ∘ φ : singularCochain X B q) c =
      h (Finsupp.linearCombination ℤ φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s a =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_zsmul]
    rfl

/-- An additive map of coefficients commutes with the coboundary. -/
theorem singularCoboundary_comp_addMonoidHom_ringChange (R R' : Type) [CommRing R] [CommRing R'] [Module R A]
    [Module R' B] (h : A →+ B) (φ : singularCochain X A q) :
    singularCoboundary R' X B q (h ∘ φ : singularCochain X B q) =
      (h ∘ singularCoboundary R X A q φ : singularCochain X B (q + 1)) := by
  funext τ
  rw [singularCoboundary_apply_eq_linearCombination, linearCombination_comp_addMonoidHom,
    ← singularCoboundary_apply_eq_linearCombination (R := R)]
  rfl

/-- The real cochain of a rational cochain. -/
@[reducible] def realCochain (φ : singularCochain X ℚ q) : singularCochain X ℝ q :=
  (Rat.castHom ℝ).toAddMonoidHom ∘ φ

end Coefficients

end FurtherProofs.DInvariant.AlgebraicTopology
