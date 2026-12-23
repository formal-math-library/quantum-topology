/-
Mutants have the same total linking number.
-/
import Canon.Knot.ConwayMutation
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.Mutation.Mutant
import Canon.Lemmas.Khovanov.Mutation.TurnedPairHomology
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.Knot.LinkingNumber
import Mathlib.Algebra.Field.ZMod

/-!
# The total linking number of a mutant

Conway mutants have diagrams whose Khovanov homologies over `𝔽₂` agree, hence their Jones
polynomials agree, and the derivative of the Jones polynomial at `1` is a nonzero multiple of the
total linking number.

* `FurtherTheory.MutationLinking.jones_eq_of_isMutant`: equal Jones polynomials, any components.
* `FurtherTheory.MutationLinking.total_eq_of_isMutant`: equal total linking numbers.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial Module

noncomputable section

namespace FurtherTheory.MutationLinking

open Knot

variable {n : ℕ}

/-- The substitution of `-q` for `t ^ (1 / 2)` is injective. -/
theorem eval₂_neg_injective :
    Function.Injective (eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)) := by
  refine Function.Injective.of_comp
    (f := eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)) ?_
  have h : ∀ p : ℤ[T;T⁻¹], eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)
      (eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit) p) = p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | C_mul_T m a =>
      have hu : ∀ k : ℤ, (((isUnit_T (R := ℤ) 1).unit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T k := by
        intro k
        induction k using Int.induction_on with
        | zero => simp
        | succ k hk => rw [zpow_add_one, Units.val_mul, hk, T_add]; rfl
        | pred k hk =>
          rw [zpow_sub_one, Units.val_mul, hk, sub_eq_add_neg, T_add]
          congr 1
          exact Units.inv_eq_of_mul_eq_one_right (by
            show T 1 * T (-1) = (1 : ℤ[T;T⁻¹])
            rw [← T_add, add_neg_cancel, T_zero])
      have hT : ∀ k : ℤ, (((-(isUnit_T (R := ℤ) 1).unit) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
          C ((((-1 : ℤˣ) ^ k : ℤˣ)) : ℤ) * T k := fun k => by
        have : -(isUnit_T (R := ℤ) 1).unit =
            Units.map (C : ℤ →+* ℤ[T;T⁻¹]).toMonoidHom (-1) * (isUnit_T (R := ℤ) 1).unit :=
          Units.ext (by simp)
        rw [this, mul_zpow, Units.val_mul, hu, ← map_zpow]
        rfl
      simp only [map_mul, eval₂_C, eval₂_T, hT]
      rw [← mul_assoc (C ((((-1 : ℤˣ) ^ m : ℤˣ)) : ℤ)), ← map_mul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, map_one, one_mul]
  exact fun p q e => by simpa only [Function.comp_apply, h] using e

/-- **Mutants have equal Jones polynomials**, with any number of components. -/
theorem jones_eq_of_isMutant (hn : 1 ≤ n)
    {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsMutant L')
    {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hk : L.IsotopicB k.toSphere)
    (hk' : L'.IsotopicB k'.toSphere) {P P' : Diagram.PD} {o : P.Orientation}
    {o' : P'.Orientation} (hP : P.IsDiagramOf o k) (hP' : P'.IsDiagramOf o' k') :
    LinkPoly.jones P o = LinkPoly.jones P' o' := by
  obtain ⟨M, M', hM, hM', ⟨T'⟩⟩ := h.exists_turnedPair
  have hfin : ∀ i j : ℤ, finrank (ZMod 2) (KhovanovB.homology (ZMod 2) P o i j) =
      finrank (ZMod 2) (KhovanovB.homology (ZMod 2) P' o' i j) := fun i j => by
    obtain ⟨e⟩ := T'.nonempty_evenHomologyEquiv hM hM' (ZMod 2) (by decide)
      (D := P) (D' := P') ⟨k, hk, hP⟩ ⟨k', hk', hP'⟩ i j
    exact e.finrank_eq
  have e := KhovanovB.finsum_negOnePow_finrank_homology_eq_jones (ZMod 2) hP.isPlanar o
    (by rw [hP.numComponents_eq]; omega)
  have e' := KhovanovB.finsum_negOnePow_finrank_homology_eq_jones (ZMod 2) hP'.isPlanar o'
    (by rw [hP'.numComponents_eq]; omega)
  simp only [hfin] at e
  have hne : (T 1 + T (-1) : ℤ[T;T⁻¹]) ≠ 0 := fun h0 => by
    have := congrArg (eval₂ (RingHom.id ℤ) 1) h0
    simp at this
  exact eval₂_neg_injective (mul_left_cancel₀ hne (e.symm.trans e'))

/-- **Mutants have equal total linking numbers.** -/
theorem total_eq_of_isMutant (hn : 1 ≤ n)
    {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsMutant L') :
    ∑ i, ∑ j, (if i < j then L.sphereLinkingNumber i j else 0) =
      ∑ i, ∑ j, if i < j then L'.sphereLinkingNumber i j else 0 := by
  classical
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  obtain ⟨k', hk'⟩ := L'.exists_isotopic_toSphere
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOf_link k
  obtain ⟨P', o', hP'⟩ := Diagram.PD.exists_isDiagramOf_link k'
  have e : ∀ {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      {c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}, K.IsotopicB c.toSphere →
      (∑ i, ∑ j, if i < j then K.sphereLinkingNumber i j else 0) = c.totalLinkingNumber := by
    intro K c hc
    unfold Link.totalLinkingNumber
    simp only [Link.sphereLinkingNumber_eq_of_isotopic_toSphere hc]
  have h1 := LinkPoly.two_mul_sum_coeff_jones P o (by rw [hP.numComponents_eq]; omega)
  have h2 := LinkPoly.two_mul_sum_coeff_jones P' o' (by rw [hP'.numComponents_eq]; omega)
  rw [hP.sum_sign_mixed_eq, hP.numComponents_eq, jones_eq_of_isMutant hn h hk hk' hP hP'] at h1
  rw [hP'.sum_sign_mixed_eq, hP'.numComponents_eq] at h2
  rw [e hk, e hk']
  have hpow : (3 * (-2) ^ (n - 1) * 2 : ℤ) ≠ 0 := by simp
  exact mul_left_cancel₀ hpow (by linarith)

end FurtherTheory.MutationLinking
