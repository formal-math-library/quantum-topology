/-
Lemmas only: the hat complex inside a filtered complex over a polynomial ring.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.DegenerationAlgebra
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Canon.Lemmas.FurtherNotions.KnotFloer.EulerSum
import Mathlib.Algebra.Field.ZMod

/-!
# The hat part of a filtered complex

A filtered complex is free over `F₂[U_1, …, U_l]` on generators with a Maslov grading and an
Alexander multi-grading.  The entries of constant coefficient between generators of one
multi-grading are a differential on the vector space of the generators.  The Euler characteristic of
its homology is the signed count of the generators.

## Main results

* `FurtherNotions.LinkKnotFloer.hatPart_comp_self`: the square of the hat part is zero.
* `FurtherNotions.LinkKnotFloer.finsum_finrank_bigradedHomology`: the Euler characteristic.
-/

open HeegaardFloer FloerAnalysis.MinusLaws Finsupp

namespace FurtherNotions.LinkKnotFloer

variable {Γ : Type*} {l : ℕ} {M : Γ → ℤ} {A : Γ → Fin l → ℚ}
  {d : (Γ →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
    (Γ →₀ MvPolynomial (Fin l) (ZMod 2))}
  {δ : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2)}

/-- An entry of a filtered complex with a constant coefficient lowers the Maslov grading by one and
does not raise the Alexander multi-grading. -/
theorem grading_of_constantCoeff_ne_zero
    (h : Grid.IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) d) {x y : Γ}
    (hxy : MvPolynomial.constantCoeff (d (single x 1) y) ≠ 0) : M x = M y + 1 ∧ A y ≤ A x := by
  classical
  have h0 : (0 : Fin l →₀ ℕ) ∈ (d (single x 1) y).support := MvPolynomial.mem_support_iff.2 hxy
  have hx : ∀ z, ∀ m ∈ ((single x (1 : MvPolynomial (Fin l) (ZMod 2))) z).support,
      z = x ∧ m = 0 := fun z m hm => by
    rw [single_apply] at hm
    split_ifs at hm with hz
    · exact ⟨hz.symm, by simpa using hm⟩
    · simp at hm
  have h1 := mem_maslovPiece_iff.1 (h.d_mem_grade (M x) (single x 1)
    (mem_maslovPiece_iff.2 fun z m hm => by obtain ⟨rfl, rfl⟩ := hx z m hm; simp)) y 0 h0
  have h2 := mem_alexanderLevel_iff.1 (h.d_mem_level (A x) (single x 1)
    (mem_alexanderLevel_iff.2 fun z m hm j => by obtain ⟨rfl, rfl⟩ := hx z m hm; simp)) y 0 h0
  simp only [Finsupp.coe_zero, Pi.zero_apply, CharP.cast_eq_zero, Finset.sum_const_zero, mul_zero,
    sub_zero] at h1 h2
  exact ⟨by omega, h2⟩

/-- **The hat part** of a filtered complex squares to zero. -/
theorem hatPart_comp_self [Finite Γ]
    (hδ : ∀ x y, δ (single x 1) y =
      if A x = A y then MvPolynomial.constantCoeff (d (single x 1) y) else 0)
    (h : Grid.IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) d) : δ ∘ₗ δ = 0 := by
  have := Fintype.ofFinite Γ
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
  change δ (δ (single x 1)) z = 0
  by_cases hxz : A x = A z
  · have h0 := congrArg MvPolynomial.constantCoeff
      ((FloerAnalysis.comp_apply_single d d x z).symm.trans
        (DFunLike.congr_fun (LinearMap.congr_fun h.d_comp_d (single x 1)) z))
    rw [LinearMap.zero_apply, Finsupp.zero_apply, map_zero, map_sum] at h0
    rw [FloerAnalysis.comp_apply_single, ← h0]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, hδ, hδ]
    by_cases hxy : A x = A y
    · rw [if_pos hxy, if_pos (hxy.symm.trans hxz)]
    · rw [if_neg hxy, zero_mul]
      by_contra hne
      exact hxy (le_antisymm (hxz.trans_le (grading_of_constantCoeff_ne_zero h
        (right_ne_zero_of_mul (Ne.symm hne))).2)
        (grading_of_constantCoeff_ne_zero h (left_ne_zero_of_mul (Ne.symm hne))).2)
  · rw [FloerAnalysis.comp_apply_single]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hδ, hδ]
    by_cases hxy : A x = A y
    · rw [if_neg fun hyz => hxz (hxy.trans hyz), mul_zero]
    · rw [if_neg hxy, zero_mul]

/-- **The Euler characteristic** of the homology of the hat part, with a weight for every
multi-grading, is the signed count of the generators. -/
theorem finsum_finrank_bigradedHomology [Finite Γ]
    (hδ : ∀ x y, δ (single x 1) y =
      if A x = A y then MvPolynomial.constantCoeff (d (single x 1) y) else 0)
    (h : Grid.IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) d) {B : Type*} [AddCommGroup B] (w : (Fin l → ℚ) → B) :
    ∑ᶠ p : ℤ × (Fin l → ℚ), ((p.1.negOnePow : ℤ) *
        (Module.finrank (ZMod 2) (bigradedHomology δ M A p.1 p.2) : ℤ)) • w p.2 =
      ∑ᶠ x, ((M x).negOnePow : ℤ) • w (A x) := by
  have key := KnotFloer.finsum_finrank_cyclesModBoundaries (M := M) (A := A)
    (hatPart_comp_self hδ h) (fun m s c hc y hy => ?_) w
  · refine (finsum_congr fun p => ?_).trans key
    have e : ∀ P Q : Submodule (ZMod 2) (Γ →₀ ZMod 2), P = Q →
        Module.finrank (ZMod 2) (↥P ⧸ (((bigradedPiece M A (p.1 + 1) p.2).map δ).comap P.subtype :
          Submodule (ZMod 2) ↥P)) = Module.finrank (ZMod 2)
            (↥Q ⧸ (((bigradedPiece M A (p.1 + 1) p.2).map δ).comap Q.subtype :
              Submodule (ZMod 2) ↥Q)) := by
      rintro P _ rfl
      rfl
    exact congrArg (fun n : ℕ => ((p.1.negOnePow : ℤ) * (n : ℤ)) • w p.2)
      (e _ _ (inf_comm _ _))
  · obtain ⟨x, hx, hne⟩ : ∃ x, c x ≠ 0 ∧ δ (single x 1) y ≠ 0 := by
      by_contra hno
      push Not at hno
      refine mem_support_iff.1 hy ?_
      rw [← Finsupp.sum_single c, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [← smul_single_one, map_smul, Finsupp.smul_apply, hno x (mem_support_iff.1 hx), smul_zero]
    obtain ⟨hxm, hxs⟩ := hc (mem_support_iff.2 hx)
    rw [hδ] at hne
    have hA : A x = A y := by
      by_contra hA
      exact hne (if_neg hA)
    rw [if_pos hA] at hne
    exact ⟨by have := (grading_of_constantCoeff_ne_zero h hne).1; omega, hA.symm.trans hxs⟩

end FurtherNotions.LinkKnotFloer
