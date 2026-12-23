/-
Homotopy equivalences of complexes with their homologies that respect degrees modulo two.
-/
import Canon.InstantonFloer.Admissible.Complex
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Complexes and their homologies

A complex of vector spaces is homotopy equivalent to its homology.  If the generators have degrees
modulo two, which the differential changes, then the maps can be chosen to keep the degrees, and the
homotopy to change them.

## Main results

* `FurtherProofs.InstantonKnot.exists_retraction`: the maps and the homotopy.
-/

open InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

section General

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {D T : V →ₗ[ℂ] V}

variable (D) in
/-- Every endomorphism of a vector space has a generalised inverse. -/
theorem exists_generalisedInverse : ∃ T : V →ₗ[ℂ] V, ∀ x, D (T (D x)) = D x := by
  obtain ⟨t, ht⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨T, rfl⟩ := t.exists_extend
  exact ⟨T, fun x => congrArg Subtype.val (LinearMap.congr_fun ht (D.rangeRestrict x))⟩

/-- A generalised inverse of the differential gives maps to the homology and back and a homotopy
between the composite and the identity. -/
theorem exists_retraction_of_generalisedInverse (hD : ∀ x, D (D x) = 0)
    (hT : ∀ x, D (T (D x)) = D x) :
    ∃ (i : CyclesModBoundaries D →ₗ[ℂ] V) (p : V →ₗ[ℂ] CyclesModBoundaries D),
      (∀ x, D (i x) = 0) ∧ p ∘ₗ i = .id ∧ (∀ z : LinearMap.ker D, p z = (boundariesIn D).mkQ z) ∧
        LinearMap.id - i ∘ₗ p = D ∘ₗ (T - T ∘ₗ T ∘ₗ D) + (T - T ∘ₗ T ∘ₗ D) ∘ₗ D ∧
        ∀ P : Submodule ℂ V, (∀ x ∈ P, D (T x) ∈ P) → (∀ x ∈ P, T (D x) ∈ P) →
          (∀ x ∈ classesIn D P, i x ∈ P) ∧ ∀ z ∈ P, p z ∈ classesIn D P := by
  have hr x : x - T (D x) ∈ LinearMap.ker D := by rw [LinearMap.mem_ker, map_sub, hT, sub_self]
  let r : V →ₗ[ℂ] LinearMap.ker D := (LinearMap.id - T ∘ₗ D).codRestrict _ hr
  have hrz (z : LinearMap.ker D) : r z = z := Subtype.ext <| by
    change (z : V) - T (D z) = z
    rw [LinearMap.mem_ker.1 z.2, map_zero, sub_zero]
  let i : CyclesModBoundaries D →ₗ[ℂ] V :=
    (boundariesIn D).liftQ ((LinearMap.id - D ∘ₗ T) ∘ₗ (LinearMap.ker D).subtype) <| by
      rintro z ⟨y, hy : D y = z⟩
      change (z : V) - D (T z) = 0
      rw [← hy, hT, sub_self]
  have hi x : D (i x) = 0 := by
    obtain ⟨z, rfl⟩ := (boundariesIn D).mkQ_surjective x
    change D (z - D (T z)) = 0
    rw [map_sub, hD, LinearMap.mem_ker.1 z.2, sub_zero]
  refine ⟨i, (boundariesIn D).mkQ ∘ₗ r, hi, LinearMap.ext fun x => ?_, fun z => congrArg _ (hrz z),
    LinearMap.ext fun x => ?_, fun P hP hP' => ⟨?_, fun z hz => ?_⟩⟩
  · refine (congrArg _ (hrz ⟨i x, hi x⟩)).trans ?_
    obtain ⟨z, rfl⟩ := (boundariesIn D).mkQ_surjective x
    refine (Submodule.Quotient.eq _).2 ⟨-T z, ?_⟩
    change D (-T z) = z - D (T z) - z
    rw [map_neg, sub_sub_cancel_left]
  · change x - (x - T (D x) - D (T (x - T (D x)))) =
      D (T x - T (T (D x))) + (T (D x) - T (T (D (D x))))
    rw [hD, map_zero, map_zero, map_sub, map_sub]
    abel
  · rintro _ ⟨z, hz, rfl⟩
    exact P.sub_mem hz (hP z hz)
  · exact ⟨r z, P.sub_mem hz (hP' z hz), rfl⟩

end General

/-- **A complex with degrees modulo two** is homotopy equivalent to its homology, by maps that keep
the degrees and a homotopy that changes them. -/
theorem exists_retraction {S : Type*} [Finite S] (d : S → ZMod 2)
    {D : (S →₀ ℂ) →ₗ[ℂ] S →₀ ℂ} (hD : D ∘ₗ D = 0)
    (hd : ∀ s t, D (.single s 1) t ≠ 0 → d t = d s + 1) :
    ∃ (i : CyclesModBoundaries D →ₗ[ℂ] S →₀ ℂ) (p : (S →₀ ℂ) →ₗ[ℂ] CyclesModBoundaries D)
      (h : (S →₀ ℂ) →ₗ[ℂ] S →₀ ℂ), (∀ x, D (i x) = 0) ∧ p ∘ₗ i = .id ∧
        (∀ z : LinearMap.ker D, p z = (boundariesIn D).mkQ z) ∧
        LinearMap.id - i ∘ₗ p = D ∘ₗ h + h ∘ₗ D ∧
        (∀ s t, h (.single s 1) t ≠ 0 → d s = d t + 1) ∧
        (∀ q, ∀ x ∈ classesIn D (Finsupp.supported ℂ ℂ {s | d s = q}),
          i x ∈ Finsupp.supported ℂ ℂ {s | d s = q}) ∧
        ∀ q, ∀ z ∈ Finsupp.supported ℂ ℂ {s | d s = q},
          p z ∈ classesIn D (Finsupp.supported ℂ ℂ {s | d s = q}) := by
  obtain ⟨σ, hσi, hσ, hσ'⟩ : ∃ σ : ZMod 2 → ℂ, Function.Injective σ ∧ (∀ p, σ p * σ p = 1) ∧
      ∀ p, σ (p + 1) = -σ p := by
    have h : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
    refine ⟨fun p => if p = 0 then 1 else -1, fun p q => ?_, fun p => ?_, fun p => ?_⟩ <;>
      rcases h p with rfl | rfl
    any_goals rcases h q with rfl | rfl
    all_goals norm_num
    decide
  obtain ⟨ε, hε⟩ : ∃ ε : (S →₀ ℂ) →ₗ[ℂ] S →₀ ℂ, ∀ x s, ε x s = σ (d s) * x s :=
    ⟨(Finsupp.linearEquivFunOnFinite ℂ ℂ S).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun s => σ (d s) • LinearMap.proj s) ∘ₗ
      (Finsupp.linearEquivFunOnFinite ℂ ℂ S).toLinearMap, fun x s => rfl⟩
  have hεε x : ε (ε x) = x := by
    ext s
    rw [hε, hε, ← mul_assoc, hσ, one_mul]
  have hmem {q x} : x ∈ Finsupp.supported ℂ ℂ {s | d s = q} ↔ ε x = σ q • x := by
    rw [Finsupp.mem_supported', Finsupp.ext_iff]
    refine forall_congr' fun s => ?_
    rw [hε, Finsupp.smul_apply, smul_eq_mul, mul_eq_mul_right_iff, or_iff_not_imp_left, hσi.eq_iff]
    rfl
  have hsingle s : (.single s 1 : S →₀ ℂ) ∈ Finsupp.supported ℂ ℂ {t | d t = d s} :=
    Finsupp.single_mem_supported ℂ 1 rfl
  have hεD x : D (ε x) = -ε (D x) := by
    refine LinearMap.congr_fun (f := D ∘ₗ ε) (g := -(ε ∘ₗ D)) (Finsupp.lhom_ext' fun s => ?_) x
    refine LinearMap.ext_ring (Finsupp.ext fun t => ?_)
    change D (ε (.single s 1)) t = -ε (D (.single s 1)) t
    rw [hmem.1 (hsingle s), map_smul, Finsupp.smul_apply, smul_eq_mul, hε]
    by_cases h : D (.single s 1) t = 0
    · rw [h, mul_zero, mul_zero, neg_zero]
    · rw [hd s t h, hσ', neg_mul, neg_neg]
  obtain ⟨T₀, hT₀⟩ := exists_generalisedInverse D
  obtain ⟨T, hT, hTε⟩ : ∃ T : (S →₀ ℂ) →ₗ[ℂ] S →₀ ℂ, (∀ x, D (T (D x)) = D x) ∧
      ∀ x, T (ε x) = -ε (T x) := by
    refine ⟨(2⁻¹ : ℂ) • (T₀ - ε ∘ₗ T₀ ∘ₗ ε), fun x => ?_, fun x => ?_⟩
    · change D ((2⁻¹ : ℂ) • (T₀ (D x) - ε (T₀ (ε (D x))))) = D x
      have h : ε (D x) = D (-ε x) := by rw [map_neg, hεD, neg_neg]
      rw [h, map_smul, map_sub, hεD, hT₀, hT₀, map_neg, hεD, neg_neg, sub_neg_eq_add, hεε]
      module
    · change (2⁻¹ : ℂ) • (T₀ (ε x) - ε (T₀ (ε (ε x)))) = -ε ((2⁻¹ : ℂ) • (T₀ x - ε (T₀ (ε x))))
      rw [hεε, map_smul, map_sub, hεε]
      module
  have hodd {A : (S →₀ ℂ) →ₗ[ℂ] S →₀ ℂ} (hA : ∀ x, A (ε x) = -ε (A x)) {q x}
      (hx : x ∈ Finsupp.supported ℂ ℂ {s | d s = q}) :
      A x ∈ Finsupp.supported ℂ ℂ {s | d s = q + 1} := by
    rw [hmem, hσ', neg_smul, ← map_smul, ← hmem.1 hx, hA, neg_neg]
  have heven {A B : (S →₀ ℂ) →ₗ[ℂ] S →₀ ℂ} (hA : ∀ x, A (ε x) = -ε (A x))
      (hB : ∀ x, B (ε x) = -ε (B x)) q x (hx : x ∈ Finsupp.supported ℂ ℂ {s | d s = q}) :
      A (B x) ∈ Finsupp.supported ℂ ℂ {s | d s = q} := by
    rw [hmem, ← map_smul, ← map_smul, ← hmem.1 hx, hB, map_neg, hA, neg_neg]
  obtain ⟨i, p, hi, hpi, hp, hip, h⟩ :=
    exists_retraction_of_generalisedInverse (LinearMap.congr_fun hD) hT
  have h' q := h _ (heven hεD hTε q) (heven hTε hεD q)
  refine ⟨i, p, _, hi, hpi, hp, hip, fun s t hst => ?_, fun q => (h' q).1, fun q => (h' q).2⟩
  have h₂ : ∀ p q : ZMod 2, q = p + 1 → p = q + 1 := by decide
  exact h₂ _ _ <| not_imp_comm.1 ((Finsupp.mem_supported' ℂ _).1 (Submodule.sub_mem _
    (hodd hTε (hsingle s)) (hodd hTε (heven hTε hεD _ _ (hsingle s)))) t) hst

end FurtherProofs.InstantonKnot
