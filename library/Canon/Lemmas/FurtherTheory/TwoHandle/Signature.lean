/-
The signature of a pointed triple is that of any domains that span.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.TripleSignature
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry

/-!
# The signature of a pointed triple

The matrices of intersection numbers of two finite families of triply periodic domains that span
all domains rationally are Gram matrices of one another, so they have the same inertia.  Hence a
pointed triple has exactly one signature, and any spanning family computes it, with or without
relations between its domains and with or without domains that pair to zero with all others.

## Main results

* `Matrix.IsHermitian.posInertia_transpose_mul_mul_le`: the positive inertia of a Gram matrix.
* `FloerAnalysis.IsPointedTriple.isTripleSignature_iff`: the signature from a spanning family.
* `FloerAnalysis.IsPointedTriple.existsUnique_isTripleSignature`: there is exactly one.
-/

open Set Matrix HeegaardFloer

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A Gram matrix has at most the positive inertia of the form. -/
theorem IsHermitian.posInertia_transpose_mul_mul_le {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (T : Matrix n m ℝ) : (Tᵀ * B * T).posInertia ≤ B.posInertia := by
  have hB' : (Tᵀ * B * T).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul T hB
  obtain ⟨W, hdim, hW⟩ := hB'.exists_finrank_eq_posInertia
  have key : ∀ v, v ⬝ᵥ (Tᵀ * B * T) *ᵥ v = T *ᵥ v ⬝ᵥ B *ᵥ T *ᵥ v := fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hinj : Function.Injective (T.mulVecLin.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h0
    have h := hW v v.2 fun h => h0 (Subtype.ext h)
    rw [key, show T *ᵥ (v : m → ℝ) = 0 from hv] at h
    simp at h
  rw [← hdim, ← LinearMap.finrank_range_of_inj hinj]
  refine hB.finrank_le_posInertia _ ?_
  rintro _ ⟨v, rfl⟩ hne
  have h := hW v v.2 fun h0 => hne (by rw [LinearMap.domRestrict_apply, h0, map_zero])
  rwa [key] at h

end Matrix

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- The intersection numbers of domains in the rational span of others are a Gram matrix. -/
theorem exists_eq_transpose_mul_mul (hS : HasFreeSides a b c) {N N' : ℕ} {P : Fin N → S → ℤ}
    {P' : Fin N' → S → ℤ} {M : Matrix (Fin N) (Fin N) ℤ} {M' : Matrix (Fin N') (Fin N') ℤ}
    (hP : ∀ i, IsTriplyPeriodicDomain a b c z (P i))
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j))
    (hM' : ∀ i j, HasIntersectionPairing a b c z (P' i) (P' j) (M' i j))
    (hspan : ∀ i, ∃ (m : ℤ) (r : Fin N → ℤ), m ≠ 0 ∧
      ∀ p ∈ offTriple a b c, m * P' i p = ∑ k, r k * P k p) :
    ∃ T : Matrix (Fin N) (Fin N') ℝ,
      M'.map (Int.cast : ℤ → ℝ) = Tᵀ * M.map (Int.cast : ℤ → ℝ) * T := by
  choose m r hm hr using hspan
  refine ⟨of fun k i => (r i k : ℝ) / (m i : ℝ), ?_⟩
  ext i j
  have hi : (m i : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hm i)
  have hj : (m j : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hm j)
  have h := congrArg (Int.cast : ℤ → ℝ)
    ((hM' i j).eq_linearCombination hS hP hM (r i) (r j) (hr i) (hr j))
  simp only [dotProduct, mulVec, Finset.mul_sum] at h
  push_cast at h
  refine mul_left_cancel₀ (mul_ne_zero hi hj) ?_
  simp only [Matrix.map_apply]
  rw [h]
  simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.map_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-- **The signature from a spanning family**: any finite family of periodic domains that spans
all of them rationally computes it. -/
theorem IsPointedTriple.isTripleSignature_iff (h : IsPointedTriple a b c z) {N : ℕ}
    {P : Fin N → S → ℤ} {M : Matrix (Fin N) (Fin N) ℤ}
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ (m : ℤ) (r : Fin N → ℤ), m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * P i p)
    (hP : ∀ i, IsTriplyPeriodicDomain a b c z (P i))
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)) (σ : ℤ) :
    IsTripleSignature a b c z σ ↔ σ = (M.map (Int.cast : ℤ → ℝ)).signature := by
  have : Nonempty S := ⟨z⟩
  have hS := FloerTheory.AbsoluteGrading.hasFreeSides_of_isPointedTriple h
  refine ⟨?_, fun hσ => ⟨N, P, M, hP, hspan, hM, hσ⟩⟩
  rintro ⟨N', P', M', hP', hspan', hM', rfl⟩
  have hsymm : ∀ {k : ℕ} {Q : Fin k → S → ℤ} {L : Matrix (Fin k) (Fin k) ℤ},
      (∀ i j, HasIntersectionPairing a b c z (Q i) (Q j) (L i j)) →
      (L.map (Int.cast : ℤ → ℝ)).IsHermitian := fun hL => by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map,
      (HasIntersectionPairing.isSymm_matrix h hS hL).eq]
  obtain ⟨T, hT⟩ := exists_eq_transpose_mul_mul hS hP hM hM' fun i => hspan _ (hP' i)
  obtain ⟨T', hT'⟩ := exists_eq_transpose_mul_mul hS hP' hM' hM fun i => hspan' _ (hP i)
  have hle : ∀ {k l : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {B : Matrix (Fin l) (Fin l) ℝ}
      {U : Matrix (Fin l) (Fin k) ℝ}, B.IsHermitian → A = Uᵀ * B * U →
      A.posInertia ≤ B.posInertia ∧ A.negInertia ≤ B.negInertia := fun {k l A B U} hB hA => by
    subst hA
    refine ⟨hB.posInertia_transpose_mul_mul_le U, ?_⟩
    rw [negInertia_eq_posInertia_neg, negInertia_eq_posInertia_neg B,
      show -(Uᵀ * B * U) = Uᵀ * -B * U by simp]
    exact hB.neg.posInertia_transpose_mul_mul_le U
  have h₁ := hle (hsymm hM) hT
  have h₂ := hle (hsymm hM') hT'
  rw [Matrix.signature, Matrix.signature, h₁.1.antisymm h₂.1, h₁.2.antisymm h₂.2]

/-- **A pointed triple has exactly one signature.** -/
theorem IsPointedTriple.existsUnique_isTripleSignature (h : IsPointedTriple a b c z) :
    ∃! σ, IsTripleSignature a b c z σ := by
  have : Nonempty S := ⟨z⟩
  obtain ⟨N, P, hP, hspan⟩ := h.exists_spanning
  choose M hM using fun i j => (hP i).exists_intersectionPairing (hP j)
  have key := h.isTripleSignature_iff (M := of M) (fun R hR => (hspan R hR).elim fun r hr =>
    ⟨1, r, one_ne_zero, fun p hp => by rw [one_mul, hr p hp]⟩) hP hM
  exact ⟨_, (key _).2 rfl, fun σ hσ => (key σ).1 hσ⟩

end FloerAnalysis

end
