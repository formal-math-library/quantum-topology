/-
The highest root of a simple Lie algebra is long.
-/
import Canon.Lemmas.Checks.NormalisedForm
import Canon.Lemmas.FurtherProofs.CompactFactors.NormalizedForm
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear

/-!
# The highest root

A root `θ` of a simple Lie algebra is the highest one, for a base of the root system, when every
root is `θ` minus a sum of simple roots.  The highest root is long, so that the basic form, the
invariant form for which the long roots have square length two, is the invariant form for which the
coroot of the highest root has square length two.

## Main results

* `RootPairing.Base.le_of_highest`: the coroot of the highest root is a shortest one.
* `LieSubalgebra.isLongRootNormalized_iff_of_highest`: the basic form by the highest root.
-/

open Module

namespace RootPairing

variable {ι R M N : Type*} [Finite ι] [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]

/-- **The highest root is long.**  Let `θ` be a root from which every root is obtained by taking
away a sum of simple roots, and let `l` measure the square lengths of the coroots.  Then the coroot
of `θ` is a shortest one. -/
theorem Base.le_of_highest (b : P.Base) {l : ι → ℕ}
    (hl : ∀ i j, (l i : ℤ) * P.pairingIn ℤ i j = l j * P.pairingIn ℤ j i)
    (hr : ∀ i j, l (P.reflectionPerm j i) = l i) {θ : ι}
    (hθ : ∀ i, ∃ c : ι → ℕ, P.root θ = P.root i + ∑ j ∈ b.support, c j • P.root j) (i : ι) :
    l θ ≤ l i := by
  classical
  have := Fintype.ofFinite ι
  -- a root of greatest height among those of its length is dominant
  have hdom {i : ι} (hmax : ∀ k, l k = l i → b.height k ≤ b.height i) {j : ι}
      (hj : j ∈ b.support) : 0 ≤ P.pairingIn ℤ j i := by
    have hk : P.root (P.reflectionPerm j i) = P.root i + (-P.pairingIn ℤ i j) • P.root j := by
      rw [P.root_reflectionPerm, P.reflection_apply_root, sub_eq_add_neg, neg_smul,
        ← P.algebraMap_pairingIn ℤ i j, algebraMap_smul]
    have h := hmax _ (hr i j)
    rw [b.height_add_zsmul hk, Base.height_one_of_mem_support hj, smul_eq_mul, mul_one] at h
    by_contra! h0
    have := (P.pairingIn_lt_zero_iff (S := ℤ)).1 h0
    omega
  -- the pairing of a coroot with both sides of `θ = i + ∑ c j • j`
  have hpair {i k : ι} {c : ι → ℕ}
      (hc : P.root θ = P.root i + ∑ j ∈ b.support, c j • P.root j) :
      P.pairingIn ℤ θ k = P.pairingIn ℤ i k + ∑ j ∈ b.support, c j * P.pairingIn ℤ j k := by
    have h := congrArg (P.coroot' k) hc
    simp only [map_add, map_sum, map_nsmul, P.root_coroot'_eq_pairing] at h
    have e (i j : ι) : ((P.pairingIn ℤ i j : ℤ) : R) = P.pairing i j := P.algebraMap_pairingIn ℤ i j
    have h2 : ((P.pairingIn ℤ θ k : ℤ) : R) =
        ((P.pairingIn ℤ i k + ∑ j ∈ b.support, c j * P.pairingIn ℤ j k : ℤ) : R) := by
      push_cast
      simp only [e, h, nsmul_eq_mul]
    exact_mod_cast h2
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image {k | l k = l i} b.height ⟨i, by simp⟩
  replace hk : l k = l i := by simpa using hk
  obtain ⟨c, hc⟩ := hθ k
  have h1 : 2 ≤ P.pairingIn ℤ θ k := by
    rw [hpair hc, P.pairingIn_same]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => mul_nonneg (by simp) (hdom ?_ hj))
    exact fun m hm => hmax m (by simpa [hk] using hm)
  have h2 : P.pairingIn ℤ k θ ≤ 2 := by
    have := hpair (k := θ) hc
    rw [P.pairingIn_same] at this
    rw [this]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => mul_nonneg (by simp) (hdom ?_ hj))
    intro m _
    obtain ⟨d, hd⟩ := hθ m
    obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int m
    have hg : P.root θ = ∑ j ∈ b.support, (f + fun j => (d j : ℤ)) j • P.root j := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← hf, natCast_zsmul, ← hd]
    rw [Base.height_eq_sum hf, Base.height_eq_sum hg]
    exact Finset.sum_le_sum fun j _ => by simp
  have h3 := hl θ k
  have h4 : (l θ : ℤ) * 2 ≤ l θ * P.pairingIn ℤ θ k := mul_le_mul_of_nonneg_left h1 (by simp)
  have h5 : (l k : ℤ) * P.pairingIn ℤ k θ ≤ l k * 2 := mul_le_mul_of_nonneg_left h2 (by simp)
  omega

end RootPairing

namespace LieSubalgebra

open LieAlgebra LieAlgebra.IsKilling LieModule Checks.NormalisedForm

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

/-- **The basic form by the highest root.**  Let `θ` be the highest root of a simple Lie algebra:
every root is `θ` minus a sum of simple roots.  An invariant form is normalised so that the long
roots have square length two exactly when the coroot of `θ` has square length two. -/
theorem isLongRootNormalized_iff_of_highest {b : (rootSystem H).Base} {θ : H.root}
    (hθ : ∀ i, ∃ c : H.root → ℕ, (rootSystem H).root θ =
      (rootSystem H).root i + ∑ j ∈ b.support, c j • (rootSystem H).root j)
    {B : LinearMap.BilinForm ℂ L} (hB : B.lieInvariant L) :
    H.IsLongRootNormalized B ↔ B ((rootSystem H).coroot θ) ((rootSystem H).coroot θ) = 2 := by
  have hnz (i : H.root) : i.1.IsNonZero := (Finset.mem_filter.1 i.2).2
  have hl (i j : H.root) : (corootLength H i.1 : ℤ) * (rootSystem H).pairingIn ℤ i j =
      corootLength H j.1 * (rootSystem H).pairingIn ℤ j i := by
    have h := killingForm_coroot_apply (hnz i) (coroot j.1)
    have h' := killingForm_coroot_apply (hnz j) (coroot i.1)
    rw [LieModule.traceForm_comm, h] at h'
    have e (i j : H.root) : (((rootSystem H).pairingIn ℤ i j : ℤ) : ℂ) = i.1 (coroot j.1) :=
      (rootSystem H).algebraMap_pairingIn ℤ i j
    have h2 : ((corootLength H i.1 : ℤ) * (rootSystem H).pairingIn ℤ i j : ℂ) =
        (corootLength H j.1 : ℤ) * (rootSystem H).pairingIn ℤ j i := by
      rw [e, e]
      push_cast
      linear_combination 2 * h'
    exact_mod_cast h2
  have hr (i j : H.root) :
      corootLength H ((rootSystem H).reflectionPerm j i).1 = corootLength H i.1 := by
    have h (i : H.root) : (corootLength H i.1 : ℂ) =
        (rootSystem H).flip.RootForm ((rootSystem H).coroot i) ((rootSystem H).coroot i) :=
      (killingForm_coroot H i.1).symm.trans
        (LinearMap.congr_fun₂ (corootForm_rootSystem_eq_killing H) (coroot i.1) (coroot i.1)).symm
    have h2 := (rootSystem H).flip.rootForm_reflection_reflection_apply j
      ((rootSystem H).coroot i) ((rootSystem H).coroot i)
    have h3 : (rootSystem H).flip.reflection j ((rootSystem H).coroot i) =
        (rootSystem H).coroot ((rootSystem H).reflectionPerm j i) :=
      ((rootSystem H).coroot_reflectionPerm j i).symm
    rw [h3, ← h, ← h] at h2
    exact_mod_cast h2
  have hmin (β : Weight ℂ H L) (hβ : β.IsNonZero) : corootLength H θ.1 ≤ corootLength H β :=
    b.le_of_highest (l := fun i => corootLength H i.1) hl hr hθ ⟨β, by simpa using hβ⟩
  obtain ⟨c, rfl⟩ := FurtherProofs.CompactFactors.exists_eq_smul_killingForm hB
  rcases eq_or_ne c 0 with rfl | hc
  · refine iff_of_false (fun h => ?_) (by simp)
    have hN : (corootLength H θ.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (corootLength_pos (hnz θ)).ne'
    have h0 := FurtherProofs.CompactFactors.eq_of_isLongRootNormalized h
      ((isLongRootNormalized_smul_killingForm_iff H (div_ne_zero two_ne_zero hN) (hnz θ) hmin).2
        (div_mul_cancel₀ 2 hN))
    have h1 := LinearMap.congr_fun₂ h0 (coroot θ.1) (coroot θ.1)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      killingForm_coroot, smul_eq_mul, smul_eq_mul, zero_mul, div_mul_cancel₀ 2 hN] at h1
    exact two_ne_zero h1.symm
  rw [isLongRootNormalized_smul_killingForm_iff H hc (hnz θ) hmin, rootSystem_coroot_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, killingForm_coroot, smul_eq_mul]

end LieSubalgebra
