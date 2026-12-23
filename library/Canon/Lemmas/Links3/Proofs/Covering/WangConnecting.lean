import Canon.Lemmas.CassonGordon.CyclicCoverBound.CohomologyWang
import Canon.Published3.Covering.WangConnecting

/-!
# The connecting map of the Wang sequence in rational cohomology

For a covering `p` on which `ℤ` acts by the covering transformations the proofs use the connecting
map `CassonGordon.wangConnecting` of the Wang sequence.  It is the only map that satisfies the
official condition `Published3.IsWangConnecting`.
-/

open AlgebraicTopology CyclicCovering

namespace Published3.Links.WangConnecting

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- **The connecting maps of the Wang sequence agree.** Let `t` be the covering transformation of
the generator `1` of `ℤ`.  A linear map is the official connecting map if and only if it is that of
the proofs. -/
theorem isWangConnecting_iff (hp : IsAddQuotientCoveringMap p ℤ) {t : E ≃ₜ E}
    (ht : ∀ e, t e = (1 : ℤ) +ᵥ e) (k : ℕ)
    (d : singularCohomologyB ℚ E ℚ k →ₗ[ℚ] singularCohomologyB ℚ Y ℚ (k + 1)) :
    IsWangConnecting (proj hp) t k d ↔ d = CassonGordon.wangConnecting hp k := by
  have h : (t : C(E, E)) = deck hp 1 := ContinuousMap.ext ht
  rw [IsWangConnecting, h]
  constructor
  · refine fun hd => LinearMap.ext fun c => ?_
    obtain ⟨z, rfl⟩ := singularCohomologyB.exists_mk_eq c
    obtain ⟨y, hy, w, h₁, h₂⟩ := CassonGordon.exists_isWangLift hp z.2
    exact (hd w z ⟨y, hy⟩ h₁ h₂).trans
      (CassonGordon.wangConnecting_mk hp z.2 hy ⟨w, h₁, h₂⟩).symm
  · rintro rfl w z y h₁ h₂
    exact CassonGordon.wangConnecting_mk hp z.2 y.2 ⟨w, h₁, h₂⟩

end Published3.Links.WangConnecting
