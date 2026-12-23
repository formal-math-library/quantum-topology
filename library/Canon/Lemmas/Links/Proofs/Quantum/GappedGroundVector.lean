import Canon.Lemmas.LatticeDynamics.GappedVector
import Canon.Lemmas.Links.Quantum.SpectralGap
import Canon.Published.Quantum.GappedGroundVector

/-!
# Ground states with a spectral gap

Two notions of a unit vector that is the ground state of a Hamiltonian with a spectral gap `Δ` are
compared. One of them bounds the spectrum apart from a simple eigenvalue, the other one names the
energy and bounds the quadratic form on the orthogonal complement of the vector.

* `Published.Links.isGappedVector_iff`: the notions agree for a positive gap.
* `Published.Links.isGappedVector_zero`: the second notion also allows the gap zero, where the
  ground state need not be unique.
-/

namespace Published.Links

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A bounded operator `H` has the unit vector `ψ` as an eigenvector of energy `e` with a gap
`Δ > 0` in the sense of `LatticeDynamics.IsGappedVector` exactly if `ψ` is its ground state with the
gap `Δ` in the sense of `Published.Quantum.IsGappedGroundVector` and has the energy `e`. -/
theorem isGappedVector_iff {H : E →L[ℂ] E} {ψ : E} {e Δ : ℝ} (hΔ : 0 < Δ) :
    LatticeDynamics.IsGappedVector H ψ e Δ ↔
      Quantum.IsGappedGroundVector H ψ Δ ∧ H ψ = (e : ℂ) • ψ := by
  have key (φ : E) : (⟪φ, H φ - (e : ℂ) • φ⟫_ℂ).re = (⟪φ, H φ⟫_ℂ).re - e * ‖φ‖ ^ 2 := by
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
      ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  constructor
  · intro h
    refine ⟨⟨h.isSelfAdjoint, h.norm_eq_one, hΔ, e, Quantum.gap_of_le_inner h.isSelfAdjoint
      h.norm_eq_one hΔ h.eigen fun φ hφ => ?_⟩, h.eigen⟩
    have := h.gap φ hφ
    rw [key] at this
    linarith
  · rintro ⟨h, he⟩
    obtain ⟨E₀, h1, h2⟩ := h.exists_energy
    have h3 : H ψ = (E₀ : ℂ) • ψ := by
      have : ψ ∈ Module.End.eigenspace (H : E →ₗ[ℂ] E) (E₀ : ℂ) :=
        h1 ▸ Submodule.mem_span_singleton_self ψ
      exact Module.End.mem_eigenspace_iff.1 this
    have hψ : ψ ≠ 0 := fun h0 => by simpa [h0] using h.norm_eq_one
    obtain rfl : e = E₀ := by exact_mod_cast smul_left_injective ℂ hψ (he.symm.trans h3)
    refine ⟨h.isSelfAdjoint, h.norm_eq_one, he, fun φ hφ => ?_⟩
    have := Quantum.le_inner_of_gap h.isSelfAdjoint hΔ h2 (φ := φ) (by
      rw [h1, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hφ)
    rw [key]
    linarith

/-- The notion `Published.Quantum.IsGappedGroundVector` is that of
`LatticeDynamics.IsGappedVector` for some energy and a positive gap. -/
theorem isGappedGroundVector_iff {H : E →L[ℂ] E} {ψ : E} {Δ : ℝ} :
    Quantum.IsGappedGroundVector H ψ Δ ↔
      0 < Δ ∧ ∃ e : ℝ, LatticeDynamics.IsGappedVector H ψ e Δ := by
  constructor
  · intro h
    obtain ⟨E₀, h1, -⟩ := h.exists_energy
    have : ψ ∈ Module.End.eigenspace (H : E →ₗ[ℂ] E) (E₀ : ℂ) :=
      h1 ▸ Submodule.mem_span_singleton_self ψ
    exact ⟨h.pos, E₀, (isGappedVector_iff h.pos).2 ⟨h, Module.End.mem_eigenspace_iff.1 this⟩⟩
  · rintro ⟨hΔ, e, h⟩
    exact ((isGappedVector_iff hΔ).1 h).1

/-- Without the condition `0 < Δ` the notion `LatticeDynamics.IsGappedVector` is wider: for the
Hamiltonian zero every unit vector has the energy zero and the gap zero. -/
theorem isGappedVector_zero {ψ : E} (hψ : ‖ψ‖ = 1) :
    LatticeDynamics.IsGappedVector (0 : E →L[ℂ] E) ψ 0 0 ∧
      ¬ Quantum.IsGappedGroundVector (0 : E →L[ℂ] E) ψ 0 :=
  ⟨⟨.zero _, hψ, by simp, by simp⟩, fun h => h.pos.false⟩

end Published.Links
