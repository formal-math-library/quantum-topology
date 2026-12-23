/-
Bounds of alternating forms.
-/
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Alternating forms and small vectors

Let the size of an alternating form be bounded by a product of sizes of vectors.  Then its value on
an orthonormal basis is small as soon as one unit vector is small.

## Main results

* `FurtherProofs.InstantonKnot.enorm_alternating_le_of_le_one`: vectors of size at most one
  suffice for a bound.
* `FurtherProofs.InstantonKnot.enorm_alternating_le_of_small`: the value on an orthonormal basis.
-/

open Module Filter
open scoped ENNReal NNReal Topology

namespace FurtherProofs.InstantonKnot

/-- **A bound of an alternating form** on the vectors in `S`.  If `p` measures the sizes of these
vectors, it suffices to consider vectors of size at most one. -/
theorem enorm_alternating_le_of_le_one {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : V [⋀^Fin k]→ₗ[ℝ] ℝ) {S : Set V} (hS : ∀ (c : ℝ), ∀ v ∈ S, c • v ∈ S) {p : V → ℝ≥0∞}
    (hp : ∀ (c : ℝ) (v : V), p (c • v) = ‖c‖ₑ * p v) (hp' : ∀ v ∈ S, p v ≠ ⊤) {B : ℝ≥0}
    (h : ∀ v : Fin k → V, (∀ i, v i ∈ S) → (∀ i, p (v i) ≤ 1) → ‖Ω v‖ₑ ≤ B) {v : Fin k → V}
    (hv : ∀ i, v i ∈ S) : ‖Ω v‖ₑ ≤ B * ∏ i, p (v i) := by
  have hq (i : Fin k) : ∃ q : ℝ≥0, (q : ℝ≥0∞) = p (v i) := ⟨_, ENNReal.coe_toNNReal (hp' _ (hv i))⟩
  choose q hq using hq
  have h1 (η : ℝ≥0) (hη : 0 < η) : ‖Ω v‖ₑ ≤ (B * ∏ i, (q i + η) : ℝ≥0) := by
    have h0 (i : Fin k) : 0 < q i + η := add_pos_of_nonneg_of_pos (q i).2 hη
    have h2 := h (fun i => ((q i + η : ℝ≥0) : ℝ)⁻¹ • v i) (fun i => hS _ _ (hv i)) fun i => by
      rw [hp, ← hq, ← NNReal.coe_inv, Real.enorm_eq_ofReal (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul]
      exact_mod_cast (inv_mul_le_one₀ (h0 i)).2 (le_add_of_nonneg_right hη.le)
    have h5 : ∏ i, (q i + η) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (h0 i).ne'
    rw [Ω.map_smul_univ, Finset.prod_inv_distrib, ← NNReal.coe_prod, ← NNReal.coe_inv, enorm_smul,
      Real.enorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv h5,
      ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 h5) ENNReal.coe_ne_top] at h2
    rwa [mul_comm, ENNReal.coe_mul]
  have h2 : Tendsto (fun η : ℝ≥0 => ((B * ∏ i, (q i + η) : ℝ≥0) : ℝ≥0∞)) (𝓝[>] 0)
      (𝓝 (B * ∏ i, (q i + 0) : ℝ≥0)) :=
    ENNReal.tendsto_coe.2 (Continuous.tendsto (by fun_prop) 0 |>.mono_left nhdsWithin_le_nhds)
  simpa [← hq] using ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun η hη => h1 η hη)

/-- **An alternating form on an orthonormal basis** is small if one unit vector is small.  Here `p`
measures the sizes of vectors. -/
theorem enorm_alternating_le_of_small {k : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin k) ℝ V) (Ω : V [⋀^Fin k]→ₗ[ℝ] ℝ)
    {p : V → ℝ≥0∞} {C K ε : ℝ≥0∞} (hp : ∀ v, ‖v‖ = 1 → p v ≤ C)
    (hΩ : ∀ w, ‖Ω w‖ₑ ≤ K * ∏ i, p (w i)) {v : V} (hv : ‖v‖ = 1) (hvε : p v ≤ ε) :
    ‖Ω b‖ₑ ≤ K * (C ^ (k - 1) * ε) := by
  have hdim : finrank ℝ V = k := by simpa using finrank_eq_card_basis b.toBasis
  have : FiniteDimensional ℝ V := b.toBasis.finiteDimensional_of_finite
  have hk : 0 < k := by
    rw [← hdim]
    exact finrank_pos_iff_exists_ne_zero.2 ⟨v, fun h => by simp [h] at hv⟩
  let o : Fin k := ⟨0, hk⟩
  obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (v := fun _ : Fin k => v) (s := {o}) (by simpa using hdim)
    ⟨fun _ => hv, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have h1 : ‖Ω b‖ₑ = ‖Ω b'‖ₑ := by
    have h2 : Ω b = Ω b' * b'.toBasis.det b := by
      simpa using congrArg (fun ω => ω b) (Ω.eq_smul_basis_det b'.toBasis)
    rcases b'.det_to_matrix_orthonormalBasis_real b with h4 | h4 <;> rw [h2, h4] <;> simp
  rw [h1]
  refine (hΩ _).trans (mul_le_mul_right ?_ K)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ o), hb' o rfl, mul_comm]
  refine mul_le_mul' ((Finset.prod_le_prod' fun i _ => hp _ (b'.norm_eq_one i)).trans_eq ?_) hvε
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ,
    Fintype.card_fin]

end FurtherProofs.InstantonKnot
