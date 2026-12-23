import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.EntireVectors
import Canon.Lemmas.QuantumTeichmuller.Projective.Intertwiners

/-!
# Irreducible systems on incomplete spaces

An irreducible system of a non-zero skew-symmetric matrix on a Hilbert space has dense invariant
subspaces other than the whole space, the entire vectors for instance.  The restriction to such a
subspace is again irreducible, so irreducible systems need not live on Hilbert spaces.

## Main results

* `FurtherTheory.WeylOrbit.one_le_norm_sub_one`: the operators of a vector outside the radical stay
  away from the identity.
* `FurtherTheory.WeylOrbit.entireVectors_ne_top`: not every vector is entire.
* `FurtherTheory.WeylOrbit.isCharacterSystem_restrict`: the restriction to an invariant subspace.
* `FurtherTheory.WeylOrbit.exists_isCharacterSystem_incomplete`: an incomplete example.
-/

open Complex Filter QuantumTeichmuller Topology

noncomputable section

namespace FurtherTheory.WeylOrbit

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {M : ι → ι → ℝ} {W : (ι → ℝ) → H →L[ℂ] H}

/-- If the form of `u` and `v` is not zero, the operators of the multiples of `u` stay away from the
identity. -/
theorem one_le_norm_sub_one [Nontrivial H]
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hn : ∀ v x, ‖W v x‖ = ‖x‖) {u v : ι → ℝ}
    (huv : ∑ e, ∑ f, v e * u f * M e f = -∑ e, ∑ f, u e * v f * M e f)
    (h : ∑ e, ∑ f, u e * v f * M e f ≠ 0) {t : ℝ} (ht : t ≠ 0) : 1 ≤ ‖W (t • u) - 1‖ := by
  set c := ∑ e, ∑ f, u e * v f * M e f with hc
  set s : ℝ := Real.pi / (2 * t * c) with hs
  have h1 : ∑ e, ∑ f, (t • u) e * (s • v) f * M e f = Real.pi / 2 := by
    have : ∑ e, ∑ f, (t • u) e * (s • v) f * M e f = t * s * c := by
      simp only [hc, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    rw [this, hs]
    field_simp
  have h2 : ∑ e, ∑ f, (s • v) e * (t • u) f * M e f = -(Real.pi / 2) := by
    have : ∑ e, ∑ f, (s • v) e * (t • u) f * M e f = t * s * -c := by
      rw [← huv]
      simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    rw [this, hs]
    field_simp
  have hanti : W (t • u) * W (s • v) = -(W (s • v) * W (t • u)) := by
    rw [hW, hW, h1, h2, add_comm (s • v), ← neg_smul]
    congr 1
    push_cast
    rw [neg_neg, neg_mul, exp_neg, exp_pi_div_two_mul_I]
    simp
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set A := W (t • u)
  set B := W (s • v)
  have h3 : (A - 1) (B x) = -B (A x + x) := by
    have := DFunLike.congr_fun hanti x
    simp only [mul_apply_eq_comp, neg_apply] at this
    rw [sub_apply, one_apply_eq_self, this, map_add, neg_add, sub_eq_add_neg]
  have h4 : ‖A x + x‖ ≤ ‖A - 1‖ * ‖x‖ := by
    rw [← hn (s • v), ← norm_neg, ← h3, ← hn (s • v) x]
    exact (A - 1).le_opNorm _
  have h5 : ‖A x - x‖ ≤ ‖A - 1‖ * ‖x‖ := by simpa using (A - 1).le_opNorm x
  have h6 : 2 * ‖x‖ ≤ ‖A x + x‖ + ‖A x - x‖ := by
    have h7 : (2 : ℝ) • x = (A x + x) - (A x - x) := by rw [two_smul]; abel
    have := norm_sub_le (A x + x) (A x - x)
    rw [← h7, norm_smul, Real.norm_two] at this
    exact this
  nlinarith

/-- On a complete space not every vector has an entire orbit: the operators of small vectors would
tend to the identity. -/
theorem entireVectors_ne_top [CompleteSpace H] [Nontrivial H]
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (h0 : W 0 = 1) (hn : ∀ v x, ‖W v x‖ = ‖x‖) {u v : ι → ℝ}
    (huv : ∑ e, ∑ f, v e * u f * M e f = -∑ e, ∑ f, u e * v f * M e f)
    (h : ∑ e, ∑ f, u e * v f * M e f ≠ 0) : entireVectors W ≠ ⊤ := by
  intro htop
  have hpos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => Nat.cast_add_one_pos n
  have hlim : ∀ x : H, ∃ C, ∀ n : ℕ, ‖(((n : ℝ) + 1) • (W (((n : ℝ) + 1)⁻¹ • u) - 1)) x‖ ≤ C := by
    intro x
    have h1 := (hasDerivAt_complexGenerator hW u ⟨x, htop ▸ Submodule.mem_top⟩).tendsto_slope_zero
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        .of_forall fun n => (inv_pos.2 (hpos n)).ne'⟩
    obtain ⟨C, hC⟩ := (h1.comp h2).norm.bddAbove_range
    refine ⟨C, fun n => ?_⟩
    have h3 := hC ⟨n, rfl⟩
    simpa [h0] using h3
  obtain ⟨C, hC⟩ := banach_steinhaus hlim
  obtain ⟨n, hnC⟩ := exists_nat_gt C
  have h1 := hC n
  rw [norm_smul, Real.norm_of_nonneg (hpos n).le] at h1
  have h2 := one_le_norm_sub_one hW hn huv h (inv_pos.2 (hpos n)).ne'
  nlinarith [hpos n]

section Character

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ħ : ℝ} {ε : Matrix ι ι ℤ} {θ : (ι → ℝ) →ₗ[ℝ] ℝ} {W : (ι → ℝ) → H →L[ℂ] H}

/-- The restriction of an irreducible system to a non-zero invariant subspace, closed or not, is an
irreducible system with the same character. -/
theorem isCharacterSystem_restrict [DecidableEq ι] (hW : IsCharacterSystem ħ ε θ W)
    {D : Submodule ℂ H} (hD : D ≠ ⊥) (hinv : ∀ v, ∀ x ∈ D, W v x ∈ D) :
    IsCharacterSystem ħ ε θ fun v => (W v).restrict (hinv v) where
  weyl :=
    { alt := hW.weyl.alt
      map_zero := by
        ext x
        simp [hW.weyl.map_zero]
      map_mul := fun u v => by
        ext x
        simpa using DFunLike.congr_fun (hW.weyl.map_mul u v) (x : H)
      norm_map := fun u x => hW.weyl.norm_map u x
      continuous := fun u x => (hW.weyl.continuous u x).subtype_mk _ }
  irreducible K hK hKinv := by
    set L := (K.map D.subtype).topologicalClosure with hL
    have hmem : ∀ x : D, (x : H) ∈ L ↔ x ∈ K := fun x => by
      rw [← SetLike.mem_coe, ← SetLike.mem_coe (p := K), hL, Submodule.topologicalClosure_coe,
        ← hK.closure_eq, closure_subtype, Submodule.map_coe]
      rfl
    have hLinv : ∀ v, ∀ x ∈ L, W v x ∈ L := fun v x hx => by
      refine map_mem_closure (W v).continuous hx ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hKinv v y hy, rfl⟩
    rcases hW.irreducible L (K.map D.subtype).isClosed_topologicalClosure hLinv with h | h
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_)
      have := (hmem x).2 hx
      rwa [h] at this
    · exact Or.inr (Submodule.eq_top_iff'.2 fun x => (hmem x).1 (h ▸ Submodule.mem_top))
  character r hr := by
    ext x
    simp [hW.character r hr]
  nontrivial := D.nontrivial_iff_ne_bot.2 hD

/-- A skew-symmetric matrix that is not zero has irreducible systems on incomplete spaces. -/
theorem exists_isCharacterSystem_incomplete [DecidableEq ι] (hskew : ∀ i j, ε i j = -ε j i)
    (θ : (ι → ℝ) →ₗ[ℝ] ℝ) (hħ : ħ ≠ 0) {N : ℕ}
    (hN : 2 * N + Module.finrank ℝ (formRadical ε) = Fintype.card ι) {i j : ι} (hij : ε i j ≠ 0) :
    ∃ (D : Submodule ℂ (Schrodinger.L2 (Fin N))) (W : (ι → ℝ) → D →L[ℂ] D),
      IsCharacterSystem ħ ε θ W ∧ ¬ CompleteSpace D := by
  obtain ⟨W, hW⟩ := exists_isCharacterSystem hskew θ hħ hN
  have := nontrivial_L2 N
  have hmul : ∀ u v, W u * W v =
      cexp ((-∑ e, ∑ f, u e * v f * (Real.pi * ħ * ε e f) : ℝ) * I) • W (u + v) := fun u v => by
    rw [hW.weyl.map_mul, xForm_one_apply]
    simp only [Finset.mul_sum, neg_div, Finset.sum_div]
    congr 5
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have hswap : ∀ u v : ι → ℝ, ∑ e, ∑ f, v e * u f * (Real.pi * ħ * ε e f) =
      -∑ e, ∑ f, u e * v f * (Real.pi * ħ * ε e f) := fun u v => by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [hskew f e]
    push_cast
    ring
  have hne : ∑ e, ∑ f, (Pi.single i 1 : ι → ℝ) e * (Pi.single j 1 : ι → ℝ) f *
      (Real.pi * ħ * ε e f) ≠ 0 := by
    simpa [Pi.single_apply, Real.pi_ne_zero, hħ] using hij
  have hdense := dense_entireVectors hmul (fun u => by linarith [hswap u u])
    hW.weyl.map_zero hW.weyl.norm_map (WeylSystem.continuous_apply hW.weyl)
  have htop := entireVectors_ne_top hmul hW.weyl.map_zero hW.weyl.norm_map
    (hswap _ _) hne
  have hinv : ∀ v, ∀ x ∈ entireVectors W, W v x ∈ entireVectors W :=
    fun v x hx => by
      have h := isEntireOrbit_apply hmul ⟨x, hx⟩ fun i => v i
      rw [(isEntireOrbit_extendedOrbit W ⟨x, hx⟩).apply_real] at h
      exact ⟨_, h⟩
  have hclosure : (entireVectors W).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.1 hdense
  refine ⟨entireVectors W, _, isCharacterSystem_restrict hW (fun h => ?_) hinv, fun hc => htop ?_⟩
  · rw [h, (Submodule.closed_of_finiteDimensional ⊥).submodule_topologicalClosure_eq] at hclosure
    exact bot_ne_top hclosure
  · rw [← hclosure, (IsComplete.isClosed
      (completeSpace_coe_iff_isComplete.1 hc)).submodule_topologicalClosure_eq]

end Character

end FurtherTheory.WeylOrbit
