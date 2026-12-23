/-
Canonical values of frames and the eigenvalues of a self-adjoint operator.
-/
import Canon.Lemmas.Checks.SpectralFlow.Shift
import Canon.Lemmas.FurtherNotions.OrientationTransport.FrameValue
import Canon.Lemmas.FurtherNotions.OrientationTransport.SelfAdjoint

/-!
# Canonical values of frames and eigenvalues

For a self-adjoint operator `T` with compact resolvent the canonical values of frames for the
shifted operators `T + δ` change their sign at each eigenvalue `-δ` according to the parity of its
multiplicity.

## Main results

* `FurtherNotions.OrientationTransport.HasFrameValue.pos_mul_frameDet`: the canonical value and the
  number of eigenvalues.
-/

open Module Set Filter Topology
open SpectralFlow SpectralFlow.CompactResolvent

noncomputable section

namespace FurtherNotions.OrientationTransport

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {V : Submodule ℝ 𝓗} {n : ℕ} {v : Basis (Fin n) ℝ V}

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The multiplicity of an eigenvalue is the dimension of the kernel of the shifted operator. -/
theorem eigenCount_singleton (hj : Function.Injective j) (δ : ℝ) :
    eigenCount (toPMap j T) {-δ} =
      finrank ℝ (LinearMap.ker ((T + δ • j : X →L[ℝ] 𝓗) : X →ₗ[ℝ] 𝓗)) := by
  have h1 : eigenspace (toPMap j T) (-δ) =
      (LinearMap.ker ((T + δ • j : X →L[ℝ] 𝓗) : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗) := by
    rw [eigenspace_toPMap hj]
    congr 2
    ext x
    simp
  rw [eigenCount, ← Icc_self, spectralSubspace_Icc_self, h1]
  exact (Submodule.equivMapOfInjective (j : X →ₗ[ℝ] 𝓗) hj _).finrank_eq.symm

/-- The numbers of eigenvalues below `-δ` for `δ` near `δ₀`. -/
theorem eventually_eigenCount_Ico (h : CompactResolvent j T) {a δ₀ : ℝ} (hδ₀ : δ₀ ≤ a) :
    ∀ᶠ δ in 𝓝 δ₀, δ ≠ δ₀ → Function.Injective (T + δ • j) ∧
      eigenCount (toPMap j T) (Ico (-a) (-δ)) = eigenCount (toPMap j T) (Ico (-a) (-δ₀)) +
        if δ < δ₀ then finrank ℝ (LinearMap.ker ((T + δ₀ • j : X →L[ℝ] 𝓗) : X →ₗ[ℝ] 𝓗)) else 0 := by
  have hd : Tendsto (fun δ : ℝ => |δ - δ₀|) (𝓝 δ₀) (𝓝 0) := by
    have h1 : Continuous fun δ : ℝ => |δ - δ₀| := by fun_prop
    simpa using h1.tendsto δ₀
  have hev : ∀ᶠ δ in 𝓝 δ₀, ∀ μ ∈ {μ : ℝ | μ ∈ Icc (-δ₀ - 1) (-δ₀ + 1) ∧
      ¬ Function.Injective (T - μ • j)}, μ = -δ₀ ∨ |δ - δ₀| < |μ + δ₀| := by
    refine (h.finite_eigenvalues _ _).eventually_all.mpr fun μ _ => ?_
    rcases eq_or_ne μ (-δ₀) with h1 | h1
    · exact Eventually.of_forall fun _ => Or.inl h1
    · have h2 : 0 < |μ + δ₀| := abs_pos.2 fun h2 => h1 (eq_neg_of_add_eq_zero_left h2)
      exact (hd.eventually (gt_mem_nhds h2)).mono fun _ => Or.inr
  filter_upwards [hev, hd.eventually (gt_mem_nhds one_pos)] with δ hδ hδ1 hne
  have hoff : ∀ μ : ℝ, |μ + δ₀| ≤ |δ - δ₀| → μ ≠ -δ₀ → Function.Injective (T - μ • j) := by
    intro μ hμ hμ0
    by_contra hcon
    have h1 := abs_le.1 (hμ.trans hδ1.le)
    rcases hδ μ ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hcon⟩ with h2 | h2
    · exact hμ0 h2
    · exact absurd hμ (not_le.2 h2)
  have hbot : ∀ μ : ℝ, |μ + δ₀| ≤ |δ - δ₀| → μ ≠ -δ₀ → eigenspace (toPMap j T) μ = ⊥ :=
    fun μ h1 h2 => (eigenspace_toPMap_eq_bot_iff h.injective).2 (hoff μ h1 h2)
  refine ⟨?_, ?_⟩
  · have h1 := hoff (-δ) (by rw [neg_add_eq_sub, abs_sub_comm]) fun h2 => hne (neg_inj.1 h2)
    rwa [neg_smul, sub_neg_eq_add] at h1
  split_ifs with hlt
  · rw [← eigenCount_singleton h.injective δ₀]
    have hfin := h.finiteDimensional_spectralSubspace (-a) (-δ₀)
    have h1 := Submodule.finiteDimensional_of_le
      (spectralSubspace_mono (toPMap j T) (Ico_subset_Icc_self : Ico (-a) (-δ₀) ⊆ Icc (-a) (-δ₀)))
    have h2 := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j T)
      (singleton_subset_iff.2 (right_mem_Icc.2 (neg_le_neg hδ₀)) : {-δ₀} ⊆ Icc (-a) (-δ₀)))
    rw [← eigenCount_union _ (by simp)]
    refine congrArg (fun W : Submodule ℝ 𝓗 => finrank ℝ W)
      (spectralSubspace_eq_of_subset _ (fun μ hμ => ?_) fun μ hμ hμn => hbot μ ?_ fun h3 =>
        hμn (Or.inr h3))
    · rcases hμ with hμ | hμ
      · exact ⟨hμ.1, hμ.2.trans (neg_lt_neg hlt)⟩
      · rw [mem_singleton_iff.1 hμ]
        exact ⟨neg_le_neg hδ₀, neg_lt_neg hlt⟩
    · have h3 : -δ₀ ≤ μ := by
        by_contra hcon
        exact hμn (Or.inl ⟨hμ.1, not_le.1 hcon⟩)
      rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
      linarith [hμ.2]
  · have hgt : δ₀ < δ := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
    rw [add_zero]
    refine congrArg (fun W : Submodule ℝ 𝓗 => finrank ℝ W)
      (spectralSubspace_eq_of_subset _ (fun μ hμ => ?_) fun μ hμ hμn => hbot μ ?_ fun h3 => ?_).symm
    · exact ⟨hμ.1, hμ.2.trans (neg_lt_neg hgt)⟩
    · have h3 : -δ ≤ μ := by
        by_contra hcon
        exact hμn ⟨hμ.1, not_le.1 hcon⟩
      rw [abs_of_nonpos (by linarith [hμ.2]), abs_of_pos (by linarith)]
      linarith
    · exact absurd hμ.2 (not_lt.2 h3.ge)

/-- **The canonical value and the eigenvalues.**  Let a continuous family of frames be given for the
operators near the shifted operators `T + δ`, `0 ≤ δ ≤ a`.  If `-a` is no eigenvalue then the sign
of the canonical value at `T` is the sign of the determinant of the frame at `T + a`, up to the
parity of the number of eigenvalues of `T` in `[-a, 0)` and a sign which depends only on the number
of vectors. -/
theorem HasFrameValue.pos_mul_frameDet (h : CompactResolvent j T) {a : ℝ} (ha : 0 ≤ a)
    {E : (X →L[ℝ] 𝓗) → Fin n → X × V}
    (hE : ∀ δ ∈ Icc 0 a, ∀ᶠ S in 𝓝 (T + δ • j), ContinuousAt E S ∧
      Function.Surjective (stabilised S V) ∧ IsFrame S V (E S))
    (hinj : Function.Injective (T + a • j)) {r : ℝ} (hr : HasFrameValue j T v (E T) r) :
    0 < r * (-1) ^ eigenCount (toPMap j T) (Ico (-a) 0) *
      ((-1) ^ (n * (n + 1) / 2) * frameDet v (E (T + a • j))) := by
  have hex : ∀ δ ∈ Icc 0 a, ∃ r, r ≠ 0 ∧ HasFrameValue j (T + δ • j) v (E (T + δ • j)) r :=
    fun δ hδ => (hE δ hδ).self_of_nhds.2.2.exists_hasFrameValue
      (Checks.CrossingSum.add_smul h δ).isSelfAdjointFredholm
      (hE δ hδ).self_of_nhds.2.1 v
  choose! ρ hρ0 hρ using hex
  set σ : ℝ := (-1) ^ (n * (n + 1) / 2)
  have hσ : σ * σ = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  set N : ℝ → ℕ := fun δ => eigenCount (toPMap j T) (Ico (-a) (-δ))
  have hP : 0 < (ρ 0 * (-1) ^ N 0) * (ρ a * (-1) ^ N a) := by
    refine isPreconnected_Icc.induction₂ (fun x y => 0 < (ρ x * (-1) ^ N x) * (ρ y * (-1) ^ N y))
      (fun δ₀ hδ₀ => ?_) (fun x y z hx hy hz hxy hyz => ?_) (fun x y _ _ hxy => by rwa [mul_comm])
      (left_mem_Icc.2 ha) (right_mem_Icc.2 ha)
    · set p := finrank ℝ (LinearMap.ker ((T + δ₀ • j : X →L[ℝ] 𝓗) : X →ₗ[ℝ] 𝓗))
      have hlim := (hρ δ₀ hδ₀).tendsto (hE δ₀ hδ₀).self_of_nhds.1
        ((hE δ₀ hδ₀).mono fun S hS => hS.2.2)
      have hpos : 0 < (σ * ρ δ₀) * (σ * ρ δ₀) :=
        mul_self_pos.2 (mul_ne_zero (by simp [σ]) (hρ0 δ₀ hδ₀))
      have hsub : Tendsto (fun δ : ℝ => δ - δ₀) (𝓝 δ₀) (𝓝 0) := by
        have h1 : Continuous fun δ : ℝ => δ - δ₀ := by fun_prop
        simpa using h1.tendsto δ₀
      have hev := hsub.eventually (eventually_nhdsWithin_iff.1
        ((hlim.mul_const (σ * ρ δ₀)).eventually (lt_mem_nhds hpos)))
      filter_upwards [nhdsWithin_le_nhds hev,
        nhdsWithin_le_nhds (eventually_eigenCount_Ico h hδ₀.2), self_mem_nhdsWithin] with δ h1 h2 hδ
      rcases eq_or_ne δ δ₀ with rfl | hne
      · exact mul_self_pos.2 (mul_ne_zero (hρ0 δ hδ) (by simp))
      have h3 := h1 (sub_ne_zero.2 hne)
      obtain ⟨h4, h5⟩ := h2 hne
      have h6 : T + δ₀ • j + (δ - δ₀) • j = T + δ • j := by
        rw [add_assoc, ← add_smul, add_sub_cancel]
      rw [h6, ← (hρ δ hδ).eq_frameDet (hE δ hδ).self_of_nhds.2.1 h4] at h3
      have hx : 0 < (δ - δ₀) ^ p * (δ - δ₀) ^ p :=
        mul_self_pos.2 (pow_ne_zero _ (sub_ne_zero.2 hne))
      have h7 : 0 < ρ δ₀ * ρ δ * (δ - δ₀) ^ p := by
        have h8 := mul_pos h3 hx
        have h9 : σ * ρ δ / (δ - δ₀) ^ p * (σ * ρ δ₀) * ((δ - δ₀) ^ p * (δ - δ₀) ^ p) =
            (σ * σ) * (ρ δ₀ * ρ δ * (δ - δ₀) ^ p) := by
          have := pow_ne_zero p (sub_ne_zero.2 hne)
          field_simp
        rwa [h9, hσ, one_mul] at h8
      have h10 : ∀ k : ℕ, ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := fun k => by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      change 0 < ρ δ₀ * (-1) ^ N δ₀ * (ρ δ * (-1) ^ N δ)
      rw [show N δ = N δ₀ + _ from h5, pow_add]
      split_ifs with hlt
      · have h11 : (δ - δ₀) ^ p = (-1) ^ p * (δ₀ - δ) ^ p := by
          rw [← mul_pow, neg_one_mul, neg_sub]
        rw [h11] at h7
        have h12 : 0 < (δ₀ - δ) ^ p := pow_pos (sub_pos.2 hlt) _
        have h13 : 0 < ρ δ₀ * ρ δ * (-1) ^ p := by
          refine (mul_pos_iff_of_pos_right h12).1 ?_
          linarith
        linear_combination h13 - (ρ δ₀ * ρ δ * (-1) ^ p) * h10 (N δ₀)
      · have h12 : 0 < (δ - δ₀) ^ p :=
          pow_pos (sub_pos.2 (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)) _
        have h13 : 0 < ρ δ₀ * ρ δ := (mul_pos_iff_of_pos_right h12).1 h7
        rw [pow_zero, mul_one]
        linear_combination h13 - (ρ δ₀ * ρ δ) * h10 (N δ₀)
    · have h1 := mul_pos hxy hyz
      have h2 : 0 < (ρ y * (-1) ^ N y) * (ρ y * (-1) ^ N y) :=
        mul_self_pos.2 (mul_ne_zero (hρ0 y hy) (by simp))
      refine (mul_pos_iff_of_pos_right h2).1 ?_
      linarith
  have h0 : r = ρ 0 := by
    have h1 := hρ 0 (left_mem_Icc.2 ha)
    have h2 := (hE 0 (left_mem_Icc.2 ha)).self_of_nhds.2.1
    simp only [zero_smul, add_zero] at h1 h2
    exact hr.unique h1 h2
  have h1 : N a = 0 := by
    have h3 : spectralSubspace (toPMap j T) (Ico (-a) (-a)) = ⊥ :=
      eq_bot_iff.2 (iSup₂_le fun μ hμ => absurd (hμ.1.trans_lt hμ.2) (lt_irrefl _))
    exact (congrArg (fun W : Submodule ℝ 𝓗 => finrank ℝ W) h3).trans (finrank_bot ℝ 𝓗)
  have h2 := (hρ a (right_mem_Icc.2 ha)).eq_frameDet
    (hE a (right_mem_Icc.2 ha)).self_of_nhds.2.1 hinj
  rw [h1, pow_zero, mul_one] at hP
  simp only [N, neg_zero] at hP
  rw [h0, ← h2, ← mul_assoc σ, hσ, one_mul]
  exact hP

end FurtherNotions.OrientationTransport
