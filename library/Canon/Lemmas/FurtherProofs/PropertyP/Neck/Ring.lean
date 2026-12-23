/-
The ring where the two sheets are glued.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Coordinates
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.FlatSheet

/-!
# The gluing of the two sheets

## Main results

* `FurtherProofs.PropertyP.ringInversion_mem`: the gluing map preserves the ring.
* `FurtherProofs.PropertyP.IsGenusTwoNeck.formPullback_up`: connections in the coordinates of the
  two sheets.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

theorem isOpen_gluingRing : IsOpen gluingRing := by
  have h : Continuous fun z : ℂ => max |z.re| |z.im| :=
    (Complex.continuous_re.abs).max Complex.continuous_im.abs
  exact (isOpen_lt continuous_const h).inter
    (isOpen_lt Complex.continuous_normSq (h.div_const 2))

/-- The square of the largest coordinate. -/
theorem sq_max_le_normSq (z : ℂ) : max |z.re| |z.im| ^ 2 ≤ Complex.normSq z := by
  rw [Complex.normSq_apply]
  rcases max_cases |z.re| |z.im| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, sq_abs] <;> nlinarith

theorem max_lt_of_mem_gluingRing {z : ℂ} (hz : z ∈ gluingRing) : max |z.re| |z.im| < 1 / 2 := by
  have h1 := sq_max_le_normSq z
  have h2 := hz.1
  have h3 := hz.2
  nlinarith

theorem normSq_pos_of_mem_gluingRing {z : ℂ} (hz : z ∈ gluingRing) : 0 < Complex.normSq z := by
  have h1 := sq_max_le_normSq z
  have h2 := hz.1
  nlinarith

/-- The ring lies in the sheet. -/
theorem mem_sheet_of_mem_gluingRing {z : ℂ} (hz : z ∈ gluingRing) (t : ℝ) : (t, z) ∈ sheet := by
  have key : ∀ {r : ℝ} {m : ℤ}, |r| < 1 / 2 → m ≠ 0 → 1 / 8 < |r - m| := fun {r m} hr hm => by
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have h2 := abs_sub_abs_le_abs_sub (m : ℝ) r
    rw [abs_sub_comm] at h2
    linarith
  have h1 := max_lt_iff.1 (max_lt_of_mem_gluingRing hz)
  intro m n
  rcases eq_or_ne m 0 with rfl | hm
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa using lt_max_iff.1 hz.1
    · exact Or.inr (key h1.2 hn)
  · exact Or.inl (key h1.1 hm)

theorem max_ringInversion {z : ℂ} : max |(ringInversion z).re| |(ringInversion z).im| =
    (16 * Complex.normSq z)⁻¹ * max |z.re| |z.im| := by
  have h : 0 ≤ (16 * Complex.normSq z)⁻¹ :=
    inv_nonneg.2 (mul_nonneg (by norm_num) (Complex.normSq_nonneg z))
  rw [ringInversion, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
    abs_of_nonneg h, mul_max_of_nonneg _ _ h]

theorem normSq_ringInversion {z : ℂ} : Complex.normSq (ringInversion z) =
    (16 * Complex.normSq z)⁻¹ ^ 2 * Complex.normSq z := by
  rw [ringInversion, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, sq]

/-- The gluing map preserves the ring. -/
theorem ringInversion_mem {z : ℂ} (hz : z ∈ gluingRing) : ringInversion z ∈ gluingRing := by
  have hn := normSq_pos_of_mem_gluingRing hz
  have h1 := hz.1
  have h2 := hz.2
  refine ⟨?_, ?_⟩
  · rw [max_ringInversion, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    linarith
  · rw [max_ringInversion, normSq_ringInversion, sq, mul_assoc, mul_div_assoc]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [inv_mul_eq_div, div_mul_cancel_right₀ hn.ne']
    linarith

theorem ringInversion_ringInversion {z : ℂ} (hz : z ∈ gluingRing) :
    ringInversion (ringInversion z) = z := by
  have hn := normSq_pos_of_mem_gluingRing hz
  rw [ringInversion, normSq_ringInversion, ringInversion, smul_smul]
  have h : (16 * ((16 * Complex.normSq z)⁻¹ ^ 2 * Complex.normSq z))⁻¹ *
      (16 * Complex.normSq z)⁻¹ = 1 := by
    field_simp
  rw [h, one_smul]

/-- The gluing map on the product with the line. -/
def ringMap (x : ℝ × ℂ) : ℝ × ℂ := (x.1, ringInversion x.2)

theorem contDiffAt_ringMap {t : ℝ} {z : ℂ} (hz : z ∈ gluingRing) :
    ContDiffAt ℝ ∞ ringMap (t, z) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => 16 * Complex.normSq z := by
    simp only [Complex.normSq_eq_norm_sq]
    exact contDiff_const.mul (contDiff_norm_sq ℝ)
  have h2 : 16 * Complex.normSq z ≠ 0 :=
    mul_ne_zero (by norm_num) (normSq_pos_of_mem_gluingRing hz).ne'
  exact contDiffAt_fst.prodMk (((h1.contDiffAt.inv h2).smul contDiffAt_id).comp (t, z)
    contDiffAt_snd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] in
/-- The two sheets may be exchanged. -/
theorem IsGenusTwoNeck.symm (hN : IsGenusTwoNeck I d d' up low) :
    IsGenusTwoNeck I d' d low up where
  isSheet_up := hN.isSheet_low
  isSheet_low := hN.isSheet_up
  up_eq t z hz := by rw [hN.up_eq t _ (ringInversion_mem hz), ringInversion_ringInversion hz]
  exists_mem_ring g x y hx hy h := by
    obtain ⟨t, z, hz, m, n, k, m', n', k', h1, h2⟩ := hN.exists_mem_ring g⁻¹ y x hy hx
      (by rw [← h, inv_smul_smul])
    exact ⟨t, ringInversion z, ringInversion_mem hz, m', n', k', m, n, k, h2,
      by rw [ringInversion_ringInversion hz, h1]⟩
  exists_eq p := by
    obtain ⟨g, x, hx, h⟩ := hN.exists_eq p
    exact ⟨g, x, hx, h.symm⟩

/-- **Connections in the coordinates of the two sheets.** -/
theorem IsGenusTwoNeck.formPullback_up (hN : IsGenusTwoNeck I d d' up low)
    (he : IsLocalFrameOn I E ∞ e univ) (A : ι → N → ℍ[ℝ]) {t : ℝ} {z : ℂ} (hz : z ∈ gluingRing) :
    formPullback he up A (t, z) =
      (formPullback he low A (ringMap (t, z))).comp (fderiv ℝ ringMap (t, z)) := by
  have h1 : up =ᶠ[𝓝 (t, z)] low ∘ ringMap :=
    ((isOpen_gluingRing.preimage continuous_snd).eventually_mem hz).mono fun x hx =>
      hN.up_eq x.1 x.2 hx
  rw [formPullback_congr h1]
  exact formPullback_comp ((hN.isSheet_low.isLocalDiffeomorphAt _ (mem_sheet_of_mem_gluingRing
    (ringInversion_mem hz) t)).contMDiffAt.mdifferentiableAt (by simp))
    ((contDiffAt_ringMap hz).differentiableAt (by simp))

/-- The component in the direction of the time is the same in both coordinates. -/
theorem IsGenusTwoNeck.formPullback_up_time (hN : IsGenusTwoNeck I d d' up low)
    (he : IsLocalFrameOn I E ∞ e univ) (A : ι → N → ℍ[ℝ]) {t : ℝ} {z : ℂ} (hz : z ∈ gluingRing) :
    formPullback he up A (t, z) (1, 0) = formPullback he low A (t, ringInversion z) (1, 0) := by
  have h0 : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : ℂ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have hd : DifferentiableAt ℝ ringMap (t, z) := (contDiffAt_ringMap hz).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s : ℝ => ringMap (s, z)) (fderiv ℝ ringMap (t, z) (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := ringMap) (f := fun s : ℝ => (s, z)) t hd.hasFDerivAt h0
  have h2 : HasDerivAt (fun s : ℝ => ringMap (s, z)) ((1 : ℝ), (0 : ℂ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (ringInversion z))
  rw [hN.formPullback_up he A hz, ContinuousLinearMap.comp_apply, h1.unique h2]
  rfl

end FurtherProofs.PropertyP
