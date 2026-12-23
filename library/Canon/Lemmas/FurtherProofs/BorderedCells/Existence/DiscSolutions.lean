/-
The Beltrami equation on the closed disc.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.DiscMaps

/-!
# The Beltrami equation on the closed disc

A smooth coefficient on the open disc of length at most `k < 1` is the dilatation of a
homeomorphism of the closed disc fixing `1`, `I` and `-1`.  It depends continuously on the
coefficient, and a sequence of such homeomorphisms has a subsequence that converges uniformly,
with the inverses, to a homeomorphism.

## Main definitions

* `FurtherProofs.BorderedCells.IsDiscSolution`: the solutions.

## Main results

* `FurtherProofs.BorderedCells.exists_isDiscSolution`: existence.
* `FurtherProofs.BorderedCells.IsDiscSolution.isDilatationOn`: the dilatation on the disc.
* `FurtherProofs.BorderedCells.exists_subseq_isDiscSolution`: compactness.
* `FurtherProofs.BorderedCells.tendstoUniformlyOn_isDiscSolution`: continuity.
-/

open Bornology Complex Set Filter MeasureTheory Metric Topology
open Canon.Models.CayleyDisc (cayley invCayley centre)
open Kleinian.Uniformisation StableMappingClass.Moduli MeasurableRiemann
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FurtherProofs.BorderedCells

/-- The coefficient on the upper half plane of a coefficient on the disc, in the Cayley
coordinate. -/
def upperCoefficient (μ : ℂ → ℂ) (w : ℂ) : ℂ :=
  μ (invCayley false w) * deriv (cayley false) (invCayley false w) /
    conj (deriv (cayley false) (invCayley false w))

/-- A map fixing `0` fixes `1` in the Cayley coordinate. -/
theorem discMap_one {f : ℂ → ℂ} (hf : f 0 = 0) : discMap f 1 = 1 := by
  rw [discMap_of_ne (by norm_num), show cayley false 1 = 0 by simp [cayley, centre], hf]
  simp [invCayley, centre, I_ne_zero]

/-- A map fixing `1` fixes `I` in the Cayley coordinate. -/
theorem discMap_I {f : ℂ → ℂ} (hf : f 1 = 1) : discMap f I = I := by
  have h1 : I ≠ -1 := fun h => by simpa using congrArg im h
  have h2 : cayley false I = 1 := by
    have h3 : -1 - I ≠ 0 := fun h => h1 (by linear_combination -h)
    simp only [cayley, centre, Bool.false_eq_true, if_false]
    rw [div_eq_one_iff_eq h3]
    linear_combination I_mul_I
  rw [discMap_of_ne h1, h2, hf, ← h2]
  exact Canon.Models.CayleyDisc.invCayley_cayley (by simpa [centre] using h1)

/-- The homeomorphism `h` of the plane, fixing `0` and `1` and preserving the upper half plane, is
a solution for the coefficient `μ` on the disc: in the Cayley coordinate its dilatation is `μ`. -/
structure IsDiscSolution (μ : ℂ → ℂ) (h : ℂ ≃ₜ ℂ) : Prop extends IsUpperMap h where
  /-- The first fixed point. -/
  map_zero : h 0 = 0
  /-- The second fixed point. -/
  map_one : h 1 = 1
  /-- The map is smooth off the real line. -/
  contDiffOn : ContDiffOn ℝ ∞ h offLine
  /-- The dilatation off the real line. -/
  isDilatationOn_offLine : IsDilatationOn (symmetricExtension (upperCoefficient μ)) h offLine

variable {μ : ℂ → ℂ} {h : ℂ ≃ₜ ℂ} {k : ℝ}

/-- The Cayley coordinate has a derivative on the disc. -/
theorem hasDerivAt_cayley {z : ℂ} (hz : z ≠ -1) :
    HasDerivAt (cayley false) (-2 * I / (1 + z) ^ 2) z := by
  have h1 : centre false - z ≠ 0 := fun h => hz (by rw [← sub_eq_zero.1 h]; simp [centre])
  have h2 : (1 : ℂ) + z ≠ 0 := fun h => hz (by linear_combination h)
  have h := ((((hasDerivAt_id z).const_add (centre false)).const_mul I).div
    ((hasDerivAt_id z).const_sub (centre false)) h1)
  refine h.congr_deriv ?_
  simp only [centre, Bool.false_eq_true, if_false, id] at h1 ⊢
  field_simp
  ring

/-- The derivative does not vanish. -/
theorem deriv_cayley_ne_zero {z : ℂ} (hz : z ≠ -1) : deriv (cayley false) z ≠ 0 := by
  have h1 : (1 : ℂ) + z ≠ 0 := fun h => hz (by linear_combination h)
  rw [(hasDerivAt_cayley hz).deriv]
  exact div_ne_zero (by simp) (pow_ne_zero 2 h1)

/-- The inverse coordinate is holomorphic on the upper half plane. -/
theorem differentiableOn_invCayley : DifferentiableOn ℂ (invCayley false) {w | 0 < w.im} := by
  intro w hw
  exact ((((differentiableAt_id.sub_const I).const_mul _).div (differentiableAt_id.add_const I)
    (Canon.Models.CayleyDisc.add_I_ne_zero (show 0 < w.im from hw).le))).differentiableWithinAt

/-- The derivative of the inverse coordinate does not vanish. -/
theorem deriv_invCayley_ne_zero {w : ℂ} (hw : 0 ≤ w.im) : deriv (invCayley false) w ≠ 0 := by
  have h0 := Canon.Models.CayleyDisc.add_I_ne_zero hw
  have h : HasDerivAt (invCayley false) (-2 * I / (w + I) ^ 2) w := by
    refine ((((hasDerivAt_id w).sub_const I).const_mul (centre false)).div
      ((hasDerivAt_id w).add_const I) h0).congr_deriv ?_
    simp only [centre, Bool.false_eq_true, if_false, id]
    ring
  rw [h.deriv]
  exact div_ne_zero (by simp) (pow_ne_zero 2 h0)

/-- The coordinate is holomorphic off its centre. -/
theorem differentiableOn_cayley : DifferentiableOn ℂ (cayley false) {z | z ≠ -1} :=
  fun _ hz => (hasDerivAt_cayley hz).differentiableAt.differentiableWithinAt

/-- The upper half plane is carried to points off the centre. -/
theorem invCayley_ne {w : ℂ} (hw : 0 ≤ w.im) :
    invCayley false w ≠ -1 ∧ cayley false (invCayley false w) = w := by
  simpa [centre] using Canon.Models.CayleyDisc.cayley_invCayley (b := false)
    (Canon.Models.CayleyDisc.add_I_ne_zero hw)

/-- The inverse coordinate is a right inverse off the centre. -/
theorem invCayley_cayley {z : ℂ} (hz : z ≠ -1) : invCayley false (cayley false z) = z :=
  Canon.Models.CayleyDisc.invCayley_cayley (by simpa [centre] using hz)

/-- The upper half plane is open. -/
theorem isOpen_upper : IsOpen {w : ℂ | 0 < w.im} :=
  isOpen_lt continuous_const continuous_im

/-- The coefficient on the upper half plane has the same length. -/
theorem norm_upperCoefficient (μ : ℂ → ℂ) {w : ℂ} (hw : 0 < w.im) :
    ‖upperCoefficient μ w‖ = ‖μ (invCayley false w)‖ := by
  have h := norm_ne_zero_iff.2 (deriv_cayley_ne_zero (invCayley_ne hw.le).1)
  rw [upperCoefficient, norm_div, norm_mul, Complex.norm_conj, mul_div_assoc, div_self h, mul_one]

/-- The coefficient on the upper half plane is smooth. -/
theorem contDiffOn_upperCoefficient (hμ : ContDiffOn ℝ ∞ μ (ball 0 1)) :
    ContDiffOn ℝ ∞ (upperCoefficient μ) {w | 0 < w.im} := by
  have h1 : ContDiffOn ℝ ∞ (invCayley false) {w | 0 < w.im} :=
    (differentiableOn_invCayley.contDiffOn isOpen_upper).restrict_scalars ℝ
  have h2 : ContDiffOn ℝ ∞ (fun w => deriv (cayley false) (invCayley false w)) {w | 0 < w.im} :=
    (((differentiableOn_cayley.deriv isOpen_ne).comp differentiableOn_invCayley
      fun w hw => (invCayley_ne (show 0 < w.im from hw).le).1).contDiffOn
      isOpen_upper).restrict_scalars ℝ
  refine ((hμ.comp h1 fun w hw => invCayley_mem_ball hw).mul h2).mul
    ((conjCLE.contDiff.comp_contDiffOn h2).inv fun w hw => ?_)
  exact (map_ne_zero conj).2 (deriv_cayley_ne_zero (invCayley_ne (le_of_lt hw)).1)

/-- **Existence.** A smooth coefficient on the disc of length at most `k < 1` has a solution. -/
theorem exists_isDiscSolution (hk1 : k < 1) (hμ : ContDiffOn ℝ ∞ μ (ball 0 1))
    (hk : ∀ z ∈ ball (0 : ℂ) 1, ‖μ z‖ ≤ k) : ∃ h, IsDiscSolution μ h := by
  obtain ⟨h, h0, h1, hs, hd, hc, hu⟩ := exists_symmetric_lineSolution hk1
    (contDiffOn_symmetricExtension (contDiffOn_upperCoefficient hμ))
    (fun z hz => norm_symmetricExtension_le (fun w hw =>
      (norm_upperCoefficient μ hw).trans_le (hk _ (invCayley_mem_ball hw))) hz)
    fun z hz => symmetricExtension_conj _ hz
  exact ⟨h, ⟨hc, hu⟩, h0, h1, hs, hd⟩

namespace IsDiscSolution

/-- The dilatation on the upper half plane. -/
theorem isDilatationOn_upper (hh : IsDiscSolution μ h) :
    IsDilatationOn (upperCoefficient μ) h {w | 0 < w.im} :=
  (hh.isDilatationOn_offLine.mono fun _ hw => ne_of_gt hw).congr fun w hw => by
    simp [symmetricExtension, show 0 < w.im from hw]

/-- **In the Cayley coordinate the dilatation is the given coefficient.** -/
theorem isDilatationOn (hh : IsDiscSolution μ h) : IsDilatationOn μ (discMap h) (ball 0 1) := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ -1 := by rintro z hz rfl; simp at hz
  have h1 : IsDilatationOn μ (h ∘ cayley false) (ball 0 1) := by
    refine hh.isDilatationOn_upper.comp_right isOpen_upper isOpen_ball
      (differentiableOn_cayley.mono hne) (fun z hz => deriv_cayley_ne_zero (hne z hz))
      (fun z hz => im_cayley_pos hz) fun z hz => ?_
    rw [upperCoefficient, invCayley_cayley (hne z hz)]
    exact div_mul_cancel₀ _ ((map_ne_zero conj).2 (deriv_cayley_ne_zero (hne z hz)))
  refine (h1.comp_left isOpen_ball isOpen_upper differentiableOn_invCayley
    (fun w hw => deriv_invCayley_ne_zero (le_of_lt hw)) fun z hz =>
      (hh.im_pos_iff _).2 (im_cayley_pos hz)).congr_fun isOpen_ball fun z hz => ?_
  exact discMap_of_ne (hne z hz)

/-- The inverse is smooth off the real line. -/
theorem contDiffOn_symm (hh : IsDiscSolution μ h) : ContDiffOn ℝ ∞ h.symm offLine := by
  intro w hw
  have hz : h.symm w ∈ offLine := fun h0 => hw <| by
    have h1 := hh.map_conj (h.symm w)
    rw [conj_eq_iff_im.2 h0, h.apply_symm_apply] at h1
    exact conj_eq_iff_im.1 h1.symm
  have hdet : (fderiv ℝ h (h.symm w)).det ≠ 0 := by
    rw [det_fderiv]
    linarith [hh.isDilatationOn_offLine.normSq_lt _ hz]
  exact (h.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ w)
    (f₀' := (LinearMap.equivOfDetNeZero (fderiv ℝ h (h.symm w) : ℂ →ₗ[ℝ] ℂ)
      hdet).toContinuousLinearEquiv)
    (hh.isDilatationOn_offLine.differentiableAt isOpen_offLine hz).hasFDerivAt
    (hh.contDiffOn.contDiffAt (isOpen_offLine.mem_nhds hz))).contDiffWithinAt

/-- A map smooth on the upper half plane and preserving it is smooth on the disc. -/
theorem contDiffOn_discMap_of_upper {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f offLine)
    (hm : ∀ w : ℂ, 0 < w.im → 0 < (f w).im) : ContDiffOn ℝ ∞ (discMap f) (ball 0 1) := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ -1 := by rintro z hz rfl; simp at hz
  have h1 : ContDiffOn ℝ ∞ (cayley false) (ball 0 1) :=
    ((differentiableOn_cayley.mono hne).contDiffOn isOpen_ball).restrict_scalars ℝ
  exact (((differentiableOn_invCayley.contDiffOn isOpen_upper).restrict_scalars ℝ).comp
    (hf.comp h1 fun z hz => ne_of_gt (im_cayley_pos hz)) fun z hz => hm _ (im_cayley_pos hz)).congr
    fun z hz => discMap_of_ne (hne z hz)

/-- The homeomorphism is smooth on the open disc. -/
theorem contDiffOn_discMap (hh : IsDiscSolution μ h) : ContDiffOn ℝ ∞ (discMap h) (ball 0 1) :=
  contDiffOn_discMap_of_upper hh.contDiffOn fun w => (hh.im_pos_iff w).2

/-- So is the inverse. -/
theorem contDiffOn_discMap_symm (hh : IsDiscSolution μ h) :
    ContDiffOn ℝ ∞ (discMap h.symm) (ball 0 1) :=
  contDiffOn_discMap_of_upper hh.contDiffOn_symm fun w => (hh.toIsUpperMap.symm.im_pos_iff w).2

/-- The coefficient off the real line keeps the bound. -/
theorem norm_coefficient_le (hk : ∀ z ∈ ball (0 : ℂ) 1, ‖μ z‖ ≤ k) {w : ℂ} (hw : w ∈ offLine) :
    ‖symmetricExtension (upperCoefficient μ) w‖ ≤ k :=
  norm_symmetricExtension_le (fun _ hv =>
    (norm_upperCoefficient μ hv).trans_le (hk _ (invCayley_mem_ball hv))) hw

/-- The coefficient is measurable. -/
theorem aestronglyMeasurable (hh : IsDiscSolution μ h) :
    AEStronglyMeasurable (symmetricExtension (upperCoefficient μ)) volume := by
  have h1 := (hh.isDilatationOn_offLine.continuousOn isOpen_offLine).aestronglyMeasurable
    (μ := volume) isOpen_offLine.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_offLine] at h1

/-- The equation holds in the weak sense. -/
theorem hasWeakWirtinger (hh : IsDiscSolution μ h) (hk1 : k < 1)
    (hk : ∀ z ∈ ball (0 : ℂ) 1, ‖μ z‖ ≤ k) :
    HasWeakWirtinger h (wirtinger h) fun z =>
      symmetricExtension (upperCoefficient μ) z * wirtinger h z :=
  (hasWeakWirtinger_of_isDilatationOn h.continuous h.injective hh.isDilatationOn_offLine hk1
    fun _ hw => norm_coefficient_le hk hw).congr (ae_eq_refl _)
    (ae_mem_offLine.mono fun z hz => hh.isDilatationOn_offLine.equation z hz)

/-- The homeomorphism is quasiconformal. -/
theorem isNormalisedQC (hh : IsDiscSolution μ h) (hk1 : k < 1)
    (hk : ∀ z ∈ ball (0 : ℂ) 1, ‖μ z‖ ≤ k) : IsNormalisedQC k h :=
  ⟨hh.map_zero, hh.map_one, _, _, hh.aestronglyMeasurable,
    ae_mem_offLine.mono fun _ hw => norm_coefficient_le hk hw, hh.hasWeakWirtinger hk1 hk⟩

end IsDiscSolution

/-! ### Convergence of quasiconformal maps -/

/-- Quasiconformal maps that converge do so uniformly near each point. -/
theorem tendsto_prod_of_isNormalisedQC (hk0 : 0 ≤ k) (hk1 : k < 1) {f : ℕ → ℂ ≃ₜ ℂ} {g : ℂ → ℂ}
    (hf : ∀ n, IsNormalisedQC k (f n)) {z : ℂ} (hlim : Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun a : ℕ × ℂ => f a.1 a.2) (atTop ×ˢ 𝓝 z) (𝓝 (g z)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδe⟩ := exists_forall_norm_sub_le hk0 hk1 ‖z‖ (show 0 < ε / 5 by positivity)
  have h1 : ∀ᶠ w in 𝓝 z, ‖z - w‖ ≤ min δ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds z (lt_min hδ one_pos)] with w hw
    rwa [← dist_eq_norm, dist_comm]
  filter_upwards [(Metric.tendsto_nhds.1 hlim (ε / 5) (by positivity)).prod_mk h1] with a ha
  obtain ⟨e, he, hne⟩ := (hf a.1).exists_isNormalised_near hk0 hk1 (‖z‖ + 1)
    (show 0 < ε / 5 by positivity)
  have h2 : ‖a.2‖ ≤ ‖z‖ + 1 := by
    have := norm_le_norm_add_norm_sub' a.2 z
    rw [norm_sub_rev] at this
    linarith [ha.2.trans (min_le_right _ _)]
  have h3 := hδe e he z a.2 le_rfl (ha.2.trans (min_le_left _ _))
  have h4 := (hne a.2 h2).1
  have h5 := (hne z (by linarith)).1
  have h6 := ha.1
  rw [dist_eq_norm] at h6 ⊢
  have h7 : f a.1 a.2 - g z = -(e a.2 - f a.1 a.2) - (e z - e a.2) + (e z - f a.1 z) +
      (f a.1 z - g z) := by ring
  rw [h7]
  refine (norm_add_le _ _).trans_lt ?_
  have h8 := (norm_add_le (-(e a.2 - f a.1 a.2) - (e z - e a.2)) (e z - f a.1 z))
  have h9 := norm_sub_le (-(e a.2 - f a.1 a.2)) (e z - e a.2)
  rw [norm_neg] at h9
  linarith

/-- Quasiconformal maps with a common bound tend to infinity uniformly. -/
theorem tendsto_cobounded_of_isNormalisedQC (hk0 : 0 ≤ k) (hk1 : k < 1) {f : ℕ → ℂ ≃ₜ ℂ}
    (hf : ∀ n, IsNormalisedQC k (f n)) :
    Tendsto (fun a : ℕ × ℂ => f a.1 a.2) (atTop ×ˢ cobounded ℂ) (cobounded ℂ) := by
  refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop.2 fun R => ?_)
  obtain ⟨M, -, hM⟩ := exists_forall_norm_le hk0 hk1 R
  have h1 : ∀ᶠ w : ℂ in cobounded ℂ, M + 1 < ‖w‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [(tendsto_snd (f := (atTop : Filter ℕ))).eventually h1] with a ha
  by_contra! h2
  obtain ⟨e, he, hne⟩ := (hf a.1).exists_isNormalised_near hk0 hk1 R one_pos
  have h3 := hM e.symm (he.symm hk1) _ h2.le
  have h4 := (hne _ h2.le).2
  rw [(f a.1).symm_apply_apply] at h4
  linarith [norm_le_norm_add_norm_sub (e.symm (f a.1 a.2)) a.2]

/-- A limit of homeomorphisms preserving the upper half plane preserves it. -/
theorem isUpperMap_of_tendsto {f : ℕ → ℂ ≃ₜ ℂ} {g : ℂ ≃ₜ ℂ} (hf : ∀ n, IsUpperMap (f n))
    (hlim : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) : IsUpperMap g := by
  have hc : ∀ z, g (conj z) = conj (g z) := fun z =>
    tendsto_nhds_unique (hlim _) (((continuous_conj.tendsto _).comp (hlim z)).congr fun n =>
      ((hf n).map_conj z).symm)
  have hreal : ∀ z, (g z).im = 0 → z.im = 0 := fun z hz => by
    rw [← conj_eq_iff_im] at hz ⊢
    exact g.injective ((hc z).trans hz)
  have hpos : ∀ z : ℂ, 0 < z.im → 0 < (g z).im := fun z hz =>
    (ge_of_tendsto' ((continuous_im.tendsto _).comp (hlim z)) fun n =>
      (((hf n).im_pos_iff z).2 hz).le).lt_of_ne fun h => hz.ne' (hreal z h.symm)
  refine ⟨hc, fun z => ⟨fun hz => ?_, hpos z⟩⟩
  rcases lt_trichotomy z.im 0 with h | h | h
  · have := hpos (conj z) (by simpa using h)
    rw [hc, conj_im] at this
    linarith
  · have h1 := hc z
    rw [conj_eq_iff_im.2 h] at h1
    rw [conj_eq_iff_im.1 h1.symm] at hz
    exact absurd hz (lt_irrefl _)
  · exact h

/-- **Convergence on the closed disc.** Quasiconformal maps preserving the upper half plane that
converge pointwise do so uniformly on the closed disc. -/
theorem tendstoUniformlyOn_discMap_of_isNormalisedQC (hk0 : 0 ≤ k) (hk1 : k < 1)
    {f : ℕ → ℂ ≃ₜ ℂ} {g : ℂ ≃ₜ ℂ} (hf : ∀ n, IsNormalisedQC k (f n)) (hg : IsUpperMap g)
    (hlim : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    TendstoUniformlyOn (fun n => discMap (f n)) (discMap g) atTop (closedBall 0 1) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall 0 1),
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have h1 := (tendsto_discMap (l := atTop) (f := fun n => f n) (fun w => (hg.im_nonneg_iff w).2)
    (fun w => tendsto_prod_of_isNormalisedQC hk0 hk1 hf (hlim w))
    (tendsto_cobounded_of_isNormalisedQC hk0 hk1 hf) hz).mono_left
    (Filter.prod_mono le_rfl (nhdsWithin_le_nhds (s := closedBall 0 1)))
  have h2 : Tendsto (fun a : ℕ × ℂ => discMap g a.2) (atTop ×ˢ 𝓝[closedBall 0 1] z)
      (𝓝 (discMap g z)) := (hg.continuousOn_discMap z hz).tendsto.comp tendsto_snd
  exact (h2.prodMk_nhds h1).mono_right (nhds_le_uniformity _)

/-! ### Compactness and continuity -/

/-- **Compactness.** Solutions for coefficients of length at most `k < 1` have a subsequence that
converges uniformly on the closed disc, with the inverses, to a homeomorphism. -/
theorem exists_subseq_isDiscSolution (hk0 : 0 ≤ k) (hk1 : k < 1) {μ : ℕ → ℂ → ℂ} {h : ℕ → ℂ ≃ₜ ℂ}
    (hh : ∀ n, IsDiscSolution (μ n) (h n)) (hk : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖μ n z‖ ≤ k) :
    ∃ (σ : ℕ → ℕ) (g : ℂ ≃ₜ ℂ), StrictMono σ ∧ IsUpperMap g ∧ g 0 = 0 ∧ g 1 = 1 ∧
      TendstoUniformlyOn (fun n => discMap (h (σ n))) (discMap g) atTop (closedBall 0 1) ∧
      TendstoUniformlyOn (fun n => discMap (h (σ n)).symm) (discMap g.symm) atTop
        (closedBall 0 1) := by
  have hqc := fun n => (hh n).isNormalisedQC hk1 (hk n)
  obtain ⟨g, σ, hσ, hg, hlim⟩ := IsNormalisedQC.exists_subseq hk0 hk1 hqc
  have hu : IsUpperMap g :=
    isUpperMap_of_tendsto (fun n => (hh (σ n)).toIsUpperMap) fun z => (hlim z).1
  exact ⟨σ, g, hσ, hu, hg.map_zero, hg.map_one,
    tendstoUniformlyOn_discMap_of_isNormalisedQC hk0 hk1 (fun n => hqc _) hu fun z => (hlim z).1,
    tendstoUniformlyOn_discMap_of_isNormalisedQC hk0 hk1 (fun n => (hqc _).symm hk0 hk1) hu.symm
      fun z => (hlim z).2⟩

/-- **Continuity.** If the coefficients converge at every point of the disc the solutions do so
uniformly on the closed disc, with the inverses. -/
theorem tendstoUniformlyOn_isDiscSolution (hk0 : 0 ≤ k) (hk1 : k < 1) {μ : ℕ → ℂ → ℂ}
    {h : ℕ → ℂ ≃ₜ ℂ} {ν : ℂ → ℂ} {g : ℂ ≃ₜ ℂ} (hh : ∀ n, IsDiscSolution (μ n) (h n))
    (hk : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖μ n z‖ ≤ k) (hg : IsDiscSolution ν g)
    (hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n => μ n z) atTop (𝓝 (ν z))) :
    TendstoUniformlyOn (fun n => discMap (h n)) (discMap g) atTop (closedBall 0 1) ∧
      TendstoUniformlyOn (fun n => discMap (h n).symm) (discMap g.symm) atTop
        (closedBall 0 1) := by
  have hqc := fun n => (hh n).isNormalisedQC hk1 (hk n)
  have hν : ∀ z ∈ ball (0 : ℂ) 1, ‖ν z‖ ≤ k := fun z hz =>
    le_of_tendsto' (hlim z hz).norm fun n => hk n z hz
  have h1 : ∀ w : ℂ, 0 < w.im → Tendsto (fun n => upperCoefficient (μ n) w) atTop
      (𝓝 (upperCoefficient ν w)) := fun w hw =>
    ((hlim _ (invCayley_mem_ball hw)).mul_const _).div_const _
  have h2 : ∀ w ∈ offLine, Tendsto (fun n => symmetricExtension (upperCoefficient (μ n)) w) atTop
      (𝓝 (symmetricExtension (upperCoefficient ν) w)) := fun w hw => by
    rcases (show w.im ≠ 0 from hw).lt_or_gt with h | h
    · simp only [symmetricExtension, h.not_gt, if_false]
      exact (continuous_conj.tendsto _).comp (h1 _ (by simpa using h))
    · simpa only [symmetricExtension, h, if_true] using h1 w h
  have h3 := tendsto_of_coefficients_ae hk0 hk1 (fun n => (hh n).aestronglyMeasurable)
    (fun n => ae_mem_offLine.mono fun w hw => IsDiscSolution.norm_coefficient_le (hk n) hw)
    (ae_mem_offLine.mono h2) (fun n => (hh n).map_zero) (fun n => (hh n).map_one)
    (fun n => (hh n).hasWeakWirtinger hk1 (hk n)) hg.map_zero hg.map_one
    (hg.hasWeakWirtinger hk1 hν)
  exact ⟨tendstoUniformlyOn_discMap_of_isNormalisedQC hk0 hk1 hqc hg.toIsUpperMap
      fun z => (h3 z).1,
    tendstoUniformlyOn_discMap_of_isNormalisedQC hk0 hk1 (fun n => (hqc n).symm hk0 hk1)
      hg.toIsUpperMap.symm fun z => (h3 z).2⟩

end FurtherProofs.BorderedCells
