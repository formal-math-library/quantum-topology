/-
The inequality of Poincaré with a potential, and functions on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.EndGap

/-!
# The inequality of Poincaré with a potential

A function on a closed manifold is bounded, in `L²`, by its derivative and its product with a
function which is not zero on any component.  This is used for the slices of the ends of a manifold
with cylindrical ends: the inequality for all slices gives that for the ends.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_eLpNorm_le`: the inequality on closed manifolds.
* `FurtherProofs.InstantonKnot.MetricFrame.End.norm_gradient_slice_le`: derivatives along slices.
* `FurtherProofs.InstantonKnot.IsEndSystem.eLpNorm_le`: from the slices to the ends.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace MetricFrame.End

variable {T : MetricFrame I M (n + 1)} (e : T.End J) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
  {s : ℝ} (hs : 0 < e.sign * s)
include hf hs

/-- The slices of a smooth function on an end are smooth. -/
theorem contMDiff_comp_slice : ContMDiff J 𝓘(ℝ) ∞ fun y => f (e.map (s, y)) := fun y =>
  (hf _).comp y ((e.isIdentification.contMDiffAt ((e.mem_source_map (s, y)).2 hs)).comp y
    (contMDiffAt_const.prodMk contMDiffAt_id))

/-- The derivative along a slice is part of the derivative. -/
theorem norm_gradient_slice_le (y : e.Slice) :
    ‖(MetricBundle.trivial e.frame ℝ).gradient (fun y => f (e.map (s, y))) y‖ ≤
      ‖(MetricBundle.trivial T ℝ).gradient f (e.map (s, y))‖ := by
  have hp := (e.mem_source_map (s, y)).2 hs
  have hd : MDifferentiableAt I 𝓘(ℝ) f (e.map (s, y)) := hf.mdifferentiableAt (by simp)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    (le_add_of_nonneg_left (sq_nonneg _))
  rw [MetricBundle.gradient_apply, MetricBundle.gradient_apply, MetricBundle.deriv_trivial,
    MetricBundle.deriv_trivial, ← e.isIdentification.frameDeriv_comp hp i.succ hd]
  exact congrArg (‖·‖ ^ 2) (frameDeriv_cylinderFrame_succ
    (hd.comp _ ((e.isIdentification.contMDiffAt hp).mdifferentiableAt (by simp))) i).symm

end MetricFrame.End

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

private theorem le_of_le_mul_add {a b : ℝ≥0∞} {c δ : ℝ≥0} (ha : a ≠ ⊤) (h : a ≤ c * (b + δ * a))
    (hc : c * δ * 2 ≤ 1) : a ≤ (2 * c : ℝ≥0) * b := by
  have h1 : 2⁻¹ * a + 2⁻¹ * a ≤ c * b + 2⁻¹ * a := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    refine h.trans ?_
    rw [mul_add, ← mul_assoc]
    exact add_le_add le_rfl
      (mul_le_mul' (ENNReal.le_inv_iff_mul_le.2 (by exact_mod_cast hc)) le_rfl)
  calc a = 2 * (2⁻¹ * a) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (c * b) := mul_le_mul' le_rfl ((ENNReal.add_le_add_iff_right (by finiteness)).1 h1)
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]

/-- **The inequality of Poincaré with a potential** on closed manifolds.  The constant is the same
for all potentials whose roots are close to a given function which is not zero on any component. -/
theorem MetricFrame.exists_eLpNorm_le [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    (T : MetricFrame I M n) {ℓ : M → ℝ} (hℓ : Continuous ℓ)
    (h0 : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, ℓ x ≠ 0) :
    ∃ C : ℝ≥0, ∀ q : M → ℝ, AEStronglyMeasurable q T.volume → (∀ x, C * |q x - ℓ x| ≤ 1) →
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → eLpNorm f 2 T.volume ≤
        C * (eLpNorm ((MetricBundle.trivial T ℝ).gradient f) 2 T.volume +
          eLpNorm (fun x => q x * f x) 2 T.volume) := by
  set F := MetricBundle.trivial T ℝ
  have h1 := MetricBundle.isBoundedCutoff_of_hasCompactSupport T (θ := fun _ => 1) contMDiff_const
    (HasCompactSupport.of_compactSpace _)
  have hL : MemLp (fun x => ℓ x • ContinuousLinearMap.id ℝ ℝ) ∞ T.volume := by
    obtain ⟨b, hb⟩ := hℓ.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace ℓ)
    refine memLp_top_of_bound (hℓ.aestronglyMeasurable.smul_const _) b (ae_of_all _ fun x => ?_)
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact hb x
  set B := fieldMulL T.volume _ hL ∘L F.jetValue
  have hB (J : F.jets) : B J =ᵐ[T.volume] fun x => ℓ x * F.jetValue J x :=
    coeFn_fieldMulL hL (F.jetValue J)
  obtain ⟨C, hC⟩ := F.exists_norm_le h1 (HasCompactSupport.of_compactSpace _) B (fun J => by
    rw [MetricBundle.jetSmul_eq_self h1 (S := univ) (fun _ _ => Eventually.of_forall fun _ => rfl)
      (MetricBundle.mem_supportedJets.2 (ae_of_all _ fun x hx => absurd (mem_univ x) hx))]
    exact le_add_of_nonneg_right (norm_nonneg _)) fun J w hw hw0 hJ => by
      have h2 : (fun x => ℓ x * w x) = fun _ => 0 := by
        refine ((hℓ.mul (MetricBundle.isSmooth_trivial.1 hw.isSmooth).continuous).ae_eq_iff_eq
          T.volume continuous_const).1 ?_
        filter_upwards [(hB J).symm.trans (hJ ▸ Lp.coeFn_zero ℝ 2 T.volume), hw.fst_ae_eq]
          with x h3 h4
        exact (congrArg (ℓ x * ·) h4.symm).trans h3
      funext y
      obtain ⟨x, hx, hℓx⟩ := h0 _ (hw.isSmooth.isClopen_norm_sq_eq hw0 (‖w y‖ ^ 2)) ⟨y, rfl⟩
      have h3 : ‖w x‖ ^ 2 = ‖w y‖ ^ 2 := hx
      rw [(mul_eq_zero.1 (congrFun h2 x)).resolve_left hℓx, eq_comm] at h3
      simpa using h3
  have hC0 : C * (2 * C + 1)⁻¹ * 2 ≤ 1 := by
    rw [mul_right_comm, ← div_eq_mul_inv, mul_comm C]
    exact div_le_one_of_le₀ le_self_add zero_le
  refine ⟨2 * C + 1, fun q hq hqℓ f hf => ?_⟩
  have hs : F.IsSmooth f := MetricBundle.isSmooth_trivial.2 hf
  have hc := HasCompactSupport.of_compactSpace f
  obtain ⟨J, hJ⟩ := hs.exists_isJet hc
  refine (le_of_le_mul_add (c := C) (hs.memLp 2 hc).2.ne ?_ hC0).trans
    (mul_le_mul' (mod_cast le_self_add) le_rfl)
  have h2 : ‖F.jetValue J‖ₑ ≤ C * (‖F.jetGradient J‖ₑ + ‖B J‖ₑ) := by
    simp only [enorm_eq_nnnorm]
    exact_mod_cast hC J
  have h3 : B J =ᵐ[T.volume] fun x => q x * f x + (ℓ x - q x) * f x := by
    filter_upwards [hB J, hJ.fst_ae_eq] with x h3 h4
    rw [h3, ← add_mul, add_sub_cancel]
    exact congrArg _ h4
  rw [Lp.enorm_def, Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae h3] at h2
  rw [← eLpNorm_congr_ae hJ.fst_ae_eq, ← eLpNorm_congr_ae hJ.snd_ae_eq]
  refine h2.trans (mul_le_mul' le_rfl ?_)
  rw [add_assoc]
  refine add_le_add le_rfl ((eLpNorm_add_le (hq.mul hf.continuous.aestronglyMeasurable)
    ((hℓ.aestronglyMeasurable.sub hq).mul hf.continuous.aestronglyMeasurable) one_le_two).trans
      (add_le_add le_rfl ?_))
  rw [eLpNorm_congr_ae hJ.fst_ae_eq]
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
  rw [Pi.mul_apply, nnnorm_mul, Pi.sub_apply]
  refine mul_le_mul' ?_ le_rfl
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_sub_comm, NNReal.coe_inv]
  exact ((le_inv_mul_iff₀ (by positivity)).2 (hqℓ x)).trans_eq (mul_one _)

/-- Functions on the ends are compared slice by slice, in `L²`. -/
theorem IsEndSystem.eLpNorm_le [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [J.Boundaryless] {κ : Type*} [Countable κ] {τ : M → ℝ} {T : MetricFrame I M (n + 1)}
    {Φ : κ → T.End J} (h : IsEndSystem τ Φ) {t : ℝ} (ht : 0 ≤ t) {f g : M → ℝ}
    (hf : AEStronglyMeasurable f T.volume) (hg : AEStronglyMeasurable g T.volume) {C : ℝ≥0}
    (hle : ∀ k s, t < (Φ k).sign * s →
      eLpNorm (fun y => f ((Φ k).map (s, y))) 2 (Φ k).frame.volume ≤
        C * eLpNorm (fun y => g ((Φ k).map (s, y))) 2 (Φ k).frame.volume) :
    eLpNorm f 2 (T.volume.restrict {x | t < τ x}) ≤
      C * eLpNorm g 2 (T.volume.restrict {x | t < τ x}) := by
  have h1 (f : M → ℝ) : eLpNorm f 2 (T.volume.restrict {x | t < τ x}) ^ 2 =
      ∫⁻ x in {x | t < τ x}, ‖f x‖ₑ ^ 2 ∂T.volume := PropertyP.eLpNorm_pow_eq_lintegral f _ 2
  have h2 (k : κ) (f : (Φ k).Slice → ℝ) : eLpNorm f 2 (Φ k).frame.volume ^ 2 =
      ∫⁻ y, ‖f y‖ₑ ^ 2 ∂(Φ k).frame.volume := PropertyP.eLpNorm_pow_eq_lintegral f _ 2
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, h1, h1, ← ENNReal.coe_pow]
  refine h.setLIntegral_le ht (hf.enorm.pow_const 2) (hg.enorm.pow_const 2) fun k s hs => ?_
  rw [← h2, ← h2, ENNReal.coe_pow, ← mul_pow]
  exact pow_le_pow_left' (hle k s hs) 2

end FurtherProofs.InstantonKnot
