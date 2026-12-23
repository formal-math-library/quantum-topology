/-
Conical points of a proper invariant closed subset of the Riemann sphere form a null set.
-/
import Canon.Lemmas.Hyperbolic.SphereAction
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Conical points are negligible

A point `z` is conical for a group `Γ ≤ SL(2, ℂ)` when there are arbitrarily small `r > 0` and
elements `γ ∈ Γ` for which the composite of `w ↦ z + r * w` with `γ` stays in a bounded part of
`SL(2, ℂ)`.  At such a point a closed invariant set other than the whole sphere leaves a hole of
size comparable with `r`, so it has no Lebesgue density point there.

## Main results

* `Kleinian.not_tendsto_density_of_isConical`: a conical point is no density point of a closed
  invariant proper subset of the sphere.
* `Kleinian.volume_conical_eq_zero`: the conical points of such a set form a null set.
-/

open Filter Topology MeasureTheory Metric Set
open scoped MatrixGroups ENNReal

noncomputable section

namespace Kleinian

/-- The matrix of the affine map `w ↦ z + r * w`, normalised to determinant one. -/
def rescale (z : ℂ) (r : ℝ) (hr : 0 < r) : SL(2, ℂ) :=
  ⟨!![(Real.sqrt r : ℂ), z / Real.sqrt r; 0, (Real.sqrt r : ℂ)⁻¹], by
    have : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
    simp [Matrix.det_fin_two_of, this]⟩

/-- The matrix `rescale z r` moves `w` to `z + r * w`. -/
theorem rescale_smul (z : ℂ) (r : ℝ) (hr : 0 < r) (w : ℂ) :
    Matrix.SpecialLinearGroup.toGL (rescale z r hr) • (w : OnePoint ℂ) =
      ((z + r * w : ℂ) : OnePoint ℂ) := by
  have hs : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have hsq : (Real.sqrt r : ℂ) ^ 2 = r := by exact_mod_cast Real.sq_sqrt hr.le
  have hentry : ∀ i j, (Matrix.SpecialLinearGroup.toGL (rescale z r hr)) i j =
      !![(Real.sqrt r : ℂ), z / Real.sqrt r; 0, (Real.sqrt r : ℂ)⁻¹] i j := fun _ _ => rfl
  rw [OnePoint.gl_smul_coe_eq_ite]
  simp [hentry, hs]
  rw [← hsq]
  field_simp
  ring

/-- `z` is conical for `Γ` with constant `C`: at arbitrarily small scales some element of `Γ`
brings the rescaling at `z` to a matrix with entries bounded by `C`. -/
def IsConicalWith (Γ : Subgroup SL(2, ℂ)) (C : ℝ) (z : ℂ) : Prop :=
  ∀ ε > 0, ∃ r, ∃ hr : 0 < r, r < ε ∧ ∃ γ ∈ Γ, ∀ i j, ‖(γ * rescale z r hr) i j‖ ≤ C

/-- `z` is conical for `Γ`: it is so with some constant. -/
def IsConical (Γ : Subgroup SL(2, ℂ)) (z : ℂ) : Prop :=
  ∃ C, IsConicalWith Γ C z

/-- A sequence of matrices of determinant one with bounded entries has a convergent subsequence. -/
theorem exists_tendsto_subseq_of_bounded {M : ℕ → SL(2, ℂ)} {C : ℝ}
    (h : ∀ n i j, ‖M n i j‖ ≤ C) :
    ∃ (L : SL(2, ℂ)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (M ∘ φ) atTop (𝓝 L) := by
  let K : Set (Fin 2 → Fin 2 → ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => closedBall (0 : ℂ) C
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem : ∀ n, (fun i j => M n i j : Fin 2 → Fin 2 → ℂ) ∈ K := fun n i _ j _ => by
    simpa using h n i j
  obtain ⟨L, -, φ, hφ, hL⟩ := hK.tendsto_subseq hmem
  have hcont : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det := continuous_id.matrix_det
  have hdet : (Matrix.of L).det = 1 := by
    refine tendsto_nhds_unique ((hcont.tendsto L).comp hL) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    exact ((M (φ n)).det_coe).symm
  exact ⟨⟨Matrix.of L, hdet⟩, φ, hφ, tendsto_subtype_rng.2 hL⟩

variable {Γ : Subgroup SL(2, ℂ)} {Λ : Set (OnePoint ℂ)}

/-- A conical point is no Lebesgue density point of a closed invariant set, unless the set is the
whole sphere. -/
theorem not_tendsto_density_of_isConical (hΛ : IsClosed Λ)
    (hinv : ∀ γ ∈ Γ, ∀ x ∈ Λ, Matrix.SpecialLinearGroup.toGL γ • x ∈ Λ) (hne : Λ ≠ univ)
    {z : ℂ} (hz : IsConical Γ z) :
    ¬ Tendsto (fun r => volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' Λ ∩ closedBall z r) /
      volume (closedBall z r)) (𝓝[>] 0) (𝓝 1) := by
  intro hdens
  obtain ⟨C, hC⟩ := hz
  choose r hr hrε γ hγ hbound using fun n : ℕ => hC (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨L, φ, hφ, hL⟩ := exists_tendsto_subseq_of_bounded (M := fun n => γ n * rescale z _ (hr n))
    hbound
  have hr0 : Tendsto (fun n => r (φ n)) atTop (𝓝 0) :=
    (squeeze_zero (fun n => (hr n).le) (fun n => (hrε n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  set s : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' Λ with hs_def
  have hs : MeasurableSet s := (hΛ.preimage OnePoint.continuous_coe).measurableSet
  -- points of a ball that eventually leave the set fill a null set
  have hnull : ∀ R : ℝ, 0 < R →
      volume {w ∈ closedBall (0 : ℂ) R | ∀ᶠ n in atTop, z + r (φ n) * w ∉ s} = 0 := by
    intro R hR
    set W : ℕ → Set ℂ := fun n => {w ∈ closedBall (0 : ℂ) R | z + r (φ n) * w ∉ s} with hW
    have hWvol : Tendsto (fun n => volume (W n)) atTop (𝓝 0) := by
      have hscale : ∀ n, volume (W n) =
          (ENNReal.ofReal (R ^ 2) * volume (closedBall (0 : ℂ) 1)) *
            (1 - volume (s ∩ closedBall z (r (φ n) * R)) /
              volume (closedBall z (r (φ n) * R))) := by
        intro n
        set t := r (φ n) with ht_def
        have ht : 0 < t := hr _
        have hpre : W n = (fun w : ℂ => t • w) ⁻¹'
            ((fun w : ℂ => z + w) ⁻¹' (closedBall z (t * R) \ s)) := by
          ext w
          simp only [hW, mem_ofPred_eq, Set.mem_preimage, Set.mem_sdiff, mem_closedBall,
            dist_eq_norm, sub_zero, add_sub_cancel_left, Complex.real_smul, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_le_mul_iff_right₀ ht]
          rfl
        have hb0 : volume (closedBall z (t * R)) ≠ 0 :=
          (measure_closedBall_pos volume z (mul_pos ht hR)).ne'
        have hbt : volume (closedBall z (t * R)) ≠ ⊤ := measure_closedBall_lt_top.ne
        rw [hpre, Measure.addHaar_preimage_smul volume ht.ne', measure_preimage_add,
          ← sdiff_inter_self_eq_sdiff, measure_sdiff inter_subset_right
            (hs.inter measurableSet_closedBall).nullMeasurableSet
            (measure_ne_top_of_subset inter_subset_right hbt),
          ← ENNReal.div_self hb0 hbt, ← ENNReal.sub_div fun _ _ => hb0]
        rw [Measure.addHaar_closedBall' volume z (mul_pos ht hR).le, Complex.finrank_real_complex,
          abs_inv, abs_of_pos (pow_pos ht 2)]
        set A := volume (closedBall (0 : ℂ) 1) with hA
        set X := volume (s ∩ closedBall z (t * R))
        have hA0 : A ≠ 0 := (measure_closedBall_pos volume _ one_pos).ne'
        have hAt : A ≠ ⊤ := measure_closedBall_lt_top.ne
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg t), ENNReal.ofReal_inv_of_pos (pow_pos ht 2),
          mul_assoc (ENNReal.ofReal (t ^ 2)), ← mul_div_assoc, mul_comm (ENNReal.ofReal (R ^ 2) * A)
            (ENNReal.ofReal (t ^ 2) * _ - X), ENNReal.mul_div_mul_right _ _ (by simp [hA0, hR.ne'])
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt), div_eq_mul_inv, mul_comm]
      have h1 : Tendsto (fun n => r (φ n) * R) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨by simpa using hr0.mul_const R,
          Eventually.of_forall fun n => mul_pos (hr _) hR⟩
      have h2 : Tendsto (fun n => 1 - volume (s ∩ closedBall z (r (φ n) * R)) /
          volume (closedBall z (r (φ n) * R))) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.sub tendsto_const_nhds (hdens.comp h1) (Or.inl ENNReal.one_ne_top)
      simp only [hscale]
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        measure_closedBall_lt_top.ne))
    have hunion : {w ∈ closedBall (0 : ℂ) R | ∀ᶠ n in atTop, z + r (φ n) * w ∉ s} ⊆
        ⋃ N, ⋂ n ∈ Ici N, W n := by
      rintro w ⟨hw, hev⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ⟨hw, hN n hn⟩⟩
    refine measure_mono_null hunion (measure_iUnion_null fun N => nonpos_iff_eq_zero.1 ?_)
    exact ge_of_tendsto hWvol (eventually_atTop.2
      ⟨N, fun n hn => measure_mono (biInter_subset_of_mem hn)⟩)
  -- the limiting transformation sends every point of the plane into the set
  have hclosed : IsClosed {x : OnePoint ℂ | Matrix.SpecialLinearGroup.toGL L • x ∈ Λ} :=
    hΛ.preimage (OnePoint.continuous_gl_smul _)
  have hplane : ∀ w : ℂ, Matrix.SpecialLinearGroup.toGL L • (w : OnePoint ℂ) ∈ Λ := by
    by_contra hout
    push Not at hout
    obtain ⟨w₀, hw₀⟩ := hout
    set U : Set ℂ := {w | Matrix.SpecialLinearGroup.toGL L • (w : OnePoint ℂ) ∉ Λ} with hU
    have hUo : IsOpen U := (hclosed.preimage OnePoint.continuous_coe).isOpen_compl
    have hsub : U ∩ ball 0 (‖w₀‖ + 1) ⊆
        {w ∈ closedBall (0 : ℂ) (‖w₀‖ + 1) | ∀ᶠ n in atTop, z + r (φ n) * w ∉ s} := by
      rintro w ⟨hw, hwb⟩
      refine ⟨ball_subset_closedBall hwb, ?_⟩
      have ht := ((OnePoint.continuous_sl_smul_left (w : OnePoint ℂ)).tendsto L).comp hL
      filter_upwards [ht (hΛ.isOpen_compl.mem_nhds hw)] with n hn
      intro hmem
      refine hn ?_
      simp only [Function.comp_apply, map_mul, mul_smul, rescale_smul]
      exact hinv _ (hγ _) _ hmem
    have h0 := measure_mono_null hsub (hnull _ (by positivity))
    exact ((hUo.inter isOpen_ball).measure_pos volume ⟨w₀, hw₀, by simp⟩).ne' h0
  refine hne (eq_univ_of_forall fun x => ?_)
  have hall := (OnePoint.denseRange_coe (X := ℂ)).induction_on
    (p := fun y => Matrix.SpecialLinearGroup.toGL L • y ∈ Λ)
    ((Matrix.SpecialLinearGroup.toGL L)⁻¹ • x) hclosed hplane
  rwa [smul_inv_smul] at hall

/-- The conical points of a closed invariant proper subset of the sphere form a null set. -/
theorem volume_conical_eq_zero (hΛ : IsClosed Λ)
    (hinv : ∀ γ ∈ Γ, ∀ x ∈ Λ, Matrix.SpecialLinearGroup.toGL γ • x ∈ Λ) (hne : Λ ≠ univ) :
    volume {z : ℂ | (z : OnePoint ℂ) ∈ Λ ∧ IsConical Γ z} = 0 := by
  have hs : MeasurableSet (((↑) : ℂ → OnePoint ℂ) ⁻¹' Λ) :=
    (hΛ.preimage OnePoint.continuous_coe).measurableSet
  have h := Besicovitch.ae_tendsto_measure_inter_div volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' Λ)
  rw [ae_restrict_iff' hs, ae_iff] at h
  refine measure_mono_null (fun z hz => ?_) h
  simp only [mem_ofPred_eq, Classical.not_imp]
  exact ⟨hz.1, not_tendsto_density_of_isConical hΛ hinv hne hz.2⟩

end Kleinian
