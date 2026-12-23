/-
Rings in a piece of the plane as bands of a framed link.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.RoundBand
import Canon.Lemmas.FurtherNotions.KirbySlide.Piece
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze

/-!
# Rings as bands

A closed ring in a piece of the plane that is embedded in a manifold is a band there, with any given
increasing radii.

## Main result

* `FurtherNotions.RelativeHandlebody.exists_ringBand`: the band.
-/

open Set Function Metric Filter Topology Skein Skein.PlanarAnnuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open FurtherNotions.KirbySlide (IsPiece)

/-- The radii of a closed ring in an open set extend to radii of a band in this set. -/
theorem exists_radii {V : Set ℂ} (hV : IsOpen V) {c : ℂ} {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrd : ∀ t, 0 < deriv r t) (h0 : 0 < r (-1))
    (hrV : ∀ z, r (-1) ≤ ‖z - c‖ → ‖z - c‖ ≤ r 1 → z ∈ V) :
    ∃ r' : ℝ → ℝ, ContDiff ℝ ∞ r' ∧ (∀ t, 0 < deriv r' t) ∧ (∀ t, 0 < r' t) ∧
      (∀ x, roundBand c r' x ∈ V) ∧ ∀ t, |t| ≤ 1 → r' t = r t := by
  have hm : StrictMono r := strictMono_of_deriv_pos hrd
  let O : Set ℝ := {t | 0 < r t ∧ ∀ u : Circle, c + r t * u ∈ V}
  have hO : IsOpen O := by
    refine (isOpen_lt continuous_const hr.continuous).inter (isOpen_iff_eventually.2 fun t ht => ?_)
    have h1 : Continuous fun x : ℝ × Circle => (c + r x.1 * x.2 : ℂ) :=
      continuous_const.add ((Complex.continuous_ofReal.comp (hr.continuous.comp
        continuous_fst)).mul (continuous_subtype_val.comp continuous_snd))
    filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
      (P := fun t (u : Circle) => (c + r t * u : ℂ) ∈ V) fun u _ =>
        (hV.preimage h1).mem_nhds (ht u)] with t ht u using ht u (mem_univ u)
  have hI : Icc (-1) 1 ⊆ O := fun t ht => by
    have h1 := h0.trans_le (hm.monotone ht.1)
    refine ⟨h1, fun u => hrV _ ?_ ?_⟩ <;>
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h1.le]
    · exact hm.monotone ht.1
    · exact hm.monotone ht.2
  obtain ⟨δ, hδ, hδO⟩ := isCompact_Icc.exists_thickening_subset_open hO hI
  obtain ⟨b, hb, hbd, hbm, hbe⟩ := FieldTheoryResults.RTDefect.exists_squeeze (l := -1) (r := 1) (by norm_num)
    (half_pos hδ)
  let σ : ℝ → ℝ := fun t => 2 * b t - 1
  have hσ : ContDiff ℝ ∞ σ := (contDiff_const.mul hb).sub contDiff_const
  have hσO : ∀ t, σ t ∈ O := fun t => by
    obtain ⟨h1, h2⟩ := hbm t
    refine hδO (mem_thickening_iff.2 ⟨max (-1) (min 1 (σ t)), ⟨le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩)
    rw [Real.dist_eq, abs_lt]
    constructor <;> cases max_cases (-1) (min 1 (σ t)) <;> cases min_cases 1 (σ t) <;>
      simp only [σ] at * <;> linarith
  refine ⟨r ∘ σ, hr.comp hσ, fun t => ?_, fun t => (hσO t).1, fun x => ?_, fun t ht => ?_⟩
  · have h1 := ((hb.differentiable (by simp) t).hasDerivAt.const_mul 2).sub_const 1
    rw [((hr.differentiable (by simp) (σ t)).hasDerivAt.comp t h1).deriv]
    exact mul_pos (hrd _) (mul_pos two_pos (hbd t))
  · obtain ⟨s, t⟩ := x
    rw [roundBand_eq_add_mul_exp]
    exact (hσO t).2 _
  · have h1 : σ t = t := by
      simp only [σ]
      rw [hbe t (abs_le.1 ht)]
      ring
    rw [comp_apply, h1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [BoundarylessManifold I M]

/-- A ring in a piece of the plane is a band of the manifold. -/
theorem exists_ringBand {p : ℂ → M} {V : TopologicalSpace.Opens ℂ} {C : FramedLink I M}
    (hp : IsPiece p V C) {c : ℂ} {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hrd : ∀ t, 0 < deriv r t)
    (h0 : 0 < r (-1)) (hrV : ∀ z, r (-1) ≤ ‖z - c‖ → ‖z - c‖ ≤ r 1 → z ∈ V) :
    ∃ b : ℝ × ℝ → M, IsBandFamily I (fun _ : Fin 1 => b) ∧
      (∀ s t, |t| ≤ 1 → b (s, t) = p (c + r t * Circle.exp (2 * Real.pi * s))) ∧
      bandSet (fun _ : Fin 1 => b) = p '' {z | r (-1) ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r 1} := by
  obtain ⟨r', hr', hrd', hr0', hV', he⟩ := exists_radii V.isOpen hr hrd h0 hrV
  have hb : ∀ s t, |t| ≤ 1 →
      p (roundBand c r' (s, t)) = p (c + r t * Circle.exp (2 * Real.pi * s)) := fun s t ht => by
    rw [roundBand_eq_add_mul_exp, he t ht]
  refine ⟨p ∘ roundBand c r', ⟨fun _ x => ?_, fun _ s t => congrArg p (roundBand_add_one _ _ s t),
    fun _ s t _ => ?_, fun i j s t s' t' _ _ e => ⟨Subsingleton.elim i j,
      eq_of_roundBand_eq (strictMono_of_deriv_pos hrd').injective hr0'
        (hp.injOn (hV' _) (hV' _) e)⟩, fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩, hb, ?_⟩
  · exact (hp.contMDiffOn.contMDiffAt (V.isOpen.mem_nhds (hV' x))).comp x
      (contDiff_roundBand c hr').contMDiff.contMDiffAt
  · rw [mfderiv_comp (s, t) ((hp.contMDiffOn.contMDiffAt
      (V.isOpen.mem_nhds (hV' _))).mdifferentiableAt (by simp))
      ((contDiff_roundBand c hr').differentiable (by simp) _).mdifferentiableAt, mfderiv_eq_fderiv]
    exact (hp.injective_mfderiv _ (hV' _)).comp
      (injective_fderiv_roundBand c hr' (hr0' t).ne' (hrd' t).ne')
  · have hm : StrictMono r := strictMono_of_deriv_pos hrd
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      refine ⟨_, ?_, (hb s t ht).symm⟩
      rw [mem_ofPred_eq, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (h0.trans_le (hm.monotone h1)).le]
      exact ⟨hm.monotone h1, hm.monotone h2⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by norm_num) hr.continuous.continuousOn hz
      refine ⟨0, (z - c).arg / (2 * Real.pi), t, abs_le.2 ht, (hb _ t (abs_le.2 ht)).trans ?_⟩
      rw [e, mul_div_cancel₀ _ (by positivity), Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I,
        add_sub_cancel]

end FurtherNotions.RelativeHandlebody

end
