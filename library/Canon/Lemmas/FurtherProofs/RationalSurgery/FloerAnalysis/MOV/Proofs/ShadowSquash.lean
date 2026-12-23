/-
Squeezes of the plane about a shadow and about a disc, and the change of heights of a chart.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Kirby.BandFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Coordinate changes for the chart of an arc

The plane is squeezed into any open set about the shadow `[-1, 1]` by a map which is the identity
near the shadow, and into a round disc by a radial map which is the identity on a smaller disc.
The height of a half plane over the shadow is read as the second coordinate of the chord model by
an increasing function which is a translation on the cap and is affine of slope `1 / c` near the
surface.

## Main results

* `FloerAnalysis.MOV.exists_shadowSquash`: the squeeze about the shadow.
* `FloerAnalysis.MOV.exists_radialSquash`: the squeeze into a disc.
* `FloerAnalysis.MOV.exists_chartHeight`: the change of heights.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

/-- The plane is squeezed into an open set about the shadow by an injective local diffeomorphism
which is the identity near the shadow. -/
theorem exists_shadowSquash {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    (hseg : ∀ x ∈ Icc (-1 : ℝ) 1, !₂[x, 0] ∈ V) :
    ∃ (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (ε : ℝ), 0 < ε ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ κ ∧ Injective κ ∧ range κ ⊆ V ∧
      ∀ v, |v 0| < 1 + ε → |v 1| < ε → κ v = v := by
  have hK : IsCompact ((fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))) '' Icc (-1) 1) :=
    isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open hV (image_subset_iff.2 hseg)
  have hε : 0 < δ / 5 := by positivity
  obtain ⟨f, hf, hf', hfid, hfb, -⟩ :=
    Kirby.exists_clampMap (show 0 ≤ 1 + δ / 5 by linarith) hε
  obtain ⟨h, hh, hh', hhid, hhb, -⟩ := Kirby.exists_clampMap hε.le hε
  set κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => !₂[f (v 0), h (v 1)]
  have hκ : ContDiff ℝ ∞ κ := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [κ]
    exacts [hf.comp (contDiff_piLp_apply 2), hh.comp (contDiff_piLp_apply 2)]
  refine ⟨κ, δ / 5, hε, fun v => ?_, fun v w e => ?_, ?_, fun v h0 h1 => ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => hκ.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    have hd : ∀ (i : Fin 2) {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ →
        (fun p => κ p i) = (fun p : EuclideanSpace ℝ (Fin 2) => φ (p i)) →
        ∀ w, fderiv ℝ κ v w i = deriv φ (v i) * w i := fun i φ hφ e w => by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp v
        (hκ.differentiable (by simp) v).hasFDerivAt
      have h2 := ((hφ.differentiable (by simp) (v i)).hasDerivAt).comp_hasFDerivAt v
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      have := h1.unique (h2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq e))
      simpa using DFunLike.congr_fun this w
    have hi : Injective (fderiv ℝ κ v) := (injective_iff_map_eq_zero _).2 fun w hw => by
      have h0 := hd 0 hf (by ext p; simp [κ]) w
      have h1 := hd 1 hh (by ext p; simp [κ]) w
      rw [hw] at h0 h1
      ext i
      fin_cases i
      · simpa [(hf' (v 0)).ne'] using h0.symm
      · simpa [(hh' (v 1)).ne'] using h1.symm
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ κ v).toLinearMap)).1 hi⟩
  · ext i
    fin_cases i
    · exact (strictMono_of_deriv_pos hf').injective (by simpa [κ] using congrArg (· 0) e)
    · exact (strictMono_of_deriv_pos hh').injective (by simpa [κ] using congrArg (· 1) e)
  · rintro _ ⟨v, rfl⟩
    obtain ⟨a₀, b₀⟩ := abs_lt.1 (hfb (v 0))
    obtain ⟨a₁, b₁⟩ := abs_lt.1 (hhb (v 1))
    refine hδV (Metric.mem_thickening_iff.2 ⟨!₂[max (-1) (min 1 (f (v 0))), 0],
      mem_image_of_mem _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩)
    have hx : |f (v 0) - max (-1) (min 1 (f (v 0)))| ≤ 2 * (δ / 5) := by
      rcases max_cases (-1 : ℝ) (min 1 (f (v 0))) with ⟨e, i⟩ | ⟨e, i⟩ <;>
        rcases min_cases (1 : ℝ) (f (v 0)) with ⟨e', i'⟩ | ⟨e', i'⟩ <;>
        rw [abs_le] <;> constructor <;> linarith
    obtain ⟨hx0, hx1⟩ := abs_le.1 hx
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_two]
    simp only [κ, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_le_sq.2 (hx.trans (le_abs_self _)),
      show (h (v 1) - 0) ^ 2 ≤ (2 * (δ / 5)) ^ 2 from sq_le_sq' (by linarith) (by linarith)]
  · ext i
    fin_cases i
    · simp [κ, hfid _ h0.le]
    · simp [κ, hhid _ h1.le]

/-- The plane is squeezed into a disc by a radial injective immersion which is the identity on a
smaller disc. -/
theorem exists_radialSquash {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ Q : ℂ → ℂ, ContDiff ℝ ∞ Q ∧ Injective Q ∧ (∀ z, Injective (fderiv ℝ Q z)) ∧
      (∀ z, ‖z‖ ≤ a → Q z = z) ∧ (∀ z, ‖Q z‖ < b) ∧
      ∀ z, ∃ k : ℝ, 0 < k ∧ Q z = k • z := by
  obtain ⟨f, hf, hf', hfid, hfb, -⟩ := Kirby.exists_clampMap ha.le (sub_pos.2 hab)
  have hf0 : f 0 = 0 := hfid 0 (by simpa using ha.le)
  have hm : StrictMono f := strictMono_of_deriv_pos hf'
  have hpos : ∀ r, 0 < r → 0 < f r := fun r hr => hf0 ▸ hm hr
  set Q : ℂ → ℂ := fun z => (f ‖z‖ / ‖z‖) • z
  have hQid : ∀ z, ‖z‖ ≤ a → Q z = z := fun z hz => by
    rcases eq_or_ne z 0 with rfl | h
    · simp [Q]
    · simp [Q, hfid ‖z‖ (by rwa [abs_norm]), norm_ne_zero_iff.2 h]
  have hQn : ∀ z, ‖Q z‖ = f ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | h
    · simp [Q, hf0]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hpos _ (norm_pos_iff.2 h))
        (norm_pos_iff.2 h)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]
  have hk : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ (fun y : ℂ => f ‖y‖ / ‖y‖) z := fun z hz =>
    (hf.contDiffAt.comp z (contDiffAt_id.norm ℝ hz)).div (contDiffAt_id.norm ℝ hz)
      (norm_ne_zero_iff.2 hz)
  have hev : ∀ z : ℂ, ‖z‖ < a → Q =ᶠ[𝓝 z] id := fun z hz => by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz] with y hy
    exact hQid y hy.le
  have hQ : ContDiff ℝ ∞ Q := contDiff_iff_contDiffAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · exact contDiffAt_id.congr_of_eventuallyEq (hev 0 (by simpa using ha))
    · exact (hk z hz).smul contDiffAt_id
  refine ⟨Q, hQ, fun z w e => ?_, fun z => (injective_iff_map_eq_zero _).2 fun v hv => ?_, hQid,
    fun z => ?_, fun z => ?_⟩
  · have hn : ‖z‖ = ‖w‖ := hm.injective (by rw [← hQn, e, hQn])
    rcases eq_or_ne z 0 with rfl | hz
    · exact (norm_eq_zero.1 (hn ▸ norm_zero)).symm
    · have hc : f ‖z‖ / ‖z‖ ≠ 0 :=
        (div_pos (hpos _ (norm_pos_iff.2 hz)) (norm_pos_iff.2 hz)).ne'
      simp only [Q, ← hn] at e
      exact smul_right_injective ℂ hc e
  · rcases eq_or_ne z 0 with rfl | hz
    · rw [(hev 0 (by simpa using ha)).fderiv_eq, fderiv_id] at hv
      simpa using hv
    · set r := ‖z‖
      have hr : 0 < r := norm_pos_iff.2 hz
      set k := f r / r
      have hk0 : k ≠ 0 := (div_pos (hpos _ hr) hr).ne'
      have hd : fderiv ℝ Q z v = k • v + fderiv ℝ (fun y : ℂ => f ‖y‖ / ‖y‖) z v • z := by
        have := ((hk z hz).differentiableAt (by simp)).hasFDerivAt.fun_smul (hasFDerivAt_id z)
        rw [show Q = fun y => (f ‖y‖ / ‖y‖) • id y from rfl, this.fderiv]
        rfl
      -- the kernel lies on the ray
      set l := -(fderiv ℝ (fun y : ℂ => f ‖y‖ / ‖y‖) z v / k)
      have hvz : v = l • z := by
        rw [hd] at hv
        apply smul_right_injective ℂ hk0
        show k • v = k • l • z
        rw [smul_smul, show k * l = -(fderiv ℝ (fun y : ℂ => f ‖y‖ / ‖y‖) z v) by
          simp only [l]; field_simp, neg_smul]
        exact eq_neg_of_add_eq_zero_left hv
      -- the derivative along the ray
      have hray : fderiv ℝ Q z z = deriv f r • z := by
        have h1 : HasDerivAt (fun t : ℝ => Q ((1 + t) • z)) (fderiv ℝ Q z z) 0 :=
          (hQ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0
            (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const z) (by simp)
        have h2 : HasDerivAt (fun t : ℝ => (f ((1 + t) * r) / r) • z) (deriv f r • z) 0 := by
          have := ((((hf.differentiable (by simp) r).hasDerivAt).comp_of_eq 0
            (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const r) (by simp)).div_const r).smul_const z
          simpa [hr.ne'] using this
        refine h1.unique (h2.congr_of_eventuallyEq ?_)
        filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
        have ht' : 0 < 1 + t := by linarith [show (-1 : ℝ) < t from ht]
        simp only [Q, norm_smul, Real.norm_eq_abs, abs_of_pos ht', smul_smul]
        congr 1
        simp only [r]
        field_simp
      rw [hvz, map_smul, hray, smul_smul] at hv
      rcases mul_eq_zero.1 ((smul_eq_zero.1 hv).resolve_right hz) with h0 | h0
      · simp [hvz, h0]
      · exact absurd h0 (hf' r).ne'
  · rw [hQn]
    linarith [le_abs_self (f ‖z‖), hfb ‖z‖]
  · rcases le_or_gt ‖z‖ a with hz | hz
    · exact ⟨1, one_pos, by rw [one_smul]; exact hQid z hz⟩
    · exact ⟨f ‖z‖ / ‖z‖, div_pos (hpos _ (ha.trans hz)) (ha.trans hz), rfl⟩

/-- Heights over the shadow are read in the chord model by an increasing function which is a
translation on the cap and is affine of slope `1 / c` near the surface. -/
theorem exists_chartHeight {s c : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4) (hc : 0 < c) :
    ∃ (φ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ ContDiff ℝ ∞ φ ∧ (∀ z, 0 < deriv φ z) ∧
      (∀ z ∈ Icc (-8 : ℝ) (-4), φ z = z + 4) ∧ ∀ z ∈ Icc (-δ) c, φ z = s + z / c := by
  obtain ⟨h₁, hh₁, hh₁', hid₁, hb₁, -⟩ :=
    Kirby.exists_clampMap (show (0 : ℝ) ≤ 2 by norm_num) (show 0 < s / 4 by positivity)
  obtain ⟨h₂, hh₂, hh₂', hid₂, hb₂, -⟩ :=
    Kirby.exists_clampMap (show (0 : ℝ) ≤ 1 by norm_num) (show 0 < s / 4 by positivity)
  set f₁ : ℝ → ℝ := fun z => h₁ (z + 6) - 2
  set f₂ : ℝ → ℝ := fun z => h₂ (s / 4 + z / c - 1) + (1 + 3 / 4 * s)
  set β : ℝ → ℝ := fun z => Real.smoothTransition ((z + 3) / 2)
  have hf₁ : ContDiff ℝ ∞ f₁ := (hh₁.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hf₂ : ContDiff ℝ ∞ f₂ := (hh₂.comp ((contDiff_const.add (contDiff_id.div_const c)).sub
    contDiff_const)).add contDiff_const
  have hβ : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hlt : ∀ z, f₁ z < f₂ z := fun z => by
    simp only [f₁, f₂]
    linarith [(abs_lt.1 (hb₁ (z + 6))).2, (abs_lt.1 (hb₂ (s / 4 + z / c - 1))).1]
  set φ : ℝ → ℝ := fun z => f₁ z + β z * (f₂ z - f₁ z)
  refine ⟨φ, min (c * s / 4) 1, lt_min (by positivity) one_pos, min_le_right _ _,
    hf₁.add (hβ.mul (hf₂.sub hf₁)), fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have d₁ : HasDerivAt f₁ (deriv h₁ (z + 6)) z :=
      (((hh₁.differentiable (by simp) _).hasDerivAt).comp_add_const z 6).sub_const 2
    have d₂ : HasDerivAt f₂ (deriv h₂ (s / 4 + z / c - 1) * (1 / c)) z :=
      (((hh₂.differentiable (by simp) _).hasDerivAt).comp z
        ((((hasDerivAt_id z).div_const c).const_add (s / 4)).sub_const 1)).add_const _
    have dβ := (hβ.differentiable (by simp) z).hasDerivAt
    have hβ' : 0 ≤ deriv β z := ((Real.smoothTransition.monotone.comp
      fun a b h => by linarith) : Monotone β).deriv_nonneg
    have hd : HasDerivAt φ _ z := d₁.add (dβ.mul (d₂.sub d₁))
    rw [hd.deriv]
    have hb0 : 0 ≤ β z := Real.smoothTransition.nonneg _
    have hb1 : β z ≤ 1 := Real.smoothTransition.le_one _
    have e₁ := hh₁' (z + 6)
    have e₂ : 0 < deriv h₂ (s / 4 + z / c - 1) * (1 / c) :=
      mul_pos (hh₂' _) (one_div_pos.2 hc)
    rcases hb1.lt_or_eq with hb | hb <;>
      nlinarith [mul_nonneg hβ' (sub_nonneg.2 (hlt z).le), mul_nonneg hb0 e₂.le]
  · simp only [φ, β, Real.smoothTransition.zero_of_nonpos (show (z + 3) / 2 ≤ 0 by linarith [hz.2]),
      zero_mul, add_zero, f₁]
    rw [hid₁ _ (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
    ring
  · have hd : -(s / 4) ≤ z / c := by
      rw [le_div_iff₀ hc]
      linarith [hz.1, min_le_left (c * s / 4) 1]
    have hu : z / c ≤ 1 := (div_le_one hc).2 hz.2
    simp only [φ, β, Real.smoothTransition.one_of_one_le (show 1 ≤ (z + 3) / 2 by
      linarith [hz.1, min_le_right (c * s / 4) 1]), one_mul, add_sub_cancel, f₂]
    rw [hid₂ _ (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
