/-
One-forms flattened near the rims of the discs across a flow.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Circle
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Flattened
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.Proofs.Arc

/-!
# Flattening near the rims

Let the differential of a one-form vanish on the field of a flow with discs, and let every orbit
come to the inside of a disc in both directions of time.  Then the one-form can be changed a little
such that it is closed near the rims of the discs.

## Main results

* `FurtherProofs.TautFoliation.exists_isFlattened`
-/

open Canon Canon.MorseDynamics Complex Filter Set Topology
open FurtherProofs.TautFoliation.RimField
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : ℕ} {D : FlowDiscs M N} {i j : Fin N}

namespace RimField.FlowDiscs

/-- An orbit that comes to the inside of a disc comes to a first one. -/
theorem exists_first_openDisc {x : M} (hx : ∀ k, x ∉ D.openDisc k) {t : ℝ} (ht : 0 ≤ t)
    (h : D.flow t x ∈ D.openDisc j) : ∃ T > 0, (∃ k, D.flow T x ∈ D.openDisc k) ∧
      ∀ u ∈ Ico 0 T, ∀ k, D.flow u x ∉ D.openDisc k := by
  set S : Set ℝ := {u | 0 ≤ u ∧ ∃ k, D.flow u x ∈ D.openDisc k}
  have hS : BddBelow S := ⟨0, fun u hu => hu.1⟩
  obtain ⟨T, ⟨hT, k, hk⟩, hTc⟩ := exists_lt_of_csInf_lt (s := S) ⟨t, ht, j, h⟩
    (lt_add_of_pos_right _ D.halfHeight_pos)
  refine ⟨T, hT.lt_of_ne ?_, ⟨k, hk⟩, fun u hu l hl => ?_⟩
  · rintro rfl
    rw [D.isFlow.map_zero] at hk
    exact hx k hk
  · have h1 := csInf_le hS ⟨hu.1, l, hl⟩
    refine flow_notMem_disc (openDisc_subset hl) (u := T - u) (by linarith [hu.2]) (by
      rw [abs_of_pos] <;> linarith [hu.2]) k ?_
    rw [← D.isFlow.map_add, sub_add_cancel]
    exact openDisc_subset hk

/-- An orbit needs some time from the plane of one disc to another disc. -/
theorem two_mul_halfHeight_lt {z : ℂ} (hz : ‖z‖ ≤ 2) {t : ℝ} (ht : t ≠ 0)
    (h : D.flow t (D.planePoint i z) ∈ D.openDisc j) : 2 * D.halfHeight < |t| := by
  by_contra! hle
  have h1 : |t / 2| ≤ D.halfHeight := by
    rw [abs_div, abs_two]
    linarith
  have hz' : z.re ^ 2 + z.im ^ 2 ≤ 4 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    linarith
  have h2 := D.chart_planePoint (i := i) hz
  obtain ⟨h3, h4⟩ := chart_flow (D.planePoint_mem_source (i := i) hz) (by simpa [h2] using hz')
    (by simp [h2, D.halfHeight_pos.le]) (u := t / 2) (by simpa [h2] using h1)
  obtain ⟨h5, h6⟩ := chart_flow h.1 (by linarith [h.2.1]) (by simp [h.2.2, D.halfHeight_pos.le])
    (u := -(t / 2)) (by simpa [h.2.2] using h1)
  rw [← D.isFlow.map_add, neg_add_eq_sub, sub_half] at h5 h6
  obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (D.disjoint hne) h3 h5
  have h7 := congrArg (fun y : Space => y 2) (h4.symm.trans h6)
  simp [h2, h.2.2] at h7
  exact ht (by linarith)

variable (D) in
/-- The insides of the boxes of half height `h` about the discs. -/
def insides (h : ℝ) : Set M :=
  {x | ∃ i, x ∈ (D.chart i).source ∧ D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2 < 1 ∧
    |D.chart i x 2| < h}

omit [T2Space M] in
theorem isOpen_insides (h : ℝ) : IsOpen (D.insides h) := by
  have h1 : D.insides h = ⋃ i, (D.chart i).source ∩
      D.chart i ⁻¹' {y : Space | y 0 ^ 2 + y 1 ^ 2 < 1 ∧ |y 2| < h} := by
    ext x
    simp [insides]
  rw [h1]
  exact isOpen_iUnion fun i => (D.chart i).isOpen_inter_preimage
    ((isOpen_lt (f := fun y : Space => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun y : Space => |y 2|) (by fun_prop) continuous_const))

/-- The orbits near the inside of a disc. -/
theorem flow_mem_insides {x : M} (hx : x ∈ D.openDisc i) {h u : ℝ} (hh : h ≤ D.halfHeight)
    (hu : |u| < h) : D.flow u x ∈ D.insides h := by
  obtain ⟨h1, h2⟩ := chart_flow hx.1 (by linarith [hx.2.1]) (by simp [hx.2.2, D.halfHeight_pos.le])
    (u := u) (by simpa [hx.2.2] using hu.le.trans hh)
  exact ⟨i, h1, by simpa [h2] using hx.2.1, by simpa [h2, hx.2.2] using hu⟩

/-- The orbits near a rim. -/
theorem flow_notMem_insides {z : ℂ} (hz : ‖z‖ = 1) {h u : ℝ} (hu : |u| ≤ D.halfHeight) :
    D.flow u (D.planePoint i z) ∉ D.insides h := by
  rintro ⟨j, hj, hj1, -⟩
  have hz' : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h2 := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at h2
    linarith
  have h2 := D.chart_planePoint (i := i) (hz.trans_le one_le_two)
  obtain ⟨h3, h4⟩ := chart_flow (D.planePoint_mem_source (i := i) (hz.trans_le one_le_two))
    (by simp [h2, hz']) (by simp [h2, D.halfHeight_pos.le]) (u := u) (by simpa [h2] using hu)
  obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (D.disjoint hne) h3 hj
  rw [h4, h2] at hj1
  simp [hz'] at hj1

end RimField.FlowDiscs

/-- An annulus about the rim of the unit disc. -/
def annulus (q : ℝ × ℝ) : ℂ := (1 + Real.sin q.2 / 2) * exp (-(q.1 * I))

theorem norm_annulus_le (q : ℝ × ℝ) : ‖annulus q‖ ≤ 2 := by
  have h1 : ‖exp (-(q.1 * I))‖ = 1 := by
    rw [← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
  have h2 : (1 + (Real.sin q.2 : ℂ) / 2) = ((1 + Real.sin q.2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [annulus, norm_mul, h1, mul_one, h2, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Real.neg_one_le_sin q.2, Real.sin_le_one q.2]

theorem contDiff_annulus : ContDiff ℝ ∞ annulus := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.sin p.2 : ℂ) :=
    ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) := ofRealCLM.contDiff.comp contDiff_fst
  exact (contDiff_const.add (h1.div_const 2)).mul (h2.mul contDiff_const).neg.cexp

theorem fderiv_annulus (a : ℝ) : fderiv ℝ annulus (a, 0) (1, 0) = -(I * exp (-(a * I))) ∧
    fderiv ℝ annulus (a, 0) (0, 1) = exp (-(a * I)) / 2 := by
  have h1 := (contDiff_annulus.differentiable (by simp) (a, 0)).hasFDerivAt
  constructor
  · refine (h1.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a (0 : ℝ)))).unique ?_
    change HasDerivAt (fun t : ℝ => (1 + (Real.sin 0 : ℂ) / 2) * exp (-(t * I))) _ _
    refine (((hasDerivAt_id a).ofReal_comp.mul_const I).neg.cexp.const_mul _).congr_deriv ?_
    simp [mul_comm]
  · refine (h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) a).prodMk
      (hasDerivAt_id (0 : ℝ)))).unique ?_
    change HasDerivAt (fun t : ℝ => (1 + (Real.sin t : ℂ) / 2) * exp (-(a * I))) _ _
    refine ((((Real.hasDerivAt_sin 0).ofReal_comp.div_const 2).const_add 1).mul_const _)
      |>.congr_deriv ?_
    simp [div_eq_inv_mul]

omit [T2Space M] in
/-- The surface swept to the tubes about a rim. -/
theorem contMDiff_planePoint_annulus (i : Fin N) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun q => D.planePoint i (annulus q) := fun q =>
  (D.contMDiffAt_planePoint i (norm_annulus_le q)).comp q contDiff_annulus.contMDiff.contMDiffAt

omit [T2Space M] in
/-- The differential of the form is positive on this surface near the rim. -/
theorem extDeriv_annulus_pos {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hpos : ∀ i, ∀ x ∈ (D.chart i).source, ∀ v w : Space,
      differential (𝓡 3) (𝓡 3) (D.chart i) x v = EuclideanSpace.single 0 1 →
      differential (𝓡 3) (𝓡 3) (D.chart i) x w = EuclideanSpace.single 1 1 →
      0 < Manifold.extDeriv (𝓡 3) l x ![v, w]) (i : Fin N) (a : ℝ) :
    0 < Manifold.extDeriv (𝓡 3) l (D.planePoint i (annulus (a, 0)))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun q => D.planePoint i (annulus q)) (a, 0) (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun q => D.planePoint i (annulus q)) (a, 0) (0, 1)] := by
  have hz := norm_annulus_le (a, 0)
  have h1 := hpos i _ (D.planePoint_mem_source hz) _ _
    ((D.differential_chart_mfderiv_planePoint i hz 1).trans (by ext l; fin_cases l <;> simp))
    ((D.differential_chart_mfderiv_planePoint i hz I).trans (by ext l; fin_cases l <;> simp))
  have h2 (v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun q => D.planePoint i (annulus q)) (a, 0) v =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (D.planePoint i) (annulus (a, 0)) (fderiv ℝ annulus (a, 0) v) := by
    have h := mfderiv_comp (a, 0) ((D.contMDiffAt_planePoint i hz).mdifferentiableAt (by simp))
      (contDiff_annulus.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h v
  rw [h2, h2, (fderiv_annulus a).1, (fderiv_annulus a).2]
  refine lt_of_lt_of_eq (half_pos h1) (Eq.trans ?_ (apply_pair (Manifold.extDeriv (𝓡 3) l _)
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (D.planePoint i) (annulus (a, 0))) _ _).symm)
  have h3 : ‖exp (-(a * I))‖ ^ 2 = 1 := by
    rw [← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_pow]
  rw [← normSq_eq_norm_sq, normSq_apply] at h3
  set z := exp (-(a * I))
  have h4 : (-(I * z)).re * (z / 2).im - (-(I * z)).im * (z / 2).re = 1 / 2 := by
    simp
    linear_combination h3 / 2
  rw [h4, one_div, inv_mul_eq_div]
  rfl

theorem norm_annulus_zero (a : ℝ) : ‖annulus (a, 0)‖ = 1 := by
  simp [annulus, norm_exp]

variable [CompactSpace M] {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  (hl : Manifold.IsSmoothForm (𝓡 3) l)
  (hker : ∀ x (w : Space), Manifold.extDeriv (𝓡 3) l x ![D.field x, w] = 0)
  (hpos : ∀ i, ∀ x ∈ (D.chart i).source, ∀ v w : Space,
    differential (𝓡 3) (𝓡 3) (D.chart i) x v = EuclideanSpace.single 0 1 →
    differential (𝓡 3) (𝓡 3) (D.chart i) x w = EuclideanSpace.single 1 1 →
    0 < Manifold.extDeriv (𝓡 3) l x ![v, w])
  (hhit : ∀ x, ∃ t ≥ 0, ∃ i, D.flow t x ∈ D.openDisc i)
  (hhit' : ∀ x, ∃ t ≤ 0, ∃ i, D.flow t x ∈ D.openDisc i)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : M → E}
  (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
  (hei : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) {h : ℝ}
  (hh : h ∈ Ioo 0 D.halfHeight)
include hl hker hpos hhit hhit' he hei hh

/-- The form can be flattened near every point of a rim. -/
theorem exists_flat_rim (i : Fin N) (a : ℝ) :
    ∃ r > 0, ∀ l', IsThinned l (D.insides h) l' → ∀ F : Set M, IsClosed F →
      (∀ p ∈ F, ∀ᶠ q in 𝓝 p, Manifold.extDeriv (𝓡 3) l' q = 0) → ∀ ε > 0,
      ∃ l'', IsThinned l (D.insides h) l'' ∧
        (∀ x (v : Space), |l'' x ![v] - l' x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) ∧
        (∀ p ∈ F, ∀ᶠ q in 𝓝 p, Manifold.extDeriv (𝓡 3) l'' q = 0) ∧
        ∀ x ∈ Metric.closedBall a r, ∀ t ∈ Icc (-D.halfHeight) D.halfHeight,
          ∀ᶠ q in 𝓝 (D.flow t (D.planePoint i (annulus (x, 0)))),
            Manifold.extDeriv (𝓡 3) l'' q = 0 := by
  have hX : ∀ x, D.field x ≠ 0 := fun x hx => by
    obtain ⟨t, -, j, hj⟩ := hhit x
    rw [D.isFlow.eq_self_of_field_eq_zero D.contMDiff_field hx] at hj
    have h1 := D.vertical j x hj.1
    rw [hx, map_zero] at h1
    simpa using congrArg (fun y : Space => y 2) h1
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = D.planePoint i (annulus (a, 0)) := ⟨_, rfl⟩
  have hno₀ : ∀ k, x₀ ∉ D.openDisc k := fun k hk => by
    have h1 := FlowDiscs.flow_mem_insides hk hh.2.le (u := 0) (by simpa using hh.1)
    rw [hx₀] at h1
    exact FlowDiscs.flow_notMem_insides (norm_annulus_zero a) (by simpa using D.halfHeight_pos.le)
      h1
  -- the next and the last disc
  obtain ⟨t, ht, j, hj⟩ := hhit x₀
  obtain ⟨T, hT, ⟨k, hk⟩, hTno⟩ := FlowDiscs.exists_first_openDisc hno₀ ht hj
  obtain ⟨t', ht', j', hj'⟩ := hhit' x₀
  obtain ⟨T', hT', ⟨k', hk'⟩, hTno'⟩ := FlowDiscs.exists_first_openDisc (D := D.reverse)
    (fun k => by rw [FlowDiscs.openDisc_reverse]; exact hno₀ k) (neg_nonneg.2 ht') (j := j') (by
      rw [FlowDiscs.openDisc_reverse]
      change D.flow (- -t') x₀ ∈ _
      rwa [neg_neg])
  simp only [FlowDiscs.openDisc_reverse] at hk' hTno'
  change D.flow (-T') x₀ ∈ _ at hk'
  have hno : ∀ u ∈ Ioo (-T') T, ∀ k, D.flow u x₀ ∉ D.openDisc k := fun u hu k hk => by
    rcases le_total 0 u with h1 | h1
    · exact hTno u ⟨h1, hu.2⟩ k hk
    · refine hTno' (-u) ⟨neg_nonneg.2 h1, neg_lt.1 hu.1⟩ k ?_
      change D.flow (- -u) x₀ ∈ _
      rwa [neg_neg]
  have h1 : 2 * D.halfHeight < T := by
    have h1 := FlowDiscs.two_mul_halfHeight_lt (norm_annulus_le (a, 0)) hT.ne' (hx₀ ▸ hk)
    rwa [abs_of_pos hT] at h1
  have h2 : 2 * D.halfHeight < T' := by
    have h1 := FlowDiscs.two_mul_halfHeight_lt (norm_annulus_le (a, 0)) (neg_ne_zero.2 hT'.ne')
      (hx₀ ▸ hk')
    rwa [abs_neg, abs_of_pos hT'] at h1
  have hh0 := hh.1
  have hh1 := hh.2
  obtain ⟨r, hr, H⟩ := exists_flat_arc D.isFlow hX hl hker (FlowDiscs.isOpen_insides h) he hei
    (contMDiff_planePoint_annulus i) (extDeriv_annulus_pos hpos i a) (T₀ := -T' + h / 3)
    (A₀ := -T' + 2 * h / 3) (A₁ := T - 2 * h / 3) (T₁ := T - h / 3) (by linarith) (by linarith)
    (fun s hs s' hs' heq => by
      by_contra hne
      wlog hlt : s < s' generalizing s s'
      · exact this s' hs' s hs heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
      refine hno (T - s' + s) ⟨by linarith [hs.1, hs'.2], by linarith⟩ k ?_
      simp only [← hx₀] at heq
      rwa [D.isFlow.map_add, heq, ← D.isFlow.map_add, sub_add_cancel])
    (fun t ht => by
      simp only [← hx₀]
      rcases ht with ht | ht
      · have h3 := FlowDiscs.flow_mem_insides hk' hh.2.le (u := t + T') (by
          rw [abs_lt]
          constructor <;> linarith [ht.1, ht.2])
        rwa [← D.isFlow.map_add, add_neg_cancel_right] at h3
      · have h3 := FlowDiscs.flow_mem_insides hk hh.2.le (u := t - T) (by
          rw [abs_lt]
          constructor <;> linarith [ht.1, ht.2])
        rwa [← D.isFlow.map_add, sub_add_cancel] at h3)
  refine ⟨r, hr, fun l' hl' F hF hFl ε hε => ?_⟩
  obtain ⟨l'', h3, h4, h5, h6⟩ := H l' hl' F hF hFl ε hε
  exact ⟨l'', h3, h4, h5, fun x hx t ht => h6 x hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (FlowDiscs.flow_notMem_insides (norm_annulus_zero x) (abs_le.2 ht))⟩

/-- The form can be flattened near all rims. -/
theorem exists_flat_rims {ε : ℝ} (hε : 0 < ε) : ∃ l₀, IsThinned l (D.insides h) l₀ ∧
    (∀ x (v : Space), |l₀ x ![v] - l x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) ∧
      ∀ i, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ t ∈ Icc (-D.halfHeight) D.halfHeight,
        ∀ᶠ q in 𝓝 (D.flow t (D.planePoint i (annulus (a, 0)))),
          Manifold.extDeriv (𝓡 3) l₀ q = 0 := by
  set G : Fin N × ℝ × ℝ → M := fun q => D.flow q.2.2 (D.planePoint q.1 (annulus (q.2.1, 0)))
  have hG : Continuous G := continuous_prod_of_discrete_left.2 fun i => by
    have h1 := (contMDiff_planePoint_annulus (D := D) i).continuous
    exact D.isFlow.continuous.comp (continuous_snd.prodMk (h1.comp (by fun_prop)))
  set S : Set (Fin N × ℝ × ℝ) :=
    univ ×ˢ (Icc (-Real.pi) Real.pi ×ˢ Icc (-D.halfHeight) D.halfHeight)
  have hS : IsCompact S := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have key := hS.induction_on (p := fun A => ∃ A', IsCompact A' ∧ A ⊆ A' ∧
    ∀ l', IsThinned l (D.insides h) l' → ∀ F : Set M, IsClosed F →
      (∀ p ∈ F, ∀ᶠ q in 𝓝 p, Manifold.extDeriv (𝓡 3) l' q = 0) → ∀ ε > 0,
      ∃ l'', IsThinned l (D.insides h) l'' ∧
        (∀ x (v : Space), |l'' x ![v] - l' x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) ∧
        (∀ p ∈ F, ∀ᶠ q in 𝓝 p, Manifold.extDeriv (𝓡 3) l'' q = 0) ∧
        ∀ a ∈ A', ∀ᶠ q in 𝓝 (G a), Manifold.extDeriv (𝓡 3) l'' q = 0) ?_ ?_ ?_ ?_
  · obtain ⟨A, -, hSA, H⟩ := key
    obtain ⟨l₀, h1, h2, -, h3⟩ := H l ⟨hl, ∅, empty_subset _, isCompact_empty,
      fun p _ => ⟨1, zero_le_one, (one_smul _ _).symm⟩⟩ ∅ isClosed_empty (by simp) ε hε
    exact ⟨l₀, h1, h2, fun i a ha t ht => h3 (i, a, t) (hSA ⟨mem_univ i, ha, ht⟩)⟩
  · exact ⟨∅, isCompact_empty, subset_rfl, fun l' hl' F _ hFl ε hε =>
      ⟨l', hl', fun x v => by rw [sub_self, abs_zero]; positivity, hFl, by simp⟩⟩
  · exact fun A B hAB ⟨A', h1, h2, h3⟩ => ⟨A', h1, hAB.trans h2, h3⟩
  · rintro A B ⟨A', hA, hAA, HA⟩ ⟨B', hB, hBB, HB⟩
    refine ⟨A' ∪ B', hA.union hB, union_subset_union hAA hBB, fun l' hl' F hF hFl ε hε => ?_⟩
    obtain ⟨l₁, h1, h2, h3, h4⟩ := HA l' hl' F hF hFl (ε / 2) (half_pos hε)
    obtain ⟨l₂, h5, h6, h7, h8⟩ := HB l₁ h1 (F ∪ G '' A') (hF.union (hA.image hG).isClosed) (by
      rintro p (hp | ⟨a, ha, rfl⟩)
      exacts [h3 p hp, h4 a ha]) (ε / 2) (half_pos hε)
    refine ⟨l₂, h5, fun x v => ?_, fun p hp => h7 p (.inl hp), ?_⟩
    · calc |l₂ x ![v] - l' x ![v]| ≤ |l₂ x ![v] - l₁ x ![v]| + |l₁ x ![v] - l' x ![v]| :=
            abs_sub_le _ _ _
        _ ≤ _ := add_le_add (h6 x v) (h2 x v)
        _ = _ := by ring
    · rintro a (ha | ha)
      exacts [h7 _ (.inr ⟨a, ha, rfl⟩), h8 a ha]
  · rintro ⟨i, a, t⟩ -
    obtain ⟨r, hr, H⟩ := exists_flat_rim hl hker hpos hhit hhit' he hei hh i a
    refine ⟨S ∩ ({i} ×ˢ (Metric.closedBall a r ×ˢ univ)), inter_mem_nhdsWithin S (prod_mem_nhds
      (mem_nhds_discrete.2 rfl) (prod_mem_nhds (Metric.closedBall_mem_nhds a hr) univ_mem)),
      {i} ×ˢ (Metric.closedBall a r ×ˢ Icc (-D.halfHeight) D.halfHeight),
      isCompact_singleton.prod ((isCompact_closedBall a r).prod isCompact_Icc),
      fun q hq => ⟨hq.2.1, hq.2.2.1, hq.1.2.2⟩, fun l' hl' F hF hFl ε hε => ?_⟩
    obtain ⟨l'', h1, h2, h3, h4⟩ := H l' hl' F hF hFl ε hε
    refine ⟨l'', h1, h2, h3, ?_⟩
    rintro ⟨i', x, t⟩ ⟨rfl, hx, ht⟩
    exact h4 x hx t ht

omit hl hker hpos hhit hhit' he hei hh [CompactSpace M] in
/-- A form that is flat near the rims is flat in tubes about them. -/
theorem exists_forall_extDeriv_eq_zero {l₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (H : ∀ i, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ t ∈ Icc (-D.halfHeight) D.halfHeight,
      ∀ᶠ q in 𝓝 (D.flow t (D.planePoint i (annulus (a, 0)))), Manifold.extDeriv (𝓡 3) l₀ q = 0) :
    ∃ s ∈ Ioo (0 : ℝ) (1 / 2), ∀ i, ∀ x ∈ (D.chart i).source, |D.chart i x 2| ≤ D.halfHeight →
      |D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2 - 1| ≤ s → Manifold.extDeriv (𝓡 3) l₀ x = 0 := by
  have hδ := D.halfHeight_pos
  have hO : IsOpen {p | ∀ᶠ q in 𝓝 p, Manifold.extDeriv (𝓡 3) l₀ q = 0} :=
    isOpen_setOfPred_eventually_nhds
  set f : Space → ℝ := fun y => |y 0 ^ 2 + y 1 ^ 2 - 1|
  have hf : Continuous f := by fun_prop
  -- the box
  set K : Set Space := {y | y 0 ^ 2 + y 1 ^ 2 ≤ 4 ∧ |y 2| ≤ D.halfHeight}
  have hKc : IsClosed K :=
    (isClosed_le (f := fun y : Space => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun y : Space => |y 2|) (by fun_prop) continuous_const)
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : Space) (2 + D.halfHeight)).of_isClosed_subset hKc
      fun y hy => ?_
    have h1 := sq_le_sq' (abs_le.1 hy.2).1 (abs_le.1 hy.2).2
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hy.1]
  -- the points of the box near which the form is not closed
  have key : ∀ i, ∃ s > 0, ∀ y ∈ K ∩ (D.chart i).symm ⁻¹' {p | ∀ᶠ q in 𝓝 p,
      Manifold.extDeriv (𝓡 3) l₀ q = 0}ᶜ, s ≤ f y := fun i => by
    refine (hK.of_isClosed_subset (((D.chart i).continuousOn_symm.mono (D.disc_subset i))
      |>.preimage_isClosed_of_isClosed hKc hO.isClosed_compl) inter_subset_left).exists_forall_le'
        hf.continuousOn fun y hy => ?_
    refine (abs_nonneg _).lt_of_ne' fun h0 => hy.2 ?_
    rw [abs_eq_zero, sub_eq_zero] at h0
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨y 0, y 1⟩ := ⟨_, rfl⟩
    have hw1 : ‖w‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_apply, hw, ← sq,
        ← sq, h0, one_pow]
    have hwa : annulus (-arg w, 0) = w := by
      have h1 := norm_mul_exp_arg_mul_I w
      rw [hw1, ofReal_one, one_mul] at h1
      simpa [annulus] using h1
    have h1 := D.chart_planePoint (i := i) (hw1.trans_le one_le_two)
    obtain ⟨h2, h3⟩ := FlowDiscs.chart_flow
      (D.planePoint_mem_source (i := i) (hw1.trans_le one_le_two)) (by rw [h1]; simp [hw, h0])
      (by simp [h1, hδ.le]) (u := y 2) (by simpa [h1] using hy.1.2)
    have h4 : D.flow (y 2) (D.planePoint i w) = (D.chart i).symm y := by
      rw [← (D.chart i).left_inv h2, h3, h1, hw]
      congr 1
      ext l
      fin_cases l <;> simp
    have h5 := H i (-arg w) ⟨neg_le_neg (arg_le_pi w), neg_le.1 (neg_pi_lt_arg w).le⟩ (y 2)
      (abs_le.1 hy.1.2)
    rwa [hwa, h4] at h5
  choose s hs hsf using key
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r ∈ Ioo 0 (s i) := eventually_all.2 fun i =>
    Ioo_mem_nhdsGT (hs i)
  obtain ⟨r, hr, hrs⟩ := (h1.and h2).exists
  refine ⟨r, hr, fun i x hx h2 hxr => by_contra fun hne => ?_⟩
  refine ((hrs i).2.trans_le (hsf i (D.chart i x) ⟨⟨?_, h2⟩, fun h => hne ?_⟩)).not_ge hxr
  · linarith [(abs_le.1 hxr).2, hr.2]
  · rw [mem_ofPred_eq, (D.chart i).left_inv hx] at h
    exact h.self_of_nhds

omit hh in
/-- **A one-form flattened near the rims** of the discs across a flow. -/
theorem exists_isFlattened {ε : ℝ} (hε : 0 < ε) : ∃ l₀,
    (∀ x (v : Space), |l₀ x ![v] - l x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) ∧
      (∀ x ∉ D.insides (3 / 4 * D.halfHeight), ∃ u : ℝ, 0 ≤ u ∧
        Manifold.extDeriv (𝓡 3) l₀ x = u • Manifold.extDeriv (𝓡 3) l x) ∧
      ∃ s ∈ Ioo (0 : ℝ) (1 / 2), IsFlattened D l l₀ s := by
  have hδ := D.halfHeight_pos
  obtain ⟨l₀, ⟨h1, K, hK, -, hKl⟩, h2, h3⟩ := exists_flat_rims hl hker hpos hhit hhit' he hei
    (h := 3 / 4 * D.halfHeight) ⟨by positivity, by linarith⟩ hε
  obtain ⟨s, hs, h4⟩ := exists_forall_extDeriv_eq_zero h3
  refine ⟨l₀, h2, fun x hx => hKl x fun h => hx (hK h), s, hs, h1, h4, fun x hx => ?_⟩
  by_cases hxK : x ∈ K
  · obtain ⟨i, hi, h5, h6⟩ := hK hxK
    refine ⟨0, le_rfl, ?_⟩
    rw [zero_smul]
    refine h4 i x hi (by linarith) ?_
    rw [abs_le]
    constructor <;> linarith [hx i hi h6.le, hs.1]
  · exact hKl x hxK

end FurtherProofs.TautFoliation

end
