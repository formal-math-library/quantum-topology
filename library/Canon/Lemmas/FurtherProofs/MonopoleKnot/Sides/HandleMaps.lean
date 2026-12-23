/-
Two dual maps to the circle on a torus with handles.
-/
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Collapse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HandledTorusMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Handles

A handle of a surface is seen by two maps of the surface to the circle that are `1` off the handle
and dual to each other: over `-1` the first one has a closed curve on which the second one has
degree one.

## Main definitions and results

* `MonopoleKnot.Sides.IsHandlePair Q a b c`: the maps `a` and `b`, the curve `c` and the handle `Q`.
* `MonopoleKnot.Sides.exists_isHandle`: the torus is a handle of a torus with handles.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff Real

namespace FurtherProofs.MonopoleKnot.Sides

open InstantonKnot PropertyP GaugeAnalysis

attribute [local instance] finrank_real_complex_fact'

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The maps `a` and `b` of the surface to the circle are `1` off a compact part of the open set
`Q`.  They are regular over `-1`, where they have one point in common, and `b` has degree one on the
closed curve `c`, which is the fibre of `a` over `-1`. -/
structure IsHandlePair (Q : Set F) (a b : F → ℂ) (c : ℝ → F) : Prop where
  isOpen : IsOpen Q
  contMDiff_left : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ a
  contMDiff_right : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b
  norm_left : ∀ y, ‖a y‖ = 1
  norm_right : ∀ y, ‖b y‖ = 1
  exists_isCompact : ∃ C ⊆ Q, IsCompact C ∧ ∀ y ∉ C, a y = 1 ∧ b y = 1
  surjective_left : ∀ y, a y = -1 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (a y).im) y)
  surjective : ∀ y, a y = -1 → b y = -1 →
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun y => ((a y).im, (b y).im)) y)
  ncard_eq_one : {y | a y = -1 ∧ b y = -1}.ncard = 1
  isClosedCurve : IsClosedCurve {y | a y = -1} c
  injOn : InjOn c (Ico 0 1)
  range_eq : range c = {y | a y = -1}
  hasDegree : HasDegree b c 1

/-- Minus the collapse of the circle has degree one. -/
theorem exists_angle_collapse : ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
    ∀ t : ℝ, -collapse 1 (Circle.exp (2 * π * t)) = Complex.exp (2 * π * θ t * .I) := by
  let e : ℝ → ℂ := fun t => Circle.exp (2 * π * t)
  have he : ∀ t, ‖e t‖ = 1 := fun t => Circle.norm_coe _
  have hec : Continuous e := by fun_prop
  let u : ℝ → ℂ := fun t => collapse 1 (e t) * (starRingEnd ℂ) (e t)
  have hu : ∀ t, u t ∈ Complex.slitPlane := fun t =>
    collapse_mul_conj_mem_slitPlane one_pos le_rfl (he t)
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t =>
    ((contDiffAt_collapse one_pos le_rfl (he t)).continuousAt.comp hec.continuousAt).mul
      (Complex.continuous_conj.comp hec).continuousAt
  have hp : ∀ t, e (t + 1) = e t := fun t => by
    simp only [e, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  refine ⟨fun t => t + (u t).arg / (2 * π) + 1 / 2, (continuous_id.add
    ((continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (hu t)).comp
      huc.continuousAt).div_const _)).add continuous_const, fun t => ?_, fun t => ?_⟩
  · simp only [u, hp]
    ring
  · have h1 : ‖u t‖ = 1 := by
      rw [norm_mul, norm_collapse one_pos le_rfl (he t), Complex.norm_conj, he, one_mul]
    have h2 := Complex.norm_mul_exp_arg_mul_I (u t)
    rw [h1, Complex.ofReal_one, one_mul] at h2
    have h3 : Complex.exp (2 * π * t * .I) = e t := by simp [e, Circle.coe_exp]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [show 2 * π * ((t + (u t).arg / (2 * π) + 1 / 2 : ℝ) : ℂ) * Complex.I =
        2 * π * t * .I + (u t).arg * .I + π * .I by
      push_cast
      field_simp, Complex.exp_add, Complex.exp_add, h2, h3, Complex.exp_pi_mul_I]
    have h4 : e t * (starRingEnd ℂ) (e t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
      simp
    simp only [u]
    linear_combination (-collapse 1 (e t)) * h4.symm

variable {h : ℕ} {N V : Set (Circle × Circle)} {J : Circle × Circle → F}

/-- The collapse of a coordinate of the torus extends over the handles. -/
private theorem exists_extend_collapse (hJ : IsHandledTorus h N J) {v : Circle × Circle → Circle}
    (hv : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ v) (hN : ∀ x ∈ N, (v x : ℂ).re < 0) :
    ∃ a : F → ℂ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ a ∧ (∀ y, ‖a y‖ = 1) ∧
      (∀ x ∉ N, a (J x) = -collapse 1 (v x)) ∧
      ∀ y, a y ≠ 1 → ∃ x ∉ N, J x = y ∧ 0 ≤ (v x : ℂ).re := by
  have hvc := hv.continuous
  obtain ⟨e, he, hn, heJ, he1⟩ := hJ.exists_extend (f := fun x => collapse 1 (v x))
    (fun x => (contDiffAt_collapse one_pos le_rfl (Circle.norm_coe _)).contMDiffAt.comp x
      ((contMDiff_coe_sphere (n := 1)).comp hv x))
    (fun x => norm_collapse one_pos le_rfl (Circle.norm_coe _)) (by
      filter_upwards [(isOpen_lt (f := fun x => (v x : ℂ).re) (by fun_prop)
        continuous_const).mem_nhdsSet.2 hN] with x hx
      exact collapse_of_re_le one_pos (by simpa using hx.le))
  refine ⟨fun y => -e y, he.neg, fun y => by rw [norm_neg, hn], fun x hx => congrArg _ (heJ x hx),
    fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ : y ∈ J '' Nᶜ := by_contra fun h' => hy (by simp [he1 y h'])
  refine ⟨x, hx, rfl, not_lt.1 fun h' => hy ?_⟩
  simp only [heJ x hx, collapse_of_re_le one_pos (z := v x) (by simpa using h'.le), neg_neg]

/-- The rate of a map along a curve is a value of its differential. -/
private theorem exists_mfderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : F → E}
    {r : ℝ → F} {u : E} {y : F} (hy : r 0 = y) (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E) f y)
    (hr : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) r 0) (h : HasDerivAt (fun s => f (r s)) u 0) :
    ∃ v, mfderiv (𝓡 2) 𝓘(ℝ, E) f y v = u := by
  subst hy
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 2) r 0 (1 : ℝ), ?_⟩
  have h1 := congrArg (fun L : ℝ →L[ℝ] E => L 1) (mfderiv_comp (0 : ℝ) hf hr)
  rw [show f ∘ r = fun s => f (r s) from rfl, h.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
  exact h1.symm.trans (by simp)

/-- Minus the collapse turns backwards at `1`. -/
private theorem hasDerivAt_im_collapse :
    HasDerivAt (fun s : ℝ => (-collapse 1 (Circle.exp s)).im) (-1) 0 := by
  have h : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) Complex.I 0 := by
    simpa [Circle.coe_exp] using
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have h1 : HasFDerivAt (fun z => (collapse 1 z).im) Complex.imCLM (Circle.exp 0 : ℂ) := by
    simpa using hasFDerivAt_im_collapse one_pos
  exact ((h1.comp_hasDerivAt (0 : ℝ) h).neg.congr_deriv (by simp)).congr_of_eventuallyEq
    (.of_forall fun _ => Complex.neg_im _)

/-- **The torus is a handle** of a torus with handles, and any open part of it that contains the
points one of whose coordinates has non-negative real part. -/
theorem exists_isHandle (hJ : IsHandledTorus h N J) (hV : IsOpen V)
    (hVN : Disjoint V N) (hVr : {x | 0 ≤ (x.1 : ℂ).re ∨ 0 ≤ (x.2 : ℂ).re} ⊆ V) :
    ∃ a b c, IsHandlePair (J '' V) a b c := by
  obtain ⟨a, ha, han, haJ, ha1⟩ := exists_extend_collapse hJ (v := Prod.fst) contMDiff_fst
    fun x hx => (hJ.neg x hx).1.1
  obtain ⟨b, hb, hbn, hbJ, hb1⟩ := exists_extend_collapse hJ (v := Prod.snd) contMDiff_snd
    fun x hx => (hJ.neg x hx).2.1
  have hp : ∀ {z : Circle}, -collapse 1 z = -1 ↔ z = 1 := fun {z} => by
    rw [neg_inj, collapse_eq_one_iff one_pos le_rfl (Circle.norm_coe z), Circle.coe_eq_one]
  have h1N : ∀ {x : Circle × Circle}, x.1 = 1 → x ∉ N := fun {x} hx h => by
    have := (hJ.neg x h).1.1
    rw [hx] at this
    exact this.not_ge zero_le_one
  have ha' : {y | a y = -1} = J '' {x | x.1 = 1} := by
    ext y
    constructor
    · intro (hy : a y = -1)
      obtain ⟨x, hx, rfl, -⟩ := ha1 y (by rw [hy]; norm_num)
      rw [haJ x hx, hp] at hy
      exact ⟨x, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (haJ x (h1N hx)).trans (hp.2 hx)
  have hab : {y | a y = -1 ∧ b y = -1} = {J (1, 1)} := by
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      obtain ⟨x, hx, rfl⟩ := ha'.subset hy
      rw [hbJ x (h1N hx), hp] at hy'
      exact congrArg J (Prod.ext hx hy')
    · rintro rfl
      exact ⟨ha'.ge ⟨(1, 1), rfl, rfl⟩, (hbJ (1, 1) (h1N rfl)).trans (hp.2 rfl)⟩
  have hu : ∀ {u : ℝ → Circle × Circle}, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ u → u 0 ∉ N →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s => J (u s)) 0 ∧ ∀ᶠ s in 𝓝 0, u s ∉ N :=
    fun hu h0 => ⟨((hJ.isLocalDiffeomorphAt _ h0).contMDiffAt.comp 0 hu.contMDiffAt
      ).mdifferentiableAt (by simp), hu.continuous.continuousAt.eventually_mem
        (hJ.isClosed.isOpen_compl.mem_nhds h0)⟩
  let c : ℝ → F := fun t => J (1, Circle.exp (2 * π * t))
  obtain ⟨θ, hθ, hθ1, hθb⟩ := exists_angle_collapse
  refine ⟨a, b, c, ?_, ha, hb, han, hbn, ⟨J '' {x | 0 ≤ (x.1 : ℂ).re ∨ 0 ≤ (x.2 : ℂ).re},
    image_mono hVr, ?_, fun y hy => ?_⟩, fun y hy => ?_, fun y hy hy' => ?_, ?_, ⟨?_, fun t => ?_,
    fun t => ?_⟩, fun s hs t ht hst => ?_, ?_, θ, hθ, by simpa using hθ1, fun t => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hJ.isLocalDiffeomorphAt x (disjoint_left.1 hVN hx)).map_nhds_eq']
    exact image_mem_map (hV.mem_nhds hx)
  · exact ((isClosed_le (g := fun x : Circle × Circle => (x.1 : ℂ).re) continuous_const
      (by fun_prop)).union (isClosed_le (g := fun x : Circle × Circle => (x.2 : ℂ).re)
        continuous_const (by fun_prop))).isCompact.image_of_continuousOn fun x hx =>
          (hJ.isLocalDiffeomorphAt x (disjoint_left.1 hVN (hVr hx))).contMDiffAt.continuousAt
            |>.continuousWithinAt
  · exact ⟨by_contra fun h => hy (by
      obtain ⟨x, -, hx, h0⟩ := ha1 y h
      exact ⟨x, Or.inl h0, hx⟩), by_contra fun h => hy (by
      obtain ⟨x, -, hx, h0⟩ := hb1 y h
      exact ⟨x, Or.inr h0, hx⟩)⟩
  · obtain ⟨⟨z, x⟩, rfl : z = 1, rfl⟩ := ha'.subset hy
    obtain ⟨hr, hrN⟩ := hu (u := fun s => (Circle.exp s, x))
      (contMDiff_circleExp.prodMk contMDiff_const) (h1N (by simp))
    obtain ⟨v, hv⟩ := exists_mfderiv_eq (y := J (1, x)) (by simp)
      ((Complex.imCLM.contDiff.contMDiff.comp ha).mdifferentiableAt (by simp)) hr
      (hasDerivAt_im_collapse.congr_of_eventuallyEq
        (hrN.mono fun s hs => congrArg Complex.im (haJ _ hs)))
    refine fun (t : ℝ) => ⟨-t • v, (map_smul _ _ _).trans ?_⟩
    exact (congrArg (-t • ·) hv).trans (show -t * -1 = t by ring)
  · obtain rfl : y = J (1, 1) := hab.subset ⟨hy, hy'⟩
    have hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun y => ((a y).im, (b y).im)) (J (1, 1)) :=
      ((Complex.imCLM.contDiff.contMDiff.comp ha).prodMk_space
        (Complex.imCLM.contDiff.contMDiff.comp hb)).mdifferentiableAt (by simp)
    obtain ⟨hr, hrN⟩ := hu (u := fun s => (Circle.exp s, 1))
      (contMDiff_circleExp.prodMk contMDiff_const) (h1N (by simp))
    obtain ⟨hr', hrN'⟩ := hu (u := fun s => (1, Circle.exp s))
      (contMDiff_const.prodMk contMDiff_circleExp) (h1N rfl)
    have h1 : HasDerivAt (fun s : ℝ => ((-collapse 1 (Circle.exp s)).im,
        (-collapse 1 (1 : Circle)).im)) (-1, 0) 0 :=
      hasDerivAt_im_collapse.prodMk (hasDerivAt_const _ _)
    have h2 : HasDerivAt (fun s : ℝ => ((-collapse 1 (1 : Circle)).im,
        (-collapse 1 (Circle.exp s)).im)) (0, -1) 0 :=
      (hasDerivAt_const _ _).prodMk hasDerivAt_im_collapse
    obtain ⟨v, hv⟩ := exists_mfderiv_eq (by simp) hf hr
      (h1.congr_of_eventuallyEq (hrN.mono fun s hs => by simp only [haJ _ hs, hbJ _ hs]))
    obtain ⟨w, hw⟩ := exists_mfderiv_eq (by simp) hf hr'
      (h2.congr_of_eventuallyEq (hrN'.mono fun s hs => by simp only [haJ _ hs, hbJ _ hs]))
    rintro ⟨s, t⟩
    refine ⟨-s • v + -t • w, (map_add _ _ _).trans ?_⟩
    refine (congrArg₂ (· + ·) ((map_smul _ _ _).trans (congrArg (-s • ·) hv))
      ((map_smul _ _ _).trans (congrArg (-t • ·) hw))).trans ?_
    exact Prod.ext (show -s * -1 + -t * 0 = s by ring) (show -s * 0 + -t * -1 = t by ring)
  · rw [hab, ncard_singleton]
  · exact continuous_iff_continuousAt.2 fun t =>
      (hJ.isLocalDiffeomorphAt _ (h1N rfl)).contMDiffAt.continuousAt.comp
        (f := fun t : ℝ => ((1 : Circle), Circle.exp (2 * π * t))) (by fun_prop)
  · simp only [c, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  · exact ha'.ge ⟨_, rfl, rfl⟩
  · have h1 := congrArg Prod.snd (hJ.injOn (h1N (x := (1, Circle.exp (2 * π * s))) rfl)
      (h1N (x := (1, Circle.exp (2 * π * t))) rfl) hst)
    have h2 : ∀ {s : ℝ}, s ∈ Ico 0 1 → 2 * π * s ∈ Ico 0 (2 * π) := fun hs =>
      ⟨mul_nonneg Real.two_pi_pos.le hs.1, mul_lt_of_lt_one_right Real.two_pi_pos hs.2⟩
    exact mul_left_cancel₀ Real.two_pi_pos.ne'
      (Circle.exp_injOn_Ico (by simp) (h2 hs) (h2 ht) h1)
  · rw [ha']
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨(1, _), rfl, rfl⟩) ?_
    rintro _ ⟨⟨x, y⟩, rfl : x = 1, rfl⟩
    refine ⟨(y : ℂ).arg / (2 * π), ?_⟩
    simp only [c]
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  · exact (hbJ _ (h1N rfl)).trans (hθb t)

end FurtherProofs.MonopoleKnot.Sides
