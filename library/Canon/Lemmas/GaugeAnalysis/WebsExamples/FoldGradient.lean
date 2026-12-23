/-
A gradient over a two-to-one chart: it pairs with each sheet, not with both together.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Stabiliser
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Signs
import Canon.Lemmas.GaugeAnalysis.WebGradientExists
import Canon.Lemmas.GaugeAnalysis.WebValue
import Canon.Lemmas.GaugeAnalysis.WebsExamples.FrameDirection

/-!
# A gradient over a two-to-one chart

Space has two charts: the identity, and on the two half spaces `x₁ ≠ 0` the fold that is the
identity on one and the half turn about the first axis on the other.  The fold is two to one and
free.  On the trivial bundle the connections `c β J dx₀`, with `β` supported in a ball of the
half space `x₁ > 0`, give a circle in that ball a holonomy that depends on `c`.  So the gradient
of the trace of that holonomy has a non-zero pairing with some direction supported over the ball:
it is the derivative on each of the two sheets over the ball, and twice the derivative on both.

## Main results

* `GaugeAnalysis.WebsExamples.exists_gradient_sheets`: on both sheets together the pairing is not the
  derivative, so the integrals of the gradient are taken where a chart is injective.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.CylinderExamples

namespace GaugeAnalysis.WebsExamples

/-! ### The atlas -/

/-- The half turn about the first axis. -/
def foldTurn : Fin 3 → ℤˣ := ![1, -1, -1]

/-- The sign change of a chart near a point: the fold turns the negative half space. -/
def foldSign (i : Bool) (x : Coord 3) : Fin 3 → ℤˣ :=
  if i = true ∧ x 1 < 0 then foldTurn else 1

/-- The domains: all of space, and the two half spaces. -/
def foldDomain (i : Bool) : Set (Coord 3) := {x | i = true → x 1 ≠ 0}

/-- A chart. -/
def foldChart (i : Bool) (x : Coord 3) : Coord 3 := signAct (foldSign i x) x

/-- The signs of the first axis are not changed. -/
theorem foldSign_zero (i : Bool) (x : Coord 3) : foldSign i x 0 = 1 := by
  unfold foldSign
  split <;> simp [foldTurn]

/-- The domains are open. -/
theorem isOpen_foldDomain (i : Bool) : IsOpen (foldDomain i) := by
  cases i
  · simp [foldDomain]
  · simpa [foldDomain] using isOpen_ne_fun (PiLp.continuous_apply 2 _ 1) continuous_const

/-- Near a point of a domain the sign change of the chart is constant. -/
theorem foldSign_eventually {i : Bool} {x : Coord 3} (hx : x ∈ foldDomain i) :
    ∀ᶠ r in 𝓝 x, foldSign i r = foldSign i x := by
  cases i
  · simp [foldSign]
  · rcases lt_or_gt_of_ne (hx rfl) with h | h
    · filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const).mem_nhds h]
        with r hr
      simp [foldSign, h, show r 1 < 0 from hr]
    · filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).mem_nhds h]
        with r hr
      simp [foldSign, not_lt.2 h.le, not_lt.2 (le_of_lt (show 0 < r 1 from hr))]

/-- Near a point of a domain the chart is a sign change. -/
theorem foldChart_eventually {i : Bool} {x : Coord 3} (hx : x ∈ foldDomain i) :
    foldChart i =ᶠ[𝓝 x] signAct (foldSign i x) := by
  filter_upwards [foldSign_eventually hx] with r hr
  rw [foldChart, hr]

/-- A sign change as a linear map. -/
def signLinear (s : Fin 3 → ℤˣ) : Coord 3 →L[ℝ] Coord 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := signAct s
      map_add' := fun x y => coord_ext fun k => by simp [mul_add]
      map_smul' := fun c x => coord_ext fun k => by simp; ring }

/-- The local groups. -/
def foldAxes (i : Bool) : Finset (Fin 3) := if i then {1, 2} else ∅

/-- The group of the fold. -/
theorem mem_signGroup_fold {s : Fin 3 → ℤˣ} :
    s ∈ signGroup (foldAxes true) ↔ s = 1 ∨ s = foldTurn := by
  simp only [signGroup, mem_ofPred_eq, foldTurn, foldAxes]
  revert s
  decide

/-- A sign change of a chart lies in its group. -/
theorem foldSign_mem (i : Bool) (x : Coord 3) : foldSign i x ∈ signGroup (foldAxes i) := by
  unfold foldSign
  split_ifs with h
  · rw [h.1]
    exact mem_signGroup_fold.2 (Or.inr rfl)
  · exact one_mem_signGroup _

/-- A sign change of the local group keeps the domain. -/
theorem mapsTo_fold {i : Bool} {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup (foldAxes i)) :
    MapsTo (signAct s) (foldDomain i) (foldDomain i) := fun x hx hi => by
  subst hi
  rcases mem_signGroup_fold.1 hs with rfl | rfl <;> simpa [foldTurn] using hx rfl

/-- Every point of a domain is free. -/
theorem isFree_fold {i : Bool} {x : Coord 3} (hx : x ∈ foldDomain i) : IsFree (foldAxes i) x := by
  cases i
  · exact isFree_empty x
  · intro s hs he
    rcases mem_signGroup_fold.1 hs with rfl | rfl
    · rfl
    · have := congrArg (fun y : Coord 3 => y 1) he
      simp [foldTurn] at this
      exact absurd (by linarith) (hx rfl)

/-- The fibres of a chart are orbits. -/
theorem foldChart_eq_iff {i : Bool} {x y : Coord 3} (hx : x ∈ foldDomain i) :
    foldChart i x = foldChart i y ↔ ∃ s ∈ signGroup (foldAxes i), y = signAct s x := by
  refine ⟨fun h => ⟨foldSign i y * foldSign i x, ?_, ?_⟩, ?_⟩
  · cases i
    · simpa [foldSign] using one_mem_signGroup _
    · rcases mem_signGroup_fold.1 (foldSign_mem true x) with e | e <;>
        rcases mem_signGroup_fold.1 (foldSign_mem true y) with e' | e' <;>
          simp [e, e', mem_signGroup_fold, show foldTurn * foldTurn = 1 from
            funext fun k => Int.units_mul_self _]
  · rw [← WebAtlas.signAct_signAct]
    simp only [foldChart] at h
    rw [h, WebAtlas.signAct_self]
  · rintro ⟨s, hs, rfl⟩
    cases i
    · simp [mem_signGroup_empty.1 hs]
    · rcases mem_signGroup_fold.1 hs with rfl | rfl
      · simp
      · simp only [foldChart, foldSign, true_and, foldTurn]
        rcases lt_or_gt_of_ne (hx rfl) with h | h
        · simp [h, not_lt.2 (show (0 : ℝ) ≤ -x 1 by linarith)]
        · simp [not_lt.2 h.le, show -x 1 < 0 by linarith]
          exact (WebAtlas.signAct_self _ x).symm

/-- Space with the identity and the fold as charts. -/
def foldAtlas : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅ where
  Index := Bool
  axes := foldAxes
  card_axes i := by cases i <;> decide
  domain := foldDomain
  isOpen_domain := isOpen_foldDomain
  stable_domain _ _ hs := mapsTo_fold hs
  chart := foldChart
  continuousOn_chart i x hx :=
    ((GaugeAnalysis.contDiff_signAct _).continuous.continuousAt.congr
      (foldChart_eventually hx).symm).continuousWithinAt
  isOpen_image i U hU hUd := isOpen_iff_mem_nhds.2 fun m ⟨x, hx, hm⟩ => by
    subst hm
    have hc : Continuous (signAct (foldSign i x)) :=
      (GaugeAnalysis.contDiff_signAct _).continuous
    have h : U ∩ {r | foldSign i r = foldSign i x} ∈ 𝓝 x :=
      inter_mem (hU.mem_nhds hx) (foldSign_eventually (hUd hx))
    have hpre : signAct (foldSign i x) ⁻¹' (U ∩ {r | foldSign i r = foldSign i x}) ∈
        𝓝 (foldChart i x) := hc.continuousAt.preimage_mem_nhds <| by
      simpa [foldChart, WebAtlas.signAct_self] using h
    refine mem_of_superset hpre fun p hp => ⟨_, hp.1, ?_⟩
    show signAct (foldSign i (signAct (foldSign i x) p)) _ = p
    rw [hp.2, WebAtlas.signAct_self]
  chart_eq_iff _ x hx y _ := foldChart_eq_iff hx
  chart_mem_iff _ x hx := by simp [isFree_fold hx]
  exists_chart p := ⟨false, p, fun h => Bool.noConfusion h, by simp [foldChart, foldSign]⟩
  contMDiffAt_chart i x hx _ := contMDiffAt_iff_contDiffAt.2
    ((GaugeAnalysis.contDiff_signAct _).contDiffAt.congr_of_eventuallyEq
      (foldChart_eventually hx))
  bijective_mfderiv i x hx _ := by
    rw [mfderiv_eq_fderiv, (foldChart_eventually hx).fderiv_eq,
      show signAct (foldSign i x) = ⇑(signLinear (foldSign i x)) from rfl,
      ContinuousLinearMap.fderiv]
    exact Function.bijective_iff_has_inverse.2
      ⟨signAct (foldSign i x), WebAtlas.signAct_self _, WebAtlas.signAct_self _⟩
  exists_lift i j x hx y hy h := by
    set ψ : Coord 3 → Coord 3 := signAct (foldSign j y * foldSign i x) with hψ
    have hc : Continuous ψ := (GaugeAnalysis.contDiff_signAct _).continuous
    have hxy : ψ x = y := by
      simp only [foldChart] at h
      rw [hψ, ← WebAtlas.signAct_signAct, h, WebAtlas.signAct_self]
    have hnear : ∀ᶠ r in 𝓝 x, r ∈ foldDomain i ∧ ψ r ∈ foldDomain j ∧
        foldChart j (ψ r) = foldChart i r := by
      have hj : ∀ᶠ r in 𝓝 x, ψ r ∈ foldDomain j ∧ foldSign j (ψ r) = foldSign j y :=
        hc.continuousAt.tendsto.eventually <| by
          rw [hxy]
          exact ((isOpen_foldDomain j).eventually_mem hy).and (foldSign_eventually hy)
      filter_upwards [(isOpen_foldDomain i).eventually_mem hx, foldSign_eventually hx, hj]
        with r h1 h2 h3
      refine ⟨h1, h3.1, ?_⟩
      rw [foldChart, foldChart, h3.2, h2, hψ, ← WebAtlas.signAct_signAct, WebAtlas.signAct_self]
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hnear
    exact ⟨V, ψ, hVo, hxV, fun r hr => (hV r hr).1, hxy, fun r hr => (hV r hr).2.1,
      (GaugeAnalysis.contDiff_signAct _).contDiffOn, fun r hr => (hV r hr).2.2⟩

/-- A change of charts is near each point a sign change keeping the first axis. -/
theorem foldLift_jacobian {i j : Bool} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : foldAtlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    ∃ s : Fin 3 → ℤˣ, s 0 = 1 ∧ jacobian ψ r = Matrix.diagonal fun k => ((s k : ℤ) : ℝ) := by
  obtain ⟨hU, hUi, hUj, hs, hchart⟩ := hl
  refine ⟨foldSign j (ψ r) * foldSign i r, by simp [foldSign_zero], ?_⟩
  have hψ : ψ =ᶠ[𝓝 r] signAct (foldSign j (ψ r) * foldSign i r) := by
    filter_upwards [hU.mem_nhds hr, foldSign_eventually (hUi hr),
      (hs.continuousOn.continuousAt (hU.mem_nhds hr)).tendsto.eventually
        (foldSign_eventually (hUj hr))] with q hq h2 h3
    have h : signAct (foldSign j (ψ q)) (ψ q) = signAct (foldSign i q) q := hchart q hq
    rw [h3, h2] at h
    rw [← WebAtlas.signAct_signAct, ← h, WebAtlas.signAct_self]
  rw [← GaugeAnalysis.jacobian_signAct _ r]
  ext a b
  simp [jacobian, hψ.fderiv_eq]

/-- The flat metric. -/
def foldMetric : BifoldMetric foldAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    obtain ⟨s, -, e⟩ := foldLift_jacobian hl hr
    rw [e, Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext k
    rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]

/-- The trivial bundle. -/
def foldBundle : BifoldBundle foldAtlas where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ hx s hs h1 he := absurd (isFree_fold hx s hs he) h1

/-- No region is marked, so the lift has no pieces. -/
def foldSpin : SpinLift foldBundle ((∅ : Set (Coord 3)) \ (∅ ∪ ∅)) where
  pieces := ∅
  isOpen_piece _ h := absurd h (notMem_empty _)
  exists_piece _ h := absurd h.1 (notMem_empty _)
  lift _ _ _ _ := 1
  liftsRotation _ h := absurd h (notMem_empty _)
  lift_comp _ h := absurd h (notMem_empty _)
  continuousOn_lift _ h := absurd h (notMem_empty _)

/-! ### The connections -/

/-- The centre of the ball. -/
def foldCentre : Coord 3 := pt 0 4 0

/-- The cut-off: one near the circle, zero outside the ball of radius three. -/
def foldBump : ContDiffBump foldCentre := ⟨2, 3, by norm_num, by norm_num⟩

/-- The function `(x₁ - 4)` cut off. -/
def foldFlux (p : Coord 3) : ℝ := foldBump p * (p 1 - 4)

/-- It vanishes outside the ball. -/
theorem foldFlux_eq_zero {p : Coord 3} (h : 3 ≤ dist p foldCentre) : foldFlux p = 0 := by
  have := foldBump.zero_of_le_dist (x := p) h
  simp [foldFlux, this]

/-- The ball lies in the positive half space. -/
theorem pos_of_mem_ball {p : Coord 3} (h : dist p foldCentre ≤ 3) : 0 < p 1 := by
  have h' := (PiLp.dist_apply_le (p := 2) p foldCentre 1).trans h
  have h'' := (abs_le.1 (Real.dist_eq _ _ ▸ h')).1
  simp [foldCentre] at h''
  linarith

/-- The connection `c β J dx₀`, pulled back by the charts. -/
def foldForm (c : ℝ) : FrameOneForm foldAtlas :=
  fun i x μ => if μ = 0 then (c * foldFlux (foldChart i x)) • generator else 0

/-- It is a 1-form of the bundle. -/
theorem isOneForm_foldForm (c : ℝ) : foldBundle.IsOneForm (foldForm c) := by
  have hflux : ContDiff ℝ ∞ foldFlux :=
    foldBump.contDiff.mul ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
      (E := fun _ : Fin 3 => ℝ) (i := 1)).sub contDiff_const)
  refine ⟨fun i μ x hx => ?_, fun i x hx => funext fun μ => ?_, fun i x μ => ?_, ?_⟩
  · unfold foldForm
    split
    · exact (((contDiffAt_const.mul (hflux.contDiffAt.comp x
        ((GaugeAnalysis.contDiff_signAct _).contDiffAt.congr_of_eventuallyEq
          (foldChart_eventually hx)))).smul contDiffAt_const)).contDiffWithinAt
    · exact contDiffWithinAt_const
  · obtain ⟨hi, h1⟩ : i = true ∧ x 1 = 0 := by
      simpa [foldAtlas, foldDomain, and_comm] using hx
    have h : foldFlux (foldChart i x) = 0 := by
      refine foldFlux_eq_zero (le_of_not_ge fun hd => ?_)
      have := pos_of_mem_ball hd
      simp [foldChart, h1] at this
    simp [foldForm, h, zero_smul_end]
  · unfold foldForm
    split
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · intro i j U ψ hl r hr _ μ
    obtain ⟨s, hs, e⟩ := foldLift_jacobian hl hr
    have hc : foldChart j (ψ r) = foldChart i r := hl.2.2.2.2 r hr
    fin_cases μ <;>
      simp [e, hs, hc, foldForm, foldBundle, zero_smul_end, smul_zero_end]

/-- It is a connection. -/
theorem isConnection_foldForm (c : ℝ) : foldBundle.IsConnection (foldForm c) := by
  obtain ⟨h1, h2, h3, h4⟩ := isOneForm_foldForm c
  refine ⟨h1, h2, h3, fun i j U ψ hl r hr hf μ => ?_⟩
  rw [h4 i j U ψ hl r hr hf μ]
  simp [foldBundle, pderiv]

/-- The connections form a line. -/
theorem foldForm_add (c s : ℝ) : foldForm c + s • foldForm 1 = foldForm (c + s) := by
  funext i x μ
  simp only [Pi.add_apply, Pi.smul_apply, foldForm]
  split
  · module
  · rw [smul_zero_end, add_zero]

/-! ### The cylinder function -/

/-- Circles about the centre, one for each point of the disc. -/
def foldTorus (t : ℝ) (y : Disc) : Coord 3 :=
  pt ((1 + y 0 / 2) * Real.sin t) (4 + (1 + y 0 / 2) * Real.cos t) (y 1 / 4)

/-- They are smooth. -/
theorem contDiff_foldTorus : ContDiff ℝ ∞ fun p : ℝ × Disc => foldTorus p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [foldTorus] <;> fun_prop

/-- They lie where the cut-off is one. -/
theorem dist_foldTorus (t : ℝ) {y : Disc} (hy : ‖y‖ ≤ 1) :
    dist (foldTorus t y) foldCentre ≤ 2 := by
  have h0 := PiLp.norm_apply_le y 0
  have h1 := PiLp.norm_apply_le y 1
  rw [Real.norm_eq_abs] at h0 h1
  have a := abs_le.1 (h0.trans hy)
  have b := abs_le.1 (h1.trans hy)
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hs : ((1 + y 0 / 2) * Real.sin t) ^ 2 + ((1 + y 0 / 2) * Real.cos t) ^ 2 =
      (1 + y 0 / 2) ^ 2 := by
    linear_combination (1 + y 0 / 2) ^ 2 * Real.sin_sq_add_cos_sq t
  simp [Fin.sum_univ_three, foldTorus, foldCentre, Real.dist_eq, sq_abs]
  nlinarith

/-- They are immersed. -/
theorem injective_mfderiv_foldTorus (t : ℝ) {y : Disc} (hy : ‖y‖ ≤ 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × Disc) 𝓘(ℝ, Coord 3)
      (fun p : ℝ × Disc => foldTorus p.1 p.2) (t, y)) := by
  rw [mfderiv_eq_fderiv]
  refine (injective_iff_map_eq_zero
    (fderiv ℝ (fun p : ℝ × Disc => foldTorus p.1 p.2) (t, y))).2 fun v hv => ?_
  have hd := ((contDiff_foldTorus.differentiable (by simp)) (t, y)).hasFDerivAt
  have key : ∀ k, fderiv ℝ (fun p : ℝ × Disc => foldTorus p.1 p.2 k) (t, y) v = 0 := fun k => by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (t, y) hd).fderiv
    exact (DFunLike.congr_fun this v).trans (congrArg (fun z : Coord 3 => z k) hv)
  have c : ∀ k : Fin 2, HasFDerivAt (fun p : ℝ × Disc => p.2 k)
      ((EuclideanSpace.proj k : Disc →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Disc)) (t, y) :=
    fun k => ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ ℝ Disc)).hasFDerivAt
  have hf : HasFDerivAt (fun p : ℝ × Disc => p.1) (ContinuousLinearMap.fst ℝ ℝ Disc) (t, y) :=
    (ContinuousLinearMap.fst ℝ ℝ Disc).hasFDerivAt
  have hr := (((c 0).mul_const (2 : ℝ)⁻¹).const_add 1)
  have e0 : HasFDerivAt (fun p : ℝ × Disc => foldTorus p.1 p.2 0) _ (t, y) := hr.mul hf.sin
  have e1 : HasFDerivAt (fun p : ℝ × Disc => foldTorus p.1 p.2 1) _ (t, y) :=
    (hr.mul hf.cos).const_add 4
  have e2 : HasFDerivAt (fun p : ℝ × Disc => foldTorus p.1 p.2 2) _ (t, y) :=
    (c 1).mul_const (4 : ℝ)⁻¹
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  rw [e0.fderiv] at k0
  rw [e1.fderiv] at k1
  rw [e2.fderiv] at k2
  simp at k0 k1 k2
  have hpos : 0 < 1 + y 0 / 2 := by
    have h := PiLp.norm_apply_le y 0
    rw [Real.norm_eq_abs] at h
    linarith [(abs_le.1 (h.trans hy)).1]
  have a : v.2 0 = 0 := by
    linear_combination 2 * Real.sin t * k0 + 2 * Real.cos t * k1 -
      v.2 0 * Real.sin_sq_add_cos_sq t
  have b : (1 + y 0 / 2) * v.1 = 0 := by
    linear_combination Real.cos t * k0 - Real.sin t * k1 -
      (1 + y 0 / 2) * v.1 * Real.sin_sq_add_cos_sq t
  refine Prod.ext ((mul_eq_zero.1 b).resolve_left hpos.ne') ?_
  ext k
  fin_cases k
  · simpa using a
  · simpa using k2

/-- The trace of the rotation around the circles. -/
def foldDatum : CylinderDatum foldAtlas ∅ ∅ where
  l := 1
  q _ := foldTorus
  marked _ := false
  h p := traceFun (p.2 0)
  μ := densityBump.normed volume
  contMDiff_q _ := contDiff_foldTorus.contMDiff
  periodic_q _ y t := by simp [foldTorus]
  immersion_q _ t _ hy := injective_mfderiv_foldTorus t hy
  regular_q _ _ _ _ := id
  marked_q _ _ _ h := Bool.noConfusion h
  base_q _ _ _ _ := rfl
  contDiff_h := by
    simp only [traceFun_eq]
    exact ContDiff.sum fun k _ => (contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
      (E := fun _ : Fin 3 => ℝ) (i := k)).comp
        (((contDiff_apply ℝ End3 (0 : Fin 1)).comp contDiff_snd).clm_apply contDiff_const)
  invariant_h g R hg u v := traceFun_conj hg (v 0)
  contDiff_μ := densityBump.contDiff_normed
  nonneg_μ _ := densityBump.nonneg_normed _
  support_μ := ⟨1 / 2, by norm_num, fun _ => density_eq_zero⟩
  integral_μ := densityBump.integral_normed

/-- The value on the circle of radius `1 + y₀ / 2`: its rotation is by `c π` times the square of
the radius. -/
theorem value_foldDatum (c : ℝ) {y : Disc} (hy : ‖y‖ ≤ 1) :
    foldDatum.value foldSpin (foldForm c) y =
      1 + 2 * Real.cos (c * (Real.pi * (1 + y 0 / 2) ^ 2)) := by
  set r := 1 + y 0 / 2 with hr
  set φ : ℝ → ℝ := fun t => -(c * r ^ 2) * (t / 2 + Real.sin (2 * t) / 4) with hφdef
  have hφ : ∀ t, HasDerivAt φ (-(c * r ^ 2) * Real.cos t ^ 2) t := fun t => by
    refine ((((hasDerivAt_id t).div_const 2).add
      ((((hasDerivAt_id t).const_mul 2).sin).div_const 4)).const_mul _).congr_deriv ?_
    dsimp only [id]
    rw [Real.cos_two_mul]
    ring
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have hend : φ (2 * Real.pi) = -(c * (Real.pi * r ^ 2)) := by
    have h4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi 4
    simp only [hφdef, h4]
    ring
  have hcont : Continuous rotation :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_rotation t).continuousAt
  refine value_eq_of_isValue foldDatum foldSpin (isConnection_foldForm c) hy
    ⟨(false, ∅), foldTorus 0 y, fun _ => 1, fun _ => rotation (φ (2 * Real.pi)),
      ⟨fun h => Bool.noConfusion h, isFree_empty _⟩, fun ⟨_, hk⟩ => Bool.noConfusion hk,
      fun k => ⟨by simp [foldAtlas, foldChart, foldSign, foldDatum], ?_,
        fun h => Bool.noConfusion h, fun _ => rfl⟩, ?_⟩
  · refine ⟨fun t _ _ => rotation (φ t), by simp [hφdef, rotation_zero], rfl,
      fun _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm, fun a b j γ _ _ hγ hm => ?_⟩
    refine ⟨(hcont.comp hφc).continuousOn, fun t ht => ?_⟩
    have hd : deriv γ t 0 = r * Real.cos t := by
      refine (hasDerivAt_coord_zero hγ ht).unique
        (((Real.hasDerivAt_sin t).const_mul r).congr_of_eventuallyEq ?_)
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      have := congrArg (fun p : Coord 3 => p 0) (hm s hs).2
      have h1 : foldSign j (γ s) 0 = 1 := foldSign_zero _ _
      simpa [foldAtlas, foldChart, h1, foldDatum, foldTorus, hr] using this
    have hflux : foldFlux (foldChart j (γ t)) = r * Real.cos t := by
      rw [show foldChart j (γ t) = foldTorus t y from (hm t (Ioo_subset_Icc_self ht)).2,
        foldFlux, foldBump.one_of_mem_closedBall (Metric.mem_closedBall.2 (dist_foldTorus t hy))]
      simp [foldTorus, hr]
    refine ((hasDerivAt_rotation _).scomp t (hφ t)).congr_deriv ?_
    simp only [Fin.sum_univ_three, foldForm, hflux, hd]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [smul_smul]
    module
  · show _ = traceFun (rotation (φ (2 * Real.pi)))
    rw [hend, traceFun_rotation, Real.cos_neg]

/-- At a small positive parameter the cylinder function is less than at the product connection. -/
theorem eval_foldDatum_lt :
    foldDatum.eval foldSpin (foldForm (1 / 8)) < foldDatum.eval foldSpin (foldForm 0) := by
  set k := 1 + 2 * Real.cos (Real.pi / 32)
  have hk : k < 3 := by
    have h : Real.cos (Real.pi / 32) < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith [Real.pi_pos]) (by positivity)
    simp only [Real.cos_zero] at h
    simp only [k]
    linarith
  have h0 : foldDatum.eval foldSpin (foldForm 0) = 3 := eval_eq_of_value _ _ _ _ fun y hy => by
    rw [value_foldDatum 0 hy]
    simp
    norm_num
  set μ := densityBump.normed (volume : Measure Disc)
  have hμ : Integrable μ := densityBump.integrable_normed
  set v : Disc → ℝ := fun y => 1 + 2 * Real.cos (1 / 8 * (Real.pi * (1 + y 0 / 2) ^ 2))
  have he : foldDatum.eval foldSpin (foldForm (1 / 8)) = ∫ y, v y * μ y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show _ * μ y = _
    by_cases hy : ‖y‖ ≤ 1
    · rw [value_foldDatum _ hy]
    · simp [μ, density_eq_zero (show 1 / 2 ≤ ‖y‖ by linarith [not_le.1 hy])]
  have hv : Integrable fun y => v y * μ y := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      densityBump.hasCompactSupport_normed.mul_left
    exact (by fun_prop : Continuous v).mul (densityBump.contDiff_normed (n := 0)).continuous
  rw [he, h0]
  refine (integral_mono hv (hμ.const_mul k) fun y => ?_).trans_lt ?_
  · by_cases hy : ‖y‖ ≤ 1 / 2
    · refine mul_le_mul_of_nonneg_right ?_ (densityBump.nonneg_normed y)
      have h := PiLp.norm_apply_le y 0
      rw [Real.norm_eq_abs] at h
      obtain ⟨a, b⟩ := abs_le.1 (h.trans hy)
      have l1 : (1 / 4 : ℝ) ≤ (1 + y 0 / 2) ^ 2 := by nlinarith
      have l2 : (1 + y 0 / 2) ^ 2 ≤ 4 := by nlinarith
      have : Real.cos (1 / 8 * (Real.pi * (1 + y 0 / 2) ^ 2)) ≤ Real.cos (Real.pi / 32) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith [mul_le_mul_of_nonneg_left l2 Real.pi_pos.le, Real.pi_pos])
          (by linarith [mul_le_mul_of_nonneg_left l1 Real.pi_pos.le])
      simp only [v, k]
      linarith
    · simp [μ, density_eq_zero (not_le.1 hy).le]
  · rw [integral_const_mul, densityBump.integral_normed, mul_one]
    exact hk

/-! ### The two sheets -/

/-- The sheet over the ball in the positive half space. -/
def foldSheet : Set (Coord 3) := Metric.closedBall foldCentre 3

/-- The other sheet. -/
def foldSheet' : Set (Coord 3) := signAct foldTurn '' foldSheet

/-- The sheets are compact, consist of regular points of the fold, and lie one to one over the
ball; they do not meet. -/
theorem foldSheets :
    IsCompact foldSheet ∧ IsCompact foldSheet' ∧
      (∀ x ∈ foldSheet ∪ foldSheet', foldAtlas.IsRegularPoint true x) ∧
      InjOn (foldChart true) foldSheet ∧ InjOn (foldChart true) foldSheet' ∧
      foldChart true '' foldSheet = foldSheet ∧ foldChart true '' foldSheet' = foldSheet ∧
      Disjoint foldSheet foldSheet' := by
  have hp : ∀ x ∈ foldSheet, 0 < x 1 := fun x hx => pos_of_mem_ball hx
  have hn : ∀ x ∈ foldSheet', x 1 < 0 := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [foldTurn] using hp x hx
  have e : ∀ x ∈ foldSheet, foldChart true x = x := fun x hx => by
    simp [foldChart, foldSign, not_lt.2 (hp x hx).le]
  have e' : ∀ x ∈ foldSheet, foldChart true (signAct foldTurn x) = x := fun x hx => by
    have h := hn _ (mem_image_of_mem _ hx)
    simp only [foldChart, foldSign, h, and_self, if_true, WebAtlas.signAct_self]
  refine ⟨isCompact_closedBall _ _, (isCompact_closedBall _ _).image
    (GaugeAnalysis.contDiff_signAct _).continuous, fun x hx => ?_, fun a ha b hb h => ?_,
    ?_, ?_, ?_, ?_⟩
  · have hd : x ∈ foldDomain true := fun _ =>
      hx.elim (fun h => (hp x h).ne') fun h => (hn x h).ne
    exact ⟨hd, isFree_fold hd⟩
  · rwa [e a ha, e b hb] at h
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [e' a ha, e' b hb] at h
    rw [h]
  · exact (image_congr e).trans (image_id' _)
  · rw [foldSheet', image_image]
    exact (image_congr e').trans (image_id' _)
  · exact Set.disjoint_left.2 fun x h h' => (lt_asymm (hp x h) (hn x h'))

/-- Away from the ball the direction `β J dx₀` vanishes. -/
theorem foldForm_eq_zero (j : Bool) {y : Coord 3} (h : foldChart j y ∉ foldSheet) :
    foldForm 1 j y = 0 := funext fun μ => by
  have := foldFlux_eq_zero (not_le.1 (show ¬ dist (foldChart j y) foldCentre ≤ 3 from h)).le
  simp [foldForm, this, zero_smul_end]

/-- **The gradient pairs with each sheet of a chart, not with both together.**  Somewhere along
the line of connections the integral of the density of the gradient and the direction over both
sheets is not the derivative of the cylinder function. -/
theorem exists_gradient_sheets :
    ∃ c ν, Perturbation.IsGradient [(1, foldDatum)] foldMetric foldSpin (foldForm c) ν ∧
      ¬ HasDerivAt
        (fun s : ℝ => Perturbation.eval [(1, foldDatum)] foldSpin (foldForm c + s • foldForm 1))
        (∫ x in foldSheet ∪ foldSheet',
          Perturbation.innerDensity foldMetric true ν (foldForm 1) x) 0 := by
  obtain ⟨hK, hK', hreg, hinj, hinj', him, him', hdisj⟩ := foldSheets
  set f : ℝ → ℝ := fun c => foldDatum.eval foldSpin (foldForm c)
  have he : ∀ c, (fun s : ℝ => Perturbation.eval [(1, foldDatum)] foldSpin
      (foldForm c + s • foldForm 1)) = fun s => f (c + s) := fun c => funext fun s => by
    simp [Perturbation.eval, foldForm_add, f]
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have hflat : ∀ c, HasDerivAt f 0 c := fun c => by
    obtain ⟨ν, hν⟩ := exists_isGradient [(1, foldDatum)] foldMetric foldSpin
      (isConnection_foldForm c)
    have h1 := hν.2 true foldSheet hK (fun x hx => hreg x (Or.inl hx)) hinj _
      (isOneForm_foldForm 1) fun j y _ hy => foldForm_eq_zero j (him ▸ hy)
    have h2 := hν.2 true foldSheet' hK' (fun x hx => hreg x (Or.inr hx)) hinj' _
      (isOneForm_foldForm 1) fun j y _ hy => foldForm_eq_zero j (him' ▸ hy)
    have hi : ∀ {K : Set (Coord 3)}, IsCompact K → K ⊆ foldSheet ∪ foldSheet' →
        IntegrableOn (Perturbation.innerDensity foldMetric true ν (foldForm 1)) K :=
      fun hK hs => integrableOn_innerDensity foldMetric hν.1 (isOneForm_foldForm 1) hK
        fun x hx => (hreg x (hs hx)).1
    have h12 := h c ν hν
    rw [setIntegral_union hdisj hK'.measurableSet (hi hK subset_union_left)
      (hi hK' subset_union_right)] at h12
    have h0 : ∫ x in foldSheet', Perturbation.innerDensity foldMetric true ν (foldForm 1) x = 0 :=
      by linarith [h12.unique h1]
    rw [h0, he] at h2
    have h2' : HasDerivAt (fun s => f (c + s)) 0 (c - c) := by simpa using h2
    simpa using h2'.comp_sub_const c c
  have := is_const_of_deriv_eq_zero (fun c => (hflat c).differentiableAt)
    (fun c => (hflat c).deriv) (1 / 8) 0
  exact absurd this eval_foldDatum_lt.ne

end GaugeAnalysis.WebsExamples

end
