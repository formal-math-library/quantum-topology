/-
Four charts of the bifold of the empty web: the double covers over two axes.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Sphere
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SharpAtlas

/-!
# The bifold of the empty web in four charts

A point `(t, u)` of a band in space goes to the point of the pair `(exp (2 i t), u²)` or of the
pair with the components exchanged.  Two bands for each order cover the 3-sphere.  The pair
`(exp (i t), u)` is the pair of square roots at the point of the chart.

## Main definitions

* `GaugeAnalysis.EmptyWebFlat.flatAtlas`: the atlas.
* `GaugeAnalysis.EmptyWebFlat.rootPair`: the square roots.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas

noncomputable section

namespace GaugeAnalysis.EmptyWebFlat

attribute [local instance] fact_four

/-- An exchange of the two components, or none. -/
def twist (s : Bool) (v : ℂ × ℂ) : ℂ × ℂ := if s then (v.2, v.1) else v

/-- The unit number of an angle. -/
def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

/-- The squares of a pair. -/
def squares (v : ℂ × ℂ) : ℂ × ℂ := (v.1 ^ 2, v.2 ^ 2)

/-- The middle of a band. -/
def bandMid : Bool → ℝ
  | false => 0
  | true => Real.pi / 2

/-- The band of a chart. -/
def band (i : Bool × Bool) : Set E3 := {x | |x 0 - bandMid i.2| < Real.pi / 2}

/-- The square roots at a point of a chart. -/
def rootPair (i : Bool × Bool) (x : E3) : ℂ × ℂ := twist i.1 (phase (x 0), (split x).2)

/-- The map of a band before folding. -/
def bandPoint (r : ℝ) (i : Bool × Bool) (z : E3) : ThreeSphere :=
  rayPoint r (twist i.1 (phase (2 * z 0), (split z).2))

/-- Its inverse, on the ambient space. -/
def bandInv (r : ℝ) (i : Bool × Bool) (p : Four) : E3 :=
  split.symm
    (bandMid i.2 +
        (Complex.log (phase (-(2 * bandMid i.2)) * (twist i.1 (linkPair r p)).1)).im / 2,
      (‖(twist i.1 (linkPair r p)).1‖⁻¹ : ℝ) • (twist i.1 (linkPair r p)).2)

/-- The chart. -/
def coverPoint (r : ℝ) (i : Bool × Bool) (x : E3) : ThreeSphere :=
  rayPoint r (squares (rootPair i x))

variable {r : ℝ} {i j : Bool × Bool}

theorem twist_twist (s : Bool) (v : ℂ × ℂ) : twist s (twist s v) = v := by cases s <;> rfl

theorem twist_smul (s : Bool) (l : ℝ) (v : ℂ × ℂ) : twist s (l • v) = l • twist s v := by
  cases s <;> rfl

theorem twist_squares (s : Bool) (v : ℂ × ℂ) : twist s (squares v) = squares (twist s v) := by
  cases s <;> rfl

theorem squares_smul (l : ℝ) (v : ℂ × ℂ) : squares (l • v) = l ^ 2 • squares v := by
  simp [squares, smul_pow, -Complex.real_smul]

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem phase_ne_zero (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  rw [phase, phase, phase, ← Complex.exp_add, Complex.ofReal_add, add_mul]

theorem phase_two_mul (t : ℝ) : phase (2 * t) = phase t ^ 2 := by
  rw [two_mul, phase_add, pow_two]

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem split_symm_zero (v : ℝ × ℂ) : (split.symm v) 0 = v.1 :=
  (congrArg Prod.fst (split.apply_symm_apply v) : (split (split.symm v)).1 = v.1)

theorem twist_ne_zero (s : Bool) {v : ℂ × ℂ} (h : v.1 ≠ 0) : twist s v ≠ 0 := by
  intro e
  cases s <;> simp [twist, Prod.ext_iff] at e <;> exact h (by first | exact e.1 | exact e.2)

theorem squares_rootPair_ne_zero (i : Bool × Bool) (x : E3) : squares (rootPair i x) ≠ 0 := by
  rw [rootPair, ← twist_squares]
  exact twist_ne_zero _ (pow_ne_zero 2 (phase_ne_zero _))

theorem coverPoint_eq (r : ℝ) (i : Bool × Bool) (x : E3) :
    coverPoint r i x = bandPoint r i (WebAtlas.sq x) := by
  rw [coverPoint, bandPoint, rootPair, ← twist_squares, squares, WebAtlas.sq, split_symm_zero,
    split.apply_symm_apply, phase_two_mul]
  rfl

theorem contDiff_twist (s : Bool) : ContDiff ℝ ∞ (twist s) := by
  cases s
  · exact contDiff_id
  · exact contDiff_snd.prodMk contDiff_fst

theorem contDiff_phase : ContDiff ℝ ∞ phase :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem contDiff_rootPair (i : Bool × Bool) : ContDiff ℝ ∞ (rootPair i) :=
  (contDiff_twist i.1).comp
    ((contDiff_phase.comp (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).prodMk
      (contDiff_snd.comp split.contDiff))

theorem contDiff_coe_bandPoint (hr : 0 < r) (i : Bool × Bool) :
    ContDiff ℝ ∞ fun z => (bandPoint r i z : Four) := by
  have hne : ∀ z : E3, twist i.1 (phase (2 * z 0), (split z).2) ≠ 0 := fun z =>
    twist_ne_zero _ (phase_ne_zero _)
  have h : ContDiff ℝ ∞ fun z : E3 => twist i.1 (phase (2 * z 0), (split z).2) :=
    (contDiff_twist i.1).comp ((contDiff_phase.comp (contDiff_const.mul
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff)).prodMk
        (contDiff_snd.comp split.contDiff))
  have h' := (contDiffOn_rayValue hr).comp_contDiff h hne
  rw [show (fun z => (bandPoint r i z : Four)) =
    rayValue r ∘ fun z : E3 => twist i.1 (phase (2 * z 0), (split z).2) from
      funext fun z => coe_rayPoint hr (hne z)]
  exact h'

theorem contDiff_coe_coverPoint (hr : 0 < r) (i : Bool × Bool) :
    ContDiff ℝ ∞ fun x => (coverPoint r i x : Four) := by
  simp only [coverPoint_eq]
  exact (contDiff_coe_bandPoint hr i).comp contDiff_sq

theorem contMDiff_coverPoint (hr : 0 < r) (i : Bool × Bool) :
    ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ (coverPoint r i) :=
  (contMDiff_iff_contDiff.2 (contDiff_coe_coverPoint hr i)).codRestrict_sphere
    fun x => (coverPoint r i x).2

/-- The points of the sphere covered by a band. -/
def bandImage (r : ℝ) (i : Bool × Bool) : Set Four :=
  {p | phase (-(2 * bandMid i.2)) * (twist i.1 (linkPair r p)).1 ∈ Complex.slitPlane}

theorem isOpen_bandImage (r : ℝ) (i : Bool × Bool) : IsOpen (bandImage r i) :=
  Complex.isOpen_slitPlane.preimage (continuous_const.mul
    (continuous_fst.comp ((contDiff_twist i.1).comp (contDiff_linkPair r)).continuous))

theorem contDiffOn_bandInv (r : ℝ) (i : Bool × Bool) :
    ContDiffOn ℝ ∞ (bandInv r i) (bandImage r i) := by
  have hv := (contDiff_twist i.1).comp (contDiff_linkPair r)
  have h1 := hv.fst
  have h2 := hv.snd
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hne : (twist i.1 (linkPair r p)).1 ≠ 0 := fun h => Complex.slitPlane_ne_zero hp (by simp [h])
  have hlog : ContDiffAt ℝ ∞ Complex.log
      (phase (-(2 * bandMid i.2)) * (twist i.1 (linkPair r p)).1) :=
    ((analyticAt_clog hp).restrictScalars (𝕜 := ℝ)).contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun q => Complex.log
      (phase (-(2 * bandMid i.2)) * (twist i.1 (linkPair r q)).1)) p :=
    ContDiffAt.comp (g := Complex.log) p hlog (contDiffAt_const.mul h1.contDiffAt)
  exact split.symm.contDiff.contDiffAt.comp p
    ((contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp p ha).div_const _)).prodMk
      (((h1.contDiffAt.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul h2.contDiffAt))

theorem bandPoint_mem (hr : 0 < r) {z : E3} (hz : z ∈ band i) :
    (bandPoint r i z : Four) ∈ bandImage r i ∧ bandInv r i (bandPoint r i z) = z := by
  set v := twist i.1 (phase (2 * z 0), (split z).2) with hv
  have hne : v ≠ 0 := twist_ne_zero _ (phase_ne_zero _)
  have hτ := rayTime_pos hr hne
  have hp : twist i.1 (linkPair r (bandPoint r i z : Four)) =
      rayTime r v • (phase (2 * z 0), (split z).2) := by
    rw [bandPoint, ← hv, linkPair_rayPoint hr hne, twist_smul, hv, twist_twist]
  have ha : phase (-(2 * bandMid i.2)) * (twist i.1 (linkPair r (bandPoint r i z : Four))).1 =
      (rayTime r v : ℂ) * phase (2 * (z 0 - bandMid i.2)) := by
    rw [hp, Prod.smul_fst, Complex.real_smul, mul_left_comm, ← phase_add]
    congr 2
    ring
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |z 0 - bandMid i.2| < Real.pi / 2 from hz)
  have harg : ((rayTime r v : ℂ) * phase (2 * (z 0 - bandMid i.2))).arg =
      2 * (z 0 - bandMid i.2) := by
    rw [Complex.arg_real_mul _ hτ, phase, Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith
  refine ⟨?_, ?_⟩
  · show _ ∈ Complex.slitPlane
    rw [ha, Complex.mem_slitPlane_iff_arg, harg]
    exact ⟨by linarith, mul_ne_zero (Complex.ofReal_ne_zero.2 hτ.ne') (phase_ne_zero _)⟩
  · refine split.injective ?_
    rw [bandInv, split.apply_symm_apply, Complex.log_im, ha, harg, hp, Prod.smul_fst, Prod.smul_snd,
      norm_smul, norm_phase, mul_one, Real.norm_eq_abs, abs_of_pos hτ, inv_smul_smul₀ hτ.ne',
      split_apply]
    exact Prod.ext (by ring) rfl

theorem bandInv_mem (hr : 0 < r) {p : ThreeSphere} (hp : (p : Four) ∈ bandImage r i) :
    bandInv r i p ∈ band i ∧ bandPoint r i (bandInv r i p) = p := by
  set v := twist i.1 (linkPair r (p : Four)) with hv
  have hne : v.1 ≠ 0 := fun h => Complex.slitPlane_ne_zero hp (by rw [← hv, h, mul_zero])
  set w := phase (-(2 * bandMid i.2)) * v.1 with hw
  have h0 : (bandInv r i p) 0 = bandMid i.2 + w.arg / 2 := by
    rw [bandInv, split_symm_zero, Complex.log_im]
  refine ⟨?_, ?_⟩
  · show |(bandInv r i p) 0 - bandMid i.2| < _
    rw [h0, add_sub_cancel_left, abs_lt]
    have h1 := Complex.neg_pi_lt_arg w
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.1 hp).1
    constructor <;> linarith
  · have hn : ‖w‖ = ‖v.1‖ := by rw [hw, norm_mul, norm_phase, one_mul]
    have key : ((‖v.1‖ : ℝ) : ℂ) * phase (2 * (bandMid i.2 + w.arg / 2)) = v.1 := by
      rw [mul_add, phase_add, mul_left_comm, ← hn, show 2 * (w.arg / 2) = w.arg by ring, phase,
        phase, Complex.norm_mul_exp_arg_mul_I, hw, ← mul_assoc, phase, ← Complex.exp_add]
      simp
    have hpair : (phase (2 * (bandInv r i p) 0), (split (bandInv r i p)).2) = ‖v.1‖⁻¹ • v := by
      refine Prod.ext ?_ ?_
      · show phase (2 * (bandInv r i p) 0) = ‖v.1‖⁻¹ • v.1
        rw [h0, eq_inv_smul_iff₀ (norm_ne_zero_iff.2 hne), Complex.real_smul, key]
      · rw [bandInv, split.apply_symm_apply]
        rfl
    rw [bandPoint, hpair, twist_smul, hv, twist_twist,
      rayPoint_smul hr (linkPair_ne_zero hr p) (inv_pos.2 (norm_pos_iff.2 hne)),
      rayPoint_linkPair hr]

/-- A band as a homeomorphism onto an open part of the sphere. -/
def bandMap (hr : 0 < r) (i : Bool × Bool) : OpenPartialHomeomorph E3 ThreeSphere where
  toFun := bandPoint r i
  invFun p := bandInv r i p
  source := band i
  target := Subtype.val ⁻¹' bandImage r i
  map_source' _ hz := (bandPoint_mem hr hz).1
  map_target' _ hp := (bandInv_mem hr hp).1
  left_inv' _ hz := (bandPoint_mem hr hz).2
  right_inv' _ hp := (bandInv_mem hr hp).2
  open_source := isOpen_lt
    (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.sub continuous_const).abs)
    continuous_const
  open_target := (isOpen_bandImage r i).preimage continuous_subtype_val
  continuousOn_toFun :=
    ((continuous_induced_rng.2 (contDiff_coe_bandPoint hr i).continuous)).continuousOn
  continuousOn_invFun := (contDiffOn_bandInv r i).continuousOn.comp
    continuous_subtype_val.continuousOn fun _ hp => hp

theorem sq_mem_band {x : E3} (hx : x ∈ band i) : WebAtlas.sq x ∈ band i := by
  show |(WebAtlas.sq x) 0 - _| < _
  rw [WebAtlas.sq, split_symm_zero]
  exact hx

theorem convex_band (i : Bool × Bool) : Convex ℝ (band i) := by
  intro x hx y hy a b ha hb hab
  show |(a • x + b • y) 0 - bandMid i.2| < _
  have e : (a • x + b • y) 0 - bandMid i.2 =
      a * (x 0 - bandMid i.2) + b * (y 0 - bandMid i.2) := by
    simp
    linear_combination bandMid i.2 * hab
  rw [e]
  have hx' : |x 0 - bandMid i.2| < Real.pi / 2 := hx
  have hy' : |y 0 - bandMid i.2| < Real.pi / 2 := hy
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases ha.eq_or_lt with rfl | ha
  · simp_all
  · calc a * |x 0 - bandMid i.2| + b * |y 0 - bandMid i.2|
        < a * (Real.pi / 2) + b * (Real.pi / 2) :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' ha)
            (mul_le_mul_of_nonneg_left hy'.le hb)
      _ = Real.pi / 2 := by rw [← add_mul, hab, one_mul]

/-- Over one point the squares are on one ray. -/
theorem squares_eq_of_coverPoint_eq (hr : 0 < r) {x y : E3}
    (h : coverPoint r i x = coverPoint r j y) :
    ∃ l : ℝ, 0 < l ∧ squares (rootPair j y) = l • squares (rootPair i x) :=
  (rayPoint_eq_iff hr (squares_rootPair_ne_zero i x) (squares_rootPair_ne_zero j y)).1 h

/-- In charts of one order the squares are equal. -/
theorem squares_eq_of_same (hr : 0 < r) (hs : i.1 = j.1) {x y : E3}
    (h : coverPoint r i x = coverPoint r j y) :
    phase (y 0) ^ 2 = phase (x 0) ^ 2 ∧ (split y).2 ^ 2 = (split x).2 ^ 2 := by
  obtain ⟨l, hl, e⟩ := squares_eq_of_coverPoint_eq hr h
  rw [rootPair, rootPair, ← twist_squares, ← twist_squares, hs, ← twist_smul] at e
  have e' := congrArg (twist j.1) e
  rw [twist_twist, twist_twist] at e'
  have e1 : phase (y 0) ^ 2 = l • phase (x 0) ^ 2 := congrArg Prod.fst e'
  have e2 : (split y).2 ^ 2 = l • (split x).2 ^ 2 := congrArg Prod.snd e'
  have hl1 : l = 1 := by
    have := congrArg norm e1
    rw [norm_smul, norm_pow, norm_pow, norm_phase, norm_phase, one_pow, mul_one,
      Real.norm_eq_abs, abs_of_pos hl] at this
    exact this.symm
  subst hl1
  exact ⟨by simpa using e1, by simpa using e2⟩

theorem coverPoint_mem_sharpSet_iff (hr : 0 < r) (x : E3) :
    coverPoint r i x ∈ sharpSet Web.empty r ↔ ¬ IsFree ({1, 2} : Finset (Fin 3)) x := by
  have h := squares_rootPair_ne_zero i x
  have hτ := (rayTime_pos hr h).ne'
  rw [mem_sharpSet_iff hr, coverPoint, linkPair_rayPoint hr h, Prod.smul_fst, Prod.smul_snd,
    isFree_pair, not_not]
  simp only [smul_eq_zero, hτ, false_or]
  obtain ⟨s, e⟩ := i
  cases s <;> simp [squares, rootPair, twist, phase_ne_zero]

theorem exists_coverPoint (hr : 0 < r) (p : ThreeSphere) :
    ∃ i, ∃ x ∈ band i, coverPoint r i x = p := by
  obtain ⟨s, hs⟩ : ∃ s, (twist s (linkPair r (p : Four))).1 ≠ 0 := by
    by_contra h
    push Not at h
    exact linkPair_ne_zero hr p (Prod.ext (h false) (h true))
  have hslit : (twist s (linkPair r (p : Four))).1 ∈ Complex.slitPlane ∨
      -(twist s (linkPair r (p : Four))).1 ∈ Complex.slitPlane := by
    simp only [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, ne_eq, neg_eq_zero,
      Left.neg_pos_iff]
    rcases lt_trichotomy (twist s (linkPair r (p : Four))).1.re 0 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr fun h' => hs (Complex.ext h h'))
    · exact Or.inl (Or.inl h)
  obtain ⟨i, hi⟩ : ∃ i : Bool × Bool, (p : Four) ∈ bandImage r i := by
    rcases hslit with h | h
    · exact ⟨(s, false), by simpa [bandImage, bandMid, phase_zero] using h⟩
    · refine ⟨(s, true), ?_⟩
      have e : phase (-(2 * bandMid true)) = -1 := by
        simp [phase, bandMid, mul_div_cancel₀, Complex.exp_neg]
      simpa [bandImage, e] using h
  obtain ⟨hz, hzp⟩ := bandInv_mem hr hi
  obtain ⟨z, hzz⟩ : ∃ z, WebAtlas.sq z = bandInv r i p := by
    obtain ⟨u, hu⟩ := (Complex.isOpenQuotientMap_pow 2).surjective (split (bandInv r i p)).2
    refine ⟨split.symm ((split (bandInv r i p)).1, u), split.injective ?_⟩
    rw [WebAtlas.sq, split.apply_symm_apply, split.apply_symm_apply]
    exact Prod.ext rfl hu
  refine ⟨i, z, ?_, by rw [coverPoint_eq, hzz, hzp]⟩
  have h0 : (WebAtlas.sq z) 0 = z 0 := by rw [WebAtlas.sq, split_symm_zero]; rfl
  show |z 0 - _| < _
  rw [← h0, hzz]
  exact hz

/-- A change of charts. -/
theorem exists_coverLift (hr : 0 < r) {x : E3} (hx : x ∈ band i) {y : E3} (hy : y ∈ band j)
    (h : coverPoint r i x = coverPoint r j y) :
    ∃ (U : Set E3) (ψ : E3 → E3), IsOpen U ∧ x ∈ U ∧ U ⊆ band i ∧ ψ x = y ∧
      MapsTo ψ U (band j) ∧ ContDiffOn ℝ ∞ ψ U ∧
        ∀ q ∈ U, coverPoint r j (ψ q) = coverPoint r i q := by
  have hi : IsOpen (band i) := (bandMap hr i).open_source
  have hj : IsOpen (band j) := (bandMap hr j).open_source
  by_cases hs : i.1 = j.1
  · obtain ⟨e1, e2⟩ := squares_eq_of_same hr hs h
    obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ (split y).2 = ε • (split x).2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with e | e
      · exact ⟨1, by norm_num, by simpa using e⟩
      · exact ⟨-1, by norm_num, by simpa using e⟩
    let ψ : E3 → E3 := fun q => split.symm (q 0 + (y 0 - x 0), ε • (split q).2)
    have hψ : ContDiff ℝ ∞ ψ := split.symm.contDiff.comp
      (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.add contDiff_const).prodMk
        ((contDiff_snd.comp split.contDiff).const_smul ε))
    have hψx : ψ x = y := split.injective <| by
      rw [split.apply_symm_apply, add_sub_cancel]
      exact Prod.ext rfl he.symm
    refine ⟨band i ∩ ψ ⁻¹' band j, ψ, hi.inter (hj.preimage hψ.continuous),
      ⟨hx, by rw [mem_preimage, hψx]; exact hy⟩, inter_subset_left, hψx, fun q hq => hq.2,
      hψ.contDiffOn, fun q _ => ?_⟩
    have hsq : squares (phase ((ψ q) 0), (split (ψ q)).2) = squares (phase (q 0), (split q).2) := by
      refine Prod.ext ?_ ?_
      · show phase ((ψ q) 0) ^ 2 = phase (q 0) ^ 2
        rw [show (ψ q) 0 = q 0 + (y 0 - x 0) from split_symm_zero _, phase_add, mul_pow,
          show phase (y 0 - x 0) ^ 2 = 1 by
            refine mul_left_cancel₀ (pow_ne_zero 2 (phase_ne_zero (x 0))) ?_
            rw [← mul_pow, ← phase_add, add_sub_cancel, mul_one, e1], mul_one]
      · show (split (ψ q)).2 ^ 2 = (split q).2 ^ 2
        rw [show (split (ψ q)).2 = ε • (split q).2 from
          congrArg Prod.snd (split.apply_symm_apply _), smul_pow, hε, one_smul]
    rw [coverPoint, coverPoint, rootPair, rootPair, ← twist_squares, hsq, twist_squares, hs]
  · obtain ⟨l, hl, e⟩ := squares_eq_of_coverPoint_eq hr h
    have hsw : ∀ v : ℂ × ℂ, twist i.1 (twist j.1 v) = (v.2, v.1) := fun v => by
      revert hs
      cases i.1 <;> cases j.1 <;> simp [twist]
    rw [rootPair, rootPair, ← twist_squares, ← twist_squares, ← twist_smul] at e
    have e' := congrArg (twist i.1) e
    rw [hsw, twist_twist] at e'
    have e1 : (split y).2 ^ 2 = l • phase (x 0) ^ 2 := congrArg Prod.fst e'
    have e2 : phase (y 0) ^ 2 = l • (split x).2 ^ 2 := congrArg Prod.snd e'
    set a := (split x).2 with ha
    have hna : l * ‖a‖ ^ 2 = 1 := by
      have := congrArg norm e2
      rw [norm_smul, norm_pow, norm_pow, norm_phase, one_pow, Real.norm_eq_abs, abs_of_pos hl]
        at this
      exact this.symm
    have ha0 : a ≠ 0 := fun h0 => by rw [h0, norm_zero] at hna; norm_num at hna
    let O : Set E3 := {q | (split q).2 / a ∈ Complex.slitPlane}
    have hO : IsOpen O := Complex.isOpen_slitPlane.preimage
      ((continuous_snd.comp split.continuous).div_const a)
    let ψ : E3 → E3 := fun q => split.symm (y 0 + (Complex.log ((split q).2 / a)).im,
      (‖a‖ / ‖(split q).2‖) • ((split y).2 * phase (q 0 - x 0)))
    have hu : ∀ q ∈ O, (split q).2 ≠ 0 := fun q hq h0 =>
      Complex.slitPlane_ne_zero hq (by rw [h0, zero_div])
    have hψ : ContDiffOn ℝ ∞ ψ O := fun q hq => by
      refine ContDiffAt.contDiffWithinAt ?_
      have hs2 : ContDiffAt ℝ ∞ (fun q : E3 => (split q).2) q :=
        (contDiff_snd.comp split.contDiff).contDiffAt
      have hl : ContDiffAt ℝ ∞ (fun q : E3 => Complex.log ((split q).2 / a)) q :=
        ContDiffAt.comp (g := Complex.log) q
          ((analyticAt_clog hq).restrictScalars (𝕜 := ℝ)).contDiffAt (hs2.div_const a)
      exact split.symm.contDiff.contDiffAt.comp q
        ((contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp q hl)).prodMk
          ((contDiffAt_const.div (hs2.norm ℝ (hu q hq)) (norm_ne_zero_iff.2 (hu q hq))).smul
            (contDiffAt_const.mul (contDiff_phase.contDiffAt.comp q
              ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.sub
                contDiff_const).contDiffAt))))
    have hxO : (split x).2 / a ∈ Complex.slitPlane := by
      rw [div_self ha0]
      exact Complex.one_mem_slitPlane
    have hψx : ψ x = y := split.injective <| by
      rw [split.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · show y 0 + (Complex.log (a / a)).im = y 0
        rw [div_self ha0, Complex.log_one, Complex.zero_im, add_zero]
      · show (‖a‖ / ‖a‖) • ((split y).2 * phase (x 0 - x 0)) = (split y).2
        rw [div_self (norm_ne_zero_iff.2 ha0), one_smul, sub_self, phase_zero, mul_one]
    refine ⟨(band i ∩ O) ∩ ψ ⁻¹' band j, ψ, (hψ.continuousOn.mono inter_subset_right
      ).isOpen_inter_preimage (hi.inter hO) hj, ⟨⟨hx, hxO⟩, by rw [mem_preimage, hψx]; exact hy⟩,
      fun q hq => hq.1.1, hψx, fun q hq => hq.2, hψ.mono fun q hq => hq.1.2, fun q hq => ?_⟩
    set u := (split q).2 with hu'
    have hu0 : u ≠ 0 := hu q hq.1.2
    have hψ0 : (ψ q) 0 = y 0 + (Complex.log (u / a)).im := split_symm_zero _
    have hψ2 : (split (ψ q)).2 = (‖a‖ / ‖u‖) • ((split y).2 * phase (q 0 - x 0)) :=
      congrArg Prod.snd (split.apply_symm_apply _)
    have hunit : phase (Complex.log (u / a)).im = (‖a‖ / ‖u‖ : ℝ) • (u / a) := by
      have hd := Complex.norm_mul_exp_arg_mul_I (u / a)
      rw [Complex.log_im, phase]
      conv_rhs => rw [← hd]
      rw [Complex.real_smul, norm_div, ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_div_cancel₀ (norm_ne_zero_iff.2 hu0), div_self (norm_ne_zero_iff.2 ha0),
        Complex.ofReal_one, one_mul]
    have key : squares (phase ((ψ q) 0), (split (ψ q)).2) =
        (‖u‖ ^ 2)⁻¹ • (u ^ 2, phase (q 0) ^ 2) := by
      refine Prod.ext ?_ ?_
      · show phase ((ψ q) 0) ^ 2 = (‖u‖ ^ 2)⁻¹ • u ^ 2
        rw [hψ0, phase_add, mul_pow, e2, hunit, smul_pow, smul_mul_smul_comm, div_pow,
          mul_comm l, div_mul_eq_mul_div, mul_comm (‖a‖ ^ 2), hna, one_div, ← mul_pow,
          mul_div_cancel₀ _ ha0]
      · show (split (ψ q)).2 ^ 2 = (‖u‖ ^ 2)⁻¹ • phase (q 0) ^ 2
        rw [hψ2, smul_pow, mul_pow, e1, smul_mul_assoc, smul_smul, ← mul_pow, ← phase_add,
          add_sub_cancel, div_pow, div_mul_eq_mul_div, mul_comm (‖a‖ ^ 2), hna, one_div]
    have hji : twist j.1 (squares (phase ((ψ q) 0), (split (ψ q)).2)) =
        (‖u‖ ^ 2)⁻¹ • twist i.1 (squares (phase (q 0), u)) := by
      rw [key, twist_smul]
      congr 1
      revert hs
      cases i.1 <;> cases j.1 <;> simp [twist, squares]
    rw [coverPoint, coverPoint, rootPair, rootPair, ← twist_squares, ← twist_squares, hji]
    exact rayPoint_smul hr (twist_squares i.1 _ ▸ squares_rootPair_ne_zero i q)
      (inv_pos.2 (sq_pos_of_pos (norm_pos_iff.2 hu0)))

theorem bijective_mfderiv_coverPoint (hr : 0 < r) {x : E3} (hx : x ∈ band i)
    (hf : IsFree ({1, 2} : Finset (Fin 3)) x) :
    Function.Bijective (mfderiv 𝓘(ℝ, E3) (𝓡 3) (coverPoint r i) x) := by
  have hd : IsDiffeoAt WebAtlas.sq x := isDiffeoAt_sq hf
  have hinv : (fun q => bandInv r i (coverPoint r i q : Four)) =ᶠ[𝓝 x] WebAtlas.sq := by
    filter_upwards [(bandMap hr i).open_source.mem_nhds hx] with q hq
    rw [coverPoint_eq]
    exact (bandPoint_mem hr (sq_mem_band hq)).2
  have hF : DifferentiableAt ℝ (fun q => (coverPoint r i q : Four)) x :=
    (contDiff_coe_coverPoint hr i).differentiable (by simp) x
  have hG : DifferentiableAt ℝ (bandInv r i) (coverPoint r i x : Four) :=
    ((contDiffOn_bandInv r i).contDiffAt ((isOpen_bandImage r i).mem_nhds
      (by rw [coverPoint_eq]; exact (bandPoint_mem hr (sq_mem_band hx)).1))).differentiableAt
        (by simp)
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Four) (Subtype.val : ThreeSphere → Four)
      (coverPoint r i x) := (contMDiff_coe_sphere (m := ∞) _).mdifferentiableAt (by simp)
  have hS : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (coverPoint r i) x :=
    (contMDiff_coverPoint hr i x).mdifferentiableAt (by simp)
  have e1 : fderiv ℝ (fun q => (coverPoint r i q : Four)) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, Four) (Subtype.val : ThreeSphere → Four) (coverPoint r i x)).comp
        (mfderiv 𝓘(ℝ, E3) (𝓡 3) (coverPoint r i) x) := by
    rw [← mfderiv_comp x hc hS, mfderiv_eq_fderiv]
    rfl
  have e2 : (fderiv ℝ (bandInv r i) (coverPoint r i x : Four)).comp
      (fderiv ℝ (fun q => (coverPoint r i q : Four)) x) = fderiv ℝ WebAtlas.sq x := by
    rw [← fderiv_comp x hG hF]
    exact hinv.fderiv_eq
  have inj : Function.Injective (mfderiv 𝓘(ℝ, E3) (𝓡 3) (coverPoint r i) x) := by
    intro v v' h
    refine hd.2.injective ?_
    rw [← e2, e1]
    exact congrArg (fderiv ℝ (bandInv r i) (coverPoint r i x : Four))
      (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, Four) (Subtype.val : ThreeSphere → Four) (coverPoint r i x)) h)
  let L : E3 →L[ℝ] E3 := mfderiv 𝓘(ℝ, E3) (𝓡 3) (coverPoint r i) x
  exact ⟨inj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 inj⟩

/-- The atlas of the four bands. -/
def flatAtlas (hr : 0 < r) : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet Web.empty r) where
  Index := Bool × Bool
  axes _ := {1, 2}
  card_axes _ := (Finset.card_le_univ _).trans (by simp)
  domain := band
  isOpen_domain i := (bandMap hr i).open_source
  stable_domain i s hs x hx := by
    show |(signAct s x) 0 - _| < _
    have h0 : s 0 = 1 := hs.1 0 (by simp)
    simpa [signAct, h0] using (show |x 0 - bandMid i.2| < _ from hx)
  chart := coverPoint r
  continuousOn_chart i := (contMDiff_coverPoint hr i).continuous.continuousOn
  isOpen_image i V hV hVd := by
    rw [show coverPoint r i = bandMap hr i ∘ WebAtlas.sq from funext (coverPoint_eq r i),
      image_comp]
    exact (bandMap hr i).isOpen_image_of_subset_source (isOpenMap_sq V hV)
      (image_subset_iff.2 fun x hx => sq_mem_band (hVd hx))
  chart_eq_iff i x hx y hy := by
    rw [← sq_eq_iff, coverPoint_eq, coverPoint_eq]
    exact (bandMap hr i).injOn.eq_iff (sq_mem_band hx) (sq_mem_band hy)
  chart_mem_iff _ x _ := coverPoint_mem_sharpSet_iff hr x
  exists_chart := exists_coverPoint hr
  contMDiffAt_chart i x _ _ := contMDiff_coverPoint hr i x
  bijective_mfderiv _ _ hx hf := bijective_mfderiv_coverPoint hr hx hf
  exists_lift _ _ _ hx _ hy h := exists_coverLift hr hx hy h

/-- The atlas has a metric. -/
theorem nonempty_metric_flatAtlas (hr : 0 < r) : Nonempty (BifoldMetric (flatAtlas hr)) :=
  nonempty_metric_sphere (flatAtlas hr) finite_empty fun i _ _ _ =>
    SmoothNear.of_contDiff (contDiff_coe_coverPoint hr i)

end GaugeAnalysis.EmptyWebFlat

end
