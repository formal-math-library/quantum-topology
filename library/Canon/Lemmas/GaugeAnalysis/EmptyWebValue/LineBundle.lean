/-
A flat connection with a parallel section over the bifold of the empty web.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Lift
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.Metric
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.GaugeAnalysis.WebCritical
import Canon.Lemmas.GaugeAnalysis.WebFlowLinesHessian

/-!
# The Hopf link without `w₂`

The meridians of both circles of the Hopf link may act by one half turn.  The flat connection with
this monodromy has a parallel section, the generator of the rotations about the axis, and a lift to
unit quaternions over all regular points.  So it is marked by each open set without an arc, and is
degenerate there.

## Main definitions

* `GaugeAnalysis.EmptyWebValue.lineBundle`: the bundle.
* `GaugeAnalysis.EmptyWebValue.lineLift`: the lift over the regular points.
* `GaugeAnalysis.EmptyWebValue.linePoint`: the marked connection.

## Main result

* `GaugeAnalysis.EmptyWebValue.not_isNondegenerate_linePoint`: the flat connection is degenerate.
-/

open scoped Manifold ContDiff Topology Quaternion ComplexConjugate
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas GaugeAnalysis.EmptyWebFlat
open FarTopology.Excision.ParallelFrame (conjTurn_apply vecPart)

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

variable {r : ℝ} {i j : Bool × Bool} {x y : E3}

/-! ### The bundle -/

/-- The product of the signs between the roots at two points. -/
def lineSign (i j : Bool × Bool) (x y : E3) : Bool :=
  Bool.xor (opposite (entry false (rootPair j y)) (entry false (rootPair i x)))
    (opposite (entry true (rootPair j y)) (entry true (rootPair i x)))

/-- The change of frames: one half turn for both signs. -/
def lineTurn (i j : Bool × Bool) (x y : E3) : End3 := kleinTurn (lineSign i j x y) false

private theorem xor_xor_xor_comm :
    ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  decide

/-- Round an edge the frames make the half turn. -/
private theorem lineTurn_neg (i : Bool × Bool) {q q' : E3}
    (hq : IsFree ({1, 2} : Finset (Fin 3)) q) (h0 : q' 0 = q 0)
    (h2 : (split q').2 = -(split q).2) : lineTurn i i q q' = kleinTurn true false := by
  show kleinTurn (Bool.xor _ _) _ = _
  rw [entry_rootPair, entry_rootPair, entry_rootPair, entry_rootPair, h0, h2]
  cases i.1 <;> simp [opposite_self, opposite_neg_self (isFree_pair.1 hq)]

/-- A sign change of order two with a fixed point turns the plane of the two axes by a half turn. -/
private theorem split_signAct {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup ({1, 2} : Finset (Fin 3)))
    (hne : s ≠ 1) (q : E3) :
    signAct s q 0 = q 0 ∧ (split (signAct s q)).2 = -(split q).2 := by
  have h0 : s 0 = 1 := hs.1 0 (by simp)
  have h12 := hs.2
  rw [Fin.prod_univ_three, h0, one_mul] at h12
  refine ⟨by simp [h0], ?_⟩
  rcases Int.units_eq_one_or (s 1) with e | e <;> rw [e] at h12
  · rw [one_mul] at h12
    exact absurd (funext fun k => by fin_cases k <;> assumption) hne
  · rw [neg_one_mul, neg_eq_iff_eq_neg] at h12
    apply Complex.ext <;> simp [split_apply, e, h12]

/-- The bundle whose meridians act by one half turn. -/
def lineBundle (hr : 0 < r) : BifoldBundle (flatAtlas hr) where
  transition := lineTurn
  isRotation i j x y _ _ _ := isRotation_kleinTurn _ _
  transition_self i x _ := by
    show kleinTurn (Bool.xor _ _) _ = 1
    rw [opposite_self, opposite_self, Bool.xor_false, kleinTurn_false]
  transition_comp i j l x y z hx hy _ hxy hyz := by
    show kleinTurn (Bool.xor _ _) _ * kleinTurn (Bool.xor _ _) _ = kleinTurn (Bool.xor _ _) _
    rw [kleinTurn_mul, Bool.xor_false,
      opposite_trans (sameRay_entry hr hyz false (entry_ne_zero j hy.2 _))
        (sameRay_entry hr hxy false (entry_ne_zero i hx.2 _)),
      opposite_trans (sameRay_entry hr hyz true (entry_ne_zero j hy.2 _))
        (sameRay_entry hr hxy true (entry_ne_zero i hx.2 _))]
    exact congrArg (kleinTurn · false) (xor_xor_xor_comm _ _ _ _)
  exists_extension i j U ψ h := by
    obtain ⟨c, hc, hc'⟩ := exists_sign hr h false
    obtain ⟨e, he, he'⟩ := exists_sign hr h true
    refine ⟨fun q => kleinTurn (Bool.xor (c q) (e q)) false, fun q hq => ?_, fun q hq hf => ?_⟩
    · refine ((contDiffAt_const (c := kleinTurn (Bool.xor (c q) (e q))
        false)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hc q hq, he q hq] with q' h1 h2
      rw [h1, h2]
    · show kleinTurn (Bool.xor (c q) (e q)) false = _
      rw [hc' q hq hf, he' q hq hf]
      rfl
  nontrivial_action i x hx s hs hne _ _ U h hU hxU hc hval := by
    obtain ⟨ht, hf⟩ := tendsto_free x
    have h1 : h x = kleinTurn true false := by
      refine tendsto_nhds_unique ((hc.continuousAt (hU.mem_nhds hxU)).tendsto.comp ht)
        ((tendsto_congr' ?_).2 tendsto_const_nhds)
      filter_upwards [hf, ht.eventually (hU.mem_nhds hxU),
        ht.eventually (((flatAtlas hr).isOpen_domain i).mem_nhds hx)] with t htf htU htd
      have h2 := split_signAct hs hne (x + t • EuclideanSpace.single 1 1)
      rw [Function.comp_apply, hval _ htU ⟨htd, htf⟩, lineTurn_neg i htf h2.1 h2.2]
    rw [h1]
    exact kleinTurn_ne_one (.inl rfl)

variable (hr : 0 < r)

/-- The zero components are a connection. -/
theorem isConnection_lineBundle : (lineBundle hr).IsConnection 0 := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => ?_, ?_⟩
  · show star (0 : End3) = -0
    rw [star_zero_end, neg_zero]
  · intro i j U ψ h q hq hf μ
    obtain ⟨c, hc, hc'⟩ := exists_sign hr h false
    obtain ⟨e, he, he'⟩ := exists_sign hr h true
    have hev : (fun t => (lineBundle hr).transition i j t (ψ t)) =ᶠ[𝓝 q]
        fun _ => kleinTurn (Bool.xor (c q) (e q)) false := by
      filter_upwards [h.1.mem_nhds hq, (GaugeAnalysis.isOpen_setOf_isFree _).mem_nhds hf, hc q hq,
        he q hq] with t ht htf h1 h2
      show kleinTurn (Bool.xor _ _) _ = _
      rw [← hc' t ht htf, ← he' t ht htf, h1, h2]
    simp [pderiv, hev.fderiv_eq, smul_zero_end]

private theorem generator_mul_kleinTurn (c : Bool) :
    generator * kleinTurn c false = kleinTurn c false * generator := by
  cases c
  · rw [kleinTurn_false, mul_one, one_mul]
  · ext v k
    fin_cases k <;>
      simp [mul_apply_eq_comp, generator, ofMatrix_apply, Fin.sum_univ_three, kleinTurn,
        conjTurn_apply, vecPart, kleinLift_apply, im_re, im_imI, im_imJ, im_imK]

/-- The generator of the rotations about the axis, as a section. -/
def lineSection : FrameZeroForm (flatAtlas hr) := fun i => (band i).indicator fun _ => generator

theorem isZeroForm_lineSection : (lineBundle hr).IsZeroForm (lineSection hr) := by
  refine ⟨fun i => ?_, fun i x hx => indicator_of_notMem hx _, fun i x => ?_, ?_⟩
  · exact contDiffOn_const.congr fun x hx => indicator_of_mem hx _
  · by_cases hx : x ∈ band i
    · rw [lineSection, indicator_of_mem hx, star_generator]
    · rw [lineSection, indicator_of_notMem hx, star_zero_end, neg_zero]
  · intro i j U ψ h q hq _
    have h1 : lineSection hr i q = generator := indicator_of_mem (h.2.1 hq) _
    have h2 : lineSection hr j (ψ q) = generator := indicator_of_mem (h.2.2.1 hq) _
    rw [h1, h2]
    exact generator_mul_kleinTurn _

/-! ### The lift -/

/-- The product of the roots at a point of a chart. -/
def rootProduct (i : Bool × Bool) (x : E3) : ℂ :=
  entry false (rootPair i x) * entry true (rootPair i x)

/-- A unit complex number with the direction of a square root. -/
def unitRoot (b : Bool) (z : ℂ) : ℂ := (‖branch b z‖⁻¹ : ℝ) • branch b z

theorem branch_ne_zero {z : ℂ} (hz : z ≠ 0) (b : Bool) : branch b z ≠ 0 := fun h =>
  hz (by rw [← branch_sq b z, h, zero_pow two_ne_zero])

theorem mul_conj_unitRoot {z : ℂ} (hz : z ≠ 0) (b : Bool) :
    unitRoot b z * conj (unitRoot b z) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unitRoot, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (branch_ne_zero hz b)), one_pow, Complex.ofReal_one]

theorem unitRoot_sq (b : Bool) (z : ℂ) : unitRoot b z ^ 2 = (‖z‖⁻¹ : ℝ) • z := by
  have h : ‖branch b z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, branch_sq]
  rw [unitRoot, smul_pow, branch_sq, inv_pow, h]

theorem signLine_apply (a : Bool) (z : ℂ) : signLine a z = (if a then -1 else 1) * z := by
  cases a <;> simp [signLine]

/-- Over one point the directions of the products of the roots differ by a sign. -/
theorem unitProduct_eq (hr : 0 < r) (h : coverPoint r i x = coverPoint r j y) :
    (‖rootProduct j y‖⁻¹ : ℝ) • rootProduct j y =
      (if lineSign i j x y then -1 else 1) * ((‖rootProduct i x‖⁻¹ : ℝ) • rootProduct i x) := by
  obtain ⟨l, hl, e⟩ := squares_eq_of_coverPoint_eq hr h
  have h1 := eq_sqrt_smul_signLine hl ((congrArg Prod.fst e).trans (Complex.real_smul ..))
  have h2 := eq_sqrt_smul_signLine hl ((congrArg Prod.snd e).trans (Complex.real_smul ..))
  have hs : (Real.sqrt l : ℂ) * Real.sqrt l = l := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hl.le]
  have h3 : rootProduct j y = l * ((if lineSign i j x y then -1 else 1) * rootProduct i x) := by
    refine (congrArg₂ (· * ·) h1 h2).trans ?_
    simp only [signLine_apply, Complex.real_smul]
    rw [mul_mul_mul_comm, hs, mul_mul_mul_comm]
    refine congrArg (fun z => (l : ℂ) * (z * rootProduct i x)) ?_
    have key : ∀ a b : Bool, (if a then -1 else 1) * (if b then -1 else 1) =
        (if Bool.xor a b then -1 else 1 : ℂ) := by
      simp
    exact key _ _
  have h4 : ‖rootProduct j y‖ = l * ‖rootProduct i x‖ := by
    rw [h3, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
    cases lineSign i j x y <;> simp
  rw [h4, h3, Complex.real_smul, Complex.real_smul]
  push_cast
  rw [mul_inv, mul_left_comm, mul_assoc (l : ℂ)⁻¹,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hl.ne'), mul_left_comm]

/-- A unit complex number whose square is a sign lies over the half turn of that sign. -/
theorem liftsRotation_coe {z : ℂ} {a : Bool} (h : z ^ 2 = if a then -1 else 1) :
    LiftsRotation (z : ℍ[ℝ]) (kleinTurn a false) := by
  have h0 := liftsRotation_kleinLift a false
  have h1 : (z : ℍ[ℝ]) = kleinLift a false ∨ (z : ℍ[ℝ]) = -kleinLift a false := by
    cases a
    · refine (sq_eq_one_iff.1 (h.trans (if_neg (by simp)))).imp (fun e => ?_) fun e => ?_ <;>
        ext <;> simp [e, kleinLift_apply]
    · have h2 : z ^ 2 = Complex.I ^ 2 := by simpa using h
      refine (sq_eq_sq_iff_eq_or_eq_neg.1 h2).imp (fun e => ?_) fun e => ?_ <;>
        ext <;> simp [e, kleinLift_apply]
  exact h1.elim (fun e => e ▸ h0) fun e => e ▸ liftsRotation_neg h0

theorem rootProduct_ne_zero (i : Bool × Bool) (hx : IsFree ({1, 2} : Finset (Fin 3)) x) :
    rootProduct i x ≠ 0 :=
  mul_ne_zero (entry_ne_zero i hx false) (entry_ne_zero i hx true)

theorem continuous_rootProduct (i : Bool × Bool) : Continuous (rootProduct i) :=
  (continuous_entry_rootPair i false).mul (continuous_entry_rootPair i true)

/-- The points of a chart over `V` where the direction of a root of the product is continuous. -/
def linePiece (r : ℝ) (V : Set ThreeSphere) (i : Bool × Bool) (b : Bool) : Set E3 :=
  {x | (x ∈ band i ∧ IsFree ({1, 2} : Finset (Fin 3)) x) ∧
    coverPoint r i x ∈ V ∧ rootProduct i x ∈ branchDomain b}

open Classical in
/-- The branch of a piece. -/
def branchOf (r : ℝ) (V : Set ThreeSphere) (p : (Bool × Bool) × Set E3) : Bool :=
  decide (p.2 = linePiece r V p.1 true)

theorem linePiece_branchOf {V : Set ThreeSphere} {p : (Bool × Bool) × Set E3}
    (h : ∃ b, p.2 = linePiece r V p.1 b) : p.2 = linePiece r V p.1 (branchOf r V p) := by
  unfold branchOf
  by_cases h1 : p.2 = linePiece r V p.1 true
  · rwa [decide_eq_true h1]
  · obtain ⟨b, hb⟩ := h
    cases b
    · rwa [decide_eq_false h1]
    · exact absurd hb h1

theorem isOpen_linePiece (hr : 0 < r) {V : Set ThreeSphere} (hV : IsOpen V) (i : Bool × Bool)
    (b : Bool) : IsOpen (linePiece r V i b) :=
  (((bandMap hr i).open_source).inter (GaugeAnalysis.isOpen_setOf_isFree _)).inter
    ((hV.preimage (contMDiff_coverPoint hr i).continuous).inter
      ((isOpen_branchDomain b).preimage (continuous_rootProduct i)))

/-- The unit complex number of a point of a piece. -/
def lineFrame (r : ℝ) (V : Set ThreeSphere) (p : (Bool × Bool) × Set E3) (x : E3) : ℂ :=
  unitRoot (branchOf r V p) (rootProduct p.1 x)

theorem exists_branchDomain {z : ℂ} (hz : z ≠ 0) : ∃ b, z ∈ branchDomain b :=
  (Complex.mem_slitPlane_or_neg_mem_slitPlane hz).elim (⟨true, ·⟩) (⟨false, ·⟩)

theorem continuous_coeComplex : Continuous fun z : ℂ => (z : ℍ[ℝ]) :=
  Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional

theorem continuousAt_lineFrame {V : Set ThreeSphere} {p : (Bool × Bool) × Set E3}
    (hp : ∃ b, p.2 = linePiece r V p.1 b) (hx : x ∈ p.2) : ContinuousAt (lineFrame r V p) x := by
  rw [linePiece_branchOf hp] at hx
  have h : ContinuousAt (fun x => branch (branchOf r V p) (rootProduct p.1 x)) x :=
    ContinuousAt.comp (g := branch (branchOf r V p)) (continuousAt_branch hx.2.2)
      (continuous_rootProduct p.1).continuousAt
  exact (h.norm.inv₀ (norm_ne_zero_iff.2
    (branch_ne_zero (rootProduct_ne_zero p.1 hx.1.2) _))).smul h

/-- The lift over the open set `V` of regular points. -/
def lineLift (hr : 0 < r) {V : Set ThreeSphere} (hV : IsOpen V)
    (hS : Disjoint V (sharpSet Web.empty r)) : SpinLift (lineBundle hr) V where
  pieces := {p | ∃ b, p.2 = linePiece r V p.1 b}
  isOpen_piece p hp := by
    obtain ⟨b, hb⟩ := hp
    rw [hb]
    exact ⟨isOpen_linePiece hr hV _ b, fun x hx => ⟨hx.1, hx.2.1⟩⟩
  exists_piece m hm := by
    obtain ⟨i, x, hx, rfl⟩ := exists_coverPoint hr m
    have hf : IsFree ({1, 2} : Finset (Fin 3)) x := by
      by_contra hf
      exact disjoint_left.1 hS hm ((coverPoint_mem_sharpSet_iff hr x).2 hf)
    obtain ⟨b, hb⟩ := exists_branchDomain (rootProduct_ne_zero i hf)
    exact ⟨(i, linePiece r V i b), ⟨b, rfl⟩, x, ⟨⟨hx, hf⟩, hm, hb⟩, rfl⟩
  lift p q x y := ((lineFrame r V q y * conj (lineFrame r V p x) : ℂ) : ℍ[ℝ])
  liftsRotation p hp q hq x hx y hy h := by
    rw [linePiece_branchOf hp] at hx
    rw [linePiece_branchOf hq] at hy
    refine liftsRotation_coe (a := lineSign p.1 q.1 x y) ?_
    have h1 := mul_conj_unitRoot (rootProduct_ne_zero p.1 hx.1.2) (branchOf r V p)
    simp only [lineFrame]
    rw [mul_pow, unitRoot_sq, unitProduct_eq hr h, ← unitRoot_sq (branchOf r V p), mul_assoc,
      ← mul_pow, h1, one_pow, mul_one]
  lift_comp p hp q hq o ho x hx y hy z hz _ _ := by
    rw [linePiece_branchOf hq] at hy
    have h1 := mul_conj_unitRoot (rootProduct_ne_zero q.1 hy.1.2) (branchOf r V q)
    rw [← Quaternion.coeComplex_mul]
    refine congrArg _ ?_
    calc _ = lineFrame r V o z * (lineFrame r V q y * conj (lineFrame r V q y)) *
          conj (lineFrame r V p x) := by ring
      _ = _ := by
        rw [show lineFrame r V q y * conj (lineFrame r V q y) = 1 from h1, mul_one]
  continuousOn_lift p hp q hq U ψ hl := by
    rintro x ⟨⟨hxU, hxp⟩, hxq⟩
    have hψ : ContinuousAt ψ x := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hxU)
    exact (continuous_coeComplex.continuousAt.comp
      (((continuousAt_lineFrame hq hxq).comp hψ).mul
        (Complex.continuous_conj.continuousAt.comp
          (continuousAt_lineFrame hp hxp)))).continuousWithinAt

/-- The flat connection marked on an open set without an arc. -/
def linePoint (hr : 0 < r) {U : Set ThreeSphere} (hU : IsOpen U) :
    MarkedConnection (flatAtlas hr) U ∅ where
  bundle := lineBundle hr
  form := 0
  isConnection := isConnection_lineBundle hr
  spin := lineLift hr (hU.sdiff (by simpa using isClosed_sharpSet hr))
    (disjoint_sdiff_left.mono_right subset_union_left)
  isMarking := ⟨rfl, by simp⟩

variable {U : Set ThreeSphere} (hU : IsOpen U) (g : BifoldMetric (flatAtlas hr))

theorem mem_criticalSet_linePoint : (linePoint hr hU).form ∈
    criticalForms g ([] : Perturbation (flatAtlas hr) U ∅) (linePoint hr hU).spin :=
  (mem_criticalSet_nil_iff g _).2 ⟨isConnection_lineBundle hr, fun i x _ μ ν => by
    simp [linePoint, curvature, pderiv]⟩

/-- **Without an arc** the flat connection with a parallel section is degenerate, whatever open set
is marked. -/
theorem not_isNondegenerate_linePoint :
    ¬ IsNondegenerate g ([] : Perturbation (flatAtlas hr) U ∅) (linePoint hr hU).spin
      (linePoint hr hU).form := fun h => by
  have hcurl : covCurl (0 : FrameOneForm (flatAtlas hr)) 0 = 0 := by
    funext i x μ ν
    simp [covCurl, pderiv]
  have h2 := h (lineSection hr, 0) (isZeroForm_lineSection hr) isOneForm_zero
    fun i x hx => ⟨?_, ?_⟩
  · have h0 : (0 : E3) ∈ band (false, false) := by simp [band, bandMid, Real.pi_pos]
    have h3 : lineSection hr (false, false) 0 = 0 :=
      congrFun (congrFun (congrArg Prod.fst h2) _) _
    have h4 := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2)
      ((indicator_of_mem h0 _).symm.trans h3)
    simp [generator, ofMatrix_apply] at h4
  · have h4 : ∀ μ, raised g (0 : FrameOneForm (flatAtlas hr)) i μ = 0 := fun μ => by
      funext y
      simp [raised, smul_zero_end]
    simp [extendedHessian, covAdjoint, h4, pderiv]
  · have hev : lineSection hr i =ᶠ[𝓝 x] fun _ => generator :=
      Filter.eventuallyEq_of_mem (((flatAtlas hr).isOpen_domain i).mem_nhds hx) fun _ hy =>
        indicator_of_mem hy _
    funext μ
    simp [linePoint, extendedHessian, hcurl, starTwo, gradientDeriv_nil_eq, covDeriv, pderiv,
      hev.fderiv_eq, smul_zero_end]

end GaugeAnalysis.EmptyWebValue

end
