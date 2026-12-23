/-
The flat bundle of the empty web with its half turns round the two circles.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Atlas
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Roots
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The flat bundle of the empty web

Between two points of charts over one regular point the two pairs of square roots differ by signs,
and the rotations of these signs are the changes of frames.  They are locally constant, so the
zero components form a flat connection, and round each circle they give a half turn.

## Main definitions

* `GaugeAnalysis.EmptyWebFlat.flatBundle`: the bundle.

## Main results

* `GaugeAnalysis.EmptyWebFlat.isConnection_zero`: the zero components are a connection.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open GaugeAnalysis.WebAtlas

noncomputable section

namespace GaugeAnalysis.EmptyWebFlat

/-- One of the two components of a pair. -/
def entry (k : Bool) (v : ℂ × ℂ) : ℂ := if k then v.2 else v.1

/-- The change of frames: the rotation of the signs between the pairs of roots. -/
def frameTurn (i j : Bool × Bool) (x y : E3) : End3 :=
  kleinTurn (opposite (entry false (rootPair j y)) (entry false (rootPair i x)))
    (opposite (entry true (rootPair j y)) (entry true (rootPair i x)))

variable {r : ℝ} {i j : Bool × Bool}

theorem continuous_entry (k : Bool) : Continuous (entry k) := by
  cases k
  · exact continuous_fst
  · exact continuous_snd

theorem entry_smul (k : Bool) (l : ℝ) (v : ℂ × ℂ) : entry k (l • v) = (l : ℂ) * entry k v := by
  cases k <;> simp [entry]

theorem entry_squares (k : Bool) (v : ℂ × ℂ) : entry k (squares v) = entry k v ^ 2 := by
  cases k <;> rfl

theorem entry_rootPair (i : Bool × Bool) (k : Bool) (x : E3) :
    entry k (rootPair i x) = if k = i.1 then phase (x 0) else (split x).2 := by
  obtain ⟨s, e⟩ := i
  cases k <;> cases s <;> rfl

theorem entry_ne_zero (i : Bool × Bool) {x : E3} (hx : IsFree ({1, 2} : Finset (Fin 3)) x)
    (k : Bool) : entry k (rootPair i x) ≠ 0 := by
  rw [entry_rootPair]
  split_ifs
  · exact phase_ne_zero _
  · exact isFree_pair.1 hx

/-- Over one point two non-zero roots are on one ray. -/
theorem sameRay_entry (hr : 0 < r) {x y : E3} (h : coverPoint r i x = coverPoint r j y) (k : Bool)
    (h0 : entry k (rootPair i x) ≠ 0) :
    SameRay (entry k (rootPair j y)) (entry k (rootPair i x)) := by
  obtain ⟨l, hl, e⟩ := squares_eq_of_coverPoint_eq hr h
  have e' := congrArg (entry k) e
  rw [entry_smul, entry_squares, entry_squares] at e'
  refine ⟨fun hz => ?_, h0, l, hl, e'⟩
  rw [hz, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at e'
  exact e'.elim (Complex.ofReal_ne_zero.2 hl.ne') (pow_ne_zero 2 h0)

theorem continuous_entry_rootPair (i : Bool × Bool) (k : Bool) :
    Continuous fun x => entry k (rootPair i x) :=
  (continuous_entry k).comp (contDiff_rootPair i).continuous

/-- Along the segment off the axis the free points come close to each point. -/
theorem tendsto_free (x : E3) :
    Tendsto (fun t : ℝ => x + t • EuclideanSpace.single 1 1) (𝓝[≠] 0) (𝓝 x) ∧
      ∀ᶠ t : ℝ in 𝓝[≠] 0, IsFree ({1, 2} : Finset (Fin 3)) (x + t • EuclideanSpace.single 1 1) := by
  refine ⟨?_, ?_⟩
  · have hc : Continuous fun t : ℝ => x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · by_cases h : x 1 = 0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [isFree_pair, split_apply]
      exact fun e => ht (by simpa [h] using congrArg Complex.re e)
    · have hc : Continuous fun t : ℝ => x 1 + t := by fun_prop
      filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually_ne (by simpa using h))]
        with t ht
      rw [isFree_pair, split_apply]
      exact fun e => ht (by simpa using congrArg Complex.re e)

/-- Along a change of charts the sign between two roots extends to a locally constant one. -/
theorem exists_sign (hr : 0 < r) {U : Set E3} {ψ : E3 → E3}
    (h : (flatAtlas hr).IsLift i j U ψ) (k : Bool) :
    ∃ c : E3 → Bool, (∀ q ∈ U, ∀ᶠ q' in 𝓝 q, c q' = c q) ∧
      ∀ q ∈ U, IsFree ({1, 2} : Finset (Fin 3)) q →
        c q = opposite (entry k (rootPair j (ψ q))) (entry k (rootPair i q)) := by
  obtain ⟨hU, -, -, hψ, hchart⟩ := h
  have hψc : ∀ q ∈ U, ContinuousAt ψ q := fun q hq =>
    hψ.continuousOn.continuousAt (hU.mem_nhds hq)
  by_cases h0 : ∀ q ∈ U, entry k (rootPair i q) ≠ 0
  · exact ⟨fun q => opposite (entry k (rootPair j (ψ q))) (entry k (rootPair i q)),
      fun q hq => eventually_opposite_eq
        ((continuous_entry_rootPair j k).continuousAt.comp (hψc q hq))
        (continuous_entry_rootPair i k).continuousAt
        (sameRay_entry hr (hchart q hq).symm k (h0 q hq)), fun _ _ _ => rfl⟩
  push Not at h0
  obtain ⟨q₀, hq₀, hz⟩ := h0
  have hki : k ≠ i.1 := fun e => by
    rw [entry_rootPair, if_pos e] at hz
    exact phase_ne_zero _ hz
  have hkj : k ≠ j.1 := fun e => by
    obtain ⟨l, -, e'⟩ := squares_eq_of_coverPoint_eq hr (hchart q₀ hq₀).symm
    have e'' := congrArg (entry k) e'
    rw [entry_smul, entry_squares, entry_squares, hz, entry_rootPair j, if_pos e,
      zero_pow two_ne_zero, mul_zero] at e''
    exact pow_ne_zero 2 (phase_ne_zero _) e''
  have hij : i.1 = j.1 := by
    revert hki hkj
    cases k <;> cases i.1 <;> cases j.1 <;> simp
  have hu : ∀ q ∈ U, (split (ψ q)).2 ^ 2 = (split q).2 ^ 2 := fun q hq =>
    (squares_eq_of_same hr hij (hchart q hq).symm).2
  set g : E3 → ℂ := fun q => (split (ψ q)).2 with hg
  have hgd : ContDiffOn ℝ ∞ g U := (contDiff_snd.comp split.contDiff).comp_contDiffOn hψ
  set d : E3 → ℝ := fun q => (fderiv ℝ g q (EuclideanSpace.single 1 1)).re with hd
  have hdc : ∀ q ∈ U, ContinuousAt d q := fun q hq =>
    Complex.continuous_re.continuousAt.comp
      ((((hgd.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
        ).continuousAt (hU.mem_nhds hq))
  -- at a free point the roots differ by a sign, which is the derivative
  have hfree : ∀ q ∈ U, IsFree ({1, 2} : Finset (Fin 3)) q →
      d q = if opposite (g q) ((split q).2) then -1 else 1 := by
    intro q hq hf
    have hu0 := isFree_pair.1 hf
    have hray : SameRay (g q) ((split q).2) := by
      refine ⟨fun e => ?_, hu0, 1, one_pos, by rw [Complex.ofReal_one, one_mul]; exact hu q hq⟩
      have := hu q hq
      rw [show (split (ψ q)).2 = g q from rfl, e, zero_pow two_ne_zero] at this
      exact pow_ne_zero 2 hu0 this.symm
    have hev : g =ᶠ[𝓝 q] fun q' =>
        (if opposite (g q) ((split q).2) then (-1 : ℝ) else 1) • (split q').2 := by
      have hgc : ContinuousAt g q := hgd.continuousOn.continuousAt (hU.mem_nhds hq)
      have hsc : Continuous fun q' : E3 => (split q').2 := continuous_snd.comp split.continuous
      filter_upwards [hU.mem_nhds hq,
        eventually_opposite_eq hgc hsc.continuousAt hray,
        hsc.continuousAt.eventually_ne hu0] with q' hq' ho hne
      rw [← ho]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hu q' hq') with e | e
      · rw [show g q' = (split q').2 from e]
        simp [opposite_self]
      · rw [show g q' = -(split q').2 from e]
        simp [opposite_neg_self hne]
    set a : ℝ := if opposite (g q) ((split q).2) then -1 else 1
    let T : E3 →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (split : E3 →L[ℝ] ℝ × ℂ)
    have hD : HasFDerivAt (fun q' : E3 => a • (split q').2) (a • T) q :=
      T.hasFDerivAt.const_smul a
    show (fderiv ℝ g q (EuclideanSpace.single 1 1)).re = _
    rw [hev.fderiv_eq, hD.fderiv]
    simp [T, split_apply]
  -- so it is a sign everywhere
  have hsq : ∀ q ∈ U, d q ^ 2 = 1 := by
    intro q hq
    obtain ⟨ht, hf⟩ := tendsto_free q
    refine tendsto_nhds_unique (((hdc q hq).pow 2).tendsto.comp ht) ?_
    refine (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [hf, ht.eventually (hU.mem_nhds hq)] with t htf htU
    rw [Function.comp_apply, Pi.pow_apply, hfree _ htU htf]
    split_ifs <;> norm_num
  refine ⟨fun q => decide (d q < 0), fun q hq => ?_, fun q hq hf => ?_⟩
  · rcases sq_eq_one_iff.1 (hsq q hq) with e | e
    · filter_upwards [(hdc q hq).eventually (eventually_gt_nhds (show (0 : ℝ) < d q by linarith))]
        with q' h'
      rw [decide_eq_false (not_lt.2 h'.le), decide_eq_false (not_lt.2 (by linarith))]
    · filter_upwards [(hdc q hq).eventually (eventually_lt_nhds (show d q < 0 by linarith))]
        with q' h'
      rw [decide_eq_true h', decide_eq_true (by linarith : d q < 0)]
  · simp only [hfree q hq hf, entry_rootPair, if_neg hki, if_neg hkj]
    show _ = opposite (g q) _
    cases opposite (g q) ((split q).2) <;> norm_num

/-- Round an edge the frames make a half turn. -/
theorem frameTurn_neg (i : Bool × Bool) {q q' : E3} (hq : IsFree ({1, 2} : Finset (Fin 3)) q)
    (h0 : q' 0 = q 0) (h2 : (split q').2 = -(split q).2) :
    frameTurn i i q q' = kleinTurn i.1 (!i.1) := by
  show kleinTurn _ _ = _
  rw [entry_rootPair, entry_rootPair, entry_rootPair, entry_rootPair, h0, h2]
  cases i.1 <;> simp [opposite_self, opposite_neg_self (isFree_pair.1 hq)]

/-- The bundle of the signs. -/
def flatBundle (hr : 0 < r) : BifoldBundle (flatAtlas hr) where
  transition := frameTurn
  isRotation i j x y _ _ _ := isRotation_kleinTurn _ _
  transition_self i x _ := by
    show kleinTurn _ _ = 1
    rw [opposite_self, opposite_self, kleinTurn_false]
  transition_comp i j l x y z hx hy _ hxy hyz := by
    show kleinTurn _ _ * kleinTurn _ _ = kleinTurn _ _
    rw [kleinTurn_mul,
      ← opposite_trans (sameRay_entry hr hyz false (entry_ne_zero j hy.2 _))
        (sameRay_entry hr hxy false (entry_ne_zero i hx.2 _)),
      ← opposite_trans (sameRay_entry hr hyz true (entry_ne_zero j hy.2 _))
        (sameRay_entry hr hxy true (entry_ne_zero i hx.2 _))]
  exists_extension i j U ψ h := by
    obtain ⟨c, hc, hc'⟩ := exists_sign hr h false
    obtain ⟨e, he, he'⟩ := exists_sign hr h true
    refine ⟨fun q => kleinTurn (c q) (e q), fun q hq => ?_, fun q hq hf => ?_⟩
    · refine ((contDiffAt_const (c := kleinTurn (c q) (e q))).congr_of_eventuallyEq ?_
        ).contDiffWithinAt
      filter_upwards [hc q hq, he q hq] with q' h1 h2
      rw [h1, h2]
    · show kleinTurn (c q) (e q) = _
      rw [hc' q hq hf, he' q hq hf]
      rfl
  nontrivial_action i x _ s hs hne hsx _ U h hU hxU hc hval := by
    have h0 : s 0 = 1 := hs.1 0 (by simp [flatAtlas])
    have hu : (split x).2 = 0 := by
      by_contra hu
      exact hne (isFree_pair.2 hu s hs hsx)
    have hneg : ∀ q : E3, (split (signAct s q)).2 = -(split q).2 := by
      have h12 := hs.2
      rw [Fin.prod_univ_three, h0, one_mul] at h12
      rcases Int.units_eq_one_or (s 1) with e | e <;> rw [e] at h12
      · rw [one_mul] at h12
        exact absurd (funext fun k => by fin_cases k <;> assumption) hne
      · rw [neg_one_mul, neg_eq_iff_eq_neg] at h12
        intro q
        apply Complex.ext <;> simp [split_apply, e, h12]
    have h00 : ∀ q : E3, (signAct s q) 0 = q 0 := fun q => by simp [h0]
    have hk : ∀ q, IsFree ({1, 2} : Finset (Fin 3)) q →
        frameTurn i i q (signAct s q) = kleinTurn i.1 (!i.1) :=
      fun q hq => frameTurn_neg i hq (h00 q) (hneg q)
    have hx' : h x = kleinTurn i.1 (!i.1) := by
      obtain ⟨ht, hf⟩ := tendsto_free x
      refine tendsto_nhds_unique ((hc.continuousAt (hU.mem_nhds hxU)).tendsto.comp ht) ?_
      refine (tendsto_congr' ?_).2 tendsto_const_nhds
      filter_upwards [hf, ht.eventually (hU.mem_nhds hxU),
        ht.eventually (((flatAtlas hr).isOpen_domain i).mem_nhds ‹_›)] with t htf htU htd
      rw [Function.comp_apply, hval _ htU ⟨htd, htf⟩, hk _ htf]
    rw [hx']
    exact kleinTurn_ne_one (by cases i.1 <;> simp)

/-- The zero components are a connection: the changes of frames are locally constant. -/
theorem isConnection_zero (hr : 0 < r) : (flatBundle hr).IsConnection 0 := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => ?_, ?_⟩
  · show star (0 : End3) = -0
    rw [star_zero_end, neg_zero]
  · intro i j U ψ h q hq hf μ
    obtain ⟨c, hc, hc'⟩ := exists_sign hr h false
    obtain ⟨e, he, he'⟩ := exists_sign hr h true
    have hev : (fun t => (flatBundle hr).transition i j t (ψ t)) =ᶠ[𝓝 q]
        fun _ => kleinTurn (c q) (e q) := by
      filter_upwards [h.1.mem_nhds hq, (GaugeAnalysis.isOpen_setOf_isFree _).mem_nhds hf, hc q hq,
        he q hq] with t ht htf h1 h2
      show kleinTurn _ _ = _
      rw [← hc' t ht htf, ← he' t ht htf, h1, h2]
    simp [pderiv, hev.fderiv_eq, smul_zero_end]

/-- The zero components are flat, so critical without perturbation. -/
theorem mem_criticalSet_zero (hr : 0 < r) (g : BifoldMetric (flatAtlas hr)) {U w : Set ThreeSphere}
    (L : SpinLift (flatBundle hr) (U \ (sharpSet Web.empty r ∪ w))) :
    (0 : FrameOneForm (flatAtlas hr)) ∈
      criticalForms g ([] : Perturbation (flatAtlas hr) U w) L := by
  refine ⟨isConnection_zero hr, fun i x _ => ?_⟩
  have hB : ∀ μ, pderiv μ (fun y : E3 => ((0 : FrameOneForm (flatAtlas hr)) i y μ)) x = 0 :=
    fun μ => by simp [pderiv]
  funext μ
  simp [vectorField, gradient_nil_eq, starTwo, curvature, pderiv]

end GaugeAnalysis.EmptyWebFlat

end
