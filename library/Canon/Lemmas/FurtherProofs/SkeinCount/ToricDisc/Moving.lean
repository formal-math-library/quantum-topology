/-
A perturbation at the disc on the toric brane that depends on the bare map.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.EmptyCurve
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Bent

/-!
# A perturbation that depends on the bare map

The structure `i` of `ℂ³` is changed near the centre of the disc, the more so the farther a bare map
stays from this centre.  For the disc itself nothing is changed, but bare maps as close to it as
wished have other structures.

## Main definitions and results

* `SkeinCount.ToricDisc.moving`: the perturbation.
* `SkeinCount.ToricDisc.arch`: discs close to the first one that miss its centre.
* `SkeinCount.ToricDisc.exists_branch_moving_ne`: they have other structures.
-/

open Canon.Models.CayleyDisc Filter Metric Set SkeinsOnBranes TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinCount.ToricDisc

/-- How far the image of a bare map stays from the centre of the disc. -/
def gap (v : BareMap (range torus)) : ℝ := infDist 0 (range v.toFun)

/-- The distance depends continuously on the bare map. -/
theorem tendsto_gap (u : BareMap (range torus)) (P : Finset u.carrier) :
    Tendsto (fun q : Σ v : BareMap (range torus), u.carrier → v.carrier => gap q.1) (u.approach P)
      (𝓝 (gap u)) := by
  rcases isEmpty_or_nonempty u.carrier with h | ⟨⟨p₀⟩⟩
  · refine (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [eventually_isEmpty_approach P] with q hq
    rw [gap, gap, range_eq_empty, range_eq_empty]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let U : Set (u.carrier × (ℂ × ℂ × ℂ)) := {q | dist q.2 (u.toFun q.1) < ε / 2}
  have hU : IsOpen U := isOpen_lt
    (continuous_snd.dist (u.continuous_toFun.comp continuous_fst)) continuous_const
  have hu (p) : (p, u.toFun p) ∈ U := (dist_self _).trans_lt (half_pos hε)
  -- a point of the domain outside of `P` whose image is close to the centre
  obtain ⟨p₁, hp₁, hP⟩ : ∃ p, dist 0 (u.toFun p) < gap u + ε / 2 ∧ p ∉ P := by
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := (infDist_lt_iff ⟨_, mem_range_self p₀⟩).1
      (lt_add_of_pos_right (gap u) (half_pos hε))
    have := BareMap.neBot_punctured u p
    exact (infinite_of_mem_nhds p ((isOpen_lt (continuous_const.dist u.continuous_toFun)
      continuous_const).mem_nhds hp)).exists_notMem_finset P
  filter_upwards [BareMap.eventually_isCloseOff isOpen_univ (subset_univ _) hU hu one_pos,
    BareMap.eventually_isCloseOff isClosed_singleton.isOpen_compl
      (fun p hp (h : p = p₁) => hP (h ▸ hp)) hU hu one_pos] with q hq hq'
  have h1 := hq'.2.1 p₁ (not_not.2 rfl)
  refine abs_sub_lt_iff.2 ⟨?_, ?_⟩
  · have h2 : gap q.1 ≤ dist 0 (q.1.toFun (q.2 p₁)) := infDist_le_dist_of_mem (mem_range_self _)
    have h3 := dist_triangle_right 0 (q.1.toFun (q.2 p₁)) (u.toFun p₁)
    linarith [show dist (q.1.toFun (q.2 p₁)) (u.toFun p₁) < ε / 2 from h1]
  · suffices h : gap u - ε / 2 ≤ gap q.1 by linarith
    refine (le_infDist ⟨_, mem_range_self (q.2 p₁)⟩).2 ?_
    rintro _ ⟨r, rfl⟩
    obtain ⟨p, -, hp⟩ := hq.2.2 r (by simp)
    have h2 : gap u ≤ dist 0 (u.toFun p) := infDist_le_dist_of_mem (mem_range_self _)
    have h3 := dist_triangle 0 (q.1.toFun r) (u.toFun p)
    linarith [show dist (q.1.toFun r) (u.toFun p) < ε / 2 from hp]

/-- Multiplication by `i` in coordinates. -/
theorem structureMap_zero (b : ℂ) (v : ℂ × ℂ × ℂ) :
    structureMap 0 b v = (Complex.I * v.1, Complex.I * v.2.1, Complex.I * v.2.2) := by
  rw [structureMap_apply]
  simp

/-- The symplectic form and multiplication by `i` give the square of the norm. -/
theorem form_self_structureMap_zero (b : ℂ) (v : ℂ × ℂ × ℂ) :
    form ![v, structureMap 0 b v] = ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 := by
  rw [structureMap_zero, form_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply] <;> ring

/-- Structures with parameters that are close to each other are close. -/
theorem eventually_isWithin_bent (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c' in 𝓝 c, ∀ x, IsWithin symplectic (acs 0) ε x (bent c' x) (bent c x) := by
  have h1 : Tendsto (fun c' : ℝ => |c' / (1 + |c'|) - c / (1 + |c|)|) (𝓝 c) (𝓝 0) := by
    have h : Continuous fun c' : ℝ => |c' / (1 + |c'|) - c / (1 + |c|)| :=
      ((continuous_id.div (by fun_prop) fun c' => by positivity).sub continuous_const).abs
    simpa using h.tendsto c
  filter_upwards [h1.eventually_le_const hε] with c' hc' x (v : ℂ × ℂ × ℂ)
  let r : ℝ := (c' / (1 + |c'|) - c / (1 + |c|)) * bump x
  have h2 : structureMap (1 / 2) (c' / (1 + |c'|) * bump x : ℝ) v -
      structureMap (1 / 2) (c / (1 + |c|) * bump x : ℝ) v =
        (0, -(Complex.I * r * (starRingEnd ℂ) v.1), 0) := by
    rw [structureMap_apply, structureMap_apply]
    simp only [Prod.mk_sub_mk, sub_self, r]
    push_cast
    ring_nf
  have h3 : |r| ≤ ε := by
    rw [abs_mul, abs_of_nonneg bump.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) bump.le_one).trans hc'
  show form ![structureMap _ _ v - structureMap _ _ v, structureMap 0 x.2.2
    (structureMap _ _ v - structureMap _ _ v)] ≤ ε ^ 2 * form ![v, structureMap 0 x.2.2 v]
  rw [h2, form_self_structureMap_zero, form_self_structureMap_zero]
  simp only [norm_zero, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, RCLike.norm_conj,
    Real.norm_eq_abs, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) h3 2) (sq_nonneg ‖v.1‖),
    mul_nonneg (sq_nonneg ε) (sq_nonneg ‖v.2.1‖), mul_nonneg (sq_nonneg ε) (sq_nonneg ‖v.2.2‖)]

/-- The perturbation with one branch, which changes the structure of `ℂ³` the more, the farther the
bare map stays from the centre of the disc. -/
def moving : Perturbation symplectic (acs 0) (range torus) where
  isTamed := isTamed_acs_zero
  number := 1
  number_pos := one_pos
  branch v _ _ := bent (gap v)
  contMDiff v _ := (isAlmostComplexStructure_bent (gap v)).contMDiff.comp contMDiff_snd
  isTamed_branch v _ _ := isTamed_bent (gap v)
  exists_support := ⟨_, isCompact_closedBall 0 (1 / 2), disjoint_closedBall_torus,
    fun v _ _ _ => bent_of_notMem (gap v)⟩
  branch_isomorphic u v e _ h := ⟨1, fun _ _ x => by
    rw [gap, gap, ← h, EquivLike.range_comp]⟩
  continuity u P _ _ _ ε hε :=
    ((tendsto_gap u P).eventually (eventually_isWithin_bent _ hε)).mono fun _ h _ =>
      ⟨1, fun _ _ _ x => h x⟩

/-- For the disc nothing is changed. -/
theorem branch_moving_bareDisc (k : Fin moving.number) (p : bareDisc.carrier) :
    moving.branch bareDisc k p = acs 0 := by
  have h : gap bareDisc = 0 := infDist_zero_of_mem ⟨Disc.middle, by
    show disc Disc.middle = 0
    rw [disc, Disc.val_middle]
    rfl⟩
  show bent (gap bareDisc) = acs 0
  rw [h, bent_zero]

/-- The formula of a disc over the first one, at the height `t` over its centre. -/
def archFormula (t : ℝ) (z : ℂ) : ℂ × ℂ × ℂ := (z, (t * (1 - ‖z‖ ^ 2) : ℝ), 0)

/-- The disc at the height `t` over the centre of the first disc. -/
def arch (t : ℝ) : BareMap (range torus) where
  carrier := Surface
  toFun p := archFormula t (val p)
  continuous_toFun := by
    have := continuous_val
    unfold archFormula
    fun_prop
  mapsTo_boundary p hp := by
    have h : archFormula t (val p) = disc p := by
      rw [archFormula, (mem_boundary_iff p).1 hp]
      simp [disc]
    show archFormula t (val p) ∈ range torus
    rw [h]
    exact bareDisc.mapsTo_boundary hp
  isBare p := by
    obtain ⟨q, hq⟩ := DiscMaps.exists_val_ne (val p)
    exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _,
      fun h => hq (congrArg Prod.fst h)⟩

/-- These discs miss the centre. -/
theorem gap_arch_ne_zero {t : ℝ} (ht : t ≠ 0) : gap (arch t) ≠ 0 := fun h => by
  have h1 : IsClosed (range (arch t).toFun) := (isCompact_range (arch t).continuous_toFun).isClosed
  obtain ⟨p, hp⟩ := (h1.mem_iff_infDist_zero ⟨_, mem_range_self (Disc.middle : Surface)⟩).2 h
  have h2 : val p = 0 := congrArg Prod.fst hp
  have h3 : archFormula t (val p) = 0 := hp
  rw [h2] at h3
  simpa [archFormula, ht] using congrArg (fun b => b.2.1) h3

/-- The discs tend to the first disc. -/
theorem tendsto_arch : Tendsto (fun t => (⟨arch t, id⟩ : Σ v : BareMap (range torus),
    bareDisc.carrier → v.carrier)) (𝓝 0) (bareDisc.approach ∅) := by
  simp only [BareMap.approach, tendsto_iInf, tendsto_principal]
  rintro W - U ⟨hU, hu⟩ δ hδ
  obtain ⟨ε, hε, h⟩ := bareDisc.exists_tube hU hu
  filter_upwards [ball_mem_nhds 0 hε] with t ht
  have h1 (p : Surface) : (p, archFormula t (val p)) ∈ U := by
    refine h p _ (lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 ht))
    have h2 : archFormula t (val p) - bareDisc.toFun p =
        (0, ((t * (1 - ‖val p‖ ^ 2) : ℝ) : ℂ), 0) := by
      show archFormula t (val p) - disc p = _
      simp [archFormula, disc]
    have h3 := norm_val_le p
    rw [h2]
    simp only [Prod.norm_def, norm_zero, Complex.norm_real, norm_mul]
    refine max_le (norm_nonneg t) (max_le ?_ (norm_nonneg t))
    refine mul_le_of_le_one_right (norm_nonneg t) ?_
    rw [Real.norm_of_nonneg (by nlinarith [norm_nonneg (val p)])]
    linarith [sq_nonneg ‖val p‖]
  exact ⟨⟨⊤, fun _ _ => trivial, isOpen_univ.isOpenEmbedding_subtypeVal,
    isHolomorphicUpTo_of_isHolomorphic
      (isHolomorphic_comp_coe BorderedRiemannSurface.isBiholomorphism_refl.1 _) (le_of_lt hδ)⟩,
    fun p _ => h1 p, fun q hq => ⟨q, by_contra fun hW => hq ⟨q, hW, rfl⟩, h1 q⟩⟩

/-- The derivative of the formula. -/
theorem hasFDerivAt_archFormula (t : ℝ) (z : ℂ) : HasFDerivAt (archFormula t)
    ((ContinuousLinearMap.id ℝ ℂ).prod ((Complex.ofRealCLM.comp
      ((-(2 * t)) • innerSL ℝ z)).prod 0)) z := by
  have h1 : HasFDerivAt (fun z : ℂ => t * (1 - ‖z‖ ^ 2)) ((-(2 * t)) • innerSL ℝ z) z := by
    refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1).const_mul t).congr_fderiv ?_
    ext v
    simp
    ring
  exact (hasFDerivAt_id z).prodMk ((Complex.ofRealCLM.hasFDerivAt.comp z h1).prodMk
    (hasFDerivAt_const 0 z))

/-- An estimate for the derivatives of the discs of small height. -/
theorem arch_estimate {t : ℝ} (ht : |t| ≤ 1 / 4) {z a : ℂ} (hz : ‖z‖ ≤ 1) {u v : ℂ × ℂ × ℂ}
    (hu : u = (Complex.I * a, ((-(2 * t) * inner ℝ z (Complex.I * a) : ℝ) : ℂ), 0))
    (hv : v = (a, ((-(2 * t) * inner ℝ z a : ℝ) : ℂ), 0)) :
    4 * form ![u - structureMap 0 0 v, structureMap 0 0 (u - structureMap 0 0 v)] ≤
        form ![v, structureMap 0 0 v] ∧
      form ![v, structureMap 0 0 v] ≤ 4 * form ![v, u] := by
  have h1 : u - structureMap 0 0 v = (0, ⟨-(2 * t) * inner ℝ z (Complex.I * a),
      2 * t * inner ℝ z a⟩, 0) := by
    rw [hu, hv, structureMap_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · apply Complex.ext <;> simp
    · simp
  have h2 : t ^ 2 ≤ 1 / 16 := by nlinarith [sq_abs t, abs_nonneg t]
  have h3 : inner ℝ z (Complex.I * a) ^ 2 + inner ℝ z a ^ 2 ≤ ‖a‖ ^ 2 := by
    have h4 : inner ℝ z (Complex.I * a) ^ 2 + inner ℝ z a ^ 2 = ‖z‖ ^ 2 * ‖a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.inner, Complex.normSq_apply]
      ring
    rw [h4]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  have h5 : form ![v, u] = ‖a‖ ^ 2 := by
    rw [form_apply, hu, hv, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  have h6 : ‖(⟨-(2 * t) * inner ℝ z (Complex.I * a), 2 * t * inner ℝ z a⟩ : ℂ)‖ ^ 2 =
      4 * t ^ 2 * (inner ℝ z (Complex.I * a) ^ 2 + inner ℝ z a ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h1, h5, form_self_structureMap_zero, form_self_structureMap_zero]
  simp only [h6, hv, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero]
  constructor
  · nlinarith [mul_le_mul h2 h3 (by positivity) (by positivity), sq_nonneg (-(2 * t) * inner ℝ z a)]
  · nlinarith [mul_le_mul h2 h3 (by positivity) (by positivity),
      mul_nonneg (sq_nonneg t) (sq_nonneg (inner ℝ z (Complex.I * a)))]

/-- The discs of small height are nearly holomorphic. -/
theorem isNearlyHolomorphic_arch {t : ℝ} (ht : |t| ≤ 1 / 4) :
    (arch t).IsNearlyHolomorphic symplectic (acs 0) := by
  have hc : ContDiff ℝ ∞ (archFormula t) := contDiff_id.prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (contDiff_const.sub (contDiff_norm_sq ℝ)))).prodMk contDiff_const)
  refine ⟨hc.contMDiff.comp Disc.contMDiff_val, fun (p : Surface) v => ?_⟩
  have h1 (v) : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) (arch t).toFun p v = (velocity p v,
      ((-(2 * t) * inner ℝ (val p) (velocity p v) : ℝ) : ℂ), 0) :=
    (mfderiv_comp_val (hasFDerivAt_archFormula t _).differentiableAt v).trans (by
      rw [(hasFDerivAt_archFormula t _).fderiv]
      rfl)
  have h2 := h1 !₂[v 1, -v 0]
  rw [velocity_turned] at h2
  exact arch_estimate ht (norm_val_le p) h2 (h1 v)

/-- **Bare maps close to the disc have other structures**: in each open set of bare maps round the
disc there is one. -/
theorem exists_branch_moving_ne {O : Set (BareMap (range torus))}
    (hO : ∀ P, ∀ᶠ q in bareDisc.approach P,
      q.1.IsNearlyHolomorphic symplectic (acs 0) → q.1 ∈ O) :
    ∃ v ∈ O, ∃ p, ∀ k, moving.branch v k p 0 ≠ acs 0 0 := by
  have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 / 4 := ((continuous_abs.tendsto' (0 : ℝ) 0
    abs_zero).eventually_le_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht, h⟩, h0⟩ := ((h1.and ((tendsto_arch.eventually (hO ∅)).filter_mono
    nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  refine ⟨arch t, h (isNearlyHolomorphic_arch ht), (Disc.middle : Surface), fun _ h2 => ?_⟩
  have h3 : bump 0 = 1 := bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le)
  have h4 := congrArg (fun b : ℂ × ℂ × ℂ => b.2.1) ((structureMap_apply _ _ _).symm.trans
    ((DFunLike.congr_fun h2 ((1, 0, 0) : ℂ × ℂ × ℂ)).trans (structureMap_zero _ _)))
  have h5 : (1 + |gap (arch t)| : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1 + |gap (arch t)|).ne'
  simp [h3, h5, gap_arch_ne_zero h0] at h4

end SkeinCount.ToricDisc
