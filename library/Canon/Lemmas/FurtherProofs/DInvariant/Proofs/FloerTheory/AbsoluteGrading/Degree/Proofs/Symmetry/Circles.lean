import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.CircleForm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Number

/-!
# The action on the circles

A symmetry carries the circle `k` onto the circle `perm k` once, in the direction of the sign
`turnSign`.  So it carries their classes, the moved circles still have winding zero, and the moved
stems arrive from the side of that sign; the change of tether meets the circle at most once.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.turnSign`: the sign.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.classMatrix_mulVec_single`:
  the classes.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.winding_mem`: **the
  winding vector moves by twice the class**, up to the span of the first generators. -/

open Set Function Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- **An increasing change of parameter keeps the side** of an arrival. -/
theorem ArrivesSide.reparam {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : ℝ}
    {γ : ℝ → S} {c c' : Circle → S} {H : ℝ → ℝ} {b : ℝ} (h : ArrivesSide σ γ c' b)
    (hH : ContDiff ℝ 1 H) (hH' : 0 < deriv H b) (hc : ∀ x, c' (Circle.exp x) = c (Circle.exp (H x)))
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) :
    ArrivesSide σ γ c (H b) := by
  obtain ⟨O, ψ, hO, hb, hinj, hψ, hop, haxis, hpos, hside⟩ := h
  rw [hc] at hb
  refine ⟨O, ψ, hO, hb, hinj, hψ, hop, ?_, ?_, hside⟩
  · rw [← (hH.contDiffAt.hasStrictDerivAt one_ne_zero).map_nhds_eq hH'.ne', eventually_map]
    filter_upwards [haxis] with x hx
    rwa [← hc]
  · have hd : DifferentiableAt ℝ (fun θ => (ψ (c (Circle.exp θ))).re) (H b) :=
      Complex.reCLM.differentiableAt.comp _
        (mdifferentiableAt_iff_differentiableAt.1
          (((hψ.contMDiffAt (hO.mem_nhds hb)).mdifferentiableAt one_ne_zero).comp (H b)
            (hsm.mdifferentiableAt one_ne_zero)))
    rw [show (fun θ => (ψ (c' (Circle.exp θ))).re) = (fun θ => (ψ (c (Circle.exp θ))).re) ∘ H from
        funext fun θ => by rw [Function.comp_apply, hc],
      deriv_comp b hd (hH.differentiable one_ne_zero b)] at hpos
    exact pos_of_mul_pos_left hpos hH'.le

namespace GradingModel

namespace Symmetry

variable {n : ℕ} {M : GradingModel n} (s : Symmetry M)

/-- The direction in which a circle is carried onto its image. -/
def turnSign (k : Fin n) : ℤ := signOf (s.pullOrient (fun _ => true) k)

/-- The lifts go in that direction. -/
theorem turnSign_mul_deriv_pos (k : Fin n) (x : ℝ) :
    0 < (s.turnSign k : ℝ) * deriv (s.lift k) x := by
  have h := s.deriv_orientLift_pos (fun _ => true) k ((s.turnSign k : ℝ) * x)
  rw [deriv_orientLift] at h
  rw [turnSign] at h ⊢
  rwa [← mul_assoc (signOf _ : ℝ) (signOf _ : ℝ) x, signOf_mul_self_real, one_mul,
    show (signOf true : ℝ) = 1 by simp [signOf], one_mul] at h

/-- The sign squares to one. -/
theorem turnSign_mul_self (k : Fin n) : (s.turnSign k : ℝ) * s.turnSign k = 1 :=
  signOf_mul_self_real _

/-- **A circle goes once round** its image. -/
theorem lift_two_pi (k : Fin n) :
    s.lift k (2 * π) = s.lift k 0 + s.turnSign k * (2 * π) := by
  have hinj := (M.circle_attaching.isCurveFamily.injective (s.perm k))
  have e := s.isReparametrised.curve k
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj (((e (2 * π)).symm.trans (by
    simp [Circle.exp_two_pi])).trans (e 0)))
  set σ : ℝ := (s.turnSign k : ℝ) with hσ
  have hσ2 : σ * σ = 1 := s.turnSign_mul_self k
  set F : ℝ → ℝ := fun x => σ * (s.lift k x - s.lift k 0)
  have hF : StrictMono F := strictMono_of_deriv_pos fun x => by
    have hd := ((s.isReparametrised.contDiff k).differentiable one_ne_zero x).hasDerivAt
    rw [((hd.sub_const (s.lift k 0)).const_mul σ).deriv]
    exact s.turnSign_mul_deriv_pos k x
  have hF0 : F 0 = 0 := by simp [F]
  have hFm : F (2 * π) = σ * m * (2 * π) := by simp [F, hm, mul_assoc]
  suffices h : σ * (m : ℝ) = 1 by
    rw [hm, show (m : ℝ) = σ by linear_combination σ * h - (m : ℝ) * hσ2]
  obtain ⟨j, hj⟩ : ∃ j : ℤ, σ * (m : ℝ) = j := ⟨s.turnSign k * m, by simp [σ]⟩
  have h1 : (0 : ℝ) < σ * m := by
    have := hF (show (0 : ℝ) < 2 * π by positivity)
    rw [hF0, hFm] at this
    exact pos_of_mul_pos_left this (by positivity)
  rcases eq_or_ne j 1 with rfl | hj1
  · simpa using hj
  exfalso
  have hj2 : (2 : ℝ) ≤ σ * m := by
    rw [hj] at h1 ⊢
    have : 0 < j := by exact_mod_cast h1
    exact_mod_cast (show (2 : ℤ) ≤ j by lia)
  have hcont : Continuous F :=
    continuous_const.mul ((s.isReparametrised.contDiff k).continuous.sub continuous_const)
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 2 * π by positivity)
    hcont.continuousOn (show 2 * π ∈ Ioo (F 0) (F (2 * π)) by
      rw [hF0, hFm]
      exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩)
  have hlift : s.lift k x = s.lift k 0 + s.turnSign k * (2 * π) := by
    have : σ * F x = σ * (2 * π) := by rw [hFx]
    simp only [F, ← mul_assoc, hσ2, one_mul] at this
    linarith
  have h0 : s.map (M.circle k (Circle.exp x)) = s.map (M.circle k (Circle.exp 0)) := by
    refine (e x).trans (Eq.trans (congrArg _ (Circle.exp_eq_exp.2 ⟨s.turnSign k, hlift⟩)) (e 0).symm)
  obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1
    (M.circle_attaching.isCurveFamily.injective k (s.map.injective h0))
  rw [zero_add] at hq
  have hq1 : (0 : ℝ) < q := by
    by_contra hneg
    nlinarith [hx.1, Real.pi_pos, not_lt.1 hneg]
  have hq2 : (q : ℝ) < 1 := by
    by_contra hge
    nlinarith [hx.2, Real.pi_pos, not_lt.1 hge]
  have q1 : (0 : ℤ) < q := by exact_mod_cast hq1
  have q2 : q < (1 : ℤ) := by exact_mod_cast hq2
  lia

/-- Along a moved circle a function turns as along its image. -/
theorem increment_lift (k : Fin n) {f : Circle → ℂ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) :
    increment (fun x => f (Circle.exp (s.lift k x))) 0 (2 * π) =
      s.turnSign k * (loopTurns f * (2 * π * Complex.I)) := by
  have hH := (s.isReparametrised.contDiff k).continuous
  obtain ⟨a, b, hab⟩ := bddBelow_bddAbove_iff_subset_Icc.1
    ⟨(isCompact_uIcc (a := (0 : ℝ)) (b := 2 * π)).bddBelow_image hH.continuousOn,
      (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * π)).bddAbove_image hH.continuousOn⟩
  have hfc : Continuous fun t => f (Circle.exp t) := hf.comp Circle.exp.continuous
  refine (increment_comp (f := fun t => f (Circle.exp t)) hH.continuousOn
    (fun x hx => hab (mem_image_of_mem _ hx)) hfc.continuousOn fun x _ => h0 _).trans ?_
  rw [lift_two_pi, increment_add_turns hfc (fun t => h0 _)
    (fun t => by rw [Circle.exp_add, Circle.exp_two_pi, mul_one]), increment_self, zero_add,
    ← loopTurns_mul_two_pi hf h0]

/-- The class of a moved circle. -/
theorem circleClass_moved (k : Fin n) :
    circleClass ℚ ((⟨s.map, s.map.continuous⟩ : C(M.Surface, M.Surface)).comp
        (M.generatorMap (.inl k))) =
      (s.turnSign k : ℚ) • circleClass ℚ (M.generatorMap (.inl (s.perm k))) := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨u, rfl⟩ := cls_surjective c
  rw [LinearMap.smul_apply, ← chainClass_circle _ 0, ← chainClass_circle _ 0]
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  have hc : ∀ g : C(Circle, M.Surface),
      IsCycle (Finsupp.single (arc g 0 (0 + 2 * π)) (1 : ℚ)) := fun g =>
    isCycle_single (g.continuous.comp (Circle.exp.continuous.comp (by fun_prop)))
      (by simp [Circle.exp_two_pi]) 1
  rw [smul_eq_mul, Rat.cast_mul, mul_assoc ((s.turnSign k : ℚ) : ℂ), chainClass_mul_increment (hc _),
    chainClass_mul_increment (hc _)]
  have hf : Continuous fun p => (u p : ℂ) := continuous_subtype_val.comp u.continuous
  have harc : ∀ g : C(Circle, M.Surface), chainIncrement (fun p => (u p : ℂ))
      (Finsupp.single (arc g 0 (0 + 2 * π)) 1) =
        increment (fun x => (u (g (Circle.exp x)) : ℂ)) 0 (2 * π) := fun g => by
    have := chainIncrement_arcs (d := 1) (g := fun _ => g) hf (coe_circle_ne_zero u)
      (fun _ => g.continuous) (fun _ => 0) (fun _ => 0 + 2 * π)
    simpa [arcs] using this
  rw [harc, harc]
  have hg : Continuous fun t => (u (M.circle (s.perm k) t) : ℂ) :=
    hf.comp (M.circle_attaching.1 _).contMDiff.continuous
  refine (increment_congr (g := fun x => (u (M.circle (s.perm k) (Circle.exp (s.lift k x))) : ℂ))
    fun x _ => congrArg (fun p => (u p : ℂ)) (s.isReparametrised.curve k x)).trans ?_
  rw [s.increment_lift k hg fun t => coe_circle_ne_zero u _,
    loopTurns_mul_two_pi hg (fun t => coe_circle_ne_zero u _) 0, zero_add, Rat.cast_intCast]
  rfl

/-- **The action on the classes** of the circles. -/
theorem classMatrix_mulVec_single (k : Fin n) :
    classMatrix (M.reading s.map : Aut n) *ᵥ Pi.single (.inl k) 1 =
      s.turnSign k • Pi.single (.inl (s.perm k)) 1 := by
  refine classMap_injective (M := M) ?_
  rw [← M.circleClass_movedCircle s.mem, circleClass_moved, ← M.classMap_single]
  simp [classMap, mul_smul, Finset.smul_sum]

/-- A moved circle has winding zero. -/
theorem omega_windingCrossed (k : Fin n) :
    omega (windingCrossed (M.reading s.map))
      (classMatrix (M.reading s.map : Aut n) *ᵥ Pi.single (.inl k) 1) = 0 := by
  have hg := M.circle_attaching.isCurveFamily
  have hg' := M.isCurveFamily_movedCircle s.map
  have hv := continuous_velocityRatio M.sect_continuous (hg.contMDiff (s.perm k))
    (M.sect_circle_ne_zero _)
  have hv0 : ∀ t, velocityRatio M.sect (M.circle (s.perm k)) t ≠ 0 :=
    velocityRatio_ne_zero (hg.velocity_ne_zero _) (M.sect_circle_ne_zero _)
  have hs0 : ∀ t, M.sect (M.movedCircle s.map k t) ≠ 0 := fun t =>
    (M.isFixedNearZeros s.mem).apply_ne_zero (M.sect_circle_ne_zero k t)
  have hv' := continuous_velocityRatio M.sect_continuous (hg'.contMDiff k) hs0
  have e := loopTurns_mul_two_pi hv' (velocityRatio_ne_zero (hg'.velocity_ne_zero k) hs0) 0
  set r : ℝ → ℂ := fun x => ((deriv (s.lift k) x ^ 4 : ℝ) : ℂ)
  have hH := s.isReparametrised.contDiff k
  have hr0 : ∀ x, 0 < deriv (s.lift k) x ^ 4 := fun x =>
    (by decide : Even 4).pow_pos (s.isReparametrised.deriv_ne_zero k x)
  have hrc : Continuous fun x => Real.log (deriv (s.lift k) x ^ 4) :=
    ((hH.continuous_deriv le_rfl).pow 4).log fun x => (hr0 x).ne'
  have e₁ : increment r 0 (2 * π) = ((Real.log (deriv (s.lift k) (2 * π) ^ 4) -
      Real.log (deriv (s.lift k) 0 ^ 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub]
    exact increment_eq (L := fun x => (Real.log (deriv (s.lift k) x ^ 4) : ℂ))
      (Complex.continuous_ofReal.comp hrc).continuousOn
      fun x _ => by rw [← Complex.ofReal_exp, Real.exp_log (hr0 x)]
  rw [movedCircle] at e
  rw [zero_add, increment_congr (g := fun x => r x *
      velocityRatio M.sect (M.circle (s.perm k)) (Circle.exp (s.lift k x)))
      fun x _ => s.isReparametrised.velocityRatio_eq hg hg' M.sect k x,
    increment_mul (f := r)
      (g := fun x => velocityRatio M.sect (M.circle (s.perm k)) (Circle.exp (s.lift k x)))
      (Complex.continuous_ofReal.comp ((hH.continuous_deriv le_rfl).pow 4)).continuousOn
      (fun x _ => Complex.ofReal_ne_zero.2 (hr0 x).ne')
      (hv.comp (Circle.exp.continuous.comp hH.continuous)).continuousOn (fun x _ => hv0 _), e₁,
    s.increment_lift k hv hv0, show loopTurns (velocityRatio M.sect (M.circle (s.perm k))) = 0 from
      M.turning_circle _] at e
  have h0 : circleTurning M.sect (M.movedCircle s.map k) = 0 := by
    have e' := congrArg Complex.im e
    simp [Real.pi_ne_zero] at e'
    exact e'
  rw [M.circleTurning_movedCircle s.mem k] at h0
  lia

/-- The moved stems arrive from the side of the sign. -/
theorem arrivesSide_moved (k : Fin n) :
    ArrivesSide (s.turnSign k : ℝ) (s.map ∘ M.stem k) (M.circle (s.perm k))
      (s.base (s.perm k)) := by
  have h := (M.stem_left k).image (s := s.map) s.mem.1
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => M.circle j (Circle.exp θ) :=
    M.circle_attaching.isCurveFamily.contMDiff
  have hpos := s.turnSign_mul_deriv_pos k (M.baseAngle k)
  simp only [base, reparamAngles, Equiv.symm_apply_apply]
  unfold turnSign signOf at hpos ⊢
  split_ifs at hpos ⊢
  · simp only [Int.cast_one, one_mul] at hpos ⊢
    exact h.reparam (s.isReparametrised.contDiff k) hpos (s.isReparametrised.curve k) (hsm _)
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hpos ⊢
    have hd : 0 < deriv (fun x => -s.lift k x) (M.baseAngle k) := by
      rwa [deriv.fun_neg]
    have := (h.reparam (c := fun t => M.circle (s.perm k) t⁻¹) (s.isReparametrised.contDiff k).neg
      hd (fun x => by simpa [Circle.exp_neg] using s.isReparametrised.curve k x)
      (by
        refine ((hsm (s.perm k)).comp (contDiff_neg.contMDiff (𝕜 := ℝ) (n := 1))).congr fun θ => ?_
        simp [Circle.exp_neg])).reverse
    simpa using this

/-- The pairing of the moved stems with the whole circle. -/
theorem two_mul_pairing_stems {Y : Set (Symmetry M)} {I : IndexData M.Surface}
    (hI : IsChangeData (fun _ => true) Y I) {a : Symmetry M} (ha : a ∈ Y) (k : Fin n) :
    2 * FloerTheory.AbsoluteGrading.pairing I.push I.time a.tether.chain (Finsupp.single
        (arc (M.circle (a.perm k))
      (a.base (a.perm k)) (a.base (a.perm k) + 2 * π)) 1) = -a.turnSign k := by
  classical
  have hg := M.circle_attaching.isCurveFamily
  have hsys := hI.system
  have hτ := hI.tether a ha
  have hor : orient (fun _ => true) M.circle = M.circle := funext fun j => funext fun t => by
    simp [orient]
  rw [hor] at hsys hτ
  have hinj : Injective fun j => a.map ∘ M.stem j := fun i j h => by
    by_contra hij
    have e := a.map.injective (congrFun h 1)
    rw [M.stem_of_one_le i 1 le_rfl, M.stem_of_one_le j 1 le_rfl] at e
    exact disjoint_left.1 (hg.disjoint hij) (mem_range_self _) ⟨_, e.symm⟩
  have hγ : ∀ j, IsPushablePath I.push I.time (corners Y) (a.map ∘ M.stem j) := fun j =>
    hτ.pushable _ (by
      rw [show (orientTether (fun _ => true) a).chain = a.tether.chain from rfl, tether,
        Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finset.sum_eq_single j
        (fun i _ hi => Finsupp.single_eq_of_ne (hinj.ne hi).symm)
        (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
      exact one_ne_zero)
  have hb : M.circle (a.perm k) (Circle.exp (a.base (a.perm k))) ∈ corners Y := by
    rw [a.circle_base]
    exact moved_mem_corners ha k
  have hpk : PushApart I.push (corners Y) (range (M.circle (a.perm k))) I.time :=
    fun t t' ht ht' hts h0 p hp q hq =>
      hsys.points t t' ht ht' hts h0 p hp q (mem_iUnion.2 ⟨_, hq⟩)
  have hoff : ∀ j t, t < 1 → ∀ i, (a.map ∘ M.stem j) t ∉ range (M.circle i) := by
    intro j t ht i h
    obtain ⟨l, rfl⟩ := a.perm.surjective i
    rw [← image_range_circle] at h
    obtain ⟨q, hq, e⟩ := h
    exact M.stem_off j t ht (mem_iUnion.2 ⟨l, a.map.injective e ▸ hq⟩)
  have hval : ∀ j, FloerTheory.AbsoluteGrading.pairing I.push I.time (Finsupp.single
      (a.map ∘ M.stem j) (1 : ℚ))
      (Finsupp.single (arc (M.circle (a.perm k)) (a.base (a.perm k))
        (a.base (a.perm k) + 2 * π)) 1) = if j = k then -(a.turnSign k : ℚ) / 2 else 0 := fun j => by
    split_ifs with hjk
    · subst hjk
      have e := pairing_single_circle hsys.family hI.index.push hI.index.ne_zero (hγ j) hpk hb
        (by rw [a.circle_base, Function.comp_apply, M.stem_of_one_le j 1 le_rfl]; rfl)
        (fun t ht => hoff j t ht _) (by unfold turnSign signOf; split_ifs <;> simp)
        (a.arrivesSide_moved j) (hsys.im_ne_zero _ _)
      rw [← Rat.cast_inj (α := ℝ), e]
      push_cast
      rfl
    · refine pairing_eq_zero_of_disjoint hI.index.push hI.index.ne_zero (hγ j)
        (isPushablePath_arc (hg.continuous _) hpk hb
          (by rw [Circle.exp_add, Circle.exp_two_pi, mul_one]; exact hb))
        (disjoint_left.2 fun p ⟨t, ht⟩ hp => ?_)
      have hp' : p ∈ range (M.circle (a.perm k)) := range_arc_subset _ _ _ hp
      rcases lt_or_ge t 1 with h | h
      · exact hoff j t h _ (ht.symm ▸ hp')
      · rw [← ht, Function.comp_apply, M.stem_of_one_le j t h, ← basePoint, ← a.circle_base] at hp'
        exact disjoint_left.1 (hg.disjoint (a.perm.injective.ne hjk)) (mem_range_self _) hp'
  simp only [tether, map_sum, LinearMap.coe_sum, Finset.sum_apply, hval, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- **The class meets a circle** once if the symmetry reverses it, else not at all. -/
theorem omega_tetherVector (k : Fin n) :
    2 * omega s.tetherVector (Pi.single (.inl (s.perm k)) 1) = s.turnSign k - 1 := by
  classical
  set i := s.perm k
  obtain ⟨I, hI⟩ := exists_isChangeData (fun _ => true) (toFinite ({1, s} : Set (Symmetry M)))
  have hg := M.circle_attaching.isCurveFamily
  have hor : orient (fun _ => true) M.circle = M.circle := funext fun j => funext fun t => by
    simp [orient]
  have hsys := hI.system
  have h1 := hI.tether 1 (Or.inl rfl)
  have hs := hI.tether s (Or.inr rfl)
  rw [hor] at hsys h1 hs
  simp only [orientTether, signAngle_true] at h1 hs
  set A : ℝ → Chain M.Surface := fun b => Finsupp.single (arc (M.circle i) b (b + 2 * π)) 1
  have hW : PushApart I.push (corners {1, s}) (⋃ _ : Fin 1, range (M.circle i)) I.time := by
    rw [iUnion_const]
    exact fun t t' ht ht' hts h0 p hp q hq =>
      hsys.points t t' ht ht' hts h0 p hp q (mem_iUnion.2 ⟨_, hq⟩)
  have hper : ∀ {b : ℝ}, M.circle i (Circle.exp b) ∈ corners {1, s} →
      M.circle i (Circle.exp (b + 2 * π)) ∈ corners {1, s} := fun h => by
    rwa [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hA : ∀ {b : ℝ}, M.circle i (Circle.exp b) ∈ corners {1, s} →
      IsPushable I.push I.time (corners {1, s}) (A b) := fun h =>
    isPushable_single (isPushablePath_arc (hg.continuous i)
      (by simpa only [iUnion_const] using hW) h (hper h)) 1
  have hb₀ := h1.base_mem i
  have hb₁ := hs.base_mem i
  set b₀ := (1 : Symmetry M).base i
  set b₁ := s.base i
  have harcs : ∀ p q : ℝ, (Finsupp.single (arc (M.circle i) p q) (1 : ℚ) : Chain M.Surface) =
      arcs (fun _ : Fin 1 => M.circle i) (fun _ => p) fun _ => q := fun p q => by simp [arcs]
  -- the start of the whole circle does not matter
  have hshift : ∀ {Q : Chain M.Surface}, IsPushable I.push I.time (corners {1, s}) Q →
      FloerTheory.AbsoluteGrading.pairing I.push I.time Q (A
          b₁) = FloerTheory.AbsoluteGrading.pairing I.push I.time Q (A b₀) := fun {Q} hQ => by
    rw [pairing_swap hI.index.push hI.index.ne_zero hQ (hA hb₁),
      pairing_swap hI.index.push hI.index.ne_zero hQ (hA hb₀)]
    have hc : ∀ _ : Fin 1, Continuous (M.circle i) := fun _ => hg.continuous i
    have f₁ := pairing_arcs_split hI.index.push hI.index.ne_zero hc hW (p := fun _ => b₁)
      (q := fun _ => b₀) (r := fun _ => b₁ + 2 * π) (fun _ => hb₁) (fun _ => hb₀)
      (fun _ => hper hb₁) hQ
    have f₂ := pairing_arcs_split hI.index.push hI.index.ne_zero hc hW (p := fun _ => b₀)
      (q := fun _ => b₁ + 2 * π) (r := fun _ => b₀ + 2 * π) (fun _ => hb₀) (fun _ => hper hb₁)
      (fun _ => hper hb₀) hQ
    have e : arc (M.circle i) (b₁ + 2 * π) (b₀ + 2 * π) = arc (M.circle i) b₁ b₀ :=
      funext fun t => congrArg _ (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
    simp only [← harcs, e] at f₁ f₂
    simp only [A]
    linarith
  have hpairA : FloerTheory.AbsoluteGrading.pairing I.push I.time (arcs M.circle s.base
      (1 : Symmetry M).base) (A b₀) = 0 := by
    rw [arcs, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp only [A, harcs]
      exact pairing_arcs_self hI.index.push hI.index.ne_zero (fun _ => hg.continuous _)
        (fun t t' ht ht' hts h0 p hp q hq => by
          rw [iUnion_const] at hp hq
          exact hsys.self t t' ht ht' hts h0 p (mem_iUnion.2 ⟨_, hp⟩) q (mem_iUnion.2 ⟨_, hq⟩))
        _ _ _ _
    · have hpj : PushApart I.push (corners {1, s}) (range (M.circle j)) I.time :=
        fun t t' ht ht' hts h0 p hp q hq =>
          hsys.points t t' ht ht' hts h0 p hp q (mem_iUnion.2 ⟨_, hq⟩)
      exact pairing_eq_zero_of_disjoint hI.index.push hI.index.ne_zero
        (isPushablePath_arc (hg.continuous j) hpj (hs.base_mem j) (h1.base_mem j))
        (isPushablePath_arc (hg.continuous i) (by simpa only [iUnion_const] using hW) hb₀ (hper hb₀))
        ((hg.disjoint hji).mono (range_arc_subset _ _ _) (range_arc_subset _ _ _))
  have e₁ := two_mul_pairing_stems hI (a := 1) (Or.inl rfl) i
  have e₂ := two_mul_pairing_stems hI (a := s) (Or.inr rfl) k
  simp only [show (1 : Symmetry M).perm i = i from rfl] at e₁
  change 2 * FloerTheory.AbsoluteGrading.pairing I.push I.time (1 : Symmetry M).tether.chain (A
      b₀) = _ at e₁
  change 2 * FloerTheory.AbsoluteGrading.pairing I.push I.time s.tether.chain (A b₁) = _ at e₂
  rw [hshift hs.pushable] at e₂
  obtain ⟨-, -, -, -, hfin, hdim⟩ := exists_intersectionForm ℚ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching
  have h := pairing_eq_neg_form M.isDualPair M.circle_attaching M.dual_attaching hdim M.form_spec.1 hI.index.push hI.index.ne_zero
    (isPushable_tetherCycle hsys h1 hs) (hA hb₀) (chainBoundary_tetherCycle h1 hs)
    (fun f => by simp [A, chainBoundary_single, arc_zero, arc_one, Circle.exp_add,
      Circle.exp_two_pi])
  rw [tetherCycle, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hpairA,
    ← tetherCycle] at h
  have hcl : FloerTheory.AbsoluteGrading.chainClass (A b₀) = M.classMap ℚ (Pi.single (.inl i) 1) := by
    rw [M.classMap_single]
    exact chainClass_circle (M.generatorMap (.inl i)) b₀
  have hone : (1 : Symmetry M).turnSign i = 1 := by
    unfold turnSign pullOrient signOf
    simp [show (1 : Symmetry M).lift i = fun x => x from rfl]
  rw [hone] at e₁
  change _ = -M.form (FloerTheory.AbsoluteGrading.chainClass (tetherCycle M.circle (1 : Symmetry
      M).tether s.tether)) _ at h
  rw [chainClass_between, tetherVector_one, ← M.classMap_sub, sub_zero, hcl, M.form_classMap] at h
  have hq : (2 * omega s.tetherVector (Pi.single (.inl i) 1) : ℤ) =
      ((s.turnSign k - 1 : ℤ) : ℚ) := by
    push_cast at e₁ e₂ h ⊢
    linarith
  exact_mod_cast hq

/-- **The winding vector moves by twice the class**, up to the span of the first generators. -/
theorem winding_mem (i : Fin n) :
    (frameWinding (M.reading s.map) + fieldShift n - (2 : ℤ) • s.tetherVector) (.inr i) = 0 := by
  obtain ⟨k, rfl⟩ := s.perm.surjective i
  set A := classMatrix (M.reading s.map : Aut n)
  set e : Vec n := Pi.single (.inl (s.perm k)) 1
  have hA : A *ᵥ Pi.single (.inl k) 1 = s.turnSign k • e := s.classMatrix_mulVec_single k
  have hfw : omega (A *ᵥ Pi.single (.inl k) 1) (frameWinding (M.reading s.map)) = -1 := by
    rw [frameWinding, map_neg, map_add, omega_mulVec, omega_single_fieldShift,
      omega_swap (windingCrossed (M.reading s.map)), s.omega_windingCrossed k]
    ring
  rw [hA, map_smul, LinearMap.smul_apply, smul_eq_mul, omega_swap (frameWinding _)] at hfw
  have hz := s.omega_tetherVector k
  have hF : omega (fieldShift n) e = -1 := by simp [e, fieldShift]
  have hσ : s.turnSign k * s.turnSign k = 1 := signOf_mul_self _
  rw [← neg_eq_zero, ← omega_single_inl]
  change omega (frameWinding (M.reading s.map) + fieldShift n - (2 : ℤ) • s.tetherVector) e = 0
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hF]
  linear_combination (-s.turnSign k) * hfw - omega (frameWinding (M.reading s.map)) e * hσ - hz

end Symmetry

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
