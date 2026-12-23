/-
The periodic domain of the zero surgery of a winding frame.
-/
import Canon.Lemmas.BorderedFloer.GeneratorCount.Crossings
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.PairRelation
import Canon.Lemmas.FloerAnalysis.SURG.BandShiftIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingSurgery
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ZeroTriple

/-!
# The periodic domain of the zero surgery

The map of a winding frame to the circle has degree zero on the lower circles and on the circles of
the zero surgery, and degree one on the meridian.  So it is dual to a combination of the circles of
the zero surgery in which the longitude occurs once, and this combination is one of the lower
circles.  The domain between the two is a Seifert surface of the knot.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.degree_zeroFamily`: the degrees.
* `FloerAnalysis.Surgery.WindingFrame.exists_periodicDomain_zeroFamily`: the domain.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Matrix HeegaardFloer Manifold3 Bruschlinsky
open FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A map has the same degree at both ends of a family of circles. -/
theorem degree_comp_eq {K : ℝ × Circle → S} (hK : Continuous K) {γ γ' : C(Circle, S)}
    (h0 : ∀ u, K (0, u) = γ u) (h1 : ∀ u, K (1, u) = γ' u) (f : C(S, Circle)) :
    Circle.degree (f.comp γ) = Circle.degree (f.comp γ') :=
  Circle.degree_eq_of_homotopic ⟨{
    toFun := fun p => f (K (p.1, p.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun u => congrArg f (h0 u)
    map_one_left := fun u => congrArg f (h1 u) }⟩

/-- **The map of the frame has degree zero on the circles of the zero surgery.** -/
theorem degree_zeroFamily (j : Fin d) (h : Continuous (F.zeroFamily j)) :
    Circle.degree (F.map.comp ⟨F.zeroFamily j, h⟩) = 0 := by
  have hw : Continuous (F.wound loopShift j) :=
    (F.isSmoothEmbedding_wound isShift_loopShift j).contMDiff.continuous
  suffices h0 : Circle.degree (F.map.comp ⟨F.wound loopShift j, hw⟩) = 0 by
    have e : F.map.comp ⟨F.zeroFamily j, h⟩ =
        (F.map.comp ⟨F.wound loopShift j, hw⟩).comp Circle.invMap := rfl
    rw [e, Circle.degree_comp, h0, zero_mul]
  have hlift : ∀ {γ : C(Circle, S)}, (∀ H, IsCircleLift F.map γ H → ∀ s, H (s + 2 * π) = H s) →
      Circle.degree (F.map.comp γ) = 0 := fun {γ} hγ => by
    obtain ⟨H, hH⟩ := exists_isCircleLift F.map γ.continuous
    exact Circle.degree_eq_of_lift hH.1 hH.2 (t := 0) (by rw [hγ H hH]; simp)
  rcases eq_or_ne j F.μ with rfl | hj
  · have hsh : ∀ r : ℝ, IsShift (7 / 8) fun t => r * loopShift t := fun r =>
      ⟨by norm_num, contDiff_const.mul isShift_loopShift.contDiff, fun t ht => ⟨0, by
        simp [loopShift, loopTurns_eq_zero ht]⟩⟩
    have hlong : Continuous F.long := F.isRadius.isSmoothEmbedding.contMDiff.continuous
    have hK : Continuous fun p : ℝ × Circle =>
        bandShift (F.band F.μ) (fun t => p.1 * loopShift t) (F.long p.2) :=
      ((F.isBand F.μ).contMDiff_bandShift_prod (σ := fun r t => r * loopShift t)
        (contDiff_fst.mul (isShift_loopShift.contDiff.comp contDiff_snd)) hsh).continuous.comp
          (continuous_fst.prodMk (hlong.comp continuous_snd))
    rw [← degree_comp_eq hK (γ := ⟨F.long, hlong⟩) (fun u => ?_) (fun u => ?_) F.map]
    · exact hlift F.degree_long
    · by_cases hu : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ F.band F.μ p = F.long u
      · obtain ⟨p, hp, e⟩ := hu
        rw [ContinuousMap.coe_mk, ← e, (F.isBand F.μ).bandShift_apply _ hp, zero_mul, add_zero]
      · exact bandShift_of_notMem _ fun p hp e => hu ⟨p, hp, e⟩
    · simp only [one_mul, ContinuousMap.coe_mk]
      rw [wound_self]
      rfl
  · have hK := continuous_graphCircle_mul (F.isBand j) translateHeight_spec.1.continuous
      translateHeight_spec.2.1
    have hex : ∀ r s : ℝ, graphCircle (F.band j) (fun x => r * translateHeight x)
        (Circle.exp s) = F.band j (s, r * translateHeight s) := fun r s =>
      Manifold.circleDescent_exp ((F.isBand j).periodic_graph
        (h := fun x => r * translateHeight x) fun x =>
          congrArg (r * ·) (translateHeight_spec.2.1 x)) s
    have hcore : Continuous (F.core j) := (F.isSmoothEmbedding_core j).contMDiff.continuous
    rw [← degree_comp_eq hK (γ := ⟨F.core j, hcore⟩) (fun u => ?_) (fun u => ?_) F.map]
    · exact hlift fun H hH s => by simpa [hj] using F.degree_core j H hH s
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [hex, zero_mul, ContinuousMap.coe_mk, F.core_exp]
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [hex, one_mul, ContinuousMap.coe_mk, F.wound_exp _ hj]

/-- **The periodic domain of the zero surgery**: it has the longitude once in its boundary. -/
theorem exists_periodicDomain_zeroFamily :
    ∃ P : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.zeroFamily) {F.wPoint} P ∧
      HasCircleJump P (otherCircles F.zeroFamily (circleSet F.lower) F.μ) (F.zeroFamily F.μ) 1 := by
  have := F.isOfType.compactSpace
  obtain ⟨⟨-, hl, hc, hz, -, hlz, hcz, -⟩, -⟩ :=
    F.isTwoHandleTriple_zeroFamily (t := -(1 / 4)) (by norm_num [abs_of_pos]) (by norm_num)
  obtain ⟨y, hy⟩ := BorderedFloer.GeneratorCount.exists_degree_eq_sum F.isOfType hz (cls F.map)
    fun j => F.degree_zeroFamily j _
  -- the lower circles
  have hy0 : y ᵥ* intersectionMatrix F.zeroFamily F.lower = 0 := funext fun i => by
    have h := hy (F.lower i) (hl.1 i) fun j s t e => isTransversePair_comm hlz j i s t e
    refine h.symm.trans (Circle.degree_eq_of_lift (F := 0) continuous_const (fun t => ?_) (t := 0)
      (by simp))
    exact Circle.exp_zero.trans (F.map_lower i _).symm
  -- the meridian
  have hμ : y F.μ = 1 := by
    have h := hy (F.core F.μ) (hc.1 F.μ) fun j s t e => isTransversePair_comm hcz j F.μ s t e
    obtain ⟨H, hH⟩ := exists_isCircleLift F.map (hc.1 F.μ).contMDiff.continuous
    have h1 : Bruschlinsky.degree (circleMap (hc.1 F.μ)) (cls F.map) = 1 :=
      Circle.degree_eq_of_lift hH.1 hH.2 (t := 0) (by simpa using F.degree_core F.μ H hH 0)
    rw [h1, Finset.sum_eq_single F.μ (fun j _ hj => ?_) (by simp),
      algebraicIntersection_swap] at h
    · obtain ⟨he, hs⟩ := F.crossingSign_zeroFamily
      have hset : {p : Circle × Circle | F.core F.μ p.1 = F.zeroFamily F.μ p.2} =
          {(Circle.exp (F.s₀ + loopShift 0), 1)} := by
        refine subset_antisymm (fun p hp => ?_) (singleton_subset_iff.2 he)
        have h2 : F.core F.μ p.1 ∈ range (F.core F.μ) ∩ range (F.zeroFamily F.μ) :=
          ⟨mem_range_self _, p.2, Eq.symm hp⟩
        rw [F.range_core_inter_zeroFamily] at h2
        exact Prod.ext ((hc.1 F.μ).isEmbedding.injective h2)
          ((hz.1 F.μ).isEmbedding.injective ((Eq.symm hp).trans (Eq.trans h2 he)))
      rw [algebraicIntersection, hset, finsum_mem_singleton, hs] at h
      linarith
    · rw [algebraicIntersection_of_disjoint, mul_zero]
      rw [range_zeroFamily]
      refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact hj (wound_core_cases isShift_loopShift hv.symm).1
  obtain ⟨P, hP, hj⟩ := FloerTheory.TorsionNonvanishing.exists_periodicDomain_of_vecMul_eq_zero
    F.isOfType hz hl (isTransversePair_comm hlz) hy0
  refine ⟨P, isPeriodicDomain_swap hP, hasCircleJump_of_forall_hasJump fun θ hθ => ?_⟩
  rw [← hμ]
  exact hj F.μ θ fun j h => hθ (Or.inl (mem_iUnion.2 ⟨j, h⟩))

end FloerAnalysis.Surgery.WindingFrame

end
