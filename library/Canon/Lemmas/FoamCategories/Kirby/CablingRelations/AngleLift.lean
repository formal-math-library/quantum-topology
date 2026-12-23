import Canon.Lemmas.FoamCategories.Kirby.RotatedCurves
import Canon.Lemmas.Lasagna.Twist.Shells.Angles
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Angles of circle-valued functions on turned pictures

Every curve of a picture leaves the times between `0` and `1`.  So the circle through any of its
points is homotopic, inside the swept surface, to one over an end, and a circle-valued function
that is `1` over the ends has a continuous real angle.

## Main results

* `FoamCat.KirbyColour.RotatedCurves.hasAngles`: the swept surfaces have angles relative to their
  ends.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace FoamCat.KirbyColour.RotatedCurves

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L} {X : Type}
  [Finite X] (C : RotatedCurves T X)

omit [Finite X] in
/-- A continuous function on the plane over the circle, constant on one line, has an angle which
is periodic along the lines. -/
theorem exists_periodic_angle {h : ℝ × ℝ → Circle} (hc : Continuous h)
    (hper : ∀ s u, h (s + 2 * Real.pi, u) = h (s, u)) {u₀ : ℝ} (h₀ : ∀ s, h (s, u₀) = 1) :
    ∃ θ : ℝ × ℝ → ℝ, Continuous θ ∧ (∀ q, Circle.exp (θ q) = h q) ∧
      ∀ s u, θ (s + 2 * Real.pi, u) = θ (s, u) := by
  obtain ⟨θ, ⟨h0, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨h, hc⟩ (0, u₀) 0 (by simp [h₀])
  have hθ' : ∀ q, Circle.exp (θ q) = h q := congrFun hθ
  refine ⟨θ, θ.continuous, hθ', fun s u => ?_⟩
  have key : (fun q : ℝ × ℝ => θ (q.1 + 2 * Real.pi, q.2)) = θ := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) θ.continuous
      (funext fun q => by simp only [comp_apply, hθ', hper]) (0, u₀) ?_
    have hl : (fun s : ℝ => θ (s, u₀)) = fun _ => (0 : ℝ) :=
      Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) continuous_const
        (funext fun s => by simp [hθ', h₀]) 0 h0
    exact (congrFun hl _).trans h0.symm
  exact congrFun key (s, u)

/-- **Turned pictures have angles**: the part between the times `0` and `1` of a swept surface
has angles relative to its part at these two times. -/
theorem hasAngles :
    Lasagna.HasAngles (C.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})
      (C.carrier ∩ {p | p.2 = 0 ∨ p.2 = 1}) := by
  classical
  obtain ⟨R, hR⟩ := C.exists_bound 1
  refine ⟨?_, fun f hf hne hb => ?_⟩
  · rintro p ⟨⟨x, ⟨s, u⟩, rfl⟩, hp⟩
    let τ : ℝ → ℝ := C.time x
    have hτc : Continuous τ := (C.contDiff_time x).continuous
    let V : Set ℝ := {v | u ≤ v ∧ τ v ∈ Icc (0 : ℝ) 1 ∧ ∀ w ∈ Icc u v, τ w ∈ Icc (0 : ℝ) 1}
    have hu : u ∈ V := ⟨le_rfl, hp, fun w hw => le_antisymm hw.2 hw.1 ▸ hp⟩
    have hVb : ∀ v ∈ V, v ≤ R := fun v hv =>
      (le_abs_self v).trans (hR x v (abs_le.2 ⟨by linarith [hv.2.1.1], hv.2.1.2⟩))
    -- the last parameter reached inside the slab
    obtain ⟨v, hv⟩ : ∃ v, IsLUB V v := ⟨_, isLUB_csSup ⟨u, hu⟩ ⟨R, hVb⟩⟩
    have huv : u ≤ v := hv.1 hu
    have hlt : ∀ w ∈ Ico u v, τ w ∈ Icc (0 : ℝ) 1 := fun w hw => by
      obtain ⟨z, hz, hwz⟩ := (lt_isLUB_iff hv).1 hw.2
      exact hz.2.2 w ⟨hw.1, hwz.le⟩
    have hin : ∀ w ∈ Icc u v, τ w ∈ Icc (0 : ℝ) 1 := fun w hw => by
      rcases huv.eq_or_lt with h | h
      · rw [le_antisymm (h ▸ hw.2) hw.1]; exact hp
      · exact (isClosed_Icc.preimage hτc).closure_subset_iff.2 hlt
          (by rwa [closure_Ico h.ne])
    have hend : τ v = 0 ∨ τ v = 1 := by
      by_contra hne'
      push Not at hne'
      have hopen : τ v ∈ Ioo (0 : ℝ) 1 :=
        ⟨(hin v ⟨huv, le_rfl⟩).1.lt_of_ne hne'.1.symm, (hin v ⟨huv, le_rfl⟩).2.lt_of_ne hne'.2⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage hτc) v hopen
      have hw : ∀ w ∈ Icc u (v + ε / 2), τ w ∈ Icc (0 : ℝ) 1 := fun w hw => by
        rcases le_total w v with h | h
        · exact hin w ⟨hw.1, h⟩
        · refine Ioo_subset_Icc_self (hball ?_)
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
          linarith [hw.2]
      have : v + ε / 2 ≤ v := hv.1 ⟨by linarith, hw _ ⟨by linarith, le_rfl⟩, hw⟩
      linarith
    refine ⟨(fun w => C.map x (s, w)) '' Icc u v, ?_, isPreconnected_Icc.image _
        ((C.contDiff_map x).continuous.comp (by fun_prop)).continuousOn, ⟨u, ⟨le_rfl, huv⟩, rfl⟩,
      C.map x (s, v), ⟨v, ⟨huv, le_rfl⟩, rfl⟩, ⟨x, (s, v), rfl⟩, hend⟩
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨x, (s, w), rfl⟩, hin w hw⟩
  -- the function on the whole surface, equal to `1` outside the slab
  let slab : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ 1}
  let F : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ := fun p => if p ∈ slab then f p else 1
  have hout : IsClosed {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.2 ≤ 0 ∨ 1 ≤ p.2} :=
    (isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const continuous_snd)
  have hcl : IsClosed C.carrier := by
    rw [C.carrier_eq]; exact C.isProperMap_lift.isClosedMap.isClosed_range
  have hF : ContinuousOn F C.carrier := by
    have h1 : ContinuousOn F (C.carrier ∩ slab) := hf.congr fun p hp => if_pos hp.2
    have h2 : ContinuousOn F (C.carrier ∩ {p | p.2 ≤ 0 ∨ 1 ≤ p.2}) := by
      refine (continuousOn_const (c := (1 : ℂ))).congr fun p hp => ?_
      show (if p ∈ slab then f p else 1) = 1
      split_ifs with hs
      · exact hb p ⟨hp.1, hp.2.imp (le_antisymm · hs.1) (le_antisymm hs.2 ·)⟩
      · rfl
    refine (h1.union_of_isClosed h2
      (hcl.inter ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))) (hcl.inter hout)).mono ?_
    intro p hp
    by_cases hs : p ∈ slab
    · exact Or.inl ⟨hp, hs⟩
    · refine Or.inr ⟨hp, ?_⟩
      rcases not_and_or.1 hs with h | h
      · exact Or.inl (not_le.1 h).le
      · exact Or.inr (not_le.1 h).le
  have hFne : ∀ p ∈ C.carrier, F p ≠ 0 := fun p hp => by
    show (if p ∈ slab then f p else 1) ≠ 0
    split_ifs with hs
    · exact hne p ⟨hp, hs⟩
    · exact one_ne_zero
  have step : ∀ x : X, ∃ θ : ℝ × ℝ → ℝ, Continuous θ ∧
      (∀ q, (Circle.exp (θ q) : ℂ) = ‖F (C.map x q)‖⁻¹ • F (C.map x q)) ∧
      ∀ s u, θ (s + 2 * Real.pi, u) = θ (s, u) := by
    intro x
    have hmem : ∀ q, C.map x q ∈ C.carrier := fun q => ⟨x, q, rfl⟩
    have hc : Continuous fun q => F (C.map x q) :=
      hF.comp_continuous (C.contDiff_map x).continuous hmem
    obtain ⟨θ, hθc, hθ, hθp⟩ := exists_periodic_angle
      (h := fun q => (⟨‖F (C.map x q)‖⁻¹ • F (C.map x q),
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hFne _ (hmem q)))⟩ : Circle))
      (((hc.norm.inv₀ fun q => norm_ne_zero_iff.2 (hFne _ (hmem q))).smul hc).subtype_mk _)
      (fun s u => Subtype.ext (by simp only [C.map_add_period x (s, u)]))
      (u₀ := R + 1) fun s => Subtype.ext (by
        have hs : C.map x (s, R + 1) ∉ slab := fun hs => by
          have := (le_abs_self (R + 1)).trans
            (hR x (R + 1) (abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans hs.1, hs.2⟩))
          linarith
        simp [F, hs])
    exact ⟨θ, hθc, fun q => congrArg Subtype.val (hθ q), hθp⟩
  choose θ hθc hθ hθp using step
  let Θ : Dom X → ℝ := fun p =>
    Periodic.lift (f := fun s => θ p.1 (s, p.2.2)) (fun s => hθp p.1 s p.2.2) p.2.1
  have hΘc : Continuous Θ := by
    refine continuous_sigma fun x => ?_
    rw [← isOpenQuotientMap_angle.continuous_comp_iff]
    exact hθc x
  have hcle : Topology.IsClosedEmbedding C.lift := .of_continuous_injective_isClosedMap
    C.continuous_lift C.injective_lift C.isProperMap_lift.isClosedMap
  refine ⟨extend C.lift Θ 0, ?_, fun p hp => ?_⟩
  · refine ContinuousOn.mono ?_ inter_subset_left
    rw [C.carrier_eq, ← image_univ, hcle.isEmbedding.isInducing.continuousOn_image_iff]
    exact hΘc.continuousOn.congr fun d _ => C.injective_lift.extend_apply Θ 0 d
  · obtain ⟨x, q, rfl⟩ := hp.1
    rw [← C.lift_domMk x q, C.injective_lift.extend_apply]
    simp only [lift_domMk]
    have hn : ‖f (C.map x q)‖ ≠ 0 := norm_ne_zero_iff.2 (hne _ hp)
    have he : f (C.map x q) = ‖f (C.map x q)‖ • Complex.exp (θ x q * Complex.I) := by
      rw [← Circle.coe_exp, hθ, show F (C.map x q) = f (C.map x q) from if_pos hp.2,
        smul_inv_smul₀ hn]
    show _ = _ * Real.cos (θ x q) ∧ _ = _ * Real.sin (θ x q)
    constructor
    · conv_lhs => rw [he, Complex.smul_re, Complex.exp_ofReal_mul_I_re, smul_eq_mul]
    · conv_lhs => rw [he, Complex.smul_im, Complex.exp_ofReal_mul_I_im, smul_eq_mul]

end FoamCat.KirbyColour.RotatedCurves

end
