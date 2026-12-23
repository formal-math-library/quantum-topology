/-
A map to the circle equal to the angle near two circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Torus.Automorphism
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Angles near two circles

A map to the circle defined off two disjoint circles which winds once, in one of the two senses,
along each parallel is changed in their tubes to the angle of the tube, so that it extends over
the circles, and then made smooth.

## Main results

* `HandleCalculus.Wall.exists_punctured_lift`: a real lift in the punctured model.
* `HandleCalculus.Wall.exists_smooth_angle`: the smooth map.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A map to the circle on the punctured model of a circle tube which has degree zero along one
parallel has a real lift. -/
theorem exists_punctured_lift {q : ↥({0}ᶜ : Set R3) × Circle → Circle} (hq : Continuous q)
    (a₀ : ↥({0}ᶜ : Set R3))
    (hdeg : Circle.degree ⟨fun θ => q (a₀, θ), hq.comp (Continuous.prodMk_right a₀)⟩ = 0) :
    ∃ l : ↥({0}ᶜ : Set R3) × Circle → ℝ, Continuous l ∧ ∀ p, Circle.exp (l p) = q p := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨g, -⟩ := exists_homotopyEquiv_punctured R3
  have : SimplyConnectedSpace ↥({0}ᶜ : Set R3) := g.symm.simplyConnectedSpace
  have : LocallyPathConnectedSpace ↥({0}ᶜ : Set R3) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  have : SimplyConnectedSpace (↥({0}ᶜ : Set R3) × ℝ) := SimplyConnectedSpace.prod
  let Q : C(↥({0}ᶜ : Set R3) × ℝ, Circle) :=
    ⟨fun p => q (p.1, Circle.exp p.2), hq.comp (by fun_prop)⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (Q (a₀, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts Q (a₀, (0 : ℝ)) e₀ he₀
  have hL' : ∀ p, Circle.exp (L p) = Q p := congrFun hL
  have hper : ∀ p : ↥({0}ᶜ : Set R3) × ℝ, L (p.1, p.2 + 2 * Real.pi) = L p := by
    refine congrFun (Circle.eq_of_exp_eq (L.continuous.comp (by fun_prop))
      L.continuous (fun p => ?_)
      (a₀, 0) ?_)
    · rw [hL', hL']
      simp [Q, Circle.exp_add, Circle.exp_two_pi]
    · rw [Circle.lift_add_two_pi (F := fun t => L (a₀, t))
        (f := ⟨fun θ => q (a₀, θ), hq.comp (Continuous.prodMk_right a₀)⟩)
        (L.continuous.comp (Continuous.prodMk_right a₀)) (fun t => hL' (a₀, t)), hdeg]
      simp
  have hper' : ∀ (a : ↥({0}ᶜ : Set R3)) (t : ℝ) (m : ℤ),
      L (a, t + m * (2 * Real.pi)) = L (a, t) := fun a t m =>
    (Function.Periodic.int_mul (f := fun t => L (a, t)) (fun t => hper (a, t)) m) t
  have hfac : ∀ (a : ↥({0}ᶜ : Set R3)) (s t : ℝ), Circle.exp s = Circle.exp t →
      L (a, s) = L (a, t) := fun a s t h => by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
    exact hper' a t m
  have hopen : IsOpenQuotientMap (Prod.map (id : ↥({0}ᶜ : Set R3) → _) (Circle.exp : ℝ → Circle)) :=
    IsOpenQuotientMap.id.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  let l : ↥({0}ᶜ : Set R3) × Circle → ℝ := fun p =>
    L (p.1, (Circle.exp_surjective p.2).choose)
  have hl : ∀ (a : ↥({0}ᶜ : Set R3)) (t : ℝ), l (a, Circle.exp t) = L (a, t) := fun a t =>
    hfac a _ t (Circle.exp_surjective (Circle.exp t)).choose_spec
  refine ⟨l, hopen.continuous_comp_iff.1 ?_, fun p => ?_⟩
  · rw [show l ∘ Prod.map id Circle.exp = L from funext fun p => hl p.1 p.2]
    exact L.continuous
  · obtain ⟨a, θ⟩ := p
    obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
    rw [hl, hL']
    rfl

variable {W : ClosedFour} {V V' : CircleModel → W.carrier}

/-- The change in one tube. -/
private theorem exists_angle_step (hV : IsCircleTube W V) {A : Set W.carrier} (hA : IsClosed A)
    (hd : Disjoint (range V) A) {f : W.carrier → Circle}
    (hf : ContinuousOn f (circleCore V ∪ A)ᶜ) (ε : ℤ) {a₀ : R3} (ha₀ : a₀ ≠ 0)
    (hdeg : Circle.degree ⟨fun θ => f (V (a₀, θ)), hf.comp_continuous
      (hV.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right a₀)) fun _ hθ =>
        hθ.elim (fun h => ha₀ (hV.mem_core_iff.1 h)) (disjoint_left.1 hd (mem_range_self _))⟩ = ε) :
    ∃ f' : W.carrier → Circle, ContinuousOn f' Aᶜ ∧ (∀ p, ‖p.1‖ ≤ 1 → f' (V p) = p.2 ^ ε) ∧
      ∀ w ∉ range V, f' w = f w := by
  classical
  have hc := hV.isLocalDiffeomorph.contMDiff.continuous
  have hoff : ∀ p : CircleModel, p.1 ≠ 0 → V p ∈ (circleCore V ∪ A)ᶜ := fun p hp h =>
    h.elim (fun h => hp (hV.mem_core_iff.1 h)) (disjoint_left.1 hd (mem_range_self _))
  let fV : ↥({0}ᶜ : Set R3) × Circle → Circle := fun p => f (V ((p.1 : R3), p.2))
  have hfV : Continuous fV := hf.comp_continuous (hc.comp (by fun_prop)) fun p => hoff _ p.1.2
  let q : ↥({0}ᶜ : Set R3) × Circle → Circle := fun p => fV p * p.2 ^ (-ε)
  have hq : Continuous q := hfV.mul ((continuous_zpow (-ε)).comp continuous_snd)
  have hq0 : Circle.degree
      ⟨fun θ => q (⟨a₀, ha₀⟩, θ), hq.comp (Continuous.prodMk_right (⟨a₀, ha₀⟩ : ↥({0}ᶜ : Set R3)))⟩
      = 0 := by
    have h := Circle.degree_zpow_mul_zpow
      ⟨fun θ => fV (⟨a₀, ha₀⟩, θ), hfV.comp (Continuous.prodMk_right _)⟩
      (ContinuousMap.id Circle) 1 (-ε)
    have hd' : Circle.degree ⟨fun θ => fV (⟨a₀, ha₀⟩, θ),
        hfV.comp (Continuous.prodMk_right _)⟩ = ε := hdeg
    rw [hd', Circle.degree_id] at h
    simp only [ContinuousMap.coe_mk, zpow_one, ContinuousMap.id_apply] at h
    exact h.trans (by ring)
  obtain ⟨l, hl, hlq⟩ := exists_punctured_lift hq _ hq0
  let χ : R3 → ℝ := fun a => max 0 (min 1 (2 - ‖a‖))
  have hχ : Continuous χ := by fun_prop
  have hχ1 : ∀ a, ‖a‖ ≤ 1 → χ a = 1 := fun a ha => by
    simp only [χ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ2 : ∀ a, 2 ≤ ‖a‖ → χ a = 0 := fun a ha => by
    simp only [χ]
    rw [max_eq_left (min_le_of_right_le (by linarith))]
  let inv := invFun V
  have hinv : ∀ p, inv (V p) = p := leftInverse_invFun hV.injective
  let g : CircleModel → ℝ := fun p => if h : p.1 ≠ 0 then χ p.1 * l (⟨p.1, h⟩, p.2) else 0
  let f' : W.carrier → Circle := fun w =>
    if w ∈ V '' {p | ‖p.1‖ < 1} then (inv w).2 ^ ε
    else if w ∈ range V then f w * (Circle.exp (g (inv w)))⁻¹ else f w
  have hin : ∀ p : CircleModel, ‖p.1‖ ≤ 1 → f' (V p) = p.2 ^ ε := by
    intro p hp
    by_cases h1 : V p ∈ V '' {p | ‖p.1‖ < 1}
    · simp only [f']
      rw [if_pos h1, hinv]
    · have hp0 : p.1 ≠ 0 := fun h0 => h1 ⟨p, by simp [h0], rfl⟩
      simp only [f']
      rw [if_neg h1, if_pos (mem_range_self p), hinv]
      simp only [g]
      rw [dif_pos hp0, hχ1 _ hp, one_mul, hlq]
      simp [q, fV]
  have hmid : ∀ p : CircleModel, (hp : p.1 ≠ 0) →
      f' (V p) = f (V p) * (Circle.exp (χ p.1 * l (⟨p.1, hp⟩, p.2)))⁻¹ := by
    intro p hp
    by_cases h1 : V p ∈ V '' {p | ‖p.1‖ < 1}
    · obtain ⟨p', hp', he⟩ := h1
      rw [hV.injective he] at hp'
      rw [hin p (show ‖p.1‖ < 1 from hp').le, hχ1 _ (show ‖p.1‖ < 1 from hp').le, one_mul, hlq]
      simp [q, fV]
    · simp only [f']
      rw [if_neg h1, if_pos (mem_range_self p), hinv]
      simp only [g]
      rw [dif_pos hp]
  have hout : ∀ w ∉ range V, f' w = f w := fun w hw => by
    simp only [f']
    rw [if_neg fun h => hw (image_subset_range _ _ h), if_neg hw]
  refine ⟨f', fun w hw => ContinuousAt.continuousWithinAt ?_, hin, hout⟩
  have hVe := hV.isOpenEmbedding
  -- off the closed thicker tube
  have hK : IsClosed (V '' {p | ‖p.1‖ ≤ 2}) := by
    have : {p : CircleModel | ‖p.1‖ ≤ 2} = closedBall (0 : R3) 2 ×ˢ univ := by
      ext p
      simp
    rw [this]
    exact (((isCompact_closedBall _ _).prod isCompact_univ).image hc).isClosed
  by_cases hwK : w ∈ V '' {p | ‖p.1‖ ≤ 2}
  · obtain ⟨p, hp, rfl⟩ := hwK
    have hVn : ContinuousAt (f' ∘ V) p → ContinuousAt f' (V p) := fun h =>
      (hVe.continuousAt_iff).1 h
    refine hVn ?_
    by_cases hp0 : p.1 = 0
    · have : (f' ∘ V) =ᶠ[𝓝 p] fun p => p.2 ^ ε :=
        eventually_of_mem ((isOpen_lt (f := fun p : CircleModel => ‖p.1‖) (g := fun _ => (1 : ℝ))
          (by fun_prop) continuous_const).mem_nhds (show ‖p.1‖ < 1 by simp [hp0]))
          fun x hx => hin x (le_of_lt hx)
      exact ((continuous_zpow ε).comp continuous_snd).continuousAt.congr this.symm
    · have hop : IsOpen {x : CircleModel | x.1 ≠ 0} :=
        isOpen_compl_singleton.preimage continuous_fst
      refine ContinuousOn.continuousAt ?_ (hop.mem_nhds hp0)
      rw [continuousOn_iff_continuous_domRestrict]
      have hF : Continuous fun x : {x : CircleModel | x.1 ≠ 0} =>
          fV (⟨x.1.1, x.2⟩, x.1.2) *
            (Circle.exp (χ x.1.1 * l (⟨x.1.1, x.2⟩, x.1.2)))⁻¹ := by
        fun_prop
      exact hF.congr fun x => (hmid x.1 x.2).symm
  · have hev : f' =ᶠ[𝓝 w] f := by
      filter_upwards [hK.isOpen_compl.mem_nhds hwK] with y hy
      by_cases hyV : y ∈ range V
      · obtain ⟨p, rfl⟩ := hyV
        have hp : 2 < ‖p.1‖ := not_le.1 fun h => hy ⟨p, h, rfl⟩
        have hp0 : p.1 ≠ 0 := norm_pos_iff.1 (by linarith)
        rw [hmid p hp0, hχ2 _ hp.le]
        simp
      · exact hout y hyV
    refine (hf.continuousAt ((hV.isClosed_core.union hA).isOpen_compl.mem_nhds ?_)).congr hev.symm
    rintro (h | h)
    · obtain ⟨p, hp, rfl⟩ := h
      exact hwK ⟨p, by simp [show p.1 = 0 from hp], rfl⟩
    · exact hw h

/-- The unit vector of a complex number, near the circle, is smooth. -/
private theorem contMDiff_unitVector {g : W.carrier → ℂ}
    (hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ g) (h0 : ∀ w, g w ≠ 0) :
    ∃ f : W.carrier → Circle, ContMDiff (𝓡∂ 4) (𝓡 1) ∞ f ∧
      ∀ w, (f w : ℂ) = ‖g w‖⁻¹ • g w := by
  have hn : ∀ w, ‖g w‖⁻¹ • g w ∈ Metric.sphere (0 : ℂ) 1 := fun w => by
    simp [h0 w]
  have hs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ fun w => ‖g w‖⁻¹ • g w := fun w =>
    ((contDiffAt_id.norm ℝ (h0 w)).inv (norm_ne_zero_iff.2 (h0 w))).contMDiffAt.comp w
      (hg w) |>.smul (hg w)
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact ⟨fun w => ⟨_, hn w⟩, hs.codRestrict_sphere hn, fun w => rfl⟩

/-- **Angles near two circles**: a map to the circle off two disjoint circles of degree one along
a parallel of the first and `ε` along one of the second gives a smooth map on the whole manifold
equal to the angle, resp. its power `ε`, near them. -/
theorem exists_smooth_angle (hV : IsCircleTube W V) (hV' : IsCircleTube W V')
    (hd : Disjoint (range V) (range V')) {f : W.carrier → Circle}
    (hf : ContinuousOn f (circleCore V ∪ circleCore V')ᶜ) (ε : ℤ) {a₀ : R3} (ha₀ : a₀ ≠ 0)
    (hdeg : Circle.degree ⟨fun θ => f (V (a₀, θ)), hf.comp_continuous
      (hV.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right a₀)) fun _ hθ =>
        hθ.elim (fun h => ha₀ (hV.mem_core_iff.1 h))
          fun h => disjoint_left.1 hd (mem_range_self _) (image_subset_range _ _ h)⟩ = 1)
    (hdeg' : Circle.degree ⟨fun θ => f (V' (a₀, θ)), hf.comp_continuous
      (hV'.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right a₀)) fun _ hθ =>
        hθ.elim (fun h => disjoint_left.1 hd (image_subset_range _ _ h) (mem_range_self _))
          fun h => ha₀ (hV'.mem_core_iff.1 h)⟩ = ε) :
    ∃ F : W.carrier → Circle, ContMDiff (𝓡∂ 4) (𝓡 1) ∞ F ∧
      (∀ p, ‖p.1‖ ≤ 1 / 2 → F (V p) = p.2) ∧ ∀ p, ‖p.1‖ ≤ 1 / 2 → F (V' p) = p.2 ^ ε := by
  obtain ⟨f₁, hf₁, hf₁V, hf₁o⟩ := exists_angle_step hV hV'.isClosed_core
    (disjoint_left.2 fun y hy h => disjoint_left.1 hd hy (image_subset_range _ _ h)) hf 1 ha₀ hdeg
  have hf₁' : ContinuousOn f₁ (circleCore V' ∪ ∅)ᶜ := by rwa [union_empty]
  have hsame : ∀ θ, f₁ (V' (a₀, θ)) = f (V' (a₀, θ)) := fun θ =>
    hf₁o _ fun h => disjoint_left.1 hd h (mem_range_self _)
  obtain ⟨f₂, hf₂, hf₂V', hf₂o⟩ := exists_angle_step hV' isClosed_empty (disjoint_empty _) hf₁' ε
    ha₀ (Eq.trans (congrArg Circle.degree (ContinuousMap.ext hsame)) hdeg')
  rw [compl_empty, continuousOn_univ] at hf₂
  have hf₂V : ∀ p, ‖p.1‖ ≤ 1 → f₂ (V p) = p.2 := fun p hp => by
    rw [hf₂o _ (disjoint_left.1 hd (mem_range_self p)), hf₁V p hp, zpow_one]
  -- smoothing off the thinner tubes
  let S : Set W.carrier := V '' {p | ‖p.1‖ ≤ 1 / 2} ∪ V' '' {p | ‖p.1‖ ≤ 1 / 2}
  let U : Set W.carrier := V '' {p | ‖p.1‖ < 1} ∪ V' '' {p | ‖p.1‖ < 1}
  have hball : {p : CircleModel | ‖p.1‖ ≤ 1 / 2} = closedBall (0 : R3) (1 / 2) ×ˢ univ := by
    ext p
    simp
  have hS : IsClosed S := by
    simp only [S, hball]
    exact (((isCompact_closedBall _ _).prod isCompact_univ).image
      hV.isLocalDiffeomorph.contMDiff.continuous).isClosed.union
        (((isCompact_closedBall _ _).prod isCompact_univ).image
          hV'.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hlt : IsOpen {p : CircleModel | ‖p.1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have hU : U ∈ 𝓝ˢ S :=
    (((hV.isOpenEmbedding.isOpenMap _ hlt).union
      (hV'.isOpenEmbedding.isOpenMap _ hlt)).mem_nhdsSet).2 (union_subset_union
        (image_mono fun p (hp : ‖p.1‖ ≤ 1 / 2) => show ‖p.1‖ < 1 by linarith)
        (image_mono fun p (hp : ‖p.1‖ ≤ 1 / 2) => show ‖p.1‖ < 1 by linarith))
  have hsm : ∀ {G : CircleModel → W.carrier} (n : ℤ), IsCircleTube W G →
      (∀ p, ‖p.1‖ ≤ 1 → f₂ (G p) = p.2 ^ n) → ∀ w ∈ G '' {p | ‖p.1‖ < 1},
        ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ (fun w => (f₂ w : ℂ)) w := by
    rintro G n hG hGf _ ⟨p, hp, rfl⟩
    have hloc := hG.isLocalDiffeomorph p
    have hev : (fun w => (f₂ w : ℂ)) =ᶠ[𝓝 (G p)]
        (fun x : CircleModel => ((x.2 ^ n : Circle) : ℂ)) ∘ hloc.localInverse := by
      filter_upwards [hloc.localInverse_eventuallyEq_right,
        hloc.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
          (by rw [hloc.localInverse_left_inv hloc.localInverse_mem_target]
              exact hlt.mem_nhds hp)] with w h1 h2
      show (f₂ w : ℂ) = _
      conv_lhs => rw [← show G (hloc.localInverse w) = w from h1]
      rw [hGf _ (le_of_lt h2)]
      rfl
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact (((contMDiff_coe_sphere.comp ((Torus.contMDiff_circle_zpow n).comp contMDiff_snd)) _).comp
      _ hloc.localInverse_contMDiffAt)
  obtain ⟨g, hgd, hgS, -⟩ :=
    (continuous_subtype_val.comp hf₂).exists_contMDiff_approx_and_eqOn (𝓡∂ 4) (⊤ : ℕ∞)
      (continuous_const (y := (1 / 2 : ℝ))) (fun _ => by norm_num) hS hU
      fun w hw => (hw.elim (hsm 1 hV (fun p hp => by rw [hf₂V p hp, zpow_one]) w)
        (hsm ε hV' hf₂V' w)).contMDiffWithinAt
  have hg0 : ∀ w, g w ≠ 0 := fun w h0 => by
    have h : dist (g w) (f₂ w : ℂ) < 1 / 2 := hgd w
    rw [dist_eq_norm, h0, zero_sub, norm_neg, Circle.norm_coe] at h
    norm_num at h
  obtain ⟨F, hF, hFv⟩ := contMDiff_unitVector g.contMDiff hg0
  have hFS : ∀ w ∈ S, F w = f₂ w := fun w hw => Subtype.ext (by
    rw [hFv, show g w = (f₂ w : ℂ) from hgS hw, Circle.norm_coe, inv_one, one_smul])
  exact ⟨F, hF, fun p hp => by rw [hFS _ (Or.inl ⟨p, hp, rfl⟩), hf₂V p (by linarith)],
    fun p hp => by rw [hFS _ (Or.inr ⟨p, hp, rfl⟩), hf₂V' p (by linarith)]⟩

end HandleCalculus.Wall

end
