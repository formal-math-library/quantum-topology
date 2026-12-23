/-
Diffeomorphisms near a homeomorphism of a compact curve.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Surface.TorusGridBeside
import Canon.Lemmas.Topology.TorusUntwist
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.CurveIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Homeomorphisms of compact curves are near diffeomorphisms

A homeomorphism of a compact curve without boundary is joined to a diffeomorphism by an isotopy as
small as wanted.

Route: a lift of the homeomorphism of a circle to the line is smoothed by convolution, and the two
lifts are joined linearly.

## Main results

* `FurtherTheorems.FibredClass.exists_isotopy_circle_near`: the circle.
* `FurtherTheorems.FibredClass.exists_isotopy_curve_near`: compact curves.
-/

open Set Function Topology
open scoped Manifold ContDiff Real Convolution unitInterval

namespace FurtherTheorems.FibredClass

/-- A continuous monotone function that commutes with the turns of the line is near a smooth one
whose derivative is positive. -/
theorem exists_contDiff_turn_near {F : ℝ → ℝ} (hF : Continuous F) (hm : Monotone F)
    (hs : ∀ (t : ℝ) (k : ℤ), F (t + k * (2 * π)) = F t + k * (2 * π)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ → ℝ, ContDiff ℝ ∞ K ∧ (∀ t, 0 < deriv K t) ∧
      (∀ (t : ℝ) (k : ℤ), K (t + k * (2 * π)) = K t + k * (2 * π)) ∧ ∀ t, |K t - F t| < ε := by
  have hπ := Real.two_pi_pos
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, |F t - t| ≤ C := by
    have hp : Periodic (fun t => F t - t) (2 * π) := fun t => by
      have := hs t 1
      simp only [Int.cast_one, one_mul] at this
      show F (t + 2 * π) - (t + 2 * π) = F t - t
      rw [this]
      ring
    obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hπ.ne' (by fun_prop)).exists_norm_le
    exact ⟨C, fun t => hC _ (mem_range_self t)⟩
  obtain ⟨δ, hδ, hFδ⟩ : ∃ δ > 0, ∀ t s, |s - t| < δ → |F s - F t| ≤ ε / 2 := by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := -1) (b := 2 * π + 1)).uniformContinuousOn_of_continuous
        hF.continuousOn) _ (half_pos hε)
    refine ⟨min δ 1, lt_min hδ one_pos, fun t s hts => ?_⟩
    have h1 := Int.floor_le (t / (2 * π))
    have h2 := Int.lt_floor_add_one (t / (2 * π))
    rw [le_div_iff₀ hπ] at h1
    rw [div_lt_iff₀ hπ] at h2
    have h3 := abs_lt.1 (hts.trans_le (min_le_right _ _))
    have h4 := h (s + (-⌊t / (2 * π)⌋ : ℤ) * (2 * π))
      ⟨by push_cast; linarith, by push_cast; linarith⟩
      (t + (-⌊t / (2 * π)⌋ : ℤ) * (2 * π)) ⟨by push_cast; linarith, by push_cast; linarith⟩
      (by rw [dist_add_right]; exact hts.trans_le (min_le_left _ _))
    rw [hs, hs, dist_add_right] at h4
    exact h4.le
  let φ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let M : ℝ → ℝ := φ.normed MeasureTheory.volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] F
  have hex : ∀ {g : ℝ → ℝ}, Continuous g → ∀ x, MeasureTheory.ConvolutionExistsAt
      (φ.normed MeasureTheory.volume) g x (ContinuousLinearMap.lsmul ℝ ℝ) := fun hg x =>
    φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed hg.locallyIntegrable x
  have hMs : ContDiff ℝ ∞ M :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hF.locallyIntegrable
  have hMF : ∀ t, |M t - F t| ≤ ε / 2 := fun t =>
    φ.dist_normed_convolution_le hF.aestronglyMeasurable fun s hs => hFδ t s hs
  have hMm : Monotone M := fun s t hst => by
    have h1 : M t = (φ.normed MeasureTheory.volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        fun x => F (x + (t - s))) s := by
      simp only [M, MeasureTheory.convolution]
      congr with x
      congr 2
      ring
    rw [h1]
    exact MeasureTheory.convolution_mono_right (hex hF _) (hex (by fun_prop) _) φ.nonneg_normed
      fun x => hm (by linarith)
  have hMk : ∀ (t : ℝ) (k : ℤ), M (t + k * (2 * π)) = M t + k * (2 * π) := fun t k => by
    have h1 : M (t + k * (2 * π)) = (φ.normed MeasureTheory.volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (F + fun _ => k * (2 * π))) t := by
      simp only [M, MeasureTheory.convolution]
      congr with x
      congr 2
      rw [Pi.add_apply, ← hs]
      congr 1
      ring
    exact h1.trans (((hex hF t).distrib_add (hex continuous_const t)).trans
      (congrArg (M t + ·) (φ.normed_convolution_eq_right fun _ _ => rfl)))
  have hC0 := (abs_nonneg _).trans (hC 0)
  have hD : 0 < C + ε := by linarith
  set η : ℝ := ε / (2 * (C + ε)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hηD : η * (C + ε) = ε / 2 := by
    rw [hη]
    field_simp
  refine ⟨fun t => (1 - η) * M t + η * t, by fun_prop, fun t => ?_, fun t k => ?_, fun t => ?_⟩
  · have h1 := ((hMs.differentiable (by simp) t).hasDerivAt.const_mul (1 - η)).add
      ((hasDerivAt_id t).const_mul η)
    rw [show deriv (fun t => (1 - η) * M t + η * t) t = _ from h1.deriv, mul_one]
    have := mul_nonneg (sub_pos.2 hη1).le (hMm.deriv_nonneg (x := t))
    linarith
  · simp only [hMk]
    ring
  · have h1 := abs_le.1 (hC t)
    have h2 := abs_le.1 (hMF t)
    have h3 := mul_lt_mul_of_pos_left (show t - M t < C + ε by linarith [h1.1, h2.1]) hη0
    have h4 := mul_lt_mul_of_pos_left (show M t - t < C + ε by linarith [h1.2, h2.2]) hη0
    rw [hηD] at h3 h4
    rw [abs_lt]
    constructor <;> linarith [h2.1, h2.2]

/-- A homeomorphism of the circle of degree one is joined by a small isotopy to a diffeomorphism. -/
theorem exists_isotopy_circle_near_of_degree {θ : Circle ≃ₜ Circle}
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : C(I × Circle, Circle), (∀ s, Bijective fun z => G (s, z)) ∧ (∀ z, G (0, z) = θ z) ∧
      (IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z => G (1, z)) ∧
      ∀ s z, dist (G (s, z)) (θ z) < ε := by
  obtain ⟨F, hFc, hFm, hF, hFs⟩ := Circle.exists_strictMono_lift θ hθ
  obtain ⟨K, hK, hKd, hKs, hKF⟩ := exists_contDiff_turn_near hFc hFm.monotone hFs hε
  have hKm : StrictMono K := strictMono_of_deriv_pos hKd
  let H : ℝ → ℝ → ℝ := fun r x => (1 - r) * F x + r * K x
  have hHs : ∀ (r t : ℝ) (k : ℤ), H r (t + k * (2 * π)) = H r t + k * (2 * π) := fun r t k => by
    simp only [H, hFs, hKs]
    ring
  have hHm : ∀ r : I, StrictMono (H r) := fun r x y hxy => by
    have h1 := mul_nonneg (sub_nonneg.2 r.2.2) (sub_pos.2 (hFm hxy)).le
    simp only [H]
    rcases r.2.1.lt_or_eq with h | h
    · linarith [mul_pos h (sub_pos.2 (hKm hxy))]
    · rw [← h]
      simpa using hFm hxy
  have hexp : ∀ r x : ℝ, Circle.exp (H r (Complex.arg (Circle.exp x : ℂ))) = Circle.exp (H r x) :=
    fun r x => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
      rw [hm, hHs, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hc : Continuous fun p : I × Circle => Circle.exp (H p.1 (Complex.arg (p.2 : ℂ))) := by
    have hq : IsQuotientMap (Prod.map (id : I → I) Circle.exp) :=
      (IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isOpenMap⟩).isQuotientMap
    rw [hq.continuous_iff]
    refine Continuous.congr (f := fun p : I × ℝ => Circle.exp (H p.1 p.2)) ?_
      fun p => (hexp p.1 p.2).symm
    have := hK.continuous
    simp only [H]
    fun_prop
  refine ⟨⟨_, hc⟩, fun r => ⟨fun z w h => ?_, fun w => ?_⟩, fun z => ?_, fun z => ?_, fun r z => ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    rw [← hHs] at hm
    rw [← Circle.exp_arg z, ← Circle.exp_arg w, (hHm r).injective hm, Circle.exp_add,
      Circle.exp_int_mul_two_pi, mul_one]
  · obtain ⟨y, rfl⟩ := Circle.exp_surjective w
    obtain ⟨x, hx⟩ := Circle.surjective_of_add_int_mul_two_pi (G := H r)
      (by have := hK.continuous; simp only [H]; fun_prop) (hHs r) y
    exact ⟨Circle.exp x, by simp only [ContinuousMap.coe_mk, hexp, hx]⟩
  · simp [H, hF, Circle.exp_arg]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ K x := by
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hK.contMDiff) ?_
      rw [mfderiv_eq_fderiv]
      have h2 : (fderiv ℝ K x : ℝ → ℝ) = fun c => c * deriv K x := funext fun c => by
        rw [fderiv_eq_smul_deriv, smul_eq_mul]
      exact h2 ▸ (Equiv.mulRight₀ _ (hKd x).ne').bijective
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (Manifold.isLocalDiffeomorph_circleExp x) ?_
    convert h1.comp (K := 𝓡 1) (P := Circle) (Manifold.isLocalDiffeomorph_circleExp (K x)) using 1
    funext y
    refine (hexp 1 y).trans (congrArg Circle.exp ?_)
    simp [H]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    rw [← hF]
    simp only [ContinuousMap.coe_mk, hexp]
    refine (Surface.TorusEven.dist_circle_exp_le _ _).trans_lt ?_
    rw [show H r x - F x = r * (K x - F x) by simp only [H]; ring, abs_mul, abs_of_nonneg r.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) r.2.2).trans_lt (hKF x)

/-- A homeomorphism of the circle is joined by a small isotopy to a diffeomorphism. -/
theorem exists_isotopy_circle_near (θ : Circle ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : C(I × Circle, Circle), (∀ s, Bijective fun z => G (s, z)) ∧ (∀ z, G (0, z) = θ z) ∧
      (IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z => G (1, z)) ∧
      ∀ s z, dist (G (s, z)) (θ z) < ε := by
  rcases Circle.degree_homeomorph θ with h | h
  · exact exists_isotopy_circle_near_of_degree h hε
  have hdeg : Circle.degree (((Homeomorph.inv Circle).trans θ : Circle ≃ₜ Circle) :
      C(Circle, Circle)) = 1 := by
    have e : (((Homeomorph.inv Circle).trans θ : Circle ≃ₜ Circle) : C(Circle, Circle)) =
        (θ : C(Circle, Circle)).comp ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow _⟩ := by
      ext z
      simp
    rw [e, Circle.degree_comp, h, Circle.degree_zpow]
    norm_num
  obtain ⟨G, hb, h0, h1, hd⟩ := exists_isotopy_circle_near_of_degree hdeg hε
  let inv : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.inv Circle
      contMDiff_toFun := contMDiff_id.inv
      contMDiff_invFun := contMDiff_id.inv }
  refine ⟨G.comp (.prodMap (.id I) ⟨_, continuous_inv⟩),
    fun s => (hb s).comp inv_involutive.bijective, fun z => (h0 z⁻¹).trans ?_,
    fun z => (inv.isLocalDiffeomorph z).comp (K := 𝓡 1) (P := Circle) (h1 z⁻¹), fun s z => ?_⟩
  · simp
  · simpa using hd s z⁻¹

/-- **Diffeomorphisms near a homeomorphism of a compact curve.**  A homeomorphism of a compact curve
is joined by a small isotopy to a diffeomorphism. -/
theorem exists_isotopy_curve_near {C : Type} [MetricSpace C] [CompactSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] [IsManifold (𝓡 1) ∞ C] (b : C ≃ₜ C) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ G : C(I × C, C), (∀ s, Bijective fun z => G (s, z)) ∧ (∀ z, G (0, z) = b z) ∧
      (IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun z => G (1, z)) ∧ ∀ s z, dist (G (s, z)) (b z) < ε := by
  obtain ⟨n, P, hP⟩ := Manifold.exists_homeomorph_fin_prod_circle (C := C)
  let Q : Fin n × Circle ≃ₜ Fin n × Circle := (P.trans b).trans P.symm
  have hconst : ∀ (R : Fin n × Circle ≃ₜ Fin n × Circle) i z, (R (i, z)).1 = (R (i, 1)).1 :=
    fun R i z => PreconnectedSpace.constant inferInstance
      (f := fun z => (R (i, z)).1) (by fun_prop)
  let μ : Fin n → Fin n := fun i => (Q (i, 1)).1
  have hμb : Bijective μ := by
    have hsurj : Surjective μ := fun j => ⟨(Q.symm (j, 1)).1, by
      rw [show μ (Q.symm (j, 1)).1 = (Q (Q.symm (j, 1))).1 from
        (hconst Q _ (Q.symm (j, 1)).2).symm, Q.apply_symm_apply]⟩
    exact ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  have hQ : ∀ i z, Q (i, z) = (μ i, (Q (i, z)).2) := fun i z => Prod.ext (hconst Q i z) rfl
  have hθ : ∀ i, Continuous (fun z => (Q (i, z)).2) ∧ Bijective fun z => (Q (i, z)).2 := fun i => by
    refine ⟨by fun_prop, fun z w h => (Prod.ext_iff.1 (Q.injective (a₁ := (i, z)) (a₂ := (i, w))
      (Prod.ext ((hconst Q i z).trans (hconst Q i w).symm) h))).2, fun w => ?_⟩
    obtain ⟨⟨j, z⟩, hj⟩ := Q.surjective (μ i, w)
    have hj' : (Q (j, z)).1 = μ i := by rw [hj]
    obtain rfl : j = i := hμb.1 ((hconst Q j z).symm.trans hj')
    exact ⟨z, congrArg Prod.snd hj⟩
  choose δ hδ hPδ using fun j => Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous
      (show Continuous fun z => P (j, z) by fun_prop)) ε hε
  choose G hGb hG0 hG1 hGδ using fun i => exists_isotopy_circle_near
    (isHomeomorph_iff_continuous_bijective.2 (hθ i)).homeomorph (hδ (μ i))
  have hall : Continuous fun q : Fin n × I × Circle => G q.1 (q.2.1, q.2.2) :=
    continuous_prod_of_discrete_left.2 fun i => by fun_prop
  let F : I × C → C := fun q => P (μ (P.symm q.2).1, G (P.symm q.2).1 (q.1, (P.symm q.2).2))
  have hF : Continuous F := by fun_prop
  have hb : ∀ x, b x = P (μ (P.symm x).1, (Q (P.symm x)).2) := fun x => by
    rw [← hQ]
    simp [Q]
  refine ⟨⟨F, hF⟩, fun s => ?_, fun x => ?_, fun x => ?_, fun s x => ?_⟩
  · suffices h : Bijective fun p : Fin n × Circle => (μ p.1, G p.1 (s, p.2)) from
      (P.bijective.comp h).comp P.symm.bijective
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨i, z⟩ := p
      obtain ⟨j, w⟩ := q
      obtain ⟨hij, hzw⟩ := Prod.mk.inj h
      obtain rfl : i = j := hμb.1 hij
      exact Prod.ext rfl ((hGb i s).1 hzw)
    · obtain ⟨i, hi⟩ := hμb.2 p.1
      obtain ⟨z, hz⟩ := (hGb i s).2 p.2
      exact ⟨(i, z), Prod.ext hi hz⟩
  · rw [hb]
    exact congrArg (fun z => P (μ (P.symm x).1, z)) (hG0 _ _)
  · obtain ⟨⟨i, z⟩, rfl⟩ := P.surjective x
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := fun z => P (i, z)) (hP i z) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hG1 i z).comp (K := 𝓡 1) (P := C) (hP (μ i) _)) (Filter.Eventually.of_forall fun w => ?_)
    simp [F]
  · rw [hb]
    exact hPδ _ (hGδ _ s _)

end FurtherTheorems.FibredClass
