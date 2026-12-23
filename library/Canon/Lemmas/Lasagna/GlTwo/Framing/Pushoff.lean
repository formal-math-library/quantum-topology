/-
Push-offs of compact surfaces of four-space along transverse fields.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Current
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Push-offs

A surface of four-space is moved along a field that is nowhere tangent to it by at least a fixed
multiple of the parameter; so for small parameters it becomes disjoint from itself.  Read in
coordinates given by an injective local diffeomorphism, the move is of first order in the
parameter.

## Main definitions

* `Lasagna.GlTwo.pushoff`: the moved surface.

## Main results

* `Lasagna.GlTwo.exists_nhds_mul_abs_le`: two pushed points are at least a multiple of the
  difference of their parameters apart.
* `Lasagna.GlTwo.eventually_pushoff_ne`: a compact surface misses its push-offs.
* `Lasagna.GlTwo.exists_nhds_pushoff_approx`: the first order of the move in coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- An injective smooth map of an open set with Jacobians that do not vanish has an open image
and a smooth inverse on it. -/
theorem isOpen_image_and_contDiffOn_invFunOn {U : Set R4} (hU : IsOpen U) {Φ : R4 → R4}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hinj : U.InjOn Φ)
    (hdet : ∀ z ∈ U, LinearMap.det (fderiv ℝ Φ z).toLinearMap ≠ 0) :
    IsOpen (Φ '' U) ∧ ContDiffOn ℝ ∞ (invFunOn Φ U) (Φ '' U) := by
  have key : ∀ z ∈ U, Φ '' U ∈ 𝓝 (Φ z) ∧ ContDiffAt ℝ ∞ (invFunOn Φ U) (Φ z) := by
    intro z hz
    have hc : ContDiffAt ℝ ∞ Φ z := hΦ.contDiffAt (hU.mem_nhds hz)
    have hd : HasFDerivAt Φ
        (((fderiv ℝ Φ z).toContinuousLinearEquivOfDetNeZero (hdet z hz) : R4 →L[ℝ] R4)) z := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hc.differentiableAt (by simp)).hasFDerivAt
    have hs := hc.hasStrictFDerivAt' hd (by simp)
    refine ⟨hs.map_nhds_eq_of_equiv ▸ image_mem_map (hU.mem_nhds hz), ?_⟩
    refine (hc.to_localInverse hd (by simp)).congr_of_eventuallyEq ?_
    rw [EventuallyEq, ← hs.map_nhds_eq_of_equiv, eventually_map]
    filter_upwards [hs.eventually_left_inverse, hU.mem_nhds hz] with y hy hyU
    exact (hinj.leftInvOn_invFunOn hyU).trans hy.symm
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z hz).1
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z hz).2.contDiffWithinAt

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The surface `ι` moved by `a` along the field `ν`. -/
def pushoff (ι ν : S → R4) (a : ℝ) (s : S) : R4 := ι s + a • ν s

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
@[simp]
theorem pushoff_zero (ι ν : S → R4) (s : S) : pushoff ι ν 0 s = ι s := by simp [pushoff]

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem contMDiff_pushoff {ι ν : S → R4} (hι : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ι)
    (hν : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ν) (a : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (pushoff ι ν a) :=
  hι.add ((contDiff_id.const_smul a).comp_contMDiff hν)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
theorem continuous_pushoff {ι ν : S → R4} (hι : Continuous ι) (hν : Continuous ν) :
    Continuous fun z : ℝ × S => pushoff ι ν z.1 z.2 :=
  (hι.comp continuous_snd).add (continuous_fst.smul (hν.comp continuous_snd))

/-- **Pushed points keep apart**: near a point at which the field is not tangent, two pushed
points are at least a multiple of the difference of their parameters apart, and are equal only
if they are pushed from one point. -/
theorem exists_nhds_mul_abs_le {ι ν : S → R4} (hι : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ι)
    (hν : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ν) {s₀ : S}
    (hd : Injective (mfderiv (𝓡∂ 2) (𝓡 4) ι s₀))
    (ht : ∀ w : TangentSpace (𝓡∂ 2) s₀, ν s₀ ≠ (mfderiv (𝓡∂ 2) (𝓡 4) ι s₀ w : R4)) :
    ∃ U ∈ 𝓝 s₀, ∃ c > 0, ∃ τ > 0, ∀ s ∈ U, ∀ s' ∈ U, ∀ a b : ℝ, |a| < τ → |b| < τ →
      c * |a - b| ≤ ‖pushoff ι ν a s - pushoff ι ν b s'‖ ∧
        (pushoff ι ν a s = pushoff ι ν b s' → s = s') := by
  set φ := extChartAt (𝓡∂ 2) s₀ with hφ
  set z₀ := φ s₀ with hz₀
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhdsWithin_iff.1
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) s₀)
  set T := range (𝓡∂ 2) ∩ ball z₀ r with hT
  have hTt : T ⊆ φ.target := fun z hz => hrT ⟨hz.2, hz.1⟩
  have hz₀T : z₀ ∈ T :=
    ⟨extChartAt_target_subset_range s₀ (φ.map_source (mem_extChartAt_source s₀)),
      mem_ball_self hr⟩
  set A := fun z => ι (φ.symm z)
  set B := fun z => ν (φ.symm z)
  have hA : ContDiffOn ℝ ∞ A T :=
    contMDiffOn_iff_contDiffOn.1 ((hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm s₀)).mono hTt)
  have hB : ContDiffOn ℝ ∞ B T :=
    contMDiffOn_iff_contDiffOn.1 ((hν.comp_contMDiffOn (contMDiffOn_extChartAt_symm s₀)).mono hTt)
  set D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := T ×ˢ (univ : Set ℝ)
  have hTc : Convex ℝ T := (𝓡∂ 2).convex_range.inter (convex_ball _ _)
  have hu : UniqueDiffOn ℝ D :=
    ((𝓡∂ 2).uniqueDiffOn.inter isOpen_ball).prod uniqueDiffOn_univ
  set f : EuclideanSpace ℝ (Fin 2) × ℝ → R4 := fun p => A p.1 + p.2 • B p.1
  have hst : MapsTo Prod.fst D T := fun p hp => hp.1
  have hf : ContDiffOn ℝ ∞ f D :=
    (hA.comp contDiffOn_fst hst).add (contDiffOn_snd.smul (hB.comp contDiffOn_fst hst))
  set p₀ : EuclideanSpace ℝ (Fin 2) × ℝ := (z₀, 0)
  have hp₀ : p₀ ∈ D := ⟨hz₀T, mem_univ _⟩
  set L := fderivWithin ℝ f D p₀ with hL
  have hz₀s : φ.symm z₀ = s₀ := φ.left_inv (mem_extChartAt_source s₀)
  -- the differential at the centre
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] R4 := mfderiv (𝓡∂ 2) (𝓡 4) ι s₀
  have hM : HasFDerivWithinAt A M T z₀ := by
    have h := ((hι s₀).mdifferentiableAt (by simp)).hasMFDerivAt.2
    have e : writtenInExtChartAt (𝓡∂ 2) (𝓡 4) s₀ ι = A := by
      funext z
      simp [writtenInExtChartAt, A, φ, chartAt_self_eq]
    rw [e] at h
    exact h.mono inter_subset_left
  have hLe : L = M.comp (ContinuousLinearMap.fst ℝ _ ℝ) +
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).smulRight (ν s₀) := by
    refine HasFDerivWithinAt.fderivWithin ?_ (hu p₀ hp₀)
    have h1 := hM.comp p₀ hasFDerivWithinAt_fst hst
    have h2 := (hasFDerivWithinAt_snd (𝕜 := ℝ) (s := D) (p := p₀)).smul
      (((hB.differentiableOn (by simp) z₀ hz₀T).hasFDerivWithinAt).comp p₀
        hasFDerivWithinAt_fst hst)
    refine (h1.add h2).congr_fderiv ?_
    rw [show p₀.2 = 0 from rfl, zero_smul, zero_add]
    simp [p₀, B, hz₀s]
  have hker : L.toLinearMap.ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun p hp => ?_
    have e : M p.1 + p.2 • ν s₀ = 0 := by simpa [hLe] using hp
    have h2 : p.2 = 0 := by
      by_contra h2
      refine ht (-(p.2⁻¹ • p.1)) ?_
      show ν s₀ = M (-(p.2⁻¹ • p.1))
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left e, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    have h1 : M p.1 = 0 := by simpa [h2] using e
    exact Prod.ext (hd (h1.trans (map_zero M).symm)) h2
  obtain ⟨K, hK, hanti⟩ := L.toLinearMap.exists_antilipschitzWith hker
  have hK' : (0 : ℝ) < K := hK
  obtain ⟨ρ, hρ, hbound⟩ := Metric.continuousWithinAt_iff.1
    ((hf.continuousOn_fderivWithin hu (by simp)) p₀ hp₀) (1 / (2 * K)) (by positivity)
  set D₁ := D ∩ ball p₀ ρ
  have hmvt : ∀ p ∈ D₁, ∀ q ∈ D₁, ‖p - q‖ ≤ 2 * K * ‖f p - f q‖ := by
    intro p hp q hq
    have hc : Convex ℝ D₁ := (hTc.prod convex_univ).inter (convex_ball _ _)
    have h := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := L) (C := 1 / (2 * K))
      (fun x hx => ((hf.differentiableOn (by simp) x hx.1).hasFDerivWithinAt).mono
        inter_subset_left) (fun x hx => by
          have := hbound hx.1 (mem_ball.1 hx.2)
          rw [dist_eq_norm] at this
          exact this.le) hq hp
    have hl : ‖p - q‖ ≤ K * ‖L (p - q)‖ := by
      simpa [dist_eq_norm, map_sub] using hanti.le_mul_dist p q
    have e : ‖L (p - q)‖ ≤ ‖f p - f q‖ + 1 / (2 * K) * ‖p - q‖ := by
      have := norm_le_norm_add_norm_sub' (L (p - q)) (f p - f q)
      rw [norm_sub_rev (L (p - q))] at this
      exact this.trans (add_le_add le_rfl h)
    have := hl.trans (mul_le_mul_of_nonneg_left e hK'.le)
    rw [mul_add, ← mul_assoc, show (K : ℝ) * (1 / (2 * K)) = 1 / 2 by field_simp] at this
    linarith
  refine ⟨φ.source ∩ φ ⁻¹' (ball z₀ (min r ρ)), ?_, 1 / (2 * K), by positivity, ρ, hρ, ?_⟩
  · exact inter_mem (extChartAt_source_mem_nhds s₀)
      ((continuousAt_extChartAt s₀).preimage_mem_nhds (ball_mem_nhds _ (lt_min hr hρ)))
  intro s hs s' hs' a b ha hb
  have hmem : ∀ {s : S}, s ∈ φ.source ∩ φ ⁻¹' (ball z₀ (min r ρ)) → ∀ {a : ℝ}, |a| < ρ →
      (φ s, a) ∈ D₁ ∧ f (φ s, a) = pushoff ι ν a s := fun {s} hs {a} ha => by
    have h1 : dist (φ s) z₀ < min r ρ := hs.2
    refine ⟨⟨⟨⟨extChartAt_target_subset_range s₀ (φ.map_source hs.1),
      mem_ball.2 (h1.trans_le (min_le_left _ _))⟩, mem_univ _⟩, ?_⟩, ?_⟩
    · rw [mem_ball, Prod.dist_eq]
      exact max_lt (h1.trans_le (min_le_right _ _)) (by simpa [p₀] using ha)
    · simp [f, A, B, pushoff, φ.left_inv hs.1]
  obtain ⟨hp, ep⟩ := hmem hs ha
  obtain ⟨hq, eq⟩ := hmem hs' hb
  have h := hmvt _ hp _ hq
  rw [ep, eq] at h
  refine ⟨?_, fun e => ?_⟩
  · rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact (norm_snd_le ((φ s, a) - (φ s', b))).trans h
  · rw [e, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact φ.injOn hs.1 hs'.1 (congrArg Prod.fst h)

/-- **A compact embedded surface misses its push-offs** along a field that is nowhere tangent. -/
theorem eventually_pushoff_ne [CompactSpace S] {ι ν : S → R4}
    (hι : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ι) (hinj : Injective ι)
    (hν : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ ν) (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 4) ι s))
    (ht : ∀ s (w : TangentSpace (𝓡∂ 2) s), ν s ≠ (mfderiv (𝓡∂ 2) (𝓡 4) ι s w : R4)) :
    ∀ᶠ a in 𝓝 (0 : ℝ), a ≠ 0 → ∀ s s', ι s ≠ pushoff ι ν a s' := by
  suffices h : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ (univ : Set (S × S)),
      a ≠ 0 → ι p.1 ≠ pushoff ι ν a p.2 from
    h.mono fun a ha h0 s s' => ha (s, s') (mem_univ _) h0
  refine isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun a (p : S × S) => a ≠ 0 → ι p.1 ≠ pushoff ι ν a p.2) fun p _ => ?_
  obtain ⟨s, s'⟩ := p
  rcases eq_or_ne s s' with rfl | hne
  · obtain ⟨U, hU, c, hc, τ, hτ, h⟩ := exists_nhds_mul_abs_le hι hν (hd s) (ht s)
    filter_upwards [prod_mem_nhds (ball_mem_nhds (0 : ℝ) hτ) (prod_mem_nhds hU hU)]
      with ⟨a, q, q'⟩ ⟨ha, hq, hq'⟩ h0 e
    have h1 := (h q hq q' hq' 0 a (by simpa using hτ)
      (by simpa [mem_ball, Real.dist_eq] using ha)).1
    rw [pushoff_zero, e, sub_self, norm_zero, zero_sub, abs_neg] at h1
    exact h0 (abs_nonpos_iff.1 (le_of_mul_le_mul_left (by linarith) hc))
  · have c1 : Continuous fun z : ℝ × S × S => ι z.2.1 :=
      hι.continuous.comp (continuous_fst.comp continuous_snd)
    have c2 : Continuous fun z : ℝ × S × S => pushoff ι ν z.1 z.2.2 :=
      (continuous_pushoff hι.continuous hν.continuous).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have h0 : (0, s, s') ∈ {z : ℝ × S × S | ι z.2.1 ≠ pushoff ι ν z.1 z.2.2} := by
      simpa using hinj.ne hne
    exact Filter.Eventually.mono ((isOpen_ne_fun c1 c2).mem_nhds h0) fun _ h _ => h

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The first order of a push-off in coordinates.** -/
theorem exists_nhds_pushoff_approx {ι ν : S → R4} (hι : Continuous ι) (hν : Continuous ν)
    {V : Set R4} (hV : IsOpen V) {Ψ : R4 → R4} (hΨ : ContDiffOn ℝ ∞ Ψ V) {s₀ : S}
    (h₀ : ι s₀ ∈ V) {η : ℝ} (hη : 0 < η) :
    ∃ U ∈ 𝓝 s₀, ∃ τ > 0, ∀ s ∈ U, ∀ a : ℝ, |a| < τ → pushoff ι ν a s ∈ V ∧
      ‖Ψ (pushoff ι ν a s) - Ψ (ι s) - a • fderiv ℝ Ψ (ι s₀) (ν s₀)‖ ≤ η * |a| := by
  set w := fderiv ℝ Ψ (ι s₀) (ν s₀)
  set g : ℝ × S → R4 := fun z => fderiv ℝ Ψ (pushoff ι ν z.1 z.2) (ν z.2)
  have hc : ContinuousAt (fun z : ℝ × S => pushoff ι ν z.1 z.2) (0, s₀) :=
    (continuous_pushoff hι hν).continuousAt
  have hmem : ∀ᶠ z : ℝ × S in 𝓝 (0, s₀), pushoff ι ν z.1 z.2 ∈ V :=
    hc.preimage_mem_nhds (hV.mem_nhds (show pushoff ι ν 0 s₀ ∈ V by simpa using h₀))
  have hg : ContinuousAt g (0, s₀) := by
    refine ContinuousAt.clm_apply (ContinuousAt.comp (g := fderiv ℝ Ψ) ?_ hc)
      (hν.comp continuous_snd).continuousAt
    exact (hΨ.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt
      (hV.mem_nhds (show pushoff ι ν 0 s₀ ∈ V by simpa using h₀))
  have hev : ∀ᶠ z : ℝ × S in 𝓝 (0, s₀),
      pushoff ι ν z.1 z.2 ∈ V ∧ ‖g z - w‖ ≤ η := by
    refine hmem.and ?_
    have h0 : g (0, s₀) = w := by simp [g, w]
    filter_upwards [hg.preimage_mem_nhds (closedBall_mem_nhds _ hη)] with z hz
    rw [← dist_eq_norm, ← h0]
    exact hz
  obtain ⟨A, hA, U, hU, hsub⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨τ, hτ, hτA⟩ := Metric.mem_nhds_iff.1 hA
  refine ⟨U, hU, τ, hτ, fun s hs a ha => ?_⟩
  have hin : ∀ x ∈ uIcc 0 a, pushoff ι ν x s ∈ V ∧ ‖g (x, s) - w‖ ≤ η := fun x hx => by
    refine hsub (mk_mem_prod (hτA ?_) hs)
    rw [mem_ball, Real.dist_eq, sub_zero]
    have h1 := abs_sub_left_of_mem_uIcc hx
    rw [sub_zero, sub_zero] at h1
    exact h1.trans_lt ha
  refine ⟨(hin a right_mem_uIcc).1, ?_⟩
  have hd : ∀ x ∈ uIcc 0 a, HasDerivWithinAt (fun x => Ψ (pushoff ι ν x s) - x • w)
      (g (x, s) - w) (uIcc 0 a) x := fun x hx => by
    have h1 : HasDerivAt (fun x => pushoff ι ν x s) (ν s) x := by
      simpa [pushoff] using ((hasDerivAt_id x).smul_const (ν s)).const_add (ι s)
    have h2 := ((hΨ.differentiableOn (by simp) _ (hin x hx).1).differentiableAt
      (hV.mem_nhds (hin x hx).1)).hasFDerivAt.comp_hasDerivAt x h1
    have h3 : HasDerivAt (fun x => x • w) w x := by
      simpa using (hasDerivAt_id x).smul_const w
    exact (h2.sub h3).hasDerivWithinAt
  have := (convex_uIcc 0 a).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun x hx => (hin x hx).2) left_mem_uIcc right_mem_uIcc
  simp only [pushoff_zero, zero_smul, sub_zero, Real.norm_eq_abs] at this
  rwa [sub_right_comm]

end Lasagna.GlTwo

end
