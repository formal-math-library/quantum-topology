/-
Maps of 3-manifolds to the plane near a fold point and near a cusp.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Published3.Manifold3.PlaneMapForm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Maps of 3-manifolds to the plane in local coordinates

## Main results

* `Published3.PlaneMap.eventually_mem_criticalSet_iff`: the singular points in coordinates.
* `Published3.PlaneMap.HasForm.nhds_le_map_iff`: openness at a point in coordinates.
* `Published3.PlaneMap.HasForm.not_isCusp`: a fold is no cusp.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Published3.PlaneMap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : M → ℝ × ℝ} {x : M}

/-- The differential in coordinates: if the map is `G` in coordinates, its differential is that of
`G`. -/
theorem mfderiv_param {κ : ℝ × ℝ × ℝ → M} {η : ℝ × ℝ → ℝ × ℝ}
    {G : ℝ × ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hκ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ p)
    (hη : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ η (G p)) (hG : DifferentiableAt ℝ G p)
    (h : ∀ᶠ q in 𝓝 p, F (κ q) = η (G q)) (v : ℝ × ℝ × ℝ) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F (κ p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) κ p v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) η (G p) (fderiv ℝ G p v) := by
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (η ∘ G) p
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) η (G p)).comp (fderiv ℝ G p)) :=
    (hη.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hG.hasFDerivAt.hasMFDerivAt
  have h5 : F =ᶠ[𝓝 (κ p)] (η ∘ G) ∘ hκ.localInverse := by
    have h3 : Tendsto hκ.localInverse (𝓝 (κ p)) (𝓝 p) := by
      have h := hκ.localInverse_contMDiffAt.continuousAt.tendsto
      rwa [hκ.localInverse_left_inv hκ.localInverse_mem_target] at h
    filter_upwards [h3.eventually h, hκ.localInverse_eventuallyEq_right] with y hy1 hy2
    have hy3 : κ (hκ.localInverse y) = y := hy2
    rwa [hy3] at hy1
  have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F (κ p) := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ h5
    refine MDifferentiableAt.comp (κ p) ?_ (hκ.localInverse_mdifferentiableAt (by simp))
    rw [hκ.localInverse_left_inv hκ.localInverse_mem_target]
    exact h4.mdifferentiableAt
  have h3 := hF.hasMFDerivAt.comp p (hκ.mdifferentiableAt (by simp)).hasMFDerivAt
  exact DFunLike.congr_fun (hasMFDerivAt_unique h3 (h4.congr_of_eventuallyEq h)) v

/-- **The singular points in coordinates**: where the map is `G` in coordinates, its singular points
are the points at which the derivative of `G` is not onto. -/
theorem eventually_mem_criticalSet_iff {κ : ℝ × ℝ × ℝ → M} {η : ℝ × ℝ → ℝ × ℝ}
    {G : ℝ × ℝ × ℝ → ℝ × ℝ} {a : ℝ × ℝ × ℝ} {b : ℝ × ℝ}
    (hκ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ a)
    (hη : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ η b) (hb : G a = b) (hG : ContDiff ℝ ∞ G)
    (h : ∀ᶠ p in 𝓝 a, F (κ p) = η (G p)) :
    ∀ᶠ p in 𝓝 a, κ p ∈ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F ↔
      ¬ Function.Surjective (fderiv ℝ G p) := by
  subst hb
  have h1 : ∀ᶠ p in 𝓝 a, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ p := by
    obtain ⟨Ψ, h0, he⟩ := hκ
    filter_upwards [Ψ.open_source.mem_nhds h0] with p hp using ⟨Ψ, hp, he⟩
  have h2 : ∀ᶠ q in 𝓝 (G a), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ η q := by
    obtain ⟨Ψ, h0, he⟩ := hη
    filter_upwards [Ψ.open_source.mem_nhds h0] with p hp using ⟨Ψ, hp, he⟩
  filter_upwards [h1, hG.continuous.continuousAt.eventually h2, h.eventually_nhds] with p hκ hη h
  have h6 := mfderiv_param hκ hη (hG.differentiable (by simp) p) h
  have hκs := (hκ.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hηb := (hη.mfderivToContinuousLinearEquiv (by simp)).bijective
  change ¬ Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F (κ p)) ↔ _
  refine not_congr ⟨fun hs w => ?_, fun hs w => ?_⟩
  · obtain ⟨v, hv⟩ := hs (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) η (G p) w)
    obtain ⟨u, rfl⟩ := hκs v
    exact ⟨u, hηb.1 ((h6 u).symm.trans hv)⟩
  · obtain ⟨z, hz⟩ := hηb.2 w
    obtain ⟨u, rfl⟩ := hs z
    exact ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) κ p u, (h6 u).trans hz⟩

/-- If the first component of the form is the first coordinate, the differential at the point does
not vanish. -/
theorem HasForm.mfderiv_ne_zero {g : ℝ × ℝ × ℝ → ℝ} (h : HasForm F x fun p => (p.1, g p))
    (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F x ≠ 0 := by
  obtain ⟨κ, η, hκ, rfl, hη, -, he⟩ := h
  intro h0
  have hG0 : ((0 : ℝ × ℝ × ℝ).1, g 0) = 0 := Prod.ext rfl hg0
  have hG : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, g p))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (fderiv ℝ g 0)) 0 :=
    hasFDerivAt_fst.prodMk (hg.differentiable (by simp) 0).hasFDerivAt
  rw [← hG0] at hη
  have h1 := mfderiv_param (G := fun p => (p.1, g p)) hκ hη hG.differentiableAt he (1, 0)
  rw [h0, hG.fderiv] at h1
  have h2 := (hη.mfderivToContinuousLinearEquiv (by simp)).injective
    ((h1.symm.trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) η
      ((0 : ℝ × ℝ × ℝ).1, g 0)).toLinearMap).symm))
  exact one_ne_zero (congrArg (fun p : ℝ × ℝ => p.1) h2)

/-- If the form is singular at the origin, the point is singular. -/
theorem HasForm.mem_criticalSet {G : ℝ × ℝ × ℝ → ℝ × ℝ} (h : HasForm F x G) (hG : ContDiff ℝ ∞ G)
    (hG0 : G 0 = 0) (hG1 : ¬ Function.Surjective (fderiv ℝ G 0)) :
    x ∈ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F := by
  obtain ⟨κ, η, hκ, rfl, hη, -, he⟩ := h
  exact (eventually_mem_criticalSet_iff hκ hη hG0 hG he).self_of_nhds.2 hG1

/-- **Openness is seen in coordinates**: the map carries neighbourhoods of the point to
neighbourhoods of its value exactly if `G` does so at the origin. -/
theorem HasForm.nhds_le_map_iff {G : ℝ × ℝ × ℝ → ℝ × ℝ} (h : HasForm F x G) (hG : Continuous G)
    (hG0 : G 0 = 0) : 𝓝 (F x) ≤ map F (𝓝 x) ↔ 𝓝 0 ≤ map G (𝓝 0) := by
  obtain ⟨κ, η, hκ, rfl, hη, hη0, he⟩ := h
  have h3 : map F (𝓝 (κ 0)) = map η (map G (𝓝 0)) := by
    rw [← hκ.map_nhds_eq', map_map, map_map]
    exact map_congr he
  rw [h3, ← hη0, ← hη.map_nhds_eq']
  refine ⟨fun h s hs => ?_, fun h => map_mono h⟩
  obtain ⟨U, hU, hi⟩ := hη.exists_injOn
  have hUG : U ∈ map G (𝓝 0) := hG.continuousAt (by rwa [hG0])
  have h1 := h (image_mem_map (inter_mem hs hUG))
  filter_upwards [h1, hU] with p ⟨q, hq, hqp⟩ hp
  rw [← hi hq.2 hp hqp]
  exact hq.1

/-- If only the origin has the value `0` under the form, the point is isolated in its fibre. -/
theorem HasForm.eventually_eq {G : ℝ × ℝ × ℝ → ℝ × ℝ} (h : HasForm F x G) (hG : Continuous G)
    (hG0 : ∀ p, G p = 0 ↔ p = 0) : ∀ᶠ y in 𝓝 x, F y = F x → y = x := by
  obtain ⟨κ, η, hκ, rfl, hη, hη0, he⟩ := h
  obtain ⟨U, hU, hi⟩ := hη.exists_injOn
  have hGt : Tendsto G (𝓝 0) (𝓝 0) := by
    have h := hG.tendsto 0
    rwa [(hG0 0).2 rfl] at h
  rw [← hκ.map_nhds_eq', eventually_map]
  filter_upwards [he, hGt.eventually hU] with p hp hpU h
  rw [hp, ← hη0] at h
  rw [(hG0 p).1 (hi hpU (mem_of_mem_nhds hU) h)]

/-- A map with a continuous local section is open at the point. -/
theorem nhds_le_map_of_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : X → Y}
    {σ : Y → X} {x : X} {y : Y} (hσ : ContinuousAt σ y) (hy : σ y = x)
      (h : ∀ᶠ q in 𝓝 y, G (σ q) = q) :
    𝓝 y ≤ map G (𝓝 x) := by
  intro s hs
  rw [← hy] at hs
  filter_upwards [hσ hs, h] with q hq h
  rwa [← h]

/-- A map with values in a half-plane is not open over the origin. -/
theorem not_nhds_le_map_of_nonneg {X : Type*} {G : X → ℝ × ℝ} {l : Filter X}
    (hG : ∀ p, 0 ≤ (G p).2) :
    ¬ 𝓝 0 ≤ map G l := by
  intro h
  have h1 : {q : ℝ × ℝ | 0 ≤ q.2} ∈ map G l := mem_map.2 (univ_mem' hG)
  have h2 : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 0) (𝓝 0) := Continuous.tendsto (by fun_prop) 0
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (h2 (h h1))
  have h3 : (-(ε / 2) : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (by positivity)]
    linarith
  have h4 : (0 : ℝ) ≤ -(ε / 2) := hb h3
  linarith

/-- The form of an indefinite fold is open at the origin. -/
theorem nhds_le_map_indefinite :
    𝓝 0 ≤ map (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 * p.2.2)) (𝓝 0) := by
  refine nhds_le_map_of_section (σ := fun q : ℝ × ℝ => (q.1, √q.2 - √(-q.2), √q.2 + √(-q.2)))
    (Continuous.continuousAt (by fun_prop)) (by simp) (Eventually.of_forall fun q =>
      Prod.ext rfl ?_)
  rcases le_total 0 q.2 with h | h
  · simp [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h), Real.mul_self_sqrt h]
  · simp [Real.sqrt_eq_zero_of_nonpos h, Real.mul_self_sqrt (neg_nonneg.2 h)]

/-- The form of a cusp is open at the origin. -/
theorem nhds_le_map_cusp :
    𝓝 0 ≤ map (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2)) (𝓝 0) := by
  -- the second coordinate of the section is `-√(|u| + √|t|)`
  refine nhds_le_map_of_section (σ := fun q : ℝ × ℝ => (q.1, -√(|q.1| + √|q.2|),
      √(q.2 + √(|q.1| + √|q.2|) ^ 3 + q.1 * √(|q.1| + √|q.2|))))
    (Continuous.continuousAt (by fun_prop)) (by simp) ?_
  have h1 : {q : ℝ × ℝ | |q.2| < 1} ∈ 𝓝 (0 : ℝ × ℝ) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [h1] with q hq
  refine Prod.ext rfl ?_
  set δ := √(|q.1| + √|q.2|) with hδ
  have hδ2 : δ ^ 2 = |q.1| + √|q.2| := Real.sq_sqrt (by positivity)
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have ht2 : √|q.2| ^ 2 = |q.2| := Real.sq_sqrt (abs_nonneg _)
  have ht0 : 0 ≤ √|q.2| := Real.sqrt_nonneg _
  have ht1 : √|q.2| ≤ 1 := Real.sqrt_le_one.2 (le_of_lt hq)
  have h2 : √|q.2| ≤ δ := by
    refine Real.le_sqrt_of_sq_le ?_
    have := abs_nonneg q.1
    nlinarith
  have h3 : 0 ≤ q.2 + δ ^ 3 + q.1 * δ := by
    have e1 : δ ^ 3 = δ * |q.1| + δ * √|q.2| := by
      rw [pow_succ, hδ2]
      ring
    have e2 : |q.2| ≤ δ * √|q.2| := by nlinarith
    have e3 := neg_abs_le q.2
    have e4 : -(|q.1| * δ) ≤ q.1 * δ := by nlinarith [neg_abs_le q.1]
    rw [e1]
    linarith
  show (-δ) ^ 3 + q.1 * -δ + √(q.2 + δ ^ 3 + q.1 * δ) ^ 2 = q.2
  rw [Real.sq_sqrt h3]
  ring

/-- The singular points of `(u, v, w) ↦ (u, h (u, v, w))` are the points at which the partial
derivatives of `h` with respect to `v` and `w` vanish. -/
theorem not_surjective_fderiv_iff {h : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hh : DifferentiableAt ℝ h p)
    {b c : ℝ} (hb : HasDerivAt (fun t => h (p.1, t, p.2.2)) b p.2.1)
    (hc : HasDerivAt (fun t => h (p.1, p.2.1, t)) c p.2.2) :
    ¬ Function.Surjective (fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, h q)) p) ↔ b = 0 ∧ c = 0 := by
  have h1 : fderiv ℝ h p (0, 1, 0) = b := by
    have h2 : HasDerivAt (fun t : ℝ => (p.1, t, p.2.2)) (0, 1, 0) p.2.1 :=
      HasDerivAt.prodMk (hasDerivAt_const _ _)
        (HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _))
    exact (hh.hasFDerivAt.comp_hasDerivAt p.2.1 h2).unique hb
  have h2 : fderiv ℝ h p (0, 0, 1) = c := by
    have h2 : HasDerivAt (fun t : ℝ => (p.1, p.2.1, t)) (0, 0, 1) p.2.2 :=
      HasDerivAt.prodMk (hasDerivAt_const _ _)
        (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _))
    exact (hh.hasFDerivAt.comp_hasDerivAt p.2.2 h2).unique hc
  have h3 : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, h q)) p v =
      (v.1, v.1 * fderiv ℝ h p (1, 0, 0) + v.2.1 * b + v.2.2 * c) := fun v => by
    have h4 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.1, h q))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (fderiv ℝ h p)) p :=
      hasFDerivAt_fst.prodMk hh.hasFDerivAt
    have h5 : v = v.1 • (1, 0, 0) + v.2.1 • (0, 1, 0) + v.2.2 • (0, 0, 1) := by simp
    rw [h4.fderiv]
    refine Prod.ext rfl ?_
    show fderiv ℝ h p v = _
    conv_lhs => rw [h5]
    rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2]
    rfl
  rw [← not_iff_not, not_not]
  constructor
  · rintro hs ⟨rfl, rfl⟩
    obtain ⟨v, hv⟩ := hs (0, 1)
    rw [h3] at hv
    have h4 := congrArg Prod.fst hv
    have h5 := congrArg Prod.snd hv
    simp only [mul_zero, add_zero] at h4 h5
    rw [h4] at h5
    simp at h5
  · intro hbc t
    have hpos : b ^ 2 + c ^ 2 ≠ 0 := fun h0 => hbc
      ⟨by nlinarith [sq_nonneg b, sq_nonneg c], by nlinarith [sq_nonneg b, sq_nonneg c]⟩
    refine ⟨(t.1, (t.2 - t.1 * fderiv ℝ h p (1, 0, 0)) * b / (b ^ 2 + c ^ 2),
      (t.2 - t.1 * fderiv ℝ h p (1, 0, 0)) * c / (b ^ 2 + c ^ 2)), ?_⟩
    rw [h3]
    refine Prod.ext rfl ?_
    simp only
    field_simp
    ring

/-- The form of a definite fold is singular exactly on the first axis. -/
theorem not_surjective_definite_iff (p : ℝ × ℝ × ℝ) :
    ¬ Function.Surjective (fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 ^ 2 + q.2.2 ^ 2)) p) ↔
      p.2 = 0 := by
  have hb : HasDerivAt (fun t : ℝ => t ^ 2 + p.2.2 ^ 2) (2 * p.2.1) p.2.1 := by
    simpa using ((hasDerivAt_id p.2.1).pow 2).add_const (p.2.2 ^ 2)
  have hc : HasDerivAt (fun t : ℝ => p.2.1 ^ 2 + t ^ 2) (2 * p.2.2) p.2.2 := by
    simpa using ((hasDerivAt_id p.2.2).pow 2).const_add (p.2.1 ^ 2)
  rw [not_surjective_fderiv_iff (h := fun q => q.2.1 ^ 2 + q.2.2 ^ 2) (by fun_prop) hb hc]
  simp [Prod.ext_iff]

/-- The form of an indefinite fold is singular exactly on the first axis. -/
theorem not_surjective_indefinite_iff (p : ℝ × ℝ × ℝ) :
    ¬ Function.Surjective (fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 * q.2.2)) p) ↔ p.2 = 0 := by
  have hb : HasDerivAt (fun t : ℝ => t * p.2.2) p.2.2 p.2.1 := by
    simpa using (hasDerivAt_id p.2.1).mul_const p.2.2
  have hc : HasDerivAt (fun t : ℝ => p.2.1 * t) p.2.1 p.2.2 := by
    simpa using (hasDerivAt_id p.2.2).const_mul p.2.1
  rw [not_surjective_fderiv_iff (h := fun q => q.2.1 * q.2.2) (by fun_prop) hb hc]
  simp [Prod.ext_iff, and_comm]

/-- The form of a cusp is singular exactly on a parabola. -/
theorem not_surjective_cusp_iff (p : ℝ × ℝ × ℝ) :
    ¬ Function.Surjective
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 ^ 3 + q.1 * q.2.1 + q.2.2 ^ 2)) p) ↔
      3 * p.2.1 ^ 2 + p.1 = 0 ∧ p.2.2 = 0 := by
  have hb : HasDerivAt (fun t : ℝ => t ^ 3 + p.1 * t + p.2.2 ^ 2) (3 * p.2.1 ^ 2 + p.1) p.2.1 := by
    simpa using (((hasDerivAt_id p.2.1).pow 3).add ((hasDerivAt_id p.2.1).const_mul p.1)).add_const
      (p.2.2 ^ 2)
  have hc : HasDerivAt (fun t : ℝ => p.2.1 ^ 3 + p.1 * p.2.1 + t ^ 2) (2 * p.2.2) p.2.2 := by
    simpa using ((hasDerivAt_id p.2.2).pow 2).const_add (p.2.1 ^ 3 + p.1 * p.2.1)
  rw [not_surjective_fderiv_iff (h := fun q => q.2.1 ^ 3 + q.1 * q.2.1 + q.2.2 ^ 2) (by fun_prop)
    hb hc]
  simp

/-- A local diffeomorphism between normed spaces has an injective derivative. -/
theorem exists_hasFDerivAt_injective {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {a : V}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ f a) :
    ∃ L : V →L[ℝ] W, HasFDerivAt f L a ∧ Function.Injective L :=
  ⟨mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f a, (hf.mdifferentiableAt (by simp)).hasMFDerivAt.hasFDerivAt,
    (hf.mfderivToContinuousLinearEquiv (by simp)).injective⟩

/-- **A fold is no cusp.**  The singular points near a fold point form a curve on which the map is
an immersion; the singular points near a cusp form a curve on which the differential of the map
vanishes at the cusp. -/
theorem HasForm.not_isCusp {Q : ℝ × ℝ → ℝ} (h : HasForm F x fun p => (p.1, Q p.2))
    (hQ : ContDiff ℝ ∞ Q) (hQ0 : Q 0 = 0)
    (hQs : ∀ p, ¬ Function.Surjective (fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, Q q.2)) p) → p.2 = 0) :
    ¬ HasForm F x fun p => (p.1, p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2) := by
  rintro ⟨κ', η', hκ', hx, hη', -, he'⟩
  obtain ⟨κ, η, hκ, rfl, hη, -, he⟩ := h
  have h0 : hκ.localInverse (κ 0) = 0 := hκ.localInverse_left_inv hκ.localInverse_mem_target
  -- the singular points near the cusp, in the coordinates of the fold
  let c : ℝ → ℝ × ℝ × ℝ := fun t => (-3 * t ^ 2, t, 0)
  have hc0 : c 0 = 0 := by simp [c]
  have hc : HasDerivAt c (0, 1, 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -3 * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-3)
    exact h1.prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have hct : Tendsto c (𝓝 0) (𝓝 0) := by
    have h1 := hc.continuousAt.tendsto
    rwa [hc0] at h1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, τ = hκ.localInverse ∘ κ' := ⟨_, rfl⟩
  have hτ0 : τ 0 = 0 := by rw [hτ, Function.comp_apply, hx, h0]
  have hκτ : ∀ᶠ t in 𝓝 (0 : ℝ), κ (τ (c t)) = κ' (c t) := by
    have h4 : Tendsto (fun t => κ' (c t)) (𝓝 0) (𝓝 (κ 0)) := by
      rw [← hx]
      exact hκ'.contMDiffAt.continuousAt.tendsto.comp hct
    rw [hτ]
    exact h4.eventually hκ.localInverse_eventuallyEq_right
  replace hτ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ τ 0 := by
    have h1 := hκ.localInverse_isLocalDiffeomorphAt
    rw [← hx] at h1
    rw [hτ]
    exact IsLocalDiffeomorphAt.comp (hf := hκ') (hg := h1)
  obtain ⟨D, hD, hDi⟩ := exists_hasFDerivAt_injective hτ
  obtain ⟨E, hE, hEi⟩ := exists_hasFDerivAt_injective hη
  obtain ⟨E', hE', -⟩ := exists_hasFDerivAt_injective hη'
  have hd : HasDerivAt (fun t => τ (c t)) (D (0, 1, 0)) 0 := by
    rw [← hc0] at hD
    exact hD.comp_hasDerivAt 0 hc
  have hdt : Tendsto (fun t => τ (c t)) (𝓝 0) (𝓝 0) := by
    have h1 := hd.continuousAt.tendsto
    rwa [hc0, hτ0] at h1
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), (τ (c t)).2 = 0 ∧ η' (-3 * t ^ 2, -2 * t ^ 3) = η
    ((τ (c t)).1, 0) := by
    have h1 := hct.eventually (eventually_mem_criticalSet_iff hκ' hη' (by simp)
      (G := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2)) (by fun_prop) he')
    have h2 := hdt.eventually (eventually_mem_criticalSet_iff hκ hη (Prod.ext rfl hQ0)
      (G := fun p => (p.1, Q p.2)) (by fun_prop) he)
    filter_upwards [h1, h2, hκτ, hct.eventually he', hdt.eventually he] with t h1 h2 h3 h4 h5
    rw [not_surjective_cusp_iff] at h1
    rw [h3] at h2 h5
    have h6 := hQs _ (h2.1 (h1.2 ⟨by simp [c], rfl⟩))
    refine ⟨h6, ?_⟩
    rw [h4, h6, hQ0] at h5
    rw [← h5]
    congr 2
    simp [c]
    ring
  have hd1 : HasDerivAt (fun t => (τ (c t)).1) (D (0, 1, 0)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hd2 : HasDerivAt (fun t => (τ (c t)).2) (D (0, 1, 0)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hD2 : (D (0, 1, 0)).2 = 0 := hd2.unique
    (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const 0 0) (hs.mono fun t ht => ht.1))
  -- the derivative of the map along this curve, computed in both coordinates
  have h1 : HasDerivAt (fun t => η ((τ (c t)).1, 0)) (E ((D (0, 1, 0)).1, 0)) 0 := by
    have h2 : HasDerivAt (fun t => ((τ (c t)).1, (0 : ℝ))) ((D (0, 1, 0)).1, 0) 0 :=
      hd1.prodMk (hasDerivAt_const _ _)
    have h3 : HasFDerivAt η E ((τ (c 0)).1, 0) := by
      rw [hc0, hτ0]
      exact hE
    exact HasFDerivAt.comp_hasDerivAt (f := fun t => ((τ (c t)).1, (0 : ℝ))) 0 h3 h2
  have h2 : HasDerivAt (fun t : ℝ => η' (-3 * t ^ 2, -2 * t ^ 3)) (E' 0) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => (-3 * t ^ 2, -2 * t ^ 3)) (0 : ℝ × ℝ) 0 := by
      have h4 : HasDerivAt (fun t : ℝ => -3 * t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-3)
      have h5 : HasDerivAt (fun t : ℝ => -2 * t ^ 3) 0 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ)).const_mul (-2)
      exact h4.prodMk h5
    have h4 : HasFDerivAt η' E' (-3 * (0 : ℝ) ^ 2, -2 * (0 : ℝ) ^ 3) := by
      have h5 : ((-3 * (0 : ℝ) ^ 2, -2 * (0 : ℝ) ^ 3) : ℝ × ℝ) = 0 := by simp
      rwa [h5]
    exact h4.comp_hasDerivAt 0 h3
  have h3 : E ((D (0, 1, 0)).1, 0) = E 0 := by
    rw [map_zero, ← map_zero E']
    exact (HasDerivAt.congr_of_eventuallyEq h1 (hs.mono fun t ht => ht.2)).unique h2
  have h4 : D (0, 1, 0) = D 0 := by
    rw [map_zero]
    exact Prod.ext (congrArg (fun q : ℝ × ℝ => q.1) (hEi h3)) hD2
  simpa using hDi h4

end Published3.PlaneMap
