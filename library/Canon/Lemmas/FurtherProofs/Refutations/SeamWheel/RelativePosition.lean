/-
Forms on pairs of points made of the position of one point relative to the height of the other.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.PairModel
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.CentredChart

/-!
# The relative position near the corner

For points `u` and `v` of a half space the position of `u` relative to the foot of `v`, divided by
the height of `v`, does not change under motions along the wall and changes of scale.  So a smooth
function of it which is zero for large and zero values, cut off near a boundary point, gives forms
which are smooth on the blown-up two-point space.

## Main definitions

* `FurtherProofs.relativePosition`: the relative position.

## Main results

* `FurtherProofs.isSmoothOnTwoPointsIn_pullback`: a map on pairs of points which extends in the
  coordinates of nearby pairs pulls smooth forms back to forms smooth on the blown-up pairs.
* `FurtherProofs.isSmoothOnTwoPoints_pullback_relativePosition`: the forms made of the relative
  position.
-/

open Set Filter Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n : ℕ}

/-- **Pull-back near the diagonal.** -/
theorem isSmoothOnTwoPointsIn_pullback {P : PolarisedManifold n} {x₀ : P.M}
    {O : Set (P.M × P.M)} (hO : IsOpen O)
    (hsrc : ∀ z ∈ O, z.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
      z.2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : P.M × P.M → V}
    {Θ : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → V}
    {Ψ : NearbyPair n → V}
    (hΦ : ∀ z ∈ O, Φ z = Θ (extChartAt (𝓡∂ (n + 1)) x₀ z.1, extChartAt (𝓡∂ (n + 1)) x₀ z.2))
    (hΘ : ∀ z, z.1 ≠ z.2 → ContDiffAt ℝ ∞ Θ z) (hΨ : ∀ c ∈ nearbyScales n, ContDiffAt ℝ ∞ Ψ c)
    (hΨΘ : ∀ c, 0 < c.2.1 → Ψ c = Θ (nearbyPairMap c)) {q : ℕ}
    {ξ : V → V [⋀^Fin q]→L[ℝ] ℝ} (hξ : ContDiff ℝ ∞ ξ) :
    IsSmoothOnTwoPointsIn P O
      (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, V) Φ ξ) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)) with hII
  have hat : ∀ z ∈ O, (fun z => Θ (extChartAt II (x₀, x₀) z)) =ᶠ[𝓝 z] Φ := fun z hz => by
    filter_upwards [hO.mem_nhds hz] with w hw
    rw [hΦ w hw, extChartAt_prod]
    rfl
  have hne : ∀ z ∈ O, z.1 ≠ z.2 → (extChartAt II (x₀, x₀) z).1 ≠ (extChartAt II (x₀, x₀) z).2 := by
    intro z hz h h'
    rw [extChartAt_prod] at h'
    exact h ((extChartAt (𝓡∂ (n + 1)) x₀).injOn (hsrc z hz).1 (hsrc z hz).2 h')
  have hΦs : ∀ z ∈ O, z.1 ≠ z.2 → ContMDiffAt II 𝓘(ℝ, V) ∞ Φ z := by
    intro z hz h
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hat z hz).symm
    refine (hΘ _ (hne z hz h)).contMDiffAt.comp z (contMDiffAt_extChartAt' ?_)
    rw [← extChartAt_source (I := II), extChartAt_prod]
    exact hsrc z hz
  have hξ' : ∀ y : V, Manifold.formInChartB 𝓘(ℝ, V) y ξ = ξ := fun y =>
    Manifold.formInChart_modelSpace (I := 𝓘(ℝ, V)) y ξ
  refine isSmoothOnTwoPointsIn_of_chart hO hsrc ?_ (F := pullForm Ψ ξ) ?_ ?_
  · refine Manifold.IsSmoothFormOn.pullback (W := univ) (fun y _ => ?_)
      (isOpen_inter_offDiagonal hO) (fun z hz => hΦs z hz.1 hz.2) (mapsTo_univ _ _)
    rw [hξ']
    exact hξ.contDiffWithinAt
  · exact fun c hc => contDiffWithinAt_pullForm (hΨ c ⟨hc.1.1, hc.1.2.1, hc.1.2.2.1,
      hc.1.2.2.2.1, hc.1.2.2.2.2.1, hc.1.2.2.2.2.2.1⟩) hξ.contDiffWithinAt (mapsTo_univ _ _)
  · intro c hc ht hr
    have hct := nearbyPairMap_mem_target hc.1
    have hcr : nearbyPairMap c ∈ range II := extChartAt_target_subset_range _ hct
    have hpt := extChartAt_prod_symm_nearbyPairMap x₀ c
    have hne' := nearbyPoints_fst_ne_snd hc.1 ht hr
    have hd : DifferentiableAt ℝ Θ (nearbyPairMap c) := by
      refine (hΘ _ fun h => ?_).differentiableAt (by simp)
      exact hne' (congrArg (extChartAt (𝓡∂ (n + 1)) x₀).symm h)
    have hev : extChartAt 𝓘(ℝ, V) (0 : V) ∘ Φ ∘ (extChartAt II (x₀, x₀)).symm
        =ᶠ[𝓝[range II] nearbyPairMap c] Θ := by
      have h := (continuousAt_extChartAt_symm'' hct).eventually (by rw [hpt]; exact hat _ hc.2)
      filter_upwards [nhdsWithin_le_nhds h,
        extChartAt_target_mem_nhdsWithin_of_mem hct] with z hz hzt
      rw [comp_apply, comp_apply, ← hz, (extChartAt II (x₀, x₀)).right_inv hzt]
      rfl
    have hread := formInChartB_pullback_apply_eq (I := II) (I' := 𝓘(ℝ, V)) (y₀ := 0) hct
      (f := Φ) (by rw [extChartAt_source, chartAt_self_eq]; trivial) (by
        rw [hpt]
        exact (hΦs _ hc.2 hne').mdifferentiableAt (by simp)) ξ
    rw [hev.fderivWithin_eq_of_mem hcr, hd.fderivWithin (II.uniqueDiffOn _ hcr), hξ',
      hev.self_of_nhdsWithin hcr] at hread
    rw [nearbyReading, hread]
    have h1 : Ψ =ᶠ[𝓝 c] Θ ∘ nearbyPairMap :=
      eventually_of_mem ((isOpen_lt continuous_const continuous_snd.fst).mem_nhds ht) hΨΘ
    rw [pullForm_congr ξ h1,
      ← pullForm_comp ξ hd (contDiff_nearbyPairMap.differentiable (by simp) c)]
    rfl

/-- The position of `u` relative to the foot of `v` on the wall, in units of the height of `v`. -/
def relativePosition (u v : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (v 0)⁻¹ • (u - horizontalLift n (horizontalProj n v))

/-- It does not change under motions along the wall and changes of scale. -/
theorem relativePosition_add_smul (h : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ≠ 0)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    relativePosition (horizontalLift n h + t • u) (horizontalLift n h + t • v) =
      relativePosition u v := by
  have h1 : horizontalProj n (horizontalLift n h) = h := rfl
  have h2 : (horizontalLift n h + t • v) 0 = t * v 0 := by
    simp [horizontalLift_apply_zero]
  rw [relativePosition, relativePosition, h2, map_add, map_smul, h1, map_add, map_smul,
    add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_inv, mul_comm t⁻¹, mul_assoc,
    inv_mul_cancel₀ ht, mul_one]

/-- A function which is zero for large and zero values, of the relative position, vanishes near the
pairs of distinct points with the second on the wall. -/
theorem eventually_comp_relativePosition_eq_zero {k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : HasCompactSupport k) (hk₀ : k 0 = 0)
    {z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z.1 ≠ z.2) (hv : z.2 0 = 0) : ∀ᶠ w in 𝓝 z, k (relativePosition w.1 w.2) = 0 := by
  obtain ⟨B, hB⟩ := hk.isCompact.isBounded.exists_norm_le
  have hne : 0 < ‖z.1 - horizontalLift n (horizontalProj n z.2)‖ := by
    rwa [horizontalLift_horizontalProj hv, norm_pos_iff, sub_ne_zero]
  have hev : ∀ᶠ w in 𝓝 z, B * |w.2 0| < ‖w.1 - horizontalLift n (horizontalProj n w.2)‖ :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [hv] using hne)
  refine hev.mono fun w hw => by_contra fun hkw => ?_
  have hw0 : w.2 0 ≠ 0 := fun h => hkw (by simp [relativePosition, h, hk₀])
  have := hB _ (subset_tsupport _ hkw)
  rw [relativePosition, norm_smul, norm_inv, Real.norm_eq_abs,
    inv_mul_le_iff₀ (abs_pos.2 hw0), mul_comm] at this
  exact hw.not_ge this

/-- The relative position is smooth off the wall. -/
theorem contDiffAt_relativePosition
    {z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))} (hv : z.2 0 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => relativePosition z.1 z.2) z := by
  have h0 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      z.2 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      z.1 - horizontalLift n (horizontalProj n z.2) := by fun_prop
  exact (h0.contDiffAt.inv hv).smul h1.contDiffAt

/-- A function which is zero for large and zero values, of the relative position, is smooth away
from the corner. -/
theorem contDiffAt_comp_relativePosition {k : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : ContDiff ℝ ∞ k) (hk' : HasCompactSupport k) (hk₀ : k 0 = 0)
    {z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z.1 = z.2 → z.2 0 ≠ 0) : ContDiffAt ℝ ∞ (fun z => k (relativePosition z.1 z.2)) z := by
  by_cases hv : z.2 0 = 0
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_comp_relativePosition_eq_zero hk' hk₀ (fun h => hz h hv) hv)
  · exact hk.contDiffAt.comp z (contDiffAt_relativePosition hv)

/-- A function of small values vanishes near the pairs with one point far away. -/
theorem eventually_forall_eq_zero {X ι : Type*} [TopologicalSpace X] {R R' : ℝ}
    {a : X → EuclideanSpace ℝ (Fin (n + 1))} (ha : Continuous a) (hR : R' < R)
    {f : ι → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ∀ i z, f i z ≠ 0 → ‖z.1‖ ≤ R' ∧ ‖z.2‖ ≤ R') {x : X × X}
    (hx : ¬ (‖a x.1‖ < R ∧ ‖a x.2‖ < R)) : ∀ᶠ y in 𝓝 x, ∀ i, f i (a y.1, a y.2) = 0 := by
  have h : ¬ (‖a x.1‖ ≤ R' ∧ ‖a x.2‖ ≤ R') := fun h => hx ⟨h.1.trans_lt hR, h.2.trans_lt hR⟩
  have hc : IsClosed {y : X × X | ‖a y.1‖ ≤ R' ∧ ‖a y.2‖ ≤ R'} :=
    (isClosed_le (ha.comp continuous_fst).norm continuous_const).inter
      (isClosed_le (ha.comp continuous_snd).norm continuous_const)
  filter_upwards [hc.isOpen_compl.mem_nhds h] with y hy i
  by_contra h'
  exact hy (hf i (a y.1, a y.2) h')

/-- A map on pairs near a boundary point, made of functions `κ i` which are smooth away from the
corner and do not change under motions along the wall and changes of scale. -/
theorem isSmoothOnTwoPoints_pullback_mul {P : PolarisedManifold n} {s : P.N} {c R R' : ℝ}
    {a : P.M → EuclideanSpace ℝ (Fin (n + 1))} (ha : IsCentredChart P (P.incl s) c R a)
    (hR : R' < R) {ι : Type*} [Fintype ι]
    {f κ : ι → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hf' : ∀ i z, f i z ≠ 0 → ‖z.1‖ ≤ R' ∧ ‖z.2‖ ≤ R')
    (hκ : ∀ i z, (z.1 = z.2 → z.2 0 ≠ 0) → ContDiffAt ℝ ∞ (κ i) z)
    (hκ' : ∀ i h (t : ℝ) u v, 0 < t →
      κ i (horizontalLift n h + t • u, horizontalLift n h + t • v) = κ i (u, v))
    {q : ℕ} {ξ : (ι → ℝ) → (ι → ℝ) [⋀^Fin q]→L[ℝ] ℝ} (hξ : ContDiff ℝ ∞ ξ) :
    IsSmoothOnTwoPoints P (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, ι → ℝ)
      (fun x i => f i (a x.1, a x.2) * κ i (a x.1, a x.2)) ξ) := by
  have hac := ha.contMDiff.continuous
  refine isSmoothOnTwoPointsIn_univ_iff.1 (isSmoothOnTwoPointsIn_of_local isOpen_univ fun z _ => ?_)
  by_cases hz : ‖a z.1‖ < R ∧ ‖a z.2‖ < R
  · set φ := extChartAt (𝓡∂ (n + 1)) (P.incl s)
    have h0 : horizontalLift n (horizontalProj n (φ (P.incl s))) = φ (P.incl s) :=
      horizontalLift_horizontalProj ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
        (mem_extChartAt_source _)).1 (P.isBoundary.2.2.1.le ⟨s, rfl⟩))
    set A : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun u =>
      horizontalLift n (-c • horizontalProj n (φ (P.incl s))) + c • u with hA
    have hAs : ContDiff ℝ ∞ A := by fun_prop
    have hAa : ∀ x, ‖a x‖ < R → a x = A (φ x) := fun x hx => by
      rw [(ha.eq_chart x hx).2, hA, map_smul, h0]
      module
    have hO : IsOpen {z : P.M × P.M | ‖a z.1‖ < R ∧ ‖a z.2‖ < R} :=
      (isOpen_lt (hac.comp continuous_fst).norm continuous_const).inter
        (isOpen_lt (hac.comp continuous_snd).norm continuous_const)
    refine ⟨_, hO, hz, isSmoothOnTwoPointsIn_pullback (x₀ := P.incl s) hO
      (fun z hz => ⟨(ha.eq_chart _ hz.1).1, (ha.eq_chart _ hz.2).1⟩)
      (Θ := fun z i => f i (A z.1, A z.2) * κ i z)
      (Ψ := fun d i => f i (A (nearbyPairMap d).1, A (nearbyPairMap d).2) *
        κ i (d.2.2.1, d.2.2.1 + d.2.2.2.1 • d.2.2.2.2))
      (fun z hz => funext fun i => ?_) (fun z hz => contDiffAt_pi.2 fun i => ?_)
      (fun d hd => contDiffAt_pi.2 fun i => ?_) (fun d hd => funext fun i => ?_) hξ⟩
    · simp only [hAa _ hz.1, hAa _ hz.2, hA, hκ' i _ c _ _ ha.pos]
      rfl
    · exact ((hf i).comp ((hAs.comp contDiff_fst).prodMk (hAs.comp contDiff_snd))).contDiffAt.mul
        (hκ i z fun h => absurd h hz)
    · obtain ⟨-, -, hw, -, -, hpr⟩ := hd
      have hN := contDiff_nearbyPairMap (n := n)
      have hpq : ContDiff ℝ ∞ fun d : NearbyPair n =>
        (d.2.2.1, d.2.2.1 + d.2.2.2.1 • d.2.2.2.2) := by fun_prop
      refine ((hf i).comp ((hAs.comp (contDiff_fst.comp hN)).prodMk
        (hAs.comp (contDiff_snd.comp hN)))).contDiffAt.mul
          (ContDiffAt.comp d (hκ i _ fun h => ?_) hpq.contDiffAt)
      have hr : d.2.2.2.1 = 0 := (smul_eq_zero.1 (left_eq_add.1 h)).resolve_right hw
      simpa [hr] using (hpr.resolve_right (by simp [hr])).ne'
    · rw [nearbyPairMap_eq, hκ' i _ _ _ _ hd]
  · refine ⟨_, isOpen_setOfPred_eventually_nhds, eventually_forall_eq_zero hac hR hf' hz,
      isSmoothOnTwoPointsIn_of_isSmoothFormOn (Manifold.IsSmoothFormOn.pullback (W := univ)
        (fun y _ => ?_) isOpen_setOfPred_eventually_nhds (fun w hw => ?_) (mapsTo_univ _ _))⟩
    · rw [show Manifold.formInChartB 𝓘(ℝ, ι → ℝ) y ξ = ξ from
        Manifold.formInChart_modelSpace (I := 𝓘(ℝ, ι → ℝ)) y ξ]
      exact hξ.contDiffWithinAt
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq
        (Eventually.mono hw fun w' hw' => funext fun i => ?_)
      exact mul_eq_zero_of_left (hw' i) _

/-- **Forms made of the relative position.** -/
theorem isSmoothOnTwoPoints_pullback_relativePosition {P : PolarisedManifold 3} {s : P.N}
    {c R R' : ℝ} {a : P.M → EuclideanSpace ℝ (Fin (3 + 1))}
    (ha : IsCentredChart P (P.incl s) c R a) (hR : R' < R)
    {f : Fin 3 → EuclideanSpace ℝ (Fin (3 + 1)) × EuclideanSpace ℝ (Fin (3 + 1)) → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hf' : ∀ i z, f i z ≠ 0 → ‖z.1‖ ≤ R' ∧ ‖z.2‖ ≤ R')
    {k : Fin 3 → EuclideanSpace ℝ (Fin (3 + 1)) → ℝ} (hk : ∀ i, ContDiff ℝ ∞ (k i))
    (hk' : ∀ i, HasCompactSupport (k i)) (hk₀ : ∀ i, k i 0 = 0) {q : ℕ}
    {ξ : (Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin q]→L[ℝ] ℝ} (hξ : ContDiff ℝ ∞ ξ) :
    IsSmoothOnTwoPoints P (Manifold.pullback ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, Fin 3 → ℝ)
      (fun x i => f i (a x.1, a x.2) * k i (relativePosition (a x.1) (a x.2))) ξ) ∧
    IsSmoothOnTwoPoints P (Manifold.pullback ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, Fin 3 → ℝ)
      (fun x i => f i (a x.1, a x.2) * k i (relativePosition (a x.2) (a x.1))) ξ) := by
  have hs := fun i z hz => contDiffAt_comp_relativePosition (hk i) (hk' i) (hk₀ i) (z := z) hz
  refine ⟨isSmoothOnTwoPoints_pullback_mul ha hR hf hf' hs (fun i h t u v ht => ?_) hξ,
    isSmoothOnTwoPoints_pullback_mul ha hR hf hf'
      (κ := fun i z => k i (relativePosition z.2 z.1)) (fun i z hz => ?_) (fun i h t u v ht => ?_)
      hξ⟩
  · rw [relativePosition_add_smul h ht.ne']
  · exact (hs i z.swap fun h => h ▸ hz h.symm).comp z
      (contDiff_snd.prodMk contDiff_fst).contDiffAt
  · simp only [relativePosition_add_smul h ht.ne']

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
