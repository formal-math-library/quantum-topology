/-
Lemmas only: a bend of the lower side of a balanced diagram in a given component.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.TubeModel
import Canon.Bridge.Proofs.Sutured.Moves.CommonBends
import Canon.Bridge.Proofs.Sutured.Moves.RealiseChain
import Canon.Lemmas.FloerApplications.Sutured.Split.Proofs.OuterCentre
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Proofs.BentDiagram

/-!
# Bends in a given place

In a chart in which a set is a half space, the model coordinates, scaled down, make it the side of
the model without critical points.  So a locally flat set has a bend inside every neighbourhood of
a point of its frontier, and outside the neighbourhood nothing changes.

## Main results

* `FurtherTheory.SuturedGraded.exists_isBend_inside`: a bend in a neighbourhood.
-/

open Set Metric Filter Function Canon Canon.BirthModel
open scoped Manifold ContDiff Topology
open Sutured Sutured.Moves Sutured.EndFlow Bridge.Stable FarFloer.Sutured
open Bridge.HeegaardStable (modelCoord contDiff_modelCoord contDiff_modelCoord_symm modelCoord_apply)

noncomputable section

namespace FurtherTheory.SuturedGraded

/-- **A bend in a neighbourhood** of a frontier point. -/
theorem exists_isBend_inside {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {U : Set P}
    (hU : IsLocallyFlat U) {x : P} (hx : x ∈ frontier U) {N : Set P} (hN : IsOpen N)
    (hxN : x ∈ N) : ∃ V, IsBend U V ∧ ∀ y ∉ N, (y ∈ V ↔ y ∈ U) := by
  classical
  obtain ⟨e₀, he₀, hxe₀, hex, hside₀⟩ := hU x hx
  set e := e₀.restr N
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P := restr_mem_maximalAtlas _ he₀ hN
  have hsrc : e.source = e₀.source ∩ N := e₀.restr_source' N hN
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (e.map_source (hsrc.superset ⟨hxe₀, hxN⟩)))
  rw [show e x = 0 from hex] at hball
  -- the model coordinates with the flat side first
  let L : Space ≃L[ℝ] Space :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toContinuousLinearEquiv
  let A : Space ≃ₜ Space := modelCoord.trans L.toHomeomorph
  have hA0 : ∀ p, A p 0 = Bridge.HeegaardStable.scale * flat 1 (-1) p := fun p => by
    rw [← (modelCoord_apply p).2.2]
    simp [A, L, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]
  -- scaled down into the ball of the chart
  obtain ⟨R, hR0, hR⟩ := (((isCompact_closedBall (0 : Space) 128).image
    A.continuous).isBounded).subset_closedBall_lt 0 0
  have hl : 0 < r / R := div_pos hr hR0
  let Θ : Space ≃ₜ Space := A.trans (Homeomorph.smulOfNeZero (r / R) hl.ne')
  let χ := e.transHomeomorph Θ.symm
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P :=
    transHomeomorph_mem_maximalAtlas_of_contDiff he _
      ((contDiff_modelCoord_symm.comp L.symm.contDiff).comp (contDiff_const_smul (r / R)⁻¹))
      ((L.contDiff.comp contDiff_modelCoord).const_smul (r / R))
  refine ⟨{y | (y ∈ χ.source ∧ height 1 (-1) 0 (χ y) < 0) ∨ (y ∉ χ.source ∧ y ∈ U)},
    ⟨χ, hχ, fun p hp => hball ?_, fun y hy => ⟨?_, by simp [hy]⟩, fun y hy => by simp [hy]⟩,
    fun y hy => ?_⟩
  · rw [mem_closedBall_zero_iff]
    show ‖(r / R) • A p‖ ≤ r
    rw [norm_smul, Real.norm_of_nonneg hl.le, div_mul_comm]
    exact mul_le_of_le_one_left hr.le
      ((div_le_one hR0).2 (mem_closedBall_zero_iff.1 (hR (mem_image_of_mem A hp))))
  · have h0 : e y 0 = r / R * (Bridge.HeegaardStable.scale * flat 1 (-1) (χ y)) := by
      rw [← hA0, show χ y = Θ.symm (e y) from rfl, ← smul_eq_mul, ← PiLp.smul_apply,
        show (r / R) • A (Θ.symm (e y)) = Θ (Θ.symm (e y)) from rfl, Θ.apply_symm_apply]
    have hy' : y ∈ e₀.source := (hsrc.subset hy).1
    rw [hside₀ y hy', show e₀ y = e y from rfl, h0]
    constructor <;> intro h <;> nlinarith [mul_pos hl Bridge.HeegaardStable.scale_pos]
  · have hy' : y ∉ χ.source := fun h => hy (hsrc.subset h).2
    simp [hy']

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D₁ : BalancedDiagram γ}

/-- **The place of a bend.**  If a bend changes the lower side of a diagram only in an open and
closed part, the centre of its room lies there. -/
theorem centre_mem_of_isBendReady {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M} {V : Set P}
    (hι : IsInteriorModel (n := 3) ι) {Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞} {a : ℝ}
    (hready : IsBendReady D₁ Φ a) (hrange : range D₁.inclusion = range D.inclusion)
    (hroom : ∀ y, ι y ∈ Φ.symm '' bendRoom → (y ∈ V ↔ height 1 (-1) 0 (Φ (ι y)) < 0))
    {Z : Set M} (hZ : IsClopen Z) (hVZ : ∀ y, ι y ∉ Z → (y ∈ V ↔ D.height (ι y) < 0)) :
    Φ.symm 0 ∈ Z := by
  by_contra hc0
  set t := √3
  have ht : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have hflat : ∀ u, flat 1 (-1) (axisPoint u) = u ^ 3 / 3 + u := fun u => by
    simp [flat, axisPoint]
  have hheight : ∀ u ∈ Icc 0 t, height 1 (-1) 0 (axisPoint u) = u * (u ^ 2 - 3) / 3 := by
    intro u hu
    have h1 : cutoff (axisPoint u) = 1 := cutoff_eq_one (by
      rw [norm_axisPoint, sq_abs]
      nlinarith [hu.1, hu.2])
    simp only [height, coeff, h1]
    simp [axisPoint]
    ring
  have hmem : ∀ u ∈ Icc 0 t, axisPoint u ∈ bendRoom := fun u hu => by
    refine ⟨?_, by simp [axisPoint]⟩
    have h3 : u ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hu.1 (hu.2.trans (by nlinarith)) 3
    rw [hflat, abs_le]
    constructor <;> nlinarith [hu.1, hu.2, pow_nonneg hu.1 3]
  let c : ℝ → M := fun u => Φ.symm (axisPoint u)
  have haxis : Continuous axisPoint := by
    unfold axisPoint
    fun_prop
  have hc : ContinuousOn c (Icc 0 t) := Φ.symm.contMDiffOn.continuousOn.comp haxis.continuousOn
    fun u hu => hready.subset_target (hmem u hu)
  have hcZ : ∀ u ∈ Icc 0 t, c u ∉ Z := fun u hu hZu => by
    have h0 : c 0 = Φ.symm 0 := congrArg Φ.symm (by ext i; fin_cases i <;> simp [axisPoint])
    exact hc0 (h0 ▸ (isPreconnected_Icc.image c hc).subset_isClopen hZ ⟨c u, mem_image_of_mem c hu, hZu⟩
      (mem_image_of_mem c ⟨le_rfl, ht0.le⟩))
  -- the old height along the axis
  have hint : ∀ u ∈ Icc 0 t, c u ∈ (𝓡∂ 3).interior M := fun u hu =>
    Manifold.isInteriorPoint_of_mem_flat_source (Φ.map_target' (hready.subset_target (hmem u hu)))
  have hsign : ∀ u ∈ Icc 0 t, (D.height (c u) < 0 ↔ u * (u ^ 2 - 3) / 3 < 0) := fun u hu => by
    obtain ⟨y, hy⟩ := hι.range_eq.superset (hint u hu)
    rw [← hheight u hu, ← hy, ← hVZ y (hy ▸ hcZ u hu), hroom y (hy ▸ mem_image_of_mem _ (hmem u hu)), hy,
      show Φ (c u) = axisPoint u from Φ.right_inv' (hready.subset_target (hmem u hu))]
  have hzero : D.height (c t) = 0 := by
    refine le_antisymm ?_ (not_lt.1 fun h => ?_)
    · have hlim := ((D.isGradientLike.2.1.continuous.comp_continuousOn hc) t ⟨ht0.le, le_rfl⟩).mono
        (Ioo_subset_Icc_self (a := 0) (b := t))
      have := right_nhdsWithin_Ioo_neBot ht0
      refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu => ?_)
      refine ((hsign u (Ioo_subset_Icc_self hu)).2 ?_).le
      have : u ^ 2 < 3 := by nlinarith [hu.1, hu.2]
      nlinarith [mul_pos hu.1 (sub_pos.2 this)]
    · have := (hsign t ⟨ht0.le, le_rfl⟩).1 h
      rw [ht] at this
      simp at this
  -- but the moved diagram has the same surface
  have h1 : c t ∈ range D₁.inclusion :=
    hrange ▸ D.range_inclusion.superset ⟨hint t ⟨ht0.le, le_rfl⟩, hzero⟩
  have h2 := (D₁.range_inclusion.subset h1).2
  rw [hready.height_eq _ (hmem t ⟨ht0.le, le_rfl⟩), hflat] at h2
  exact absurd h2 (mul_pos hready.pos (by positivity)).ne'

end FurtherTheory.SuturedGraded

end
