/-
The Euler characteristic of a compact curve in a region of the plane.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasureFinite
import Canon.Lemmas.Khovanov.MarkedRegion.CurveEnds

/-!
# Compact curves in a region of the plane

Let `u` be a smooth function on the plane whose differential does not vanish at its zeros.  The
points with `u ≤ 0` are a closed region with a smooth boundary.  A compact curve in this region,
transverse to its boundary, consists of arcs, which end on the boundary, and of circles.  So twice
its Euler characteristic is the number of its points on the boundary.

## Main results

* `Supplements.MarkedRegion.two_mul_eulerCharacteristic_of_curve`
-/

open Set Topology AlgebraicTopology ComparisonTheorems.WehrliEmbedded
open scoped ContDiff NNReal

noncomputable section

namespace Supplements.MarkedRegion

variable {u g : ℂ → ℝ} {T : Set ℂ}

/-- Inside the region a curve has charts with values in the line. -/
theorem exists_lineChart (p : T) (hg : ContDiff ℝ ∞ g) (hgp : fderiv ℝ g p ≠ 0)
    (hT : ∀ᶠ z in 𝓝 (p : ℂ), z ∈ T ↔ g z = 0) : ∃ e : OpenPartialHomeomorph T ℝ, p ∈ e.source := by
  obtain ⟨U, hUT, hU, hpU⟩ := eventually_nhds_iff.1 hT
  obtain ⟨e, he⟩ := exists_chart_of_equation (n := 1) (F := ℝ)
    (by rw [Complex.finrank_real_complex, Module.finrank_self]) p hU hpU hg
    (LinearMap.surjective (f := (fderiv ℝ g p).toLinearMap)
      fun h => hgp (ContinuousLinearMap.coe_injective h)) hUT
  exact ⟨e.transHomeomorph ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)), he⟩

/-- At the boundary of the region a transverse curve has charts with values in the half-line. -/
theorem exists_halfLineChart (p : T) (hu : ContDiff ℝ ∞ u) (hu' : fderiv ℝ u p ≠ 0)
    (hg : ContDiff ℝ ∞ g) {v : ℂ} (hv : fderiv ℝ u p v = 0) (hgv : fderiv ℝ g p v ≠ 0)
    (hT : ∀ᶠ z in 𝓝 (p : ℂ), z ∈ T ↔ u z ≤ 0 ∧ g z = 0) :
    ∃ e : OpenPartialHomeomorph T ℝ≥0, p ∈ e.source ∧ ∀ z ∈ e.source, u z = 0 ↔ e z = 0 := by
  obtain ⟨U, hUT, hU, hpU⟩ := eventually_nhds_iff.1 hT
  -- the functions `g` and `-u` are coordinates at `p`
  obtain ⟨m, hm⟩ : ∃ m, fderiv ℝ u p m ≠ 0 := by
    by_contra hcon
    exact hu' (ContinuousLinearMap.ext fun m => by_contra fun h => hcon ⟨m, h⟩)
  set D : ℂ →L[ℝ] ℝ × ℝ := (fderiv ℝ g p).prod (-fderiv ℝ u p)
  have hD : Function.Surjective D := by
    rintro ⟨a, b⟩
    refine ⟨((a + b / fderiv ℝ u p m * fderiv ℝ g p m) / fderiv ℝ g p v) • v +
      (-b / fderiv ℝ u p m) • m, Prod.ext ?_ ?_⟩
    · show fderiv ℝ g p _ = a
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hgv]
      ring
    · show -fderiv ℝ u p _ = b
      rw [map_add, map_smul, map_smul, hv, smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ hm,
        neg_neg]
  set A : ℂ ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self])).2 hD))
    (LinearMap.range_eq_top.2 hD)
  have hΦ : ContDiff ℝ ∞ fun z => (g z, -u z) := hg.prodMk hu.neg
  have hd : HasFDerivAt (fun z => (g z, -u z)) (A : ℂ →L[ℝ] ℝ × ℝ) p :=
    ((hg.differentiable (by simp) _).hasFDerivAt.prodMk
      (hu.differentiable (by simp) _).hasFDerivAt.neg).congr_fderiv rfl
  set Φ := (hΦ.contDiffAt.toOpenPartialHomeomorph _ hd (by simp)).restrOpen U hU
  have hval : ∀ z, Φ z = (g z, -u z) := fun _ => rfl
  have hmem : ∀ z ∈ Φ.source, z ∈ T ↔ 0 ≤ -u z ∧ g z = 0 := fun z hz => by
    rw [hUT z hz.2, neg_nonneg]
  have hp : (p : ℂ) ∈ Φ.source :=
    ⟨hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), hpU⟩
  have hj : Continuous fun y : ℝ => ((0 : ℝ), y) := by fun_prop
  have hback : ∀ y ∈ (fun y : ℝ => ((0 : ℝ), y)) ⁻¹' Φ.target,
      g (Φ.symm (0, y)) = 0 ∧ -u (Φ.symm (0, y)) = y := fun y hy => by
    have h := Φ.right_inv hy
    rw [hval] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hforth : ∀ z ∈ T, z ∈ Φ.source → ((0 : ℝ), -u z) = Φ z := fun z hz hzΦ => by
    rw [hval, ((hmem z hzΦ).1 hz).2]
  let e : OpenPartialHomeomorph T ℝ≥0 := TopManifold.subtypeChart (p := (· ∈ T))
    (q := fun y : ℝ => 0 ≤ y) (fun z => -u z) (fun y => Φ.symm (0, y)) Φ.source
    ((fun y : ℝ => ((0 : ℝ), y)) ⁻¹' Φ.target) p 0 Φ.open_source (Φ.open_target.preimage hj)
    (fun z hz hzΦ => ⟨((hmem z hzΦ).1 hz).1, by
      rw [mem_preimage, hforth z hz hzΦ]
      exact Φ.map_source hzΦ⟩)
    (fun y hy hy' => ⟨(hmem _ (Φ.map_target hy')).2 ⟨(hback y hy').2.symm ▸ hy, (hback y hy').1⟩,
      Φ.map_target hy'⟩)
    (fun z hz hzΦ => by rw [hforth z hz hzΦ, Φ.left_inv hzΦ]) (fun y _ hy' => (hback y hy').2)
    hu.continuous.neg.continuousOn (Φ.continuousOn_symm.comp hj.continuousOn fun y hy => hy.2)
  refine ⟨e, hp, fun z hz => ?_⟩
  have h : (e z : ℝ) = -u z := TopManifold.subtypeChart_apply hz
  rw [← NNReal.coe_eq_zero, h, neg_eq_zero]

/-- **The Euler characteristic of a compact curve in a region.**  The region consists of the points
with `u ≤ 0`, for a smooth function `u` that is regular at its zeros, and near each of its points
the curve is the part in the region of the zero set of a smooth function, transverse to the boundary
of the region.  The homology of the curve is of finite type, and twice its Euler characteristic is
the number of its points on the boundary. -/
theorem two_mul_eulerCharacteristic_of_curve (hu : ContDiff ℝ ∞ u)
    (hu' : ∀ z, u z = 0 → fderiv ℝ u z ≠ 0) (hc : IsCompact T)
    (hT : ∀ p ∈ T, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
      (∃ v, (u p = 0 → fderiv ℝ u p v = 0) ∧ fderiv ℝ g p v ≠ 0) ∧
      ∀ᶠ z in 𝓝 p, z ∈ T ↔ u z ≤ 0 ∧ g z = 0) :
    (∃ N, IsHomologyFinite T N) ∧ 2 * eulerCharacteristic T = {z ∈ T | u z = 0}.ncard := by
  have := isCompact_iff_compactSpace.1 hc
  have key : IsCurveWithEnds {z : T | u z = 0} := by
    refine isCurveWithEnds_of_charts (isClosed_eq (hu.continuous.comp continuous_subtype_val)
      continuous_const) (fun p hp => ?_) fun p hp => ?_ <;>
      obtain ⟨g, hg, ⟨v, hv, hgv⟩, hpT⟩ := hT p p.2
    · have hup : u p < 0 := (hpT.self_of_nhds.1 p.2).1.lt_of_ne hp
      refine exists_lineChart p hg (fun h => hgv (by rw [h]; rfl)) ?_
      filter_upwards [hpT, (hu.continuous.tendsto _).eventually_lt_const hup] with z hz hz'
      rw [hz]
      exact and_iff_right hz'.le
    · exact exists_halfLineChart p hu (hu' p hp) hg (hv hp) hgv hpT
  obtain ⟨h1, h2⟩ := two_mul_eulerCharacteristic_of_isCurveWithEnds key
  refine ⟨h1, h2.trans ?_⟩
  rw [← ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ T)))]
  congr 2
  ext z
  simp [and_comm]

end Supplements.MarkedRegion
