/-
A regular level of a spanning surface as a flow-invariant curve, and the arc of a connected level.
-/
import Canon.Lemmas.Knot.LevelBoxEdge
import Canon.Lemmas.Knot.LevelBoxInterior
import Canon.Lemmas.Knot.LevelPlane
import Canon.Lemmas.Knot.LevelTangentField
import Canon.Lemmas.Topology.OrbitPieces
import Canon.Lemmas.Analysis.SmoothFlow

/-!
# The arc of a connected regular level

A plane `x = c` transverse to a spanning surface `F` and to its edge `C` cuts the surface in a
compact curve.  A smooth vector field tangent to the surface and to the planes `x = const`, not
vanishing on this curve, has a flow whose orbits trace the curve.

* `Knot.IsSpanning.exists_flow_isLocallyOrbit_level`: the trace of `F` on a regular level is
  locally an orbit piece of such a flow (`Flow.IsLocallyOrbit`), with end points the points of
  the edge on the level.
* `Knot.IsSpanning.exists_arc_of_isConnected_level`: if the edge meets the level in two points
  and the trace of `F` is connected, the trace is a smooth regular injective arc from one point
  to the other.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

/-- **A regular level is locally an orbit piece.**  Let `x = c` be a regular level of a spanning
surface `F` with edge `C`.  Then some smooth vector field `V` on `ℝ³`, tangent to the planes
`x = const` and not vanishing on the trace of `F` on the level, has a smooth flow for which the
trace of `F` on the level is locally an orbit piece, with end points the points of `C` on the
level. -/
theorem IsSpanning.exists_flow_isLocallyOrbit_level {C F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSpanning C F) {c : ℝ} (hreg : IsRegularLevel C F c) :
    ∃ (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (ϕ : Flow ℝ (EuclideanSpace ℝ (Fin 3))),
      (∀ q, V q 0 = 0) ∧ (∀ p ∈ F, p 0 = c → V p ≠ 0) ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ϕ p.1 p.2) ∧
      (∀ t x, HasDerivAt (fun s => ϕ s x) (V (ϕ t x)) t) ∧
      ϕ.IsLocallyOrbit (F ∩ {p | p 0 = c}) (C ∩ {p | p 0 = c}) := by
  obtain ⟨ν, hν⟩ := hF.twoSided
  obtain ⟨V, hV, hVc, hV0, hVν, hVne⟩ :=
    exists_levelTangentField hF.isCompact hF.interior hF.edge hν hreg.1
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hadd, -⟩ := SmoothFlow.exists_contDiff_flow hV hVc
  let ϕ : Flow ℝ (EuclideanSpace ℝ (Fin 3)) := ⟨Θ, hΘs.continuous, hadd, hΘ0⟩
  have hcoord : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  refine ⟨V, ϕ, hV0, hVne, hΘs, hΘ, hF.isCompact.inter_right (isClosed_eq hcoord
    continuous_const), ?_, ?_⟩
  · rintro p ⟨⟨hpF, hpc⟩, hpB⟩
    have hpc' : p 0 = c := hpc
    have hpC : p ∉ C := fun h => hpB ⟨h, hpc⟩
    have h1 := exists_orbit_box_of_isSurfaceAt hν hV hV0 hVν hΘ0 hΘ hpF
      (hF.interior p ⟨hpF, hpC⟩) (hVne p hpF hpc') (hreg.1 p hpF hpc')
    rw [hpc'] at h1
    exact h1
  · rintro p ⟨hpC, hpc⟩
    have hpc' : p 0 = c := hpc
    have h1 := exists_orbit_box_of_isSurfaceWithEdgeAt hν hV hV0 hVν hΘ0 hΘ hpC
      (hF.edge p hpC) (hVne p (hF.subset hpC) hpc') (hreg.2 p hpC hpc')
    rw [hpc'] at h1
    exact h1

/-- **A connected regular level is a smooth arc.**  Let `x = c` be a regular level of a spanning
surface `F` whose edge meets the plane `x = c` in two points, and let the trace of `F` on the
plane be connected.  Then the trace is a smooth regular injective arc from the first point to
the second. -/
theorem IsSpanning.exists_arc_of_isConnected_level {C F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSpanning C F) {c : ℝ} (hreg : IsRegularLevel C F c)
    (hconn : IsConnected (F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c})) {z₁ z₂ : ℂ}
    (hC : C ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c} = {levelPoint c z₁, levelPoint c z₂}) :
    ∃ α : ℝ → ℂ, ContDiff ℝ ∞ α ∧ (∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0) ∧ InjOn α (Icc 0 1) ∧
      α 0 = z₁ ∧ α 1 = z₂ ∧
      F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c} =
        (fun t => levelPoint c (α t)) '' Icc 0 1 := by
  obtain ⟨V, ϕ, hV0, hVne, hϕs, hϕd, hloc⟩ := hF.exists_flow_isLocallyOrbit_level hreg
  set q : EuclideanSpace ℝ (Fin 3) := levelPoint c z₁ with hq
  have hqB : q ∈ C ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c} := by
    rw [hC]
    exact mem_insert _ _
  have hqΓ : q ∈ F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c} := hloc.subset hqB
  obtain ⟨σ, hσ, T, hT, hend, hinj, -, himg⟩ := hloc.exists_arc hqB
  rw [hconn.isPreconnected.connectedComponentIn hqΓ] at himg
  have hσ0 : σ ≠ 0 := by
    rcases hσ with rfl | rfl <;> norm_num
  -- the orbit stays on the level
  have hlev : ∀ t, ϕ t q 0 = c := by
    intro t
    have h1 : ∀ s, HasDerivAt (fun s => ϕ s q 0) 0 s := fun s => by
      have h2 := (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hϕd s q)
      have h4 : (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (V (ϕ s q)) = 0 := hV0 _
      rw [h4] at h2
      exact h2
    have h3 := is_const_of_deriv_eq_zero (f := fun s => ϕ s q 0)
      (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
    simpa [hq] using h3
  -- the end of the arc is the second point
  have hend' : ϕ (σ * T) q = levelPoint c z₂ := by
    rw [hC] at hend
    rcases hend with h | h
    · exfalso
      have h1 := hinj (x₁ := T) (x₂ := 0) ⟨hT.le, le_rfl⟩ ⟨le_rfl, hT.le⟩
        (by simpa [hq] using h)
      exact hT.ne' h1
    · exact h
  -- the plane coordinate as a continuous linear map
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
  have hL : ∀ p, L p = planeCoord p := fun p => rfl
  set α : ℝ → ℂ := fun t => planeCoord (ϕ (σ * T * t) q) with hα
  have hlp : ∀ t, levelPoint c (α t) = ϕ (σ * T * t) q := fun t => by
    have h1 := levelPoint_planeCoord (ϕ (σ * T * t) q)
    rwa [hlev] at h1
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ϕ (σ * T * t) q ∈
      F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c} := by
    intro t ht
    rw [← himg]
    exact ⟨T * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, by simp only [mul_assoc]⟩
  have hder : ∀ t, HasDerivAt α ((σ * T) • L (V (ϕ (σ * T * t) q))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => σ * T * t) (σ * T) t := by
      simpa using (hasDerivAt_id t).const_mul (σ * T)
    have h2 : HasDerivAt (fun t : ℝ => ϕ (σ * T * t) q) ((σ * T) • V (ϕ (σ * T * t) q)) t :=
      (hϕd (σ * T * t) q).scomp t h1
    have h3 := L.hasFDerivAt.comp_hasDerivAt t h2
    rw [map_smul] at h3
    exact h3
  refine ⟨α, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun t : ℝ => ϕ (σ * T * t) q :=
      hϕs.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)
    exact L.contDiff.comp h1
  · intro t ht
    rw [(hder t).deriv]
    have hp := hmem t ht
    have h1 : V (ϕ (σ * T * t) q) ≠ 0 := hVne _ hp.1 hp.2
    have h2 : L (V (ϕ (σ * T * t) q)) ≠ 0 := by
      intro h
      apply h1
      have h3 : planeCoord (V (ϕ (σ * T * t) q)) = 0 := h
      ext i
      fin_cases i
      · exact hV0 _
      · exact congrArg Complex.re h3
      · exact congrArg Complex.im h3
    exact smul_ne_zero (mul_ne_zero hσ0 hT.ne') h2
  · intro s hs s' hs' h
    have h1 : ϕ (σ * (T * s)) q = ϕ (σ * (T * s')) q := by
      rw [← mul_assoc, ← mul_assoc, ← hlp, ← hlp]
      exact congrArg (levelPoint c) h
    have h2 := hinj (x₁ := T * s) (x₂ := T * s') ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩ h1
    exact mul_left_cancel₀ hT.ne' h2
  · simp [hα, hq]
  · simp only [hα, mul_one]
    rw [hend', planeCoord_levelPoint]
  · rw [← himg]
    ext p
    simp only [mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / T, ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩, ?_⟩
      rw [hlp]
      congr 1
      field_simp
    · rintro ⟨s, hs, rfl⟩
      refine ⟨T * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
      rw [hlp, mul_assoc]

end Knot
