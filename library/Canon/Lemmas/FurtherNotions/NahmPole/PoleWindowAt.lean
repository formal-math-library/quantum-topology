/-
Boundary points with a window of the Nahm pole.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugePole

/-!
# Boundary points with a window

At a boundary point of the kind asked for by the Nahm pole condition the fields have a window: a
chart, a gauge smooth up to the boundary and a coframe in which they are the pole up to smaller
terms.  Whether there is one depends only on the fields near the point, up to terms smaller than the
pole.

## Main definitions

* `FurtherNotions.NahmPole.HasPoleWindow g o t F x`: the fields `F` have a window at `x`.

## Main results

* `FurtherNotions.NahmPole.HasPoleWindow.of_isClose`: close solutions have windows at the same points.
* `FurtherNotions.NahmPole.HasPoleWindow.congr`: only the fields near the point matter.
-/

open Set Filter Gauge KapustinWitten KapustinWitten.StatementNotions
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → Matrix n n ℂ} {F F' : Fields P} {x : W}

variable (g o t) in
/-- The fields `F` have a window at the boundary point `x`. -/
def HasPoleWindow (F : Fields P) (x : W) : Prop :=
  ∃ (ε : ℝ) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (u v : Coord → Matrix n n ℂ) (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (Ω : Set Coord),
    x ∈ φ.source ∧ IsOrientedChart o φ ∧ φ.source ⊆ P.baseSet i ∧
    IsGaugedCoframe g φ G e u v ∧ coords φ x ∈ Ω ∧ Ω ∩ closedUpperPart ⊆ domain φ ∧
    IsPoleWindow G t ε Ω e
      (fun z μ => v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
      (fun z μ => v z * F.higgsIn φ i z μ * u z)

/-- Close solutions have windows at the same points. -/
theorem HasPoleWindow.of_isClose {ε : ℝ} (hF : HasPoleWindow g o t F x)
    (hG : IsCompactSimpleUnitaryGroup G) (hsol : IsSolution g o F') (h : IsClose ε F F')
    (hε : 0 < ε) : HasPoleWindow g o t F' x := by
  obtain ⟨ε', φ, i, u, v, e, Ω, hxφ, hφ, hi, hframe, hxΩ, hΩd, hw⟩ := hF
  exact ⟨min ε' ε, φ, i, u, v, e, Ω, hxφ, hφ, hi, hframe, hxΩ, hΩd,
    isPoleWindow_of_isClose hG hsol h hε hφ hi hframe hΩd hw⟩

/-- Solutions equal near a point have windows there together. -/
theorem HasPoleWindow.congr (hF : HasPoleWindow g o t F x) (hG : IsCompactSimpleUnitaryGroup G)
    (hsol : IsSolution g o F') {O : Set W} (hO : IsOpen O) (hx : x ∈ O)
    (h : ∀ i, ∀ y : interiorOpens W, (y : W) ∈ O →
      F'.connection.form i y = F.connection.form i y ∧ F'.higgs.1 i y = F.higgs.1 i y) :
    HasPoleWindow g o t F' x := by
  obtain ⟨ε, φ, i, u, v, e, Ω, hxφ, hφ, hi, hframe, hxΩ, hΩd, hw⟩ := hF
  obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 (contMDiffOn_param hφ.1).continuousOn O hO
  have hs : Ω ∩ U ⊆ Ω := inter_subset_left
  refine ⟨ε, φ, i, u, v, e, Ω ∩ U, hxφ, hφ, hi, hframe,
    ⟨hxΩ, (hUe.subset ⟨by rwa [mem_preimage, param_coords hxφ], coords_mem_domain hxφ⟩).1⟩,
    fun z hz => hΩd ⟨hz.1.1, hz.2⟩, isPoleWindow_of_isGaugedCoframe hG hsol hφ hi hframe
      (hw.isOpen.inter hU) (fun z hz => hΩd ⟨hz.1.1, hz.2⟩) (fun a μ => (hw.coframe a μ).mono hs)
      (fun z hz => hw.det_pos z hz.1) (fun z hz => hw.product z hz.1)
      (fun z hz z' hz' => hw.tangential z hz.1 z' hz'.1) hw.exponent fun K hK hKΩ => ?_⟩
  obtain ⟨C, hC⟩ := hw.bound K hK (hKΩ.trans hs)
  refine ⟨C, fun z hz μ => ?_⟩
  have hzd : z ∈ domain φ := hΩd ⟨(hKΩ hz.1).1, upperPart_subset hz.2⟩
  have hm : param φ z ∈ interiorOpens W := (param_mem_interior_iff hφ.1 hzd).2 hz.2
  obtain ⟨h1, h2⟩ := h i ⟨_, hm⟩ (hUe.superset ⟨(hKΩ hz.1).2, hzd⟩).1
  have h3 : F'.connectionIn φ i z μ = F.connectionIn φ i z μ ∧
      F'.higgsIn φ i z μ = F.higgsIn φ i z μ := by
    simp only [Fields.connectionIn, Fields.higgsIn, component, dif_pos hm, h1, h2, and_self]
  rw [h3.1, h3.2]
  exact hC z hz μ

end FurtherNotions.NahmPole

end
