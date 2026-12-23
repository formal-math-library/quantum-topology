/-
The boundary condition along a link and its weights, away from the link.
-/
import Canon.Gauge.NahmPole.Knot.WeightedSpaces
import Canon.Lemmas.FurtherNotions.NahmPole.PoleWindowAt
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Window.Boundary

/-!
# Away from the link

Away from the link the Nahm pole condition modified along it is the condition without a knot, so the
fields have a window at the boundary points there.  On a core whose closure does not meet the link
the powers of the distance to the link are bounded, so they do not matter for square integrability.

* `FurtherNotions.NahmPole.hasPoleWindow_of_isKnotPole`: the windows.
* `FurtherNotions.NahmPole.memLp_of_radialPower_smul`: the weights.
-/

open Set MeasureTheory Gauge KapustinWitten
open scoped Manifold ContDiff ENNReal Matrix Matrix.Norms.Frobenius

noncomputable section

universe w

namespace FurtherNotions.NahmPole

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {k : ℕ} {K : Fin k → Set W}

/-- **Off the link** the modified boundary condition gives windows. -/
theorem hasPoleWindow_of_isKnotPole {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {t : Fin 3 → Matrix n n ℂ} {F : Fields P} {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x}
    {H : Fin k → Matrix n n ℂ} (hG : IsCompactSimpleUnitaryGroup G) (hsol : IsSolution g o F)
    (hpole : IsKnotPole g o t K d H F) {x : W} (hx : x ∈ (𝓡∂ 4).boundary W)
    (hxK : x ∉ ⋃ j, K j) : HasPoleWindow g o t F x := by
  obtain ⟨ε, hε, hoff⟩ := hpole.exists_isPoleChart_off
  obtain ⟨φ, i, hxφ, hP⟩ := hoff x hx hxK
  obtain ⟨u, v, e, Ω, h⟩ := hP.exists_isPoleWindow hG hsol hε hxφ
  exact ⟨ε, φ, i, u, v, e, Ω, hxφ, hP.isOrientedChart, hP.source_subset, h⟩

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {𝒰 : Atlas P o} {c : Fin 𝒰.size} {ρ : W → ℝ}

/-- **On a core off the link** a power of the distance to the link may be left out of a square
integrable function. -/
theorem memLp_of_radialPower_smul (hρ : IsKnotDistance K ρ)
    (hc : Disjoint (closure (𝒰.core c)) (⋃ j, K j)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} {u : Coord → E}
    (hu : MemLp (fun z => 𝒰.radialPower ρ a c z • u z) 2 (volume.restrict (𝒰.region c))) :
    MemLp u 2 (volume.restrict (𝒰.region c)) := by
  have hpos : ∀ x ∈ closure (𝒰.core c), ρ x ≠ 0 := fun x hx h0 =>
    disjoint_left.1 hc hx ((hρ.2.2.1 x).1 h0)
  have hcont : ContinuousOn (fun x => ρ x ^ (-a)) (closure (𝒰.core c)) :=
    hρ.1.continuousOn.rpow_const fun x hx => Or.inl (hpos x hx)
  obtain ⟨C, hC⟩ := (𝒰.isCompact_closure_core c).exists_bound_of_continuousOn hcont
  have hm : MapsTo (param (𝒰.chart c)) (𝒰.region c) (closure (𝒰.core c)) := fun z hz =>
    subset_closure hz.1.2
  have hreg := (𝒰.isOpen_region c).measurableSet
  have hp : MemLp (𝒰.radialPower ρ (-a) c) ∞ (volume.restrict (𝒰.region c)) :=
    memLp_top_of_bound ((hcont.comp ((contMDiffOn_param (𝒰.isOrientedChart c).1).continuousOn.mono
      fun z hz => hz.1.1) hm).aestronglyMeasurable hreg) C
      ((ae_restrict_iff' hreg).2 (.of_forall fun z hz => hC _ (hm hz)))
  refine (hu.smul hp).ae_eq ((ae_restrict_iff' hreg).2 (.of_forall fun z hz => ?_))
  have h0 := (hρ.2.1 (param (𝒰.chart c) z)).lt_of_ne (hpos _ (hm hz)).symm
  simp only [Pi.smul_apply', Atlas.radialPower, smul_smul]
  rw [← Real.rpow_add h0, neg_add_cancel, Real.rpow_zero, one_smul]

end FurtherNotions.NahmPole

end
