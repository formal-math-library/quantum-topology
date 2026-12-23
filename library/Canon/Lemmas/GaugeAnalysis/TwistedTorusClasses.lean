/-
Two critical connections of the three-torus that only the enlarged gauge group identifies.
-/
import Canon.Lemmas.TopologicalTheories.Excision.TorusTurn
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.GaugeAnalysis.WebCritical

/-!
# The dual of a torus identifies two critical connections of the three-torus

On the three-torus the product connection and the connection with one whole turn along the first
circle are both flat.  The turn of the frames joins them in the gauge group enlarged by the dual of
a torus, and no isomorphism of determinant one joins them: it would differ from the turn by a
constant rotation, so the turn would lift.  Both connections are reducible, so a complex would need
a perturbation besides.

## Main results

* `GaugeAnalysis.TwistedTorusClasses.torusForm_mem_criticalSet`: both connections are critical.
* `GaugeAnalysis.TwistedTorusClasses.not_isIso`: no isomorphism of determinant one joins them.
* `GaugeAnalysis.TwistedTorusClasses.exists_critical_identified`: the summary.
-/

noncomputable section

namespace GaugeAnalysis.TwistedTorusClasses

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision FarTopology.Excision.TorusTurn
open TorusModel (cover)
open BifoldConnection (carries_trans carries_symm isBundleIso_trans liftsRotation_star)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)
open FarTopology.Excision.ParallelFrame (lifts_mul)

/-- The connection with component `c J dx₀` is critical for the empty perturbation. -/
theorem torusForm_mem_criticalSet (g : BifoldMetric torusAtlas) (c : ℝ) :
    (torusConnection c).form ∈
      criticalForms g ([] : Perturbation torusAtlas univ ∅) (torusConnection c).spin := by
  refine (mem_criticalSet_nil_iff g _).2 ⟨isConnection_torusForm c, fun i x hx μ ν => ?_⟩
  have hd : ∀ μ ν, pderiv μ (fun y => torusForm c i y ν) x = 0 := fun μ ν => by
    have e : (fun y => torusForm c i y ν) =ᶠ[𝓝 x] fun _ => torusForm c i x ν := by
      filter_upwards [(torusAtlas.isOpen_domain i).mem_nhds hx] with y hy
      by_cases hν : ν = 0 <;> simp [torusForm, hx, hy, hν]
    simp [pderiv, e.fderiv_eq]
  show pderiv μ (fun y => torusForm c i y ν) x - pderiv ν (fun y => torusForm c i y μ) x + _ = 0
  rw [hd, hd]
  by_cases hμ : μ = 0 <;> by_cases hν : ν = 0 <;>
    simp [torusConnection, torusForm, hx, hμ, hν]

/-- An automorphism that carries the product connection to itself is one constant rotation. -/
theorem exists_eq_const {ρ : FrameZeroForm torusAtlas}
    (hρ : torusBundle.IsBundleIso torusBundle ρ)
    (hc : Carries ρ (torusForm 0) (torusForm 0)) :
    ∃ R : End3, IsRotation R ∧ ∀ i, ∀ x ∈ torusAtlas.domain i, ρ i x = R := by
  have hsame : ∀ i j x y, x ∈ torusAtlas.domain i → y ∈ torusAtlas.domain j →
      cover x = cover y → ρ i x = ρ j y := fun i j x y hx hy e => by
    have h := hρ.2.2 i j x y ⟨hx, isFree_empty x⟩ ⟨hy, isFree_empty y⟩ e
    simpa [torusBundle] using h
  have hself : ∀ x : Coord 3, x ∈ torusAtlas.domain x := fun x => Metric.mem_ball_self one_pos
  have hlocal : ∀ z, (fun y : Coord 3 => ρ y y) =ᶠ[𝓝 z] ρ z := fun z =>
    eventually_of_mem (Metric.ball_mem_nhds z one_pos) fun y hy =>
      hsame y z y y (hself y) hy rfl
  have hd : ∀ z, HasFDerivAt (fun y : Coord 3 => ρ y y) (0 : Coord 3 →L[ℝ] End3) z := by
    intro z
    have h1 : DifferentiableAt ℝ (ρ z) z := ((hρ.1 z).differentiableOn (by simp)).differentiableAt
      ((torusAtlas.isOpen_domain z).mem_nhds (hself z))
    have h0 : fderiv ℝ (ρ z) z = 0 := by
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun μ => ?_)
      have := hc z z (hself z) μ
      simpa [torusForm, pderiv, zero_smul_end, eq_comm] using this
    exact (h0 ▸ h1.hasFDerivAt).congr_of_eventuallyEq (hlocal z)
  refine ⟨ρ (0 : Coord 3) 0, hρ.2.1 _ _ (hself 0), fun i x hx => ?_⟩
  rw [hsame i x x x hx (hself x) rfl]
  exact is_const_of_fderiv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).fderiv) x 0

/-- No isomorphism of determinant one joins the two connections. -/
theorem not_isIso (τ : FrameZeroForm torusAtlas) :
    ¬ (torusConnection 0).IsIso (torusConnection (-1)) τ := by
  rintro ⟨hb, hc, u, hu, huc, hcont⟩
  obtain ⟨R, hR, hρ⟩ := exists_eq_const (ρ := fun i x => star (turnFrames i x) * τ i x)
    (isBundleIso_trans hb (isBundleIso_star isBundleIso_turn))
    (carries_trans hb.1 (isBundleIso_star isBundleIso_turn).1 hc
      (carries_symm isBundleIso_turn.1 isBundleIso_turn.2.1 carries_turn))
  have hτ : ∀ i, ∀ x ∈ torusAtlas.domain i, τ i x * star R = turnFrames i x := fun i x hx => by
    have h1 := mul_star_of_isRotation (isBundleIso_turn.2.1 i x hx)
    calc τ i x * star R
        = turnFrames i x * (star (turnFrames i x) * τ i x) * star R := by
          rw [← mul_assoc (turnFrames i x), h1, one_mul]
      _ = turnFrames i x := by rw [hρ i x hx, mul_assoc, mul_star_of_isRotation hR, mul_one]
  let q₀ : ℍ[ℝ] := u (TorusTurn.piece 0) (TorusTurn.piece 0) 0 0
  have h0 : (0 : Coord 3) ∈ (TorusTurn.piece 0).2 := Metric.mem_ball_self one_pos
  have hq₀ : LiftsRotation q₀ R := by
    have h := hu _ ⟨0, rfl⟩ _ ⟨0, rfl⟩ 0 h0 0 h0 rfl (by simp)
    have hz : τ (0 : Coord 3) 0 = R := by
      have hr := hρ (0 : Coord 3) 0 h0
      simpa [turnFrames, rotation_zero] using hr
    simpa [q₀, torusConnection, torusBundle, TorusTurn.piece, hz] using h
  have hcomp : torusLift.IsCompatible torusLift (univ \ (∅ ∪ ∅)) turnFrames := by
    refine ⟨fun p q x y => u p q x y * star q₀, fun p hp q hq x hx y hy e hT => ?_,
      fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT => ?_,
      fun p hp q hq U ψ hl => (hcont p hp q hq U ψ hl).mul continuousOn_const⟩
    · have h := lifts_mul (hu p hp q hq x hx y hy e hT) (liftsRotation_star hR hq₀)
      rw [mul_assoc] at h
      rwa [hτ _ x ((torusLift.isOpen_piece p hp).2 x hx).1.1] at h
    · have h := huc p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hT
      simp only [torusConnection, torusLift, mul_one, one_mul] at h ⊢
      rw [h]
  have e := even_winding_of_isCompatible hcomp firstLoop (by simp)
  simp [winding_firstLoop.1] at e

/-- For every metric the dual of a torus identifies two critical marked connections of the
three-torus that are different points of the quotient by the trivial group. -/
theorem exists_critical_identified (g : BifoldMetric torusAtlas) :
    ∃ c c' : MarkedConnection torusAtlas univ (∅ : Set TorusModel.Torus),
      c.form ∈ criticalForms g ([] : Perturbation torusAtlas univ ∅) c.spin ∧
        c'.form ∈ criticalForms g ([] : Perturbation torusAtlas univ ∅) c'.spin ∧
        (∃ τ, IsTwistedIso (dualClasses firstTorus) c c' τ) ∧ ∀ τ, ¬ c.IsIso c' τ :=
  ⟨torusConnection 0, torusConnection (-1), torusForm_mem_criticalSet g 0,
    torusForm_mem_criticalSet g (-1), ⟨turnFrames, isTwistedIso_turn⟩, not_isIso⟩

end GaugeAnalysis.TwistedTorusClasses

end
