/-
The rates at which the dual functions and the angle turn at the surface of the torus part.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.NarrowDual
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TurnRate

/-!
# The dual functions at the surface

At the points of the torus part on the surface, where the third coordinate is `-1`, the angle, the
function dual to the surface and, where the second coordinate is `-1`, the function of that
coordinate turn as the three coordinates.  So their rates can be prescribed.

## Main results

* `FurtherProofs.PropertyP.exists_turnRates`
* `FurtherProofs.PropertyP.exists_turnRates_narrowDual`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

/-- On the surface in the torus part the rates of the angle and of the dual functions are free. -/
theorem exists_turnRates (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {y : piece} (hy : torusCoord 2 y.1 = Circle.exp Real.pi) (r s t : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 3),
      turnRate (fun _ => v) (closedAngle T φ) ((gluing T).inr y) = r ∧
      (torusCoord 1 y.1 = Circle.exp Real.pi →
        turnRate (fun _ => v) (waistDual T) ((gluing T).inr y) = s) ∧
      turnRate (fun _ => v) (surfaceDual T) ((gluing T).inr y) = t := by
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), ∀ i, 2 * Real.pi * w i = ![r, s, t] i :=
    ⟨WithLp.toLp 2 fun i => (2 * Real.pi)⁻¹ * ![r, s, t] i, fun i =>
      mul_inv_cancel_left₀ (by positivity) _⟩
  set v : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) (gluing T).inr y w
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (gluing T).inr y :=
    (((gluing T).contMDiff_inr (isSmooth_gluing T)) y).mdifferentiableAt (by simp)
  have hv : ∀ {Θ : Closed T → ℂ} {Θ' : piece → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Θ →
      Θ ∘ (gluing T).inr =ᶠ[𝓝 y] Θ' → turnRate (fun _ => v) Θ ((gluing T).inr y) =
        turnRate (fun _ => w) Θ' y := fun {Θ Θ'} hΘ h =>
    (turnRate_of_mfderiv_eq (V := fun _ => w) (X := fun _ => v) hd
      ((hΘ _).mdifferentiableAt (by simp)) rfl).trans (turnRate_congr h)
  have hcoe : ∀ i, Continuous fun z : piece => (torusCoord i z.1 : ℂ) := fun i =>
    continuous_subtype_val.comp ((contMDiff_torusCoord i).continuous.comp continuous_subtype_val)
  have hexp : (Circle.exp Real.pi : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  refine ⟨v, ?_, fun h1 => ?_, ?_⟩
  · rw [hv (contMDiff_closedAngle T hX hT) (Θ' := fun z => (torusCoord 0 z.1 : ℂ))
      (Eventually.of_forall fun z => closedAngle_inr T hX hT z), turnRate_torusCoord, hw]
    rfl
  · rw [hv (contMDiff_waistDual T) (Θ' := fun z => (torusCoord 1 z.1 : ℂ)) ?_,
      turnRate_torusCoord, hw]
    · rfl
    · filter_upwards [(Complex.continuous_re.comp (hcoe 1)).continuousAt.eventually_lt_const
        (show (torusCoord 1 y.1 : ℂ).re < -1 / 2 by rw [h1, hexp]; norm_num)] with z hz
      exact (waistDual_inr T z).trans (waist_of_re_le hz.le)
  · rw [hv (contMDiff_surfaceDual T) (Θ' := fun z => -(torusCoord 2 z.1 : ℂ)) ?_,
      turnRate_neg, turnRate_torusCoord, hw]
    · rfl
    · have h1 : y.1 ∉ squareSublevel (1 / 2) := fun h => by
        have h2 := ((mem_squareSublevel_iff (by norm_num)).1 h).1.2
        rw [hy, hexp] at h2
        exact absurd h2 (by simp [Complex.mem_slitPlane_iff])
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        ((isClosed_squareSublevel (1 / 2)).isOpen_compl.mem_nhds h1)] with z hz
      exact (glueFun_inr T (g := fun y => innerDual y.1)
        (fun x hx => innerDual_toPiece T hx) z).trans (innerDual_of_notMem hz)

/-- The same for the narrow dual function. -/
theorem exists_turnRates_narrowDual (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (c : ℝ) {p : Closed T} (hp : surfaceDual T p = 1) (r s t : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => v) (closedAngle T φ) p = r ∧
      (waistDual T p = -1 → turnRate (fun _ => v) (waistDual T) p = s) ∧
      turnRate (fun _ => v) (narrowDual T c) p = t := by
  have h := narrowDual_eventuallyEq T c hp
  obtain ⟨y, hy, rfl⟩ := (surfaceDual_eq_one_iff T p).1 hp
  obtain ⟨v, h1, h2, h3⟩ := exists_turnRates T hX hT hy r s t
  exact ⟨v, h1, fun h4 => h2 (by rwa [waistDual_inr, waist_eq_neg_one_iff] at h4),
    by rw [turnRate_congr h, turnRate_neg, h3]⟩

end FurtherProofs.PropertyP

end
