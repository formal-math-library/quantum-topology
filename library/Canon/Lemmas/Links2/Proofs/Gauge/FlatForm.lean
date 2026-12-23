import Canon.Lemmas.Manifold.ImmersionConnection
import Canon.Published2.GaugeTheory.PureGauge

/-!
# The flat form of a trivialisation

A function `G` on a vector space `V` with values in the isomorphisms from `B` to `V` gives the
one-form `-dG G⁻¹`, `Manifold.flatForm`, for which the fields `G b` are parallel.  When `B` is
identified with `V`, it is the pure gauge form `g⁻¹ dg`, `Published2.GaugeTheory.pureGauge`, of the
function `g` whose values are the inverses of those of `G`.
-/

open scoped Manifold

namespace Published2.Links.Gauge

open GaugeTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The flat form of a trivialisation is the pure gauge form of the inverse function, for every
identification of the two spaces. -/
theorem flatForm_apply_eq_pureGauge (e : V ≃L[ℝ] B) {G : V → B →L[ℝ] V} {y : V}
    (hG : DifferentiableAt ℝ G y) (hy : (G y).IsInvertible) (v : V) :
    Manifold.flatForm G y v =
      pureGauge 𝓘(ℝ, V) (fun z => Ring.inverse (G z ∘L (e : V →L[ℝ] B))) y ![v] := by
  obtain ⟨f, hf⟩ := hy
  let u : (V →L[ℝ] V)ˣ := ContinuousLinearEquiv.toUnit (e.trans f)
  have hu : G y ∘L (e : V →L[ℝ] B) = u := by
    rw [← hf]
    rfl
  have hd : HasFDerivAt (fun z => G z ∘L (e : V →L[ℝ] B)) _ y :=
    hG.hasFDerivAt.clm_comp (hasFDerivAt_const (e : V →L[ℝ] B) y)
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [← hu] at hi
  have h1 : mvfderiv 𝓘(ℝ, V) (fun z => Ring.inverse (G z ∘L (e : V →L[ℝ] B))) y v =
      -(↑u⁻¹ * (fderiv ℝ G y v ∘L (e : V →L[ℝ] B)) * ↑u⁻¹) := by
    have h2 : mvfderiv 𝓘(ℝ, V) (fun z => Ring.inverse (G z ∘L (e : V →L[ℝ] B))) y =
        fderiv ℝ (fun z => Ring.inverse (G z ∘L (e : V →L[ℝ] B))) y := by
      rw [mvfderiv, mfderiv_eq_fderiv]
      rfl
    have h3 := HasFDerivAt.comp (g := Ring.inverse) y hi hd
    refine (congrArg (fun L : V →L[ℝ] V →L[ℝ] V => L v) (h2.trans h3.fderiv)).trans ?_
    ext w
    simp
  show _ = Ring.inverse (Ring.inverse (G y ∘L (e : V →L[ℝ] B))) *
    mvfderiv 𝓘(ℝ, V) (fun z => Ring.inverse (G z ∘L (e : V →L[ℝ] B))) y v
  rw [h1, hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv, mul_neg, mul_assoc,
    Units.mul_inv_cancel_left]
  ext w
  show -(fderiv ℝ G y v ((G y).inverse w)) = -(fderiv ℝ G y v (e (e.symm (f.symm w))))
  rw [e.apply_symm_apply, ← hf, ContinuousLinearMap.inverse_equiv]
  rfl

end Published2.Links.Gauge
