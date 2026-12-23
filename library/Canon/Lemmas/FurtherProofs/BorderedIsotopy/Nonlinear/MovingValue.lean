/-
The equation of a twisted map in charts of its moving values.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.TwistedLead

/-!
# The equation of the moving values

Let `u` be a map of a source with projection `F`, and let the twist make of it the map
`x ↦ T (F x) (u x)`.  In a chart of the surface at the values of the latter its derivative is that
of `u`, together with the drift, carried by the fibre derivative of the twist.  So the value there
of the equation of a curve is carried from the value of the equation with drift in a chart at the
values of `u`.

## Main results

* `BorderedFloer.Isotopy.Twist.injective_readingFibre`: the fibre derivative.
* `BorderedFloer.Isotopy.Twist.reading_equation`: the value of the equation.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis BorderedRiemannSurface BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy.Twist

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} (T : Twist H)
  {φ ψ : OpenPartialHomeomorph H.Surface ℂ}
  (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {q : ℂ × ℂ}
  (hq : q ∈ T.readingDomain φ ψ)
include hφ hψ hq

/-- The fibre derivative of the inverse twist is a right inverse. -/
theorem readingFibre_symm (w : ℂ) :
    T.readingFibre φ ψ q (T.symm.readingFibre ψ φ (q.1, T.reading φ ψ q) w) = w := by
  set a := φ.symm q.2
  have key : ∀ b, b = T q.1 a → ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ b v : ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T q.1 a) v : ℂ) := by
    rintro b rfl v
    rfl
  have key' : ∀ y, y = q.2 → ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm y v : ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.2 v : ℂ) := by
    rintro y rfl v
    rfl
  obtain ⟨v, rfl⟩ : ∃ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T q.1 a) v : ℂ) = w :=
    ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ (T q.1 a)) w,
      (key _ (ψ.left_inv hq.2) _).symm.trans (DFunLike.congr_fun
        ((mdifferentiable_of_mem_maximalAtlas hψ).comp_symm_deriv (ψ.map_source hq.2)) w)⟩
  rw [T.symm_readingFibre_apply hφ hψ hq v]
  refine (T.readingFibre_apply hφ hψ hq _).trans ?_
  refine congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T q.1 a) w : ℂ)) ?_
  refine (congrArg (T.deriv q.1 a) ((key' _ (φ.right_inv hq.1) _).symm.trans (DFunLike.congr_fun
    ((mdifferentiable_of_mem_maximalAtlas hφ).symm_comp_deriv (φ.map_target hq.1))
      (T.derivInv q.1 a v)))).trans ?_
  exact T.deriv_derivInv q.1 a v

/-- The fibre derivative is injective. -/
theorem injective_readingFibre : Function.Injective (T.readingFibre φ ψ q) :=
  LinearMap.injective_iff_surjective (f := (T.readingFibre φ ψ q : ℂ →ₗ[ℝ] ℂ)).2
    fun w => ⟨_, T.readingFibre_symm hφ hψ hq w⟩

/-- **The value of the equation** at a map, given in a chart by its derivatives `a` and `b`, in a
chart of the moving values and in the given one. -/
theorem reading_equation (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (s : ℝ) (D S : ℂ →L[ℝ] ℂ)
    (a b : ℂ) :
    let R := T.readingFibre φ ψ q
    let B := (T.readingBase φ ψ q).comp D
    let E := (T.driftCoeff φ q).comp D
    B 1 + R a + deformedLead (chartCoeff ψ (fun _ => J s) (0, T.reading φ ψ q)) S
        (B Complex.I + R b) =
      R (a + E 1 + deformedLead (T.pullCoeff φ J (q.1, s, q.2)) S (b + E Complex.I)) := by
  intro R B E
  have hB : ∀ v, B v = R (E v) := fun v => by
    simp only [B, R, E, ContinuousLinearMap.comp_apply, T.driftCoeff_eq hφ hψ hq,
      T.readingFibre_symm hφ hψ hq]
  have hA : ∀ v, chartCoeff ψ (fun _ => J s) (0, T.reading φ ψ q) (R v) =
      R (T.pullCoeff φ J (q.1, s, q.2) v) := fun v => by
    rw [T.pullCoeff_eq hφ hψ J (q := (q.1, s, q.2)) hq]
    exact (T.readingFibre_symm hφ hψ hq _).symm
  simp only [hB, deformedLead, map_add, add_apply, smul_apply, ContinuousLinearMap.id_apply, hA,
    map_smul]
  module

end BorderedFloer.Isotopy.Twist
