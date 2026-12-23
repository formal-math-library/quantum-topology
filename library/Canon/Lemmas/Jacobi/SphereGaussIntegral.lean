/-
Configuration space integrals of Gauss's propagator on the three-sphere.
-/
import Canon.Jacobi.ConfigurationIntegral
import Canon.Lemmas.Jacobi.EdgeWedgeTranslation
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm

/-!
# The integrals of Gauss's propagator

On the three-sphere, with Gauss's propagator, the density of a graph with a vertex vanishes at
every configuration, for translations of all points together are in its kernel; so its
configuration space integral is zero.

* `Jacobi.Diagram.isIntegralOverConfigurations_of_eq_zero`: a density that vanishes has integral
  zero;
* `Jacobi.Diagram.density_sphereForm`, `Jacobi.Diagram.isConfigurationIntegral_sphereForm`.
-/

noncomputable section

namespace Jacobi.Diagram

open MeasureTheory Module Set
open scoped Manifold ContDiff

variable {m : ℕ}

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] (o : _root_.Manifold.Orientation (𝓡 3) M)

/-- a density that vanishes at every configuration integrates to zero. -/
theorem isIntegralOverConfigurations_of_eq_zero
    {F : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}
    (hF : ∀ x u, F x u = 0) : IsIntegralOverConfigurations o F 0 := by
  intro ρ _
  have hi : ∀ c y, weightedIntegrand o F (fun a b => ρ a b) c y = 0 := fun c y => by
    simp [weightedIntegrand, hF]
  refine ⟨fun c => ?_, ?_⟩
  · rw [show weightedIntegrand o F (fun a b => ρ a b) c = fun _ => (0 : ℝ) from funext (hi c)]
    exact integrableOn_zero
  · simp [hi]

end

open _root_.Manifold.PropagatorSanity (sphereForm displacement pullSolid S E)
attribute [local instance] _root_.Manifold.PropagatorWitnesses.chartedSpace
  _root_.Manifold.PropagatorWitnesses.isManifold

/-- Gauss's form only sees the difference of the velocities of the two points. -/
theorem sphereForm_add_translation (p q : S) (a b a' b' k k' : E) :
    sphereForm (p, q) ![(a + k, b + k), (a' + k', b' + k')] =
      sphereForm (p, q) ![(a, b), (a', b')] := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe x =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hd : fderiv ℝ displacement (x, z) =
          ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E :=
        (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).fderiv
      show _root_.Manifold.solidAngleForm _ (⇑(fderiv ℝ displacement (x, z)) ∘ _) =
        _root_.Manifold.solidAngleForm _ (⇑(fderiv ℝ displacement (x, z)) ∘ _)
      congr 1
      rw [hd]
      ext j : 1
      fin_cases j <;> exact add_sub_add_right_eq_sub _ _ _

/-- For Gauss's propagator of the three-sphere the density of every graph with a vertex vanishes:
translations of all the points together are in its kernel. -/
theorem density_sphereForm {m : ℕ} (D : Diagram (Fin m) Empty) (t₀ : Fin m) (x : Fin m → S)
    (u : Fin m × Fin 3 → E) : D.configurationDensity sphereForm x u = 0 :=
  D.edgeWedge_eq_zero_of_translation _ x t₀
    (fun _ _ a b a' b' k k' => sphereForm_add_translation _ _ a b a' b' k k') _

/-- On the three-sphere the integral for Gauss's propagator of every graph with a vertex
and without loops is zero. -/
theorem isConfigurationIntegral_sphereForm {m : ℕ} (D : Diagram (Fin m) Empty) (hD : D.IsLoopFree) (t₀ : Fin m) :
    D.IsConfigurationIntegral _root_.Manifold.PropagatorWitnesses.orientation sphereForm 0 :=
  ⟨⟨_, _, _, _root_.Manifold.PropagatorSanity.sphereForm_isPropagator⟩, hD,
    isIntegralOverConfigurations_of_eq_zero _ (density_sphereForm D t₀)⟩

end Jacobi.Diagram

end
