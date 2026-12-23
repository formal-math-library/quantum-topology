/-
Values of the 3-sphere by Kuperberg's rule with another exponent of the antipode.
-/
import Canon.Lemmas.Kuperberg.ObjectCode
import Canon.Lemmas.Kuperberg.PresentedPair
import Canon.Lemmas.Kuperberg.PresentedSphereMean
import Canon.Lemmas.FurtherProofs.KuperbergExponent.ShiftedRule

/-!
# The 3-sphere and the exponent of the antipode

## Main results

* `FurtherProofs.KuperbergExponent.isShiftedValue_of_crossing`: the value of a diagram with one
  crossing.
* `FurtherProofs.KuperbergExponent.isShiftedValue_quatFrame`: the diagram of genus zero gives the
  3-sphere the value `1` for every exponent.
-/

open CategoryTheory MonoidalCategory Hopf Kuperberg
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergExponent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] {P : Integrals H} {k : Type*} [Field k] [Linear k C]
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- A diagram with one lower circle, one upper circle and one crossing: the value is the scalar of
the cointegral, the map of the crossing and the integral. -/
theorem isShiftedValue_of_crossing [CompactSpace M] [BoundarylessManifold I M] {H₁ H₂ : Set M}
    {α β : Fin 1 → Circle → M} {θ θ' : ℝ} {n t : Fin 1 → ℤ} {z : k}
    (hF : Manifold.FramingHomotopic o F F')
    (hP : Integrals.IsFramedValue.IsPresented o F' H₁ H₂ α β)
    (hc : IsFramedHeegaardCode o F' H₁ H₂ α β (fun _ => (θ, [0])) (fun _ => (θ', [0])) n t)
    (el mu : ℤ) (hel : (el : ℝ) - 1 / 2 = θ) (hmu : (mu : ℝ) - 1 / 2 = -θ') (m : ℤ) (r r' : Bool)
    (hz : z • 𝟙 (𝟙_ C) =
      P.twistedCointegral el ≫ P.crossing (n 0 + m) (t 0) ≫ P.twistedIntegral mu) :
    IsShiftedValue P k m r r' o F z := by
  obtain ⟨G, hG⟩ := isPresentedFraming_iff.2 ⟨⟨1, _, _, _, _, hc⟩, hP⟩
  refine ⟨F', G, 1, H₁, H₂, α, β, hF, hG, inferInstance, inferInstance, 1, _, _, n, t, fun _ => el,
    fun _ => mu, hc, fun _ => hel, fun _ => hmu, hz.trans ?_⟩
  exact (P.contraction_ofFn_crossing (fun _ => el) (fun _ => mu) _ _ 0 (by simp) (by simp)
    (fun x => n x + m) t).symm

/-- By the rule with any exponent the 3-sphere with the quaternion framing has the value `1`: its
diagram of genus zero has no circles. -/
theorem isShiftedValue_quatFrame (m : ℤ) (r r' : Bool) :
    IsShiftedValue P k m r r' (Manifold.sphereOrientation 3) Manifold.quatFrame 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hcode := isFramedHeegaardCode_sphere Fin.elim0 Fin.elim0 (X := Fin 0) Fin.elim0 Fin.elim0
    Fin.elim0 Fin.elim0
  obtain ⟨G, hG⟩ := IsPresentedFraming.exists_quatFrame Fin.elim0 Fin.elim0
  exact ⟨_, G, 0, _, _, _, _, .refl Manifold.isFraming_quatFrame, hG, inferInstance, inferInstance,
    0, _, _, _, _, Fin.elim0, Fin.elim0, hcode, fun i => i.elim0, fun j => j.elim0,
    (one_smul k _).trans (P.contraction_nil_nil _ _).symm⟩

end FurtherProofs.KuperbergExponent
