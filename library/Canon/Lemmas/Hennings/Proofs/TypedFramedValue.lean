/-
Kuperberg's invariant of framed 3-manifolds for integrals of any type.
-/
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Lemmas.Hennings.TypedValueInvariance
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramedClass
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.UniqueScalar

/-!
# Kuperberg's invariant for integrals of any type

The integrals of a Hopf object are morphisms to some invertible object `L`, its type. For a Hopf
algebra `L` is the unit object, for a Hopf superalgebra it may be the odd line. For every type each
framing of a closed connected oriented 3-manifold has exactly one value of Kuperberg's invariant.

## Main results

* `AdditionalLemmas.Hennings.existsUnique_isFramedValue`: every framing has exactly one value.
-/

open CategoryTheory MonoidalCategory Kuperberg FurtherProofs.KuperbergFramed
open scoped Manifold ContDiff

universe v u

namespace AdditionalLemmas.Hennings

/-- **Every framing has exactly one value**, for integrals of any type. -/
theorem existsUnique_isFramedValue {k : Type*} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (hk : Function.Bijective fun a : k => a • 𝟙 (𝟙_ C)) {H L : C} [HopfObj H]
    (P : TypedIntegrals H L) {B : Type} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [ConnectedSpace M] {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} (hF : Manifold.IsFraming o F) :
    ∃! z : k, P.IsFramedValue k o F z := by
  obtain ⟨Y, _, _, _, _, _, o', Φ, hΦ⟩ := Skein.OtherBridge.exists_euclidean_model (I := I) (M := M)
    (by simp) o
  have : ConnectedSpace Y := Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨G, hG⟩ := Manifold.exists_frame_map_diffeomorph Φ F
  have hG' := hF.map_diffeomorph Φ hΦ hG
  have hiff : ∀ z, P.IsFramedValue k o F z ↔ P.IsFramedValue k o' G z := fun z =>
    isFramedValue_iff_of_diffeomorph Φ hΦ hG (.refl hG')
  obtain ⟨z, hz⟩ := exists_isFramedValue (P := P) hk.2 hG'
  exact ⟨z, (hiff z).2 hz, fun z' hz' => isFramedValue_unique
    (X := { carrier := Y, orientation := o'.toOther }) hk.1 ((hiff z').1 hz') hz⟩

end AdditionalLemmas.Hennings
