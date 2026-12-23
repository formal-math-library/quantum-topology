/-
Cobordisms of links with tame auxiliary data are cobordisms of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm
import Canon.Lemmas.FurtherProofs.SingularSigns.BaseSigns

/-!
# Cobordisms of links with tame data as orbifolds

Over a cobordism of links let the perturbations be tame.  Then the bundle data and the perturbations
are those of a four-orbifold with two cylindrical ends.

## Main results

* `SingularInstanton.CobordismData.IsOverOrbifold`: data of a cobordism over an orbifold.
* `SingularInstanton.CobordismData.exists_isOverOrbifold`: **tame data.**
-/

open scoped Manifold ContDiff Quaternion Topology
open Metric (sphere)

noncomputable section

namespace SingularInstanton.CobordismData

open FurtherProofs.Orbifold
open OrbifoldSpace (Cover)

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {N₁ N₀ : SliceDatum (𝓡 3)}

/-- The bundle data and the perturbations of a cobordism are those of a four-orbifold, with the
terms `S₁` and `S₀` of the secondary perturbations. -/
structure IsOverOrbifold (c : CobordismData S a₁ a₀)
    (W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀) (R : Gram4) (R₁ R₀ : Gram)
    (r₁ : N₁.Slice → ℍ[ℝ]) (r₀ : N₀.Slice → ℍ[ℝ]) (S₁ : SliceTerm N₁.bundle)
    (S₀ : SliceTerm N₀.bundle) : Prop where
  isStructureOf : IsStructureOf D S c.metric
  isCobordism : IsCobordism c.complement c.metric c.model R F
    fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)
  isSphere₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁
  isSphere₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀
  isReadAt₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
    (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    Γ₁.complement R₁ r₁ 0
  isReadAt₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
    (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    Γ₀.complement R₀ r₀ 1
  isTermOf₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ a₁.perturbation N₁.term
  isTermOf₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ a₀.perturbation N₀.term
  isTermOf_secondary₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ c.secondary₁ S₁
  isTermOf_secondary₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ c.secondary₀ S₀

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

/-- **Tame data** of a cobordism are data over an orbifold. -/
theorem exists_isOverOrbifold (c : CobordismData S a₁ a₀)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T) (N₁ N₀ : SliceDatum (𝓡 3)) (_ : ConnectedSpace N₁.Slice)
      (_ : ConnectedSpace N₀.Slice) (_ : CompactSpace (Cover (𝓡 3) N₁.Slice))
      (_ : CompactSpace (Cover (𝓡 3) N₀.Slice))
      (W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀) (R : Gram4) (R₁ R₀ : Gram)
      (r₁ : N₁.Slice → ℍ[ℝ]) (r₀ : N₀.Slice → ℍ[ℝ]) (S₁ : SliceTerm N₁.bundle)
      (S₀ : SliceTerm N₀.bundle), c.IsOverOrbifold W R R₁ R₀ r₁ r₀ S₁ S₀ := by
  obtain ⟨-, -, hG₁, -, -, hM₁, -⟩ := a₁.isAdmissible
  obtain ⟨-, -, hG₀, -, -, hM₀, -⟩ := a₀.isAdmissible
  obtain ⟨ζ₁, hζ₁, g₁, e₁⟩ := hG₁.exists_coneMetric
  obtain ⟨ζ₀, hζ₀, g₀, e₀⟩ := hG₀.exists_coneMetric
  obtain ⟨T₁, F₁, h₁⟩ := DoubleCover.exists_isSphere g₁ (e₁.symm ▸ hG₁) hM₁
  obtain ⟨T₀, F₀, h₀⟩ := DoubleCover.exists_isSphere g₀ (e₀.symm ▸ hG₀) hM₀
  have h₁' : IsSphere Γ₁.complement a₁.metric M₁ g₁.frameMatrix F₁ fun x => x.1 := e₁ ▸ h₁
  have h₀' : IsSphere Γ₀.complement a₀.metric M₀ g₀.frameMatrix F₀ fun x => x.1 := e₀ ▸ h₀
  obtain ⟨N₁, -, hN₁⟩ := h₁'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₁) ha₁
  obtain ⟨N₀, -, hN₀⟩ := h₀'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₀) ha₀
  obtain ⟨P₁, -, hP₁⟩ := h₁'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₁) hs₁
  obtain ⟨P₀, -, hP₀⟩ := h₀'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₀) hs₀
  obtain ⟨D, T, F, R, Z, hD, hF, hZ₁, hZ₀⟩ :=
    (c.isCobordismBetween e₁ e₀).exists_cobordism hζ₁ hζ₀ hM₁ hM₀ h₁ h₀ N₁ N₀
  obtain ⟨hk₁, hk₀⟩ := c.isReadAt hF h₁' h₀' hZ₁ hZ₀
  exact ⟨D, T, F, sliceDatum N₁, sliceDatum N₀, inferInstanceAs (ConnectedSpace (ConeSphere _)),
    inferInstanceAs (ConnectedSpace (ConeSphere _)), inferInstance, inferInstance, Z, R, _, _, _, _,
    P₁, P₀, hD, hF, h₁', h₀', hk₁, hk₀, h₁'.isTermOf hN₁, h₀'.isTermOf hN₀, h₁'.isTermOf hP₁,
    h₀'.isTermOf hP₀⟩

end SingularInstanton.CobordismData
