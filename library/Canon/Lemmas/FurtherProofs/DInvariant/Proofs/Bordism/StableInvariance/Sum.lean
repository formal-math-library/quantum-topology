import Canon.Bordism.Category
import Canon.Bordism.Empty
import Canon.Bordism.Ends
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Ball
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The data of an interior connected sum

## Main definitions

* `BordismB.IsSumData o S W W' i₁ i₂ j₁ j₂`: the data of
  `FurtherProofs.DInvariant.BordismB.IsInteriorSum`, with the orientation of the model space as a
  parameter. -/

open Set Function Filter Topology Metric Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open FurtherProofs.DInvariant

/-- The standard orientation of `ℝ⁴` as a vector space, indexed by its dimension. -/
def stdOrientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :=
  _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

variable {A B A' B' : ClosedOrientedManifold 3}

/-- The maps `i₁, i₂, j₁, j₂` exhibit `W'` as the sum of `W` with `S` formed in the interior. -/
structure IsSumData
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))))
    (S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
    (W W' : BordismB A B) (i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier)
    (i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier) (j₁ : W.carrier → W'.carrier)
    (j₂ : S.carrier → W'.carrier) : Prop where
  left : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i₁
  left_inj : Injective i₁
  right : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i₂
  right_inj : Injective i₂
  preserves : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Preserves
    W.orientation i₁
  reverses : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Reverses
    S.orientation i₂
  smooth₁ : IsLocalDiffeomorphOn (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ {i₁ 0}ᶜ
  injOn₁ : InjOn j₁ {i₁ 0}ᶜ
  smooth₂ : IsLocalDiffeomorphOn (𝓡∂ 4) (𝓡∂ 4) ∞ j₂ {i₂ 0}ᶜ
  injOn₂ : InjOn j₂ {i₂ 0}ᶜ
  preserves₁ : ∀ x, x ≠ i₁ 0 → W.orientation.PreservesAt W'.orientation j₁ x
  preserves₂ : ∀ y, y ≠ i₂ 0 → S.orientation.PreservesAt W'.orientation j₂ y
  cover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ
  inter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ)
  glue : ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 →
    j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))
  map_inEnd : ∀ a, j₁ (W.inEnd a) = W'.inEnd a
  map_outEnd : ∀ b, j₁ (W.outEnd b) = W'.outEnd b

variable {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
  {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {W W' : BordismB A B} {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier}
  {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier} {j₁ : W.carrier → W'.carrier}
  {j₂ : S.carrier → W'.carrier}

/-- The first map of sum data for the standard orientation is a ball. -/
theorem IsSumData.isBall (h : IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂) : W.IsBall i₁ :=
  ⟨h.left, h.left_inj, h.preserves⟩

/-- The first gluing map is injective off the centre. -/
theorem IsSumData.inj_left (h : IsSumData o S W W' i₁ i₂ j₁ j₂) {x y : W.carrier}
    (hx : x ≠ i₁ 0) (hy : y ≠ i₁ 0) (e : j₁ x = j₁ y) : x = y :=
  h.injOn₁ hx hy e

/-- The two pieces of a sum meet only in the neck. -/
theorem IsSumData.exists_of_eq (h : IsSumData o S W W' i₁ i₂ j₁ j₂) {x : W.carrier}
    {y : S.carrier} (hx : x ≠ i₁ 0) (hy : y ≠ i₂ 0) (e : j₁ x = j₂ y) :
    ∃ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 ∧ x = i₁ v ∧
      y = i₂ (EuclideanGeometry.inversion 0 1 v) := by
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ :=
    h.inter.subset (show j₁ x ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ from
      ⟨⟨x, hx, rfl⟩, ⟨y, hy, e.symm⟩⟩)
  have hxv : x = i₁ v := h.inj_left hx (fun e' => hv (h.left_inj e')) hv'.symm
  refine ⟨v, hv, hxv, h.injOn₂ hy (fun e' => ?_) ?_⟩
  · exact hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 (h.right_inj e'))
  · rw [← e, hxv, h.glue v hv]

end FurtherProofs.DInvariant.BordismB
