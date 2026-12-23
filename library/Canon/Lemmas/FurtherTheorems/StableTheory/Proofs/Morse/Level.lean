/-
Regular levels of functions on oriented manifolds, with their bicollars.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube

/-!
# Regular levels with bicollars

The zero set of a smooth function on an oriented manifold, at whose points the differential does
not vanish, is a closed oriented manifold as soon as it is compact and has no boundary points: it
has a bicollar in which the function is the first coordinate.

## Main definitions

* `FurtherTheorems.StableTheory.IsLevel o g L β η`: the level `g = 0` as a closed manifold.

## Main results

* `FurtherTheorems.StableTheory.exists_isLevel`: regular levels are closed oriented manifolds.
-/

open scoped Manifold ContDiff Topology
open Set Function Module BordismB

noncomputable section

namespace FurtherTheorems.StableTheory

variable {m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X]

/-- The closed oriented manifold `L` is the level `g = 0`, with the bicollar `β` of width `η`: there
`g` is the first coordinate, which comes first in the orientation. -/
structure IsLevel (o : Manifold.Orientation (𝓡∂ (m + 1)) X) (g : X → ℝ)
    (L : ClosedOrientedManifold m) (β : ℝ × L.carrier → X) (η : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < η
  /-- The bicollar is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p, |p.1| < η →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p
  /-- The bicollar is injective. -/
  injOn : InjOn β {p | |p.1| < η}
  /-- The bicollar preserves orientation. -/
  preservesAt : ∀ p, |p.1| < η → (Manifold.lineOrientation.prod L.orientation).PreservesAt o β p
  /-- The function is the first coordinate. -/
  apply_eq : ∀ p, |p.1| < η → g (β p) = p.1
  /-- Every point near the level lies in the bicollar. -/
  exists_eq : ∀ x, |g x| < η → ∃ p, |p.1| < η ∧ β p = x

/-- **Regular levels are closed oriented manifolds.** -/
theorem exists_isLevel [T2Space X] [SigmaCompactSpace X] (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    {g : X → ℝ} (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact {x | |g x| ≤ δ₀}) (hint : ∀ x, |g x| ≤ δ₀ → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) g x ≠ 0) :
    ∃ (L : ClosedOrientedManifold m) (β : ℝ × L.carrier → X) (η : ℝ), IsLevel o g L β η := by
  let f : Fin 1 → X → ℝ := fun _ => g
  have hreg' : Manifold.IsRegularZeroSet (𝓡∂ (m + 1)) m f := by
    refine ⟨fun _ => hg, fun x hx => hint x ?_, finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    · rw [show g x = 0 from hx 0, abs_zero]
      exact hδ₀.le
    · let D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) g x
      obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero (show D ≠ 0 from hreg x (hx 0))
      refine ⟨(w 0 / D v) • v, fun l => ?_⟩
      rw [Subsingleton.elim l 0]
      show D ((w 0 / D v) • v) = w 0
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have hsets : ∀ t : ℝ, {x | ∀ l, |f l x| ≤ t} = {x | |g x| ≤ t} := fun t => by
    ext x
    exact ⟨fun h => h 0, fun h _ => h⟩
  let _ := hreg'.chartedSpace
  have := hreg'.isManifold
  obtain ⟨η, T, hη, hηδ₀, hTs, hT0, hTd, hTi, hTim, hTg⟩ :=
    hreg'.exists_tube hδ₀ (by rw [hsets]; exact hK) fun x hx => hint x (hx 0)
  have hZc : IsCompact (Manifold.zeroSet f) :=
    hK.of_isClosed_subset hreg'.isClosed fun x hx => by
      show |g x| ≤ δ₀
      rw [show g x = 0 from hx 0, abs_zero]
      exact hδ₀.le
  have : CompactSpace (Manifold.zeroSet f) := isCompact_iff_compactSpace.1 hZc
  have : LocallyConnectedSpace (Manifold.zeroSet f) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) (Manifold.zeroSet f)
  have : IsManifold (𝓡∂ (m + 1)) 1 X := IsManifold.of_le (n := ∞) (by simp)
  -- the line as the cube of dimension one, with the orientation of the line
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation e.toDiffeomorph
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod o w₁ hη hTd
  let L : ClosedOrientedManifold m := { carrier := Manifold.zeroSet f, orientation := R }
  let Φ : (ℝ × L.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 m)⟯
      ((Fin 1 → ℝ) × L.carrier) := e.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  have hcube : ∀ p : ℝ × L.carrier, |p.1| < η → ∀ l, |(Φ p).1 l| < η := fun p hp l => hp
  have hΦo : ∀ p : ℝ × L.carrier,
      (Manifold.lineOrientation.prod R).PreservesAt (w₁.prod R) Φ p := fun p =>
    (hw₁ p.1).prodMap (Manifold.Orientation.preservesAt_id R p.2)
      ((e.toDiffeomorph.mdifferentiable (by simp)) p.1) mdifferentiableAt_id
  refine ⟨L, fun p => T (Φ p), η, hη, fun p hp => ?_, fun p hp q hq h => ?_, fun p hp => ?_,
    fun p hp => hTg (Φ p) (hcube p hp) 0, fun x hx => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X (Φ.isLocalDiffeomorph p) (hTd _ (hcube p hp))
  · have h' : Φ p = Φ q := hTi (hcube p hp) (hcube q hq) h
    exact Φ.injective h'
  · exact Manifold.Orientation.PreservesAt.comp (g := T) (f := Φ) (hR _ (hcube p hp)) (hΦo p)
      ((hTd _ (hcube p hp)).mdifferentiableAt (by simp)) ((Φ.mdifferentiable (by simp)) p)
  · obtain ⟨q, hq, rfl⟩ : x ∈ T '' {q | ∀ l, |q.1 l| < η} := hTim ▸ fun l => hx
    exact ⟨Φ.symm q, hq 0, congrArg T (Φ.apply_symm_apply q)⟩

end FurtherTheorems.StableTheory
