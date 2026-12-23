/-
The quiet system of the slices of the product of the plane without two points and a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.QuietSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.EndSlab
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietParts

/-!
# The quiet system of the slices

The slices of the ends of the product of the plane without two points and a double torus are the
disjoint union of three necks of genus two.  The flat connections which are critical on all of them
are a quiet system for the slice term.

## Main results

* `FurtherProofs.PropertyP.bijective_endInclusion`: the slices of the three ends are all slices.
* `FurtherProofs.PropertyP.exists_isQuietSystem_pantsTerm`: the quiet system.
-/

open scoped ContDiff Manifold Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The slices of the three ends are all slices. -/
theorem bijective_endInclusion {R : Type*} [TopologicalSpace R] {α : Fin 2 → C(R, Circle)} :
    Bijective fun p : Σ l, (circleProductRoots α l).Cover => endInclusion α p.1 p.2 := by
  refine ⟨?_, fun z => ?_⟩
  · rintro ⟨l, y⟩ ⟨m, z⟩ h
    obtain rfl : m = l := by
      by_contra hm
      exact endInclusion_notMem_range hm y ⟨z, h.symm⟩
    exact congrArg _ (RootData.injective_coverMap (endRoots_copy α m) (Prod.mk_right_injective m) h)
  · obtain ⟨y, hy⟩ := mem_range_endInclusion.2 (rfl : ((endRoots α).proj z).index = _)
    exact ⟨⟨_, y⟩, hy⟩

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {d d' : Fin 3 → Fin 3 → Fin 2 → ℤˣ}
  {p q : (l : Fin 3) → ℝ × ℂ → (circleProductRoots α l).Cover} {κ : Fin 2 → ℝ → ℝ → ℝ}
  [MeasurableSpace (endRoots α).Cover] [BorelSpace (endRoots α).Cover]

/-- **The quiet system of the slices.** -/
theorem exists_isQuietSystem_pantsTerm (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hN : ∀ l, IsFramedNeck (𝓡 3) ((circleProductRoots α l).liftFrame (circleProductFrame n u))
      pairTwist (d l) (d' l) (p l) (q l))
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      ((endRoots α).liftFrame (endSlicesFrame n u)) univ) (hκ : IsLoopProfile κ)
    (hκ' : IsSmallProfile κ) :
    ∃ m : Fin 3 → ℕ, ∃ X : (∀ l, Fin (m l)) → Fin 3 → (endRoots α).Cover → ℍ[ℝ],
      (pantsTerm hN he hκ).IsQuietSystem X := by
  let (l : Fin 3) : MeasurableSpace (circleProductRoots α l).Cover := borel _
  have (l : Fin 3) : BorelSpace (circleProductRoots α l).Cover := ⟨rfl⟩
  have hf := fun l => RootData.isLocalFrameOn_liftFrame (a := circleProductRoots α l)
    (isLocalFrameOn_circleProductFrame hn)
  choose m _ x hx using fun l => (hN l).exists_isQuietSystem (hf l) hκ hκ'
  obtain ⟨X, hX, -⟩ := SliceTerm.exists_isQuietSystem_union (isFrameEmbedding_endInclusion α)
    bijective_endInclusion (fun l A i y => pantsTerm_toFun_endInclusion (hf l) A i y) hx
  exact ⟨m, X, hX⟩

end FurtherProofs.PropertyP
