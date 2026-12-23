/-
Diagrams with the names of the arcs changed.
-/
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.RenamedArcs

/-!
# Renaming the arcs of a bordered diagram

If two pointed matched circles have the same pairs with different names, their surfaces are
homeomorphic by the identity of the disc, and a diagram with renamed arcs is as nice and as
admissible as the diagram and represents the same manifolds.

## Main definitions

* `FloerTheory.BorderedUniqueness.renameSurface`: the homeomorphism of the two surfaces.

## Main results

* `FloerTheory.BorderedUniqueness.isBorderedManifold_rename`,
  `FloerTheory.BorderedUniqueness.represents_renameArcs`: the same manifold is represented.
* `FloerTheory.BorderedUniqueness.isNiceBordered_renameArcs`,
  `FloerTheory.BorderedUniqueness.isAdmissible_renameArcs`: niceness and admissibility are kept.
-/

open scoped Manifold ContDiff Topology
open Set BorderedFloer BorderedFloer.Gluing BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z Z' : PointedMatchedCircle k} {σ : Equiv.Perm (Fin (2 * k))}

/-- The same pairs have the same partners. -/
theorem partner_eq_of_matching (h : ∀ q, Z'.matching q = σ (Z.matching q)) (p : Fin (4 * k)) :
    Z'.partner p = Z.partner p := by
  have hm : Z'.matching (Z.partner p) = Z'.matching p := by rw [h, h, Z.matching_partner]
  exact ((Z'.eq_or_eq_partner hm).resolve_left (Z.partner_ne p)).symm

/-- The same pairs glue the same points of the disc. -/
theorem isGlued_of_matching (h : ∀ q, Z'.matching q = σ (Z.matching q)) :
    Z'.IsGlued = Z.IsGlued := by
  funext x y
  simp only [IsGlued, partner_eq_of_matching h]

/-- The identity of the disc, between the surfaces of two circles with the same pairs. -/
def renameSurface (h : ∀ q, Z'.matching q = σ (Z.matching q)) : Z'.Surface ≃ₜ Z.Surface where
  toFun := Quot.map id fun _ _ hxy => by rwa [isGlued_of_matching h] at hxy
  invFun := Quot.map id fun _ _ hxy => by rwa [isGlued_of_matching h]
  left_inv := by rintro ⟨x⟩; rfl
  right_inv := by rintro ⟨x⟩; rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

theorem renameSurface_polar (h : ∀ q, Z'.matching q = σ (Z.matching q)) (r t : ℝ) :
    renameSurface h (Surface.polar Z' r t) = Surface.polar Z r t := by
  unfold Surface.polar
  split <;> rfl

/-- The identity of the disc carries marked discs, complements and cores to themselves. -/
theorem renameSurface_image (h : ∀ q, Z'.matching q = σ (Z.matching q)) :
    renameSurface h '' Surface.markedDisc Z' = Surface.markedDisc Z ∧
      renameSurface h '' Surface.markedComplement Z' = Surface.markedComplement Z ∧
      ∀ i, renameSurface h '' Surface.handleCore Z' i = Surface.handleCore Z (σ.symm i) := by
  refine ⟨?_, ?_, fun i => ?_⟩ <;> ext x <;> constructor
  · rintro ⟨y, ⟨r, t, hr, rfl⟩, rfl⟩
    exact ⟨r, t, hr, renameSurface_polar h r t⟩
  · rintro ⟨r, t, hr, rfl⟩
    exact ⟨_, ⟨r, t, hr, rfl⟩, renameSurface_polar h r t⟩
  · rintro ⟨y, ⟨r, t, hr, rfl⟩, rfl⟩
    exact ⟨r, t, hr, renameSurface_polar h r t⟩
  · rintro ⟨r, t, hr, rfl⟩
    exact ⟨_, ⟨r, t, hr, rfl⟩, renameSurface_polar h r t⟩
  · rintro ⟨y, ⟨q, r, hq, hr, rfl⟩, rfl⟩
    exact ⟨q, r, σ.eq_symm_apply.2 ((h q).symm.trans hq), hr, renameSurface_polar h _ _⟩
  · rintro ⟨q, r, hq, hr, rfl⟩
    exact ⟨_, ⟨q, r, (h q).trans (by rw [hq, Equiv.apply_symm_apply]), hr, rfl⟩,
      renameSurface_polar h _ _⟩

variable {H : AnalyticBorderedDiagram Z} (h : ∀ q, Z'.matching q = σ (Z.matching q))

theorem isNiceBordered_renameArcs (hn : IsNiceBordered H) : IsNiceBordered (renameArcs H h) := by
  unfold IsNiceBordered
  rw [alphaSet_renameArcs h]
  exact hn

theorem isAdmissible_renameArcs (ha : H.IsAdmissible) : (renameArcs H h).IsAdmissible := by
  unfold AnalyticBorderedDiagram.IsAdmissible AnalyticBorderedDiagram.IsPeriodicDomain
  rw [alphaSet_renameArcs h]
  exact ha

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- A manifold bordered by the surface of one circle is bordered by that of the other. -/
theorem isBorderedManifold_rename (hY : IsBorderedManifold Z o φ) :
    IsBorderedManifold Z' o (φ ∘ renameSurface h) where
  compactSpace := hY.compactSpace
  connectedSpace := hY.connectedSpace
  isEmbedding_boundary := ⟨hY.isEmbedding_boundary.1.comp (renameSurface h).isEmbedding,
    ((renameSurface h).surjective.range_comp φ).trans hY.isEmbedding_boundary.2⟩
  orientation := by
    unfold PreservesBoundaryOrientation
    dsimp only [Function.comp_apply]
    rw [renameSurface_polar h 0 0]
    simp only [renameSurface_polar]
    exact hY.orientation

/-- The renamed diagram represents the same manifold. -/
theorem represents_renameArcs (hH : H.Represents o φ) :
    (renameArcs H h).Represents o (φ ∘ renameSurface h) := by
  obtain ⟨hY, e, Hα, Hβ, turn, hH⟩ := hH
  refine ⟨isBorderedManifold_rename h hY, e, Hα, Hβ, turn, ?_⟩
  dsimp only
  rw [image_comp φ, image_comp φ, (renameSurface_image h).1, (renameSurface_image h).2.1,
    (renameSurface h).surjective.range_comp]
  simp only [Surface.markedCircle, Function.comp_apply, renameSurface_polar]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hH
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun i => ?_, h13⟩
  have hi := h12 (σ.symm i)
  rw [← (renameSurface_image h).2.2, image_image] at hi
  exact hi

end FloerTheory.BorderedUniqueness

end
