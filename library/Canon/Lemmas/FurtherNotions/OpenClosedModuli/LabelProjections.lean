/-
Projections of the categories of surfaces to the surfaces with given labels.
-/
import Canon.ChainFactorization.ChangeOfBranes
import Canon.Lemmas.CategoryTheory.Twisted.MorphismProjections
import Canon.Lemmas.ChainFactorization.ChangeOfBranes.NoBranes
import Canon.Lemmas.FurtherNotions.CircleCap.FreeBranes
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.FreeBoundary

/-!
# Surfaces with given labels

The chains of the surfaces whose free boundaries have labels in a given set, as projections of the
cellular category and of the category of chains on moduli spaces.  Without free boundaries they are
the chains of the categories without D-branes.

## Main definitions

* `ChainFactorization.OpenClosed.branesProjection`
* `FurtherNotions.OpenClosedModuli.OpenClosedChains.labelProjection`

## Main results

* `ChainFactorization.OpenClosed.isImage_mapBranes`,
  `FurtherNotions.OpenClosedModuli.OpenClosedChains.isImage_mapBranes`
-/

open CategoryTheory ChainFactorization StatementNotions.OpenModuli
open scoped Manifold

universe u

noncomputable section

namespace ChainFactorization.OpenClosed

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) {L : Type u} (S : Set L)

/-- The projection to the cells whose free boundaries have branes in `S`. -/
def branesProjection : MorphismProjection K (OpenClosed K d L) where
  app X Y := branesProj (α := X.boundary) (β := Y.boundary) K d S
  app_mem hf := (isCellKind_branes S).proj_mem hf
  d_app f := boundaryChain_branesProj f
  app_app f := (isCellKind_branes S).proj_proj f
  app_comp f g := (glueChain_branesProj f g).symm
  app_tensorHom f g := (unionChains_branesProj f g).symm

variable {K d}

/-- Without D-branes there are no free boundaries. -/
theorem isImage_mapBranes [IsEmpty L] {L' : Type u} (f : L → L') :
    (branesProjection K d (∅ : Set L')).IsImage (mapBranes f) where
  injective h := mapChains_injective f h
  app_map x := by
    obtain ⟨r, h, h'⟩ := exists_leftInverse_mapChains (K := K) (d := d) f
    exact (h' _).symm.trans (congrArg _ (h x))
  app_μ X Y := FurtherNotions.CircleCap.branesProj_surfaceRelabel _ (by
    rintro _ (⟨i, -⟩ | ⟨i, -⟩) <;> exact isEmptyElim ((X.boundary.union Y.boundary).src i))
  exists_map_eq x := exists_mapChains_eq f x

end ChainFactorization.OpenClosed

namespace FurtherNotions.OpenClosedModuli

variable {K : Type u} [CommRing K] {d : ℤ} {L : Type u} {S : Set L} {α β : OpenClosedBoundary L}

theorem hasLabels_of_isThin {n : ℕ} {e : BoundaryIso α β} {X : OpenClosedFamily α β n}
    (h : StatementNotions.OpenModuli.OpenClosedFamily.IsThin e X) (hα : α.branes ⊆ S) :
    HasLabels S X := fun x => by
  let b : ExtendedSimplex n := Classical.arbitrary _
  obtain ⟨⟨k | k, z⟩, hz⟩ := h.exists_eq b x.1
  · have hz' := ((X.isCollar_incoming (.inl k)).1.mem_boundary_iff b (x := z)).1
      ((congrArg (· ∈ (𝓡∂ 2).boundary X.carrier) hz).mpr x.2)
    exact (isEmpty_boundary_collar k).elim ⟨z, hz'⟩
  · rw [X.label_incoming k b z x hz.symm]
    split_ifs
    exacts [hα (.inl ⟨k, rfl⟩), hα (.inr ⟨k, rfl⟩)]

/-- The labels of the thinnest strips are those of the intervals. -/
theorem labelProj_thin (e : BoundaryIso α β) (hα : α.branes ⊆ S) :
    labelProj S (thin K d e) = thin K d e := by
  obtain ⟨x, hx⟩ := OrientedFamily.exists_isThin 0 e
  have h : (classEquiv K d α β).symm (OrientedSimplicialSet.chain K d x.cls) = thin K d e :=
    (LinearEquiv.symm_apply_eq _).2 (by
      rw [classEquiv_thin, ← OrientedFamily.strip_eq hx, OrientedCategory.stripChain])
  rw [← h, labelProj_chain x (hasLabels_of_isThin hx.1 hα)]

namespace OpenClosedChains

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) {L : Type u} (S : Set L)

/-- The projection to the chains of surfaces whose free boundaries have labels in `S`. -/
def labelProjection : MorphismProjection K (OpenClosedChains K d L) where
  app X Y := labelProj (α := X.boundary) (β := Y.boundary) S
  app_mem hf := labelProj_mem hf
  d_app f := boundary_labelProj f
  app_app f := (labelProj_labelProj S f).trans
    (congrArg (fun T => labelProj T f) (Set.inter_self S))
  app_comp f g := labelProj_comp g f
  app_tensorHom f g := labelProj_union f g

variable {K d S}

theorem labelProjection_thinIso {X Y : OpenClosedChains K d L}
    (e : BoundaryIso X.boundary Y.boundary) (hX : X.boundary.branes ⊆ S) :
    (labelProjection K d S).app X Y (thinIso e).hom = (thinIso e).hom :=
  labelProj_thin e hX

/-- Without D-branes there are no free boundaries. -/
theorem isImage_mapBranes [IsEmpty L] {L' : Type u} (f : L → L') :
    (labelProjection K d (∅ : Set L')).IsImage (mapBranesMonoidal f) where
  injective h := relabelChain_injective areImages_comp areImages_comp h
  app_map x := labelProj_relabelChain areImages_comp areImages_comp x
  app_μ X Y := labelProjection_thinIso _ (by
    rintro _ (⟨i, -⟩ | ⟨i, -⟩) <;> exact isEmptyElim ((X.boundary.union Y.boundary).src i))
  exists_map_eq x := exists_relabelChain_eq areImages_comp areImages_comp x

end OpenClosedChains

end FurtherNotions.OpenClosedModuli

end
