/-
The labels of the free boundaries of surfaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Branes
import Canon.Lemmas.StatementNotions.OpenModuli.PartRetraction

/-!
# The labels of the free boundaries

The surfaces whose free boundaries have labels in a given set form a union of components of the
moduli space.  A surface that is glued from two others belongs to it exactly if both of them do, so
the projection to the chains of these surfaces respects gluing and disjoint unions.

## Main definitions

* `FurtherNotions.OpenClosedModuli.labelClasses`: the surfaces with labels in a set.
* `FurtherNotions.OpenClosedModuli.labelProj`: the projection to their chains.

## Main results

* `FurtherNotions.OpenClosedModuli.labelProj_comp`, `FurtherNotions.OpenClosedModuli.labelProj_union`
* `FurtherNotions.OpenClosedModuli.exists_relabelChain_eq`: surfaces without labels.
-/

open CategoryTheory ChainFactorization Function Set Simplicial StatementNotions.OpenModuli
open scoped Manifold

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L L' : Type u} {α α' β β' γ : OpenClosedBoundary L} {n : ℕ}

/-- The labels of the free boundaries lie in `S`. -/
def HasLabels (S : Set L) (X : OpenClosedFamily α β n) : Prop := ∀ x, X.label x ∈ S

theorem hasLabels_iff_of_isIso {S : Set L} {X Y : OpenClosedFamily α β n} {φ} (h : X.IsIso Y φ) :
    HasLabels S X ↔ HasLabels S Y := by
  let b : ExtendedSimplex n := Classical.arbitrary _
  have hφ := fun x => h.isEmbeddingFamily.mem_boundary_iff b (x := x)
  refine ⟨fun hX y => ?_, fun hY x => ?_⟩
  · obtain ⟨x, hx⟩ := h.surjective b y
    exact h.1.2.2 b ⟨x, (hφ x).1 (hx ▸ y.2)⟩ y hx ▸ hX _
  · exact h.1.2.2 b x ⟨_, (hφ x).2 x.2⟩ rfl ▸ hY _

/-- The labels of a surface that is covered by two others. -/
theorem hasLabels_iff {S : Set L} {α'' β'' : OpenClosedBoundary L} {X : OpenClosedFamily α β n}
    {Y : OpenClosedFamily α' β' n} {Z : OpenClosedFamily α'' β'' n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (hi : X.IsEmbedding Z i) (hj : Y.IsEmbedding Z j)
    (h : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b)) :
    HasLabels S Z ↔ HasLabels S X ∧ HasLabels S Y := by
  let b : ExtendedSimplex n := Classical.arbitrary _
  have hi' := fun x => hi.1.1.mem_boundary_iff b (x := x)
  have hj' := fun y => hj.1.1.mem_boundary_iff b (x := y)
  refine ⟨fun hZ => ⟨fun x => ?_, fun y => ?_⟩, fun ⟨hX, hY⟩ z => ?_⟩
  · exact hi.1.2.2 b x ⟨_, (hi' x).2 x.2⟩ rfl ▸ hZ _
  · exact hj.1.2.2 b y ⟨_, (hj' y).2 y.2⟩ rfl ▸ hZ _
  · rcases h b z with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact hi.1.2.2 b ⟨x, (hi' x).1 (hx ▸ z.2)⟩ z hx ▸ hX _
    · exact hj.1.2.2 b ⟨y, (hj' y).1 (hy ▸ z.2)⟩ z hy ▸ hY _

/-- The class is that of surfaces with labels in `S`. -/
def IsLabelClass (S : Set L) (σ : ((surfaceCategory L).hom α β).simplices _⦋n⦌) : Prop :=
  ∃ x : OrientedFamily α β n, x.cls = σ ∧ HasLabels S x.1

theorem isLabelClass_cls {S : Set L} (x : OrientedFamily α β n) :
    IsLabelClass S x.cls ↔ HasLabels S x.1 := by
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨x, rfl, h⟩⟩
  obtain ⟨φ, hφ, -⟩ := OrientedFamily.isIso_iff.1 (OrientedFamily.cls_eq_cls.1 hy)
  exact (hasLabels_iff_of_isIso hφ).1 h

/-- The surfaces with labels in `S` form a union of components. -/
def labelClasses (S : Set L) (α β : OpenClosedBoundary L) : ((surfaceCategory L).hom α β).Part where
  mem := IsLabelClass S
  mem_map_iff θ σ := by
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
    rw [OrientedFamily.map_cls, isLabelClass_cls, isLabelClass_cls]
    rfl
  mem_reverse_iff σ := by
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
    rw [OrientedFamily.reverse_cls, isLabelClass_cls, isLabelClass_cls]

variable {S : Set L}

theorem isLabelClass_comp (b : ((surfaceCategory L).hom β γ).simplices _⦋n⦌)
    (a : ((surfaceCategory L).hom α β).simplices _⦋n⦌) :
    IsLabelClass S (((surfaceCategory L).comp α β γ).toFun n b a) ↔
      IsLabelClass S b ∧ IsLabelClass S a := by
  obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective a
  obtain ⟨y, rfl⟩ := OrientedFamily.cls_surjective b
  obtain ⟨z, h⟩ := x.exists_isComposite y
  rw [OrientedFamily.comp_cls h, isLabelClass_cls, isLabelClass_cls, isLabelClass_cls]
  obtain ⟨i, j, h, -⟩ := h
  exact (hasLabels_iff h.left h.right h.mem_range).trans and_comm

theorem isLabelClass_union (a : ((surfaceCategory L).hom α α').simplices _⦋n⦌)
    (b : ((surfaceCategory L).hom β β').simplices _⦋n⦌) :
    IsLabelClass S (((surfaceCategory L).union α α' β β').toFun n a b) ↔
      IsLabelClass S a ∧ IsLabelClass S b := by
  obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective a
  obtain ⟨y, rfl⟩ := OrientedFamily.cls_surjective b
  obtain ⟨z, h⟩ := x.exists_isUnion y
  rw [OrientedFamily.union_cls h, isLabelClass_cls, isLabelClass_cls, isLabelClass_cls]
  obtain ⟨i, j, h, -⟩ := h
  exact hasLabels_iff h.left h.right h.mem_range

section Projection

variable {K : Type u} [CommRing K] {d : ℤ}

variable (S) in
/-- The projection to the chains of the surfaces with labels in `S`. -/
def labelProj : SurfaceChains (det K d α β) →ₗ[K] SurfaceChains (det K d α β) :=
  (classEquiv K d α β).symm.toLinearMap ∘ₗ (labelClasses S α β).proj K d ∘ₗ
    (classEquiv K d α β).toLinearMap

theorem classEquiv_labelProj (x : SurfaceChains (det K d α β)) :
    classEquiv K d α β (labelProj S x) = (labelClasses S α β).proj K d (classEquiv K d α β x) :=
  (classEquiv K d α β).apply_symm_apply _

theorem labelProj_mem {m : ℤ} {x : SurfaceChains (det K d α β)}
    (hx : x ∈ SurfaceChains.ofDegree _ m) : labelProj S x ∈ SurfaceChains.ofDegree _ m := by
  rw [mem_ofDegree_iff, classEquiv_labelProj]
  exact (labelClasses S α β).proj_mem (mem_ofDegree_iff.1 hx)

theorem boundary_labelProj (x : SurfaceChains (det K d α β)) :
    SurfaceChains.boundary (det K d α β) (labelProj S x) =
      labelProj S (SurfaceChains.boundary _ x) :=
  (classEquiv K d α β).injective (by
    rw [classEquiv_boundary, classEquiv_labelProj, classEquiv_labelProj, classEquiv_boundary,
      OrientedSimplicialSet.Part.boundary_proj])

/-- **The projection respects gluing.** -/
theorem labelProj_comp (y : SurfaceChains (det K d β γ)) (x : SurfaceChains (det K d α β)) :
    labelProj S (comp K d α β γ y x) = comp K d α β γ (labelProj S y) (labelProj S x) :=
  (classEquiv K d α γ).injective (by
    rw [classEquiv_labelProj, classEquiv_comp, classEquiv_comp, classEquiv_labelProj,
      classEquiv_labelProj]
    exact OrientedSimplicialSet.Part.proj_cross_of_iff (A := labelClasses S β γ)
      (B := labelClasses S α β) (C := labelClasses S α γ) _ isLabelClass_comp _ _)

/-- **The projection respects disjoint unions.** -/
theorem labelProj_union (x : SurfaceChains (det K d α α')) (y : SurfaceChains (det K d β β')) :
    labelProj S (union K d α α' β β' x y) =
      union K d α α' β β' (labelProj S x) (labelProj S y) :=
  (classEquiv K d _ _).injective (by
    rw [classEquiv_labelProj, classEquiv_union, classEquiv_union, classEquiv_labelProj,
      classEquiv_labelProj]
    exact OrientedSimplicialSet.Part.proj_cross_of_iff (A := labelClasses S α α')
      (B := labelClasses S β β') (C := labelClasses S (α.union β) (α'.union β')) _
        isLabelClass_union _ _)

theorem labelProj_labelProj (T : Set L) (x : SurfaceChains (det K d α β)) :
    labelProj S (labelProj T x) = labelProj (S ∩ T) x := by
  have h {n : ℕ} (σ : ((surfaceCategory L).hom α β).simplices _⦋n⦌) :
      (labelClasses (S ∩ T) α β).mem σ ↔
        (labelClasses S α β).mem σ ∧ (labelClasses T α β).mem σ := by
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
    exact (isLabelClass_cls x).trans (forall_and.trans
      (and_congr (isLabelClass_cls x).symm (isLabelClass_cls x).symm))
  refine (classEquiv K d α β).injective ?_
  rw [classEquiv_labelProj, classEquiv_labelProj, classEquiv_labelProj]
  refine LinearMap.congr_fun (f := (labelClasses S α β).proj K d ∘ₗ (labelClasses T α β).proj K d)
    (OrientedSimplicialSet.chains_ext fun σ => ?_) _
  rw [LinearMap.comp_apply]
  by_cases hT : (labelClasses T α β).mem σ
  · rw [OrientedSimplicialSet.Part.proj_chain hT]
    by_cases hS : (labelClasses S α β).mem σ
    · rw [OrientedSimplicialSet.Part.proj_chain hS,
        OrientedSimplicialSet.Part.proj_chain ((h σ).2 ⟨hS, hT⟩)]
    · rw [OrientedSimplicialSet.Part.proj_chain_of_not hS,
        OrientedSimplicialSet.Part.proj_chain_of_not fun hσ => hS ((h σ).1 hσ).1]
  · rw [OrientedSimplicialSet.Part.proj_chain_of_not hT, map_zero,
      OrientedSimplicialSet.Part.proj_chain_of_not fun hσ => hT ((h σ).1 hσ).2]

/-- Surfaces with labels in `S`. -/
theorem labelProj_chain (x : OrientedFamily α β n) (hx : HasLabels S x.1) :
    labelProj S ((classEquiv K d α β).symm (OrientedSimplicialSet.chain K d x.cls)) =
      (classEquiv K d α β).symm (OrientedSimplicialSet.chain K d x.cls) :=
  (classEquiv K d α β).injective (by
    rw [classEquiv_labelProj, LinearEquiv.apply_symm_apply]
    exact OrientedSimplicialSet.Part.proj_chain ((isLabelClass_cls x).2 hx))

end Projection

section NoLabels

variable [IsEmpty L] {f : L → L'} {s t : Fin α.numOpen → L'} {s' t' : Fin β.numOpen → L'}
  (h : AreImages f α s t) (h' : AreImages f β s' t')

/-- A family of surfaces without free boundaries has no labels. -/
def unlabel (Y : OpenClosedFamily (withBranes α s t) (withBranes β s' t') n)
    (hY : HasLabels ∅ Y) : OpenClosedFamily α β n :=
  have : IsEmpty ((𝓡∂ 2).boundary Y.carrier) := ⟨hY⟩
  { Y with
    label := isEmptyElim
    isLocallyConstant_label := .of_discrete _
    label_incoming := fun _ _ _ x => isEmptyElim x
    label_outgoing := fun _ _ _ x => isEmptyElim x }

/-- Surfaces without labels are the surfaces with labels that have no free boundaries. -/
theorem isImage_labelClasses :
    (labelClasses ∅ (withBranes α s t) (withBranes β s' t')).IsImage (relabelHom h h') := by
  refine ⟨fun n a b hab => ?_, fun {n} σ => ⟨?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective a
    obtain ⟨y, rfl⟩ := OrientedFamily.cls_surjective b
    have hxy := OrientedFamily.cls_eq_cls.1
      ((relabelClass_cls h h' x).symm.trans (hab.trans (relabelClass_cls h h' y)))
    obtain ⟨φ, hφ, ho⟩ := OrientedFamily.isIso_iff.1 hxy
    exact OrientedFamily.cls_eq_cls.2 (OrientedFamily.isIso_iff.2 ⟨φ, ⟨⟨hφ.1.1, hφ.1.2.1,
      fun _ x => isEmptyElim (OpenClosedFamily.label _ x)⟩, hφ.2, hφ.3, hφ.4, hφ.5⟩, ho⟩)
  · rintro ⟨y, rfl, hy⟩
    refine ⟨OrientedFamily.cls ⟨unlabel y.1 hy, y.2⟩, (relabelClass_cls h h' _).trans
      (OrientedFamily.cls_eq_cls.2 (OrientedFamily.isIso_iff.2 ⟨fun _ p => p, ?_,
        PairOrientation.isPullback_of_eq_id (fun _ => rfl) _⟩))⟩
    have hr := OpenClosedFamily.IsIso.refl y.1
    exact ⟨⟨hr.1.1, hr.1.2.1, fun _ x => (hy x).elim⟩, hr.2, hr.3, hr.4, hr.5⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective a
    exact ⟨_, (relabelClass_cls h h' x).symm, fun y => isEmptyElim (x.1.label y)⟩

variable {K : Type u} [CommRing K] {d : ℤ}

theorem relabelChain_injective :
    Injective (relabelChain h h' : SurfaceChains (det K d α β) →ₗ[K] _) :=
  fun x y hxy => (classEquiv K d _ _).injective ((isImage_labelClasses h h').mapChains_injective (by
    rw [← classEquiv_relabelChain, ← classEquiv_relabelChain, hxy]))

/-- **The chains of surfaces without free boundaries** are those of surfaces without labels. -/
theorem exists_relabelChain_eq
    (y : SurfaceChains (det K d (withBranes α s t) (withBranes β s' t'))) :
    ∃ x : SurfaceChains (det K d α β), relabelChain h h' x = labelProj ∅ y :=
  ⟨(classEquiv K d _ _).symm ((isImage_labelClasses h h').retraction K d (classEquiv K d _ _ y)),
    (classEquiv K d _ _).injective (by
      rw [classEquiv_relabelChain, LinearEquiv.apply_symm_apply, classEquiv_labelProj,
        (isImage_labelClasses h h').mapChains_retraction])⟩

theorem labelProj_relabelChain (x : SurfaceChains (det K d α β)) :
    labelProj ∅ (relabelChain h h' x) = relabelChain h h' x :=
  (classEquiv K d _ _).injective (by
    rw [classEquiv_labelProj, classEquiv_relabelChain,
      ← (isImage_labelClasses h h').mapChains_retraction,
      (isImage_labelClasses h h').retraction_mapChains])

end NoLabels

end FurtherNotions.OpenClosedModuli

end
