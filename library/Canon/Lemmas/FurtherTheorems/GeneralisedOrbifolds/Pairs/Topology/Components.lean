/-
Open and closed parts of a bordism from the empty manifold.
-/
import Canon.Lemmas.Bordism.CircleMorphisms
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartUnion

/-!
# Parts of a bordism from the empty manifold

An open and closed subset of a bordism from the empty manifold and its complement are bordisms from
the empty manifold to the parts of the outgoing end, and the bordism is their disjoint union, up to
a relabelling of the end.

## Main results

* `BordismB.exists_parts`: the two parts.
-/

open Set Function TopologicalSpace CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedOrientedManifold FieldTheoryResults.RTDefect

section Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A space is the disjoint union of the two parts of a locally constant function. -/
private def partsDiffeomorph (c : LocallyConstant X (Fin 2)) :
    (fiberOpens c 0 ⊕ fiberOpens c 1) ≃ₘ^∞⟮I, I⟯ X :=
  (isLocalDiffeomorph_sum_iff (f := Sum.elim Subtype.val Subtype.val)).2
    ⟨Manifold.isLocalDiffeomorph_subtype_val _, Manifold.isLocalDiffeomorph_subtype_val _⟩
    |>.diffeomorphOfBijective (by
      constructor
      · rintro (x | x) (y | y) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · exact absurd (x.2.symm.trans ((congrArg c h).trans y.2)) zero_ne_one
        · exact absurd (y.2.symm.trans ((congrArg c h).symm.trans x.2)) zero_ne_one
        · exact congrArg Sum.inr (Subtype.ext h)
      · intro x
        by_cases h : c x = 0
        · exact ⟨Sum.inl ⟨x, h⟩, rfl⟩
        · exact ⟨Sum.inr ⟨x, Fin.eq_one_of_ne_zero _ h⟩, rfl⟩)

end Parts

variable {m : ℕ} {X : ClosedOrientedManifold m}

/-- The identification with the disjoint union of the parts keeps the orientations. -/
private theorem preserves_partsDiffeomorph (c : LocallyConstant X.carrier (Fin 2)) :
    ((manifoldPart X c 0).sum (manifoldPart X c 1)).orientation.Preserves X.orientation
      (partsDiffeomorph (I := 𝓡 m) c) :=
  (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨X.orientation.restrictOpens_preserves _, X.orientation.restrictOpens_preserves _⟩

/-- The part of a bordism from the empty manifold where a function has one value. -/
private def part (W : BordismB (empty m) X) (c : LocallyConstant W.carrier (Fin 2)) (r : Fin 2) :
    BordismB (empty m) (manifoldPart X (c.comap W.outEnd) r) :=
  have : IsEmpty (manifoldPart (empty m) (c.comap W.inEnd) r).carrier := ⟨fun x => isEmptyElim x.1⟩
  (bordismPart W c (cM := c.comap W.inEnd) (fun _ => rfl) (fun _ => rfl) r).relabelIn
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x }
    (Manifold.Orientation.preserves_of_isEmpty _ _ _)

/-- **A bordism from the empty manifold is the disjoint union of two parts**, an open and closed
subset and its complement. -/
theorem exists_parts (W : BordismB (empty m) X) {U : Set W.carrier} (hU : IsClopen U) :
    ∃ (C N : ClosedOrientedManifold m) (W₁ : BordismB (empty m) C) (W₂ : BordismB (empty m) N)
      (φ : (C.sum N).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X.carrier)
      (hφ : (C.sum N).orientation.Preserves X.orientation φ),
      Nonempty (W₁.carrier ≃ₜ U) ∧ Nonempty (W₂.carrier ≃ₜ (Uᶜ : Set W.carrier)) ∧
        (Hom.mk W : 𝟙_ (ClosedOrientedManifold m) ⟶ X) =
          (λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫
            ((Hom.mk W₁ : 𝟙_ (ClosedOrientedManifold m) ⟶ C) ⊗ₘ
              (Hom.mk W₂ : 𝟙_ (ClosedOrientedManifold m) ⟶ N)) ≫
            (Hom.ofDiffeo φ hφ : C ⊗ N ⟶ X) := by
  classical
  let c := LocallyConstant.ofIsClopen hU
  let g := partsDiffeomorph (I := 𝓡 m) (c.comap W.outEnd)
  let C := manifoldPart X (c.comap W.outEnd) 0
  let N := manifoldPart X (c.comap W.outEnd) 1
  let W₁ : BordismB (empty m) C := part W c 0
  let W₂ : BordismB (empty m) N := part W c 1
  have hg : (C.sum N).orientation.Preserves X.orientation g := preserves_partsDiffeomorph _
  refine ⟨C, N, W₁, W₂, g, hg, ⟨Homeomorph.setCongr (LocallyConstant.ofIsClopen_fiber_zero hU)⟩,
    ⟨Homeomorph.setCongr (LocallyConstant.ofIsClopen_fiber_one hU)⟩, ?_⟩
  refine Eq.trans (Hom.mk_eq_mk ?_) ((Hom.ofDiffeo_comp_mk ((W₁.sum W₂).relabelOut g hg) _
    (preserves_symm _ (preserves_emptySum _))).symm.trans (congrArg (Hom.comp _)
      (Hom.mk_comp_ofDiffeo (W₁.sum W₂) g hg).symm))
  refine Equiv.symm ⟨partsDiffeomorph c, (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨W.orientation.restrictOpens_preserves _, W.orientation.restrictOpens_preserves _⟩,
    ⟨1, one_pos, fun p => isEmptyElim (α := (empty m).carrier) p.2⟩, ⟨1, one_pos, fun p _ => ?_⟩⟩
  obtain ⟨t, y⟩ := p
  obtain ⟨z | z, rfl⟩ := g.surjective y
  · refine (congrArg (fun v => partsDiffeomorph (I := 𝓡∂ (m + 1)) c
      ((W₁.sum W₂).outCollar (t, v))) (g.symm_apply_apply _)).trans ?_
    rfl
  · refine (congrArg (fun v => partsDiffeomorph (I := 𝓡∂ (m + 1)) c
      ((W₁.sum W₂).outCollar (t, v))) (g.symm_apply_apply _)).trans ?_
    rfl

end BordismB
