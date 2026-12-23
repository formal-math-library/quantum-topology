import Canon.Bridge.Proofs.FactorizationHomology.Finality.SurfaceCover
import Canon.HomologyTheories.Proofs.Sifted.EmbeddingSpace
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Sifted.ManifoldSlices
import Canon.Lemmas.InfinityCat.CoherentQuasicategory

/-!
# The diagonal property of the disks over a manifold from a cover

If a family of manifolds of a class embedded in one of them, with images growing along the
edges of its index, models the spaces of embeddings of disjoint unions of copies of `ℝ^n`, and
the products of two of them, by the embeddings landing in the images, and the disks over each
member have the diagonal property, so have the disks over the manifold.

## Main definitions

* `FurtherTheory.GluedHomology.Mfld.diskProj`

## Main results

* `FurtherTheory.GluedHomology.Mfld.isDiagonalEquivalence_diskProj_of_embeddings`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace HomotopicalAlgebra
open HomologyTheories (embTop rangeUp)
open CartesianMonoidalCategory (fst snd)
open SSet.coneSlice (Arrow point factorPart homSpace upPart toPart)
open InfinityCat.OperadicNerve (Objects)
open SSet.modelCategoryQuillen

universe u

noncomputable section

namespace FurtherTheory.GluedHomology.Mfld

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- The disks over a manifold, projected to the disks. -/
abbrev diskProj (M : Mfld P) :=
  toPart (SSet.overVertex.fullSlice (nerveVertex M) IsNerveDiskVertex) le_rfl

/-- The space of maps to a manifold as the singular simplicial set of the embeddings. -/
def homSpaceIso (z : (SimplicialNerve (Objs P)) _⦋0⦌) (M : Mfld P) :
    homSpace z (nerveVertex M) ≅ TopCat.toSSet.obj (embTop (manifoldAt z) M) where
  hom :=
    { app := fun L => ↾fun σ => (TopCat.toSSetObjEquiv (embTop (manifoldAt z) M) L).symm
        ⟨fun t => ULift.up (Objects.simplexMap σ.down t),
          continuous_uliftUp.comp (Objects.simplexMap σ.down).continuous⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun L => ↾fun τ => ULift.up ((TopCat.toSSetObjEquiv
        (TopCat.of (point (C := Objs P) z ⟶ toObjs M)) L).symm
          ⟨fun t => (TopCat.toSSetObjEquiv (embTop (manifoldAt z) M) L τ t).down,
            continuous_uliftDown.comp (TopCat.toSSetObjEquiv _ L τ).continuous⟩)
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The embeddings landing in the image of an embedding are the maps factoring through it. -/
theorem preimage_homSpaceIso (z : (SimplicialNerve (Objs P)) _⦋0⦌) {N M : Mfld P}
    (g : N ⟶ M) :
    (TopCat.singPart (embTop (manifoldAt z) M) (rangeUp (manifoldAt z) (Set.range g.1))).preimage
        (homSpaceIso z M).hom =
      upPart.{u + 1} (factorPart (embeddingArrow g) (point z)) := by
  rw [← rangePart_eq_factorPart g rfl]
  rfl

/-- The space of maps to a manifold is a Kan complex. -/
theorem kanComplex_homSpace (z : (SimplicialNerve (Objs P)) _⦋0⦌) (M : Mfld P) :
    SSet.KanComplex (homSpace z (nerveVertex M)) :=
  isFibrant_of_fibration (homSpaceIso z M).hom

/-- The maps factoring through an embedding form a Kan complex. -/
theorem kanComplex_upPart (z : (SimplicialNerve (Objs P)) _⦋0⦌) {N M : Mfld P}
    (g : N ⟶ M) :
    SSet.KanComplex (upPart.{u + 1} (factorPart (embeddingArrow g) (point z)) :
      SSet.{u + 1}) := by
  rw [← preimage_homSpaceIso z g]
  let A := TopCat.singPart (embTop (manifoldAt z) M) (rangeUp (manifoldAt z) (Set.range g.1))
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  exact ((fibrations SSet.{u + 1}).arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk
    (SSet.preimageSubcomplexIso (homSpaceIso z M) A).symm (Iso.refl _)
      (Limits.terminal.hom_ext _ _))).1 (mem_fibrations (Limits.terminal.from (A : SSet.{u + 1})))

/-- Where the embeddings landing in the images of a family of embeddings model all embeddings, so
do the maps factoring through their arrows. -/
theorem isWeakEquivalence_snd_upPart {M : Mfld P} {T : SSet.{u + 1}}
    (N : T _⦋0⦌ → Mfld P) (g : ∀ t, N t ⟶ M)
    (z : (SimplicialNerve (Objs P)) _⦋0⦌)
    (h : Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t =>
        TopCat.singPart (embTop (manifoldAt z) M) (rangeUp (manifoldAt z) (Set.range (g t).1))).ι ≫
      snd T (TopCat.toSSet.obj (embTop (manifoldAt z) M)))) :
    Canon.IsWeakEquivalence ((SSet.mappingSimplex fun t =>
        upPart.{u + 1} (factorPart (embeddingArrow (g t)) (point z))).ι ≫
      snd T (homSpace z (nerveVertex M))) :=
  (congrArg (fun F : T _⦋0⦌ → (homSpace z (nerveVertex M)).Subcomplex =>
      Canon.IsWeakEquivalence ((SSet.mappingSimplex F).ι ≫ snd T _))
    (funext fun t => preimage_homSpaceIso z (g t))).mp
      ((SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff _ (homSpaceIso z M)).2 h)

/-- The disks over a manifold have the diagonal property if those over the sources of a family of
embeddings with monotone images have it, and the embeddings landing in the images model all
embeddings of disjoint unions of copies of `ℝ^n` and all pairs of them. -/
theorem isDiagonalEquivalence_diskProj_of_embeddings {M : Mfld P} {T : SSet.{u + 1}}
    (N : T _⦋0⦌ → Mfld P) (g : ∀ t, N t ⟶ M)
    (hmono : ∀ e : T _⦋1⦌, Set.range (g (T.δ 1 e)).1 ⊆ Set.range (g (T.δ 0 e)).1)
    (hD : ∀ t, SSet.IsDiagonalEquivalence (diskProj (N t)))
    (h₁ : ∀ D : Mfld P, IsDiskUnion D → Canon.IsWeakEquivalence
      ((SSet.mappingSimplex fun t =>
          TopCat.singPart (embTop D M) (rangeUp D (Set.range (g t).1))).ι ≫
        snd T (TopCat.toSSet.obj (embTop D M))))
    (h₂ : ∀ D D' : Mfld P, IsDiskUnion D → IsDiskUnion D' →
      Canon.IsWeakEquivalence ((SSet.mappingSimplex (SSet.pairFamily
        (fun t => TopCat.singPart (embTop D M) (rangeUp D (Set.range (g t).1)))
        fun t => TopCat.singPart (embTop D' M) (rangeUp D' (Set.range (g t).1)))).ι ≫
          snd T (TopCat.toSSet.obj (embTop D M) ⊗ TopCat.toSSet.obj (embTop D' M)))) :
    SSet.IsDiagonalEquivalence (diskProj M) := by
  refine SSet.coneSlice.isDiagonalEquivalence_of_arrows
    (fun t => embeddingArrow (g t)) (fun e A => ?_)
    (fun t => nerveVertex (N t)) (fun _ => rfl) hD
    (fun z => kanComplex_homSpace z M) (fun t z => kanComplex_upPart z (g t))
    (fun z hz => ?_) fun z z' hz hz' => ?_
  · exact ((congrFun (rangePart_eq_factorPart (g (T.δ 1 e)) rfl) A).ge.trans
      (rangePart_mono (hmono e) A)).trans
        (congrFun (rangePart_eq_factorPart (g (T.δ 0 e)) rfl) A).le
  · exact isWeakEquivalence_snd_upPart N g z (h₁ _ hz)
  · have he := funext fun t => preimage_homSpaceIso z (g t)
    have he' := funext fun t => preimage_homSpaceIso z' (g t)
    exact (congrArg₂ (fun (F : T _⦋0⦌ → (homSpace z (nerveVertex M)).Subcomplex)
        (F' : T _⦋0⦌ → (homSpace z' (nerveVertex M)).Subcomplex) =>
      Canon.IsWeakEquivalence ((SSet.mappingSimplex (SSet.pairFamily F F')).ι ≫ snd T _))
      he he').mp
        ((SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff
          (SSet.pairFamily (fun t => TopCat.singPart (embTop (manifoldAt z) M)
              (rangeUp (manifoldAt z) (Set.range (g t).1)))
            fun t => TopCat.singPart (embTop (manifoldAt z') M)
              (rangeUp (manifoldAt z') (Set.range (g t).1)))
          (MonoidalCategory.tensorIso (homSpaceIso z M) (homSpaceIso z' M))).2 (h₂ _ _ hz hz'))

end FurtherTheory.GluedHomology.Mfld
