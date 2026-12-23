import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingGraph
import Canon.HomologyTheories.Proofs.Descent.OrderSlice
import Canon.HomologyTheories.Proofs.Sifted.DiscCover
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Monoidal.DiscPoset
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Sifted.ManifoldCover

/-!
# The open disks in a manifold are cofinal in the disks over it

The inclusions of the open disks of a manifold are arrows to it in the coherent nerve of manifolds,
and the embeddings landing in open disks model every space of embeddings of a disjoint union of
Euclidean spaces.  So the diagram of the open disks, continued by the manifold, is cofinal in the
part of the slice over the manifold on the disks.

## Main definitions and results

* `FurtherTheory.GluedHomology.discsObjs`: the open disks continued by the manifold, in the
  simplicial category of manifolds.
* `FurtherTheory.GluedHomology.discsSlice`: their chains as simplices of the slice of disks.
* `FurtherTheory.GluedHomology.isCofinal_discsSlice`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace FactorizationHomology
open CartesianMonoidalCategory (fst snd)
open SSet.coneSlice (point arrowsMap factorPart upPart homSpace)
open SSet.overVertex (fullSlice)

universe u

noncomputable section

open HomologyTheories FactorizationHomology

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n} (M : Mfld P)

/-- The open disks continued by the manifold, in the simplicial category of manifolds. -/
def discsObjs : WithTop (DiscOpens M) ⥤ Mfld.Objs P :=
  discsFunctor M

/-- The open disks among the elements of the ordered set of open disks and the manifold. -/
abbrev discsInclusion : DiscOpens M ⥤ WithTop (DiscOpens M) :=
  (WithTop.coe_mono (α := DiscOpens M)).functor

/-- An open disk is below the greatest element. -/
theorem discsInclusion_le_top (V : DiscOpens M) : (discsInclusion M).obj V ≤ ⊤ :=
  le_top

/-- Composition with the inclusion of an open disk is injective on simplices of embeddings. -/
theorem injective_sComp_discsObjs (V : DiscOpens M) (A : Mfld.Objs P)
    (L : SimplexCategoryᵒᵖ) : Function.Injective
      fun φ : (SimplicialCategory.sHom A ((discsObjs M).obj ((discsInclusion M).obj V))).obj L ↦
        CoherentNerve.sComp φ (CoherentNerve.constSimplex
          ((discsObjs M).map (homOfLE (discsInclusion_le_top M V))) L) :=
  (Mfld.embeddingArrow ((discsObjs M).map
    (homOfLE (discsInclusion_le_top M V)))).injective A L

/-- The image of the arrow of an open disk is the open disk. -/
theorem range_discsObjs_map_top (V : DiscOpens M) :
    Set.range ((discsObjs M).map (homOfLE (discsInclusion_le_top M V))).1 =
      (V.down.1 : Set M) := by
  have h := discsFunctor_map_top M (V : WithTop (DiscOpens M))
  exact (congrArg (fun g : discMfld V ⟶ M => Set.range g.1) h).trans (range_discHom V)

/-- The vertices of the open disks are vertices of disks. -/
theorem isNerveDiskVertex_discsObjs (V : DiscOpens M) (z)
    (hz : point z = (discsObjs M).obj ((discsInclusion M).obj V)) :
    Mfld.IsNerveDiskVertex z :=
  (congrArg (fun N : Mfld.Objs P => Mfld.IsDiskUnion (N : Mfld P)) hz).mpr
    (exists_homeomorph_discMfld V)

/-- The chains of open disks continued by the manifold, in the slice of disks over it. -/
def discsSlice : nerve (DiscOpens M) ⟶
    (fullSlice (objectVertex ((discsObjs M).obj ⊤)) Mfld.IsNerveDiskVertex : SSet.{u + 1}) :=
  arrowsMap (isGrowing_orderArrow (discsObjs M) ⊤ (discsInclusion M) (discsInclusion_le_top M)
      (injective_sComp_discsObjs M))
    fun t z h ↦ isNerveDiskVertex_discsObjs M (t.obj 0) z h

/-- In the slice, the chains of open disks are the diagram continued by the manifold. -/
theorem discsSlice_ι :
    discsSlice M ≫ (fullSlice _ Mfld.IsNerveDiskVertex).ι =
      orderSlim (discsObjs M) ⊤ (discsInclusion M) (discsInclusion_le_top M) :=
  arrowsMap_orderArrow (discsObjs M) ⊤ (discsInclusion M) (discsInclusion_le_top M)
    (injective_sComp_discsObjs M) (isNerveDiskVertex_discsObjs M)

/-- **The open disks of a manifold are cofinal in the disks over it.** -/
theorem isCofinal_discsSlice : SSet.IsCofinal (discsSlice M) := by
  refine SSet.coneSlice.isCofinal_arrowsMap_of_cover _ _
    (factorPart_orderArrow_mono (discsObjs M) ⊤ (discsInclusion M) (discsInclusion_le_top M)
      (injective_sComp_discsObjs M))
    (fun t ↦ objectVertex ((discsObjs M).obj ((discsInclusion M).obj (t.obj 0))))
    (fun _ ↦ rfl) (fun z ↦ Mfld.kanComplex_homSpace z (M))
    (fun t z ↦ Mfld.kanComplex_upPart z
      ((discsObjs M).map (homOfLE (discsInclusion_le_top M (t.obj 0))))) fun z hz ↦ ?_
  let D := Mfld.manifoldAt z
  refine Mfld.isWeakEquivalence_snd_upPart _
    (fun t : (CategoryTheory.nerve (DiscOpens M)) _⦋0⦌ ↦
      (discsObjs M).map (homOfLE (discsInclusion_le_top M (t.obj 0)))) z ?_
  have hr : (fun t : (CategoryTheory.nerve (DiscOpens M)) _⦋0⦌ ↦
      TopCat.singPart (embTop D M) (rangeUp D ((t.obj 0).down.1 : Set M))) = _ :=
    funext fun t ↦ congrArg (fun U : Set M ↦ TopCat.singPart (embTop D M) (rangeUp D U))
      (range_discsObjs_map_top M (t.obj 0)).symm
  refine (congrArg (fun F ↦ Canon.IsWeakEquivalence ((SSet.mappingSimplex F).ι ≫
    snd (CategoryTheory.nerve (DiscOpens M)) (TopCat.toSSet.obj (embTop D M)))) hr).mp ?_
  obtain ⟨m, ⟨e⟩⟩ := hz
  have : T2Space M := P.t2Space M.2
  exact (isWeakEquivalence_snd_rangeUp_diskUnions (W := fun V : DiscOpens M ↦ V.down.1)
        (fun _ _ ↦ Iff.rfl) (P.exists_chart M.2) e {⊤}
        (fun V ↦ V.down.2) (fun _ ↦ ⟨⊤, rfl, le_top⟩)
        (fun V hV _ ↦ ⟨⟨⟨V, hV⟩⟩, rfl⟩) fun P _ ↦ ⟨⊤, rfl, Set.subset_univ P⟩)

end FurtherTheory.GluedHomology

end
