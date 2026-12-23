/-
Morphisms of open–closed surfaces that are recognised after opening circles.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms
import Canon.Lemmas.FurtherNotions.CircleCap.Doubling
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.AnnuliUnion
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.CapEntries

/-!
# Recognising morphisms after opening a circle

Let `a` be the annulus from an interval `b` to the circle `c`, and `k` an annulus from `c` to `b`.
A morphism of `OC^d_Λ` from `W ⊗ c` is a boundary if it becomes one after composition with `a`.  It
factors through `k` at the outgoing boundaries, up to a boundary, if it does so after composition
with `a`.

## Main definitions

* `FurtherNotions.CircleCap.openedAnnuli`: the annuli at the circles of an object.

## Main results

* `FurtherNotions.CircleCap.mem_range_of_closeInterval`: boundaries.
* `FurtherNotions.CircleCap.exists_factor_openCircle`: morphisms that factor through `k`.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open CategoryTheory ChainFactorization ChainFactorization.CellList ChainDGCategory
  DGSymmetricMonoidalCategory

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ}

namespace IsOpening

variable {α β β' γ : OpenClosedBoundary L} {I : Set (Fin γ.numOpen)} {t : SurfaceChains K d γ α}
  (hT : IsOpening I fun β => glueChain K d γ α β t)

include hT

theorem entriesProj_eq (x : SurfaceChains K d α β) :
    entriesProj I (glueChain K d γ α β t x) = glueChain K d γ α β t x := by
  obtain ⟨y, hy⟩ := (hT.range_eq β).le (LinearMap.mem_range_self _ x)
  rw [← hy]
  exact (isInvariant_hasEntries _).proj_proj y

/-- A chain is a boundary if it becomes one after opening the incoming circles. -/
theorem mem_range {x : SurfaceChains K d α β}
    (h : glueChain K d γ α β t x ∈ LinearMap.range (boundaryChain K d γ β)) :
    x ∈ LinearMap.range (boundaryChain K d α β) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, hz⟩ := (hT.range_eq β).ge ⟨y, rfl⟩
  refine ⟨z, hT.injective β ?_⟩
  rw [← hT.boundary_eq, hz, boundaryChain_entriesProj, hy, hT.entriesProj_eq]

/-- A chain factors through `z`, up to a boundary, if it does so after opening the incoming
circles. -/
theorem exists_factor (hγ : γ.numClosed = 0) {z : SurfaceChains K d β β'} (hz : KeepsColours z)
    {x : SurfaceChains K d α β'} {w : SurfaceChains K d γ β} (hw : boundaryChain K d γ β w = 0)
    (h : glueChain K d γ α β' t x - glueChain K d γ β β' w z ∈
      LinearMap.range (boundaryChain K d γ β')) :
    ∃ g, boundaryChain K d α β g = 0 ∧
      x - glueChain K d α β β' g z ∈ LinearMap.range (boundaryChain K d α β') := by
  obtain ⟨g, hg⟩ := (hT.range_eq β).ge ⟨w, rfl⟩
  refine ⟨g, hT.injective β ?_, hT.mem_range ?_⟩
  · rw [← hT.boundary_eq, hg, boundaryChain_entriesProj, hw, map_zero, map_zero]
  · obtain ⟨y, hy⟩ := h
    refine ⟨entriesProj I y, ?_⟩
    rw [boundaryChain_entriesProj, hy, map_sub, map_sub, hT.entriesProj_eq,
      entriesProj_glueChain hγ hz, ← hg, glueChain_assoc]

end IsOpening

/-- A boundary type with an interval in place of each circle. -/
abbrev openedBoundary (b : L) (α : OpenClosedBoundary L) : OpenClosedBoundary L :=
  ⟨0, α.numClosed + α.numOpen, Fin.append (fun _ => b) α.src, Fin.append (fun _ => b) α.tgt⟩

variable {b : L}

theorem openedBoundary_inl {α : OpenClosedBoundary L} (k : Fin α.numClosed) :
    (openedBoundary b α).src (finSumFinEquiv (.inl k)) = b ∧
      (openedBoundary b α).tgt (finSumFinEquiv (.inl k)) = b :=
  ⟨Fin.append_left (fun _ => b) α.src k, Fin.append_left (fun _ => b) α.tgt k⟩

theorem openedBoundary_inr {α : OpenClosedBoundary L} (k : Fin α.numOpen) :
    (openedBoundary b α).src (finSumFinEquiv (.inr k)) = α.src k ∧
      (openedBoundary b α).tgt (finSumFinEquiv (.inr k)) = α.tgt k :=
  ⟨Fin.append_right (fun _ => b) α.src k, Fin.append_right (fun _ => b) α.tgt k⟩

variable (K d) in
/-- The annuli at the circles of an object. -/
def openedAnnuli (b : L) (W : OpenClosed K d L) :
    (⟨openedBoundary b W.boundary⟩ : OpenClosed K d L) ⟶ W :=
  annuli K d b finSumFinEquiv

/-- The intervals in place of the circles. -/
abbrev openedPlaces (b : L) (α : OpenClosedBoundary L) : Set (Fin (openedBoundary b α).numOpen) :=
  Set.range fun k : Fin α.numClosed => finSumFinEquiv (.inl k)

theorem isAnnuli_openedAnnuli (b : L) (W : OpenClosed K d L) :
    IsAnnuli b (openedPlaces b W.boundary) (openedAnnuli K d b W) :=
  ⟨finSumFinEquiv, openedBoundary_inl, openedBoundary_inr, rfl, rfl⟩

theorem isAnnuli_closeInterval (b : L) : IsAnnuli b Set.univ (closeInterval K d b) := by
  refine ⟨Equiv.sumEmpty (Fin 1) (Fin 0), fun _ => ⟨rfl, rfl⟩, fun k => k.elim0,
    (Set.range_eq_univ.2 fun k => ⟨k, rfl⟩).symm, ?_⟩
  exact (chainClass_map_mapSlots_of_injOn (g := (· + 1)) (isNodal_annulusCell b) fun _ _ _ _ h =>
    Nat.succ_injective h).symm

theorem closedDegZero_openedAnnuli (b : L) (W : OpenClosed K d L) :
    closedDegZero _ (openedAnnuli K d b W) :=
  ⟨(isAnnuli_openedAnnuli b W).mem, (isAnnuli_openedAnnuli b W).boundaryChain_eq_zero rfl⟩

variable {W Z : OpenClosed K d L}

theorem closedDegZero_openedAnnuli_beside (b : L) (W X : OpenClosed K d L) :
    closedDegZero _ (tensorHom (openedAnnuli K d b W) (𝟙 X)) :=
  closedDegZero_tensorHom (closedDegZero_openedAnnuli b W) ((closedDegZero _).id_mem X)

/-- Opening a circle and those of `W`. -/
theorem openedAnnuli_beside_comp
    (x : tensorObj W (⟨circleBoundary L⟩ : OpenClosed K d L) ⟶ Z) :
    tensorHom (openedAnnuli K d b W) (closeInterval K d b) ≫ x =
      tensorHom (openedAnnuli K d b W) (𝟙 _) ≫ tensorHom (𝟙 W) (closeInterval K d b) ≫ x := by
  rw [← Category.assoc, tensorHom_comp_of_left _ _ _ (closedDegZero_openedAnnuli b W).1,
    Category.comp_id, Category.id_comp]

/-- **A morphism from a circle beside others** is a boundary if it becomes one after opening the
circle. -/
theorem mem_range_of_closeInterval {x : tensorObj W (⟨circleBoundary L⟩ : OpenClosed K d L) ⟶ Z}
    (h : tensorHom (𝟙 W) (closeInterval K d b) ≫ x ∈ LinearMap.range (ChainDGCategory.d _ Z)) :
    x ∈ LinearMap.range (ChainDGCategory.d _ Z) := by
  have ha := (isAnnuli_openedAnnuli b W).union rfl rfl (isAnnuli_closeInterval b)
  refine (ha.isOpening rfl).mem_range (?_ : tensorHom _ (closeInterval K d b) ≫ x ∈
    LinearMap.range (ChainDGCategory.d _ _))
  obtain ⟨y, hy⟩ := h
  rw [openedAnnuli_beside_comp, ← hy,
    ← d_comp_of_left (closedDegZero_openedAnnuli_beside b W _)]
  exact LinearMap.mem_range_self _ _

/-- **A morphism factors through the annulus that opens a circle**, up to a boundary, if it does so
after opening an incoming circle. -/
theorem exists_factor_openCircle
    {x : tensorObj W (⟨circleBoundary L⟩ : OpenClosed K d L) ⟶ tensorObj Z ⟨capInterval b⟩}
    {w : tensorObj W (⟨capInterval b⟩ : OpenClosed K d L) ⟶ tensorObj Z ⟨circleBoundary L⟩}
    (hw : ChainDGCategory.d _ _ w = 0)
    (h : tensorHom (𝟙 W) (closeInterval K d b) ≫ x - w ≫ tensorHom (𝟙 Z) (openCircle K d b) ∈
      LinearMap.range (ChainDGCategory.d _ _)) :
    ∃ g : tensorObj W (⟨circleBoundary L⟩ : OpenClosed K d L) ⟶ tensorObj Z ⟨circleBoundary L⟩,
      ChainDGCategory.d _ _ g = 0 ∧
        x - g ≫ tensorHom (𝟙 Z) (openCircle K d b) ∈ LinearMap.range (ChainDGCategory.d _ _) := by
  have ha := (isAnnuli_openedAnnuli b W).union rfl rfl (isAnnuli_closeInterval b)
  have ht := closedDegZero_openedAnnuli_beside b W (⟨capInterval b⟩ : OpenClosed K d L)
  refine (ha.isOpening rfl).exists_factor rfl (z := tensorHom (𝟙 Z) (openCircle K d b))
    (w := tensorHom (openedAnnuli K d b W) (𝟙 _) ≫ w)
    ((keepsColours_surfaceRelabel (.refl _)).union (keepsColours_capCell b)) ?_
    (?_ : tensorHom _ (closeInterval K d b) ≫ x - _ ∈ LinearMap.range (ChainDGCategory.d _ _))
  · exact (d_comp_of_left ht w).trans (by rw [hw, Limits.comp_zero]; rfl)
  · obtain ⟨y, hy⟩ := h
    refine ⟨tensorHom (openedAnnuli K d b W) (𝟙 _) ≫ y, (d_comp_of_left ht y).trans ?_⟩
    rw [openedAnnuli_beside_comp, hy, Preadditive.comp_sub, ← Category.assoc _ w]
    rfl

end FurtherNotions.CircleCap

end
