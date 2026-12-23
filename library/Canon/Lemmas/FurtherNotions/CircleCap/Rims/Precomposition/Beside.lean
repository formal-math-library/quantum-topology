/-
Morphisms of open surfaces that keep rims and entries beside them.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms
import Canon.Lemmas.ChainFactorization.CircleResolution.TwistEntries
import Canon.Lemmas.ChainFactorization.DerivedExtension.InducedComplex
import Canon.Lemmas.FurtherNotions.CircleCap.Renumbered
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Precomposition.Cells

/-!
# Morphisms that keep rims and entries

The morphisms of open surfaces that commute, beside strips, with the projection to the surfaces with
given rims and entries are closed under composition.  Those of surfaces that fill no gap belong to
them, and so do the entries of the twist of the complex of cyclic words.

## Main definitions

* `FurtherNotions.CircleCap.endsBeside`: the projection.
* `FurtherNotions.CircleCap.keepsEnds`: the morphisms.

## Main results

* `FurtherNotions.CircleCap.chainClass_mem_keepsEnds`: surfaces that fill no gap.
* `FurtherNotions.CircleCap.twistMat_mem_keepsEnds`: the twist.
-/

universe u

noncomputable section

namespace FurtherNotions.CircleCap

open CategoryTheory ChainFactorization ChainFactorization.CellList ChainDGCategory
  DGSymmetricMonoidalCategory ChainFactorization.DerivedExtension ChainFactorization.TheoryCalabiYau
  ChainFactorization.CircleResolution ChainFactorization.ClosedSector

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {V Y : OpenClosed K d L}
  (I : Set (Fin V.boundary.numOpen)) (J : Set (Fin Y.boundary.numOpen))

/-- The projection of the complex of morphisms from `V ⊗ X` to `Y` to the surfaces with the rims `J`
and the entries `I`. -/
def endsBeside (X : OpenClosed K d L) : (GComplex.hom (R := K) (tensorObj V X) Y).Projection :=
  endsProjection K d (α := V.boundary.union X.boundary) (β := Y.boundary) (unionMarks I ∅) J

/-- The morphisms of open surfaces that keep the rims and the entries beside them. -/
def keepsEnds (X X' : Open K d L) : Submodule K (X ⟶ X') where
  carrier := {f | ∀ x : tensorObj V X'.obj ⟶ Y,
    (endsBeside I J X.obj).proj (tensorHom (𝟙 V) f.hom ≫ x) =
      tensorHom (𝟙 V) f.hom ≫ (endsBeside I J X'.obj).proj x}
  add_mem' {f g} hf hg x := by
    have h : tensorHom (𝟙 V) (f + g).hom = tensorHom (𝟙 V) f.hom + tensorHom (𝟙 V) g.hom :=
      map_add (tensorHom (𝟙 V)) f.hom g.hom
    rw [h, Preadditive.add_comp, Preadditive.add_comp, ← hf, ← hg]
    exact map_add _ _ _
  zero_mem' x := by
    have h : tensorHom (𝟙 V) (0 : X ⟶ X').hom = 0 := map_zero (tensorHom (𝟙 V))
    rw [h, Limits.zero_comp, Limits.zero_comp]
    exact map_zero _
  smul_mem' c f hf x := by
    have h : tensorHom (𝟙 V) (c • f).hom = c • tensorHom (𝟙 V) f.hom :=
      map_smul (tensorHom (𝟙 V)) c f.hom
    rw [h, Linear.smul_comp, Linear.smul_comp, ← hf]
    exact map_smul _ _ _

variable {I J} {X X' X'' : Open K d L}

theorem id_mem_keepsEnds : 𝟙 X ∈ keepsEnds I J X X := fun x => by
  have h : tensorHom (𝟙 V) (𝟙 X : X ⟶ X).hom = 𝟙 _ := tensorHom_id V X.obj
  rw [h, Category.id_comp, Category.id_comp]

theorem comp_mem_keepsEnds {f : X ⟶ X'} {g : X' ⟶ X''} (hf : f ∈ keepsEnds I J X X')
    (hg : g ∈ keepsEnds I J X' X'') : f ≫ g ∈ keepsEnds I J X X'' := fun x => by
  have h : tensorHom (𝟙 V) (f ≫ g).hom = tensorHom (𝟙 V) f.hom ≫ tensorHom (𝟙 V) g.hom := by
    rw [tensorHom_comp_of_left _ _ _ (ChainDGCategory.id_mem V), Category.comp_id]
    rfl
  rw [h, Category.assoc, Category.assoc, hf, hg]

/-- **A surface that fills no gap** keeps the rims and the entries beside it. -/
theorem chainClass_mem_keepsEnds (hV : V.boundary.numClosed = 0)
    {l : CellList X.obj.boundary X'.obj.boundary} (hl : l.IsNodal) (h : FillsNoGap l) :
    (ObjectProperty.homMk (chainClass K d l) : X ⟶ X') ∈ keepsEnds I J X X' := fun x => by
  have hs (o) := (hasStrip_relabelling (BoundaryIso.refl V.boundary) o).disjointUnion l
  have hr := isNodal_relabelling_refl V.boundary
  have h₀ : (V.boundary.union X'.obj.boundary).numClosed = 0 := by
    rw [OpenClosedBoundary.union, hV, X'.property]
  have h₁ := (fillsNoGap_relabelling (.refl V.boundary)).disjointUnion h
  have h₂ : unionChains K d _ _ _ _ (surfaceId K d V.boundary) (chainClass K d l) =
      chainClass K d _ := unionChains_chainClass ..
  have h₃ := endsProjection_glueChain (K := K) (d := d) (J := J) (I := unionMarks I ∅)
    (I' := unionMarks I ∅) h₀ (hr.disjointUnion hl) h₁
    (by rintro _ (⟨o, ho, rfl⟩ | ⟨o, ho, -⟩); exacts [⟨_, .inl ⟨o, ho, rfl⟩, hs o⟩, ho.elim])
    (by rintro _ (⟨o, ho, rfl⟩ | ⟨o, ho, -⟩); exacts [⟨_, .inl ⟨o, ho, rfl⟩, hs o⟩, ho.elim]) x
  rw [← h₂] at h₃
  exact h₃

/-- The twist of the complex of cyclic words keeps the rims and the entries beside it. -/
theorem twistMat_mem_keepsEnds {V Y : OpenClosed K d L} (hV : V.boundary.numClosed = 0)
    (I : Set (Fin V.boundary.numOpen)) (J : Set (Fin Y.boundary.numOpen)) (U U' : ClosedWord L) :
    twistMat K d L U U' ∈ keepsEnds I J (wordObject U) (wordObject U') := by
  refine twistMat_mem_of (fun X => id_mem_keepsEnds) comp_mem_keepsEnds (fun σ => ?_)
    (fun M hM A => ?_) U U'
  · exact chainClass_mem_keepsEnds hV (isNodal_relabelling _ _ _ _ σ.boundaryIso.src_eq
      σ.boundaryIso.tgt_eq) (fillsNoGap_relabelling σ.boundaryIso)
  · exact chainClass_mem_keepsEnds hV ((Disc.mult M hM).isNodal_cellBeside A)
      (.reindex _ _ ((fillsNoGap_relabelling (.refl _)).disjointUnion (fillsNoGap_mult M hM)))

end FurtherNotions.CircleCap

end
