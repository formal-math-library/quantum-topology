import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.LabelledPoint

/-!
# The Grassmannian as a torsor over the local Hecke stack

A point `(x, E₁, E₂, β)` of the local Hecke stack with a trivialisation `s` of `E₁` is the point
`(x, E₂, β(s))` of the Grassmannian.  A point of the gerbe over the Grassmannian is one of these:
its chain gives the point of the local Hecke stack and its frame the trivialisation.

## Main definitions and results

* `LanglandsStatement.LocalHeckePoint.framed`: the point `(x, E₂, β(s))`;
* `LanglandsStatement.RootedGrassmannianPoint.toGrassmannianPoint_eq_framed`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement

open FactorisationOperation

section Span

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {D₀ D₁ D Y U : Over B} {d₀ : D ⟶ D₀}
  {d₁ : D ⟶ D₁} {T₀ : SchemeTorsor G D₀} {T₁ : SchemeTorsor G D₁} {T : SchemeTorsor G D}

/-- A section of the first torsor of a span, moved to the second. -/
@[reducible] def movedSection (r₀ : SchemeTorsor.MapOver d₀ T T₀)
    (r₁ : SchemeTorsor.MapOver d₁ T T₁) (s : D₀ ⟶ T₀.tot) (hs : s ≫ T₀.proj = 𝟙 _) :
    TrivialisedTorsor G d₁ where
  torsor := T₁
  triv := r₀.isPullback.lift (d₀ ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id,
    Category.id_comp]) ≫ r₁.hom
  triv_proj := by rw [Category.assoc, r₁.isPullback.w, IsPullback.lift_snd_assoc, Category.id_comp]

/-- Moving a section commutes with inverse images. -/
theorem movedSection_pullback (r₀ : SchemeTorsor.MapOver d₀ T T₀)
    (r₁ : SchemeTorsor.MapOver d₁ T T₁) {F : D₀ ⟶ T₀.tot} (hF : F ≫ T₀.proj = 𝟙 _) {j : U ⟶ Y}
    {f₀ : Y ⟶ D₀} {f₁ : Y ⟶ D₁} {g : U ⟶ D} (w₀ : j ≫ f₀ = g ≫ d₀) (w₁ : j ≫ f₁ = g ≫ d₁)
    (s : Y ⟶ (T₀.pullback f₀).tot) (hs : s ≫ (T₀.pullback f₀).proj = 𝟙 _)
    (h : s ≫ T₀.pullbackFst f₀ = f₀ ≫ F) :
    (movedSection r₀ r₁ F hF).toClass.pullback f₁ g w₁.symm =
      (movedSection (r₀.restrict j w₀) (r₁.restrict j w₁) s hs).toClass := by
  refine TrivialisedTorsor.toClass_eq_iff.2 ⟨Iso.refl _, (Category.comp_id _).trans ?_⟩
  refine (T₁.isPullback_pullbackFst f₁).hom_ext ?_ ?_
  · refine (IsPullback.lift_fst _ _ _ _).trans ?_
    rw [Category.assoc, SchemeTorsor.MapOver.restrict_hom_fst, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ r₁.hom) (r₀.isPullback.hom_ext ?_ ?_)
    · rw [Category.assoc, IsPullback.lift_fst, Category.assoc,
        ← SchemeTorsor.MapOver.restrict_hom_fst r₀ j w₀, IsPullback.lift_fst_assoc, Category.assoc,
        h, ← Category.assoc, ← Category.assoc, w₀]
    · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, SchemeTorsor.pullbackFst_proj,
        IsPullback.lift_snd_assoc, Category.id_comp, Category.comp_id]
  · refine (IsPullback.lift_snd _ _ _ _).trans ?_
    rw [Category.assoc, SchemeTorsor.MapOver.restrict_hom_proj, IsPullback.lift_snd_assoc,
      Category.id_comp]

end Span

section Step

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GrpObj G] {ι : Type} [Finite ι]

/-- **A point `(x, E₁, E₂, β)` of the local Hecke stack with a trivialisation** `s` of `E₁` gives
the point `(x, E₂, β(s))` of the Grassmannian. -/
def LocalHeckePoint.framed (L : LocalHeckePoint X G ι)
    (s : tupleDiscScheme L.points ∅ ⟶ L.source.tot) (hs : s ≫ L.source.proj = 𝟙 _) :
    GrassmannianPoint X G ι L.algebra where
  points := L.points
  bundle := TrivialisedTorsor.toClass
    { torsor := L.target
      triv := (L.source.isPullback_pullbackFst _).lift (tuplePuncture L.points ≫ s) (𝟙 _)
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]) ≫
          L.modification.hom.hom ≫ L.target.pullbackFst _
      triv_proj := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (SchemeTorsor.pullbackFst_proj _ _)).trans
          (L.modification.hom.hom_proj_assoc _)))).trans
            ((IsPullback.lift_snd_assoc _ _ _ _ _).trans (Category.id_comp _))) }

theorem LocalHeckePoint.framed_ofSpan {R : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
    {P₀ P₁ : SchemeTorsor G (tupleDiscScheme x ∅)} {Q : SchemeTorsor G (tupleDiscScheme x Set.univ)}
    (e₀ : SchemeTorsor.MapOver (tuplePuncture x) Q P₀)
    (e₁ : SchemeTorsor.MapOver (tuplePuncture x) Q P₁) (s : tupleDiscScheme x ∅ ⟶ P₀.tot)
    (hs : s ≫ P₀.proj = 𝟙 _) :
    framed (.ofSpan e₀ e₁) s hs = ⟨x, (movedSection e₀ e₁ s hs).toClass⟩ := by
  refine congrArg (GrassmannianPoint.mk x) (TrivialisedTorsor.toClass_eq_iff.2
    ⟨Iso.refl _, (Category.comp_id _).trans ?_⟩)
  have h : (tuplePuncture x ≫ s) ≫ P₀.proj = 𝟙 _ ≫ tuplePuncture x := by
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  have ht : (P₀.isPullback_pullbackFst _).lift (tuplePuncture x ≫ s) (𝟙 _) h =
      e₀.isPullback.lift (tuplePuncture x ≫ s) (𝟙 _) h ≫ e₀.isoPullback.hom.hom := by
    refine (P₀.isPullback_pullbackFst _).hom_ext ?_ ?_
    · rw [IsPullback.lift_fst, Category.assoc, e₀.isoPullback_hom_fst, IsPullback.lift_fst]
    · rw [IsPullback.lift_snd, Category.assoc, SchemeTorsor.Hom.hom_proj, IsPullback.lift_snd]
  have hi : e₀.isoPullback.hom.hom ≫ (e₀.isoPullback.symm ≪≫ e₁.isoPullback).hom.hom =
      e₁.isoPullback.hom.hom := by
    rw [← SchemeTorsor.comp_hom]
    exact congrArg SchemeTorsor.Hom.hom (by simp)
  change (P₀.isPullback_pullbackFst _).lift (tuplePuncture x ≫ s) (𝟙 _) h ≫
    (e₀.isoPullback.symm ≪≫ e₁.isoPullback).hom.hom ≫ P₁.pullbackFst _ = _
  rw [ht, Category.assoc, reassoc_of% hi, e₁.isoPullback_hom_fst]

end Step

namespace RootedGrassmannianPoint

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

/-- The point `(x, E₁, E₂, β)` of the local Hecke stack of the chain of a point. -/
@[reducible] def toLocalHeckePoint (A : RootedGrassmannianPoint k H X n) :
    LocalHeckePoint X (hopfGroup k H) (Fin (n + 1)) :=
  .ofSpan (A.point.chain.tupleRestrict (N := (ChainPoint.startNode A.isHecke).around Set.univ)
      (N' := A.offNode) A.labels.range_eq_univ (Set.image_empty _) A.labels.range_eq_univ
      (Set.image_univ.trans A.labels.range_eq_univ) A.startNode_le_offNode)
    (A.point.chain.tupleRestrict (N := A.lastNode) (N' := A.offNode) A.labels.range_eq_univ
      (Set.image_empty _) A.labels.range_eq_univ (Set.image_univ.trans A.labels.range_eq_univ)
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ))

/-- The frame of a point on the disc around the tuple. -/
def tupleFrame (A : RootedGrassmannianPoint k H X n) :
    tupleDiscScheme (A.point.chain.points ∘ A.labels) ∅ ⟶ A.toLocalHeckePoint.source.tot :=
  (SchemeTorsor.isPullback_pullbackFst _ _).lift (functionsTestHom X (A.point.chain.tupleHom
    (N := (ChainPoint.startNode A.isHecke).around Set.univ)
    A.labels.range_eq_univ (Set.image_empty _)) ≫ A.frame) (𝟙 _)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) A.frame_proj).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

theorem tupleFrame_proj (A : RootedGrassmannianPoint k H X n) :
    A.tupleFrame ≫ A.toLocalHeckePoint.source.proj = 𝟙 _ :=
  IsPullback.lift_snd _ _ _ _

/-- **The point of the Grassmannian is that of the local Hecke stack with its trivialisation.** -/
theorem toGrassmannianPoint_eq_framed (A : RootedGrassmannianPoint k H X n) :
    A.toGrassmannianPoint = A.toLocalHeckePoint.framed A.tupleFrame A.tupleFrame_proj := by
  refine (AdditionalLemmas.toGrassmannianPoint_eq A).trans
    (Eq.trans ?_ (LocalHeckePoint.framed_ofSpan _ _ _ _).symm)
  refine congrArg (GrassmannianPoint.mk (A.point.chain.points ∘ A.labels)) ?_
  exact movedSection_pullback (A.point.chain.restrict A.startNode_le_offNode)
    (A.point.chain.restrict ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ))
    A.frame_proj _ _ A.tupleFrame _ (IsPullback.lift_fst _ _ _ _)

end RootedGrassmannianPoint

end LanglandsStatement

end
