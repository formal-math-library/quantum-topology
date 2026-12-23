import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Position
import Canon.Lemmas.LanglandsTheory.Tori.CocharacterPoint
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.DiscIsos
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.LabelledPoint

/-!
# The relative position of a bundle on a disc

The relative position of a bundle on a disc that is trivialised on a smaller, punctured one depends
on its class alone and can be read on every disc identified with the given one.  So the position of
a rational point of the gerbe on the Grassmannian is that of its second bundle.

## Main definitions and results

* `LanglandsStatement.HasPositionOn`: a trivialised bundle has a relative position.
* `LanglandsStatement.hasPositionOn_iff`: it can be read on an identified disc.
* `LanglandsStatement.RootedGrassmannianPoint.hasPosition_map_iff`: the points of the gerbe.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands CartesianMonoidalCategory

namespace LanglandsStatement

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
  {D D' D₁ D₁' : PuncturedDiscData X}

/-- A trivialised bundle has a section whose move from the trivialisation is `a · l(ϖ)`. -/
def HasPositionOn (r : D ⟶ D') (E : TrivialisedTorsor (hopfGroup k H) (functionsTestHom X r)) :
    Prop :=
  ∃ (s : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ E.torsor.tot)
    (a : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ hopfGroup k H)
    (ϖ : PuncturedDiscData.functionsFunctor.obj D)
    (v : (PuncturedDiscData.functionsFunctor.obj D' : Type u)ˣ),
    s ≫ E.torsor.proj = 𝟙 _ ∧ (Ideal.span {ϖ}).IsMaximal ∧
      v.val = (PuncturedDiscData.functionsFunctor.map r).hom ϖ ∧ functionsTestHom X r ≫ s =
        lift (lift E.triv (functionsTestHom X r ≫ a) ≫ E.torsor.act)
          (GrassmannianPoint.cocharacterPoint P l v) ≫ E.torsor.act

variable {P l}

/-- Isomorphic trivialised bundles have one position. -/
theorem HasPositionOn.of_toClass_eq {r : D ⟶ D'}
    {E F : TrivialisedTorsor (hopfGroup k H) (functionsTestHom X r)} (h : HasPositionOn P l r E)
    (e : E.toClass = F.toClass) : HasPositionOn P l r F := by
  obtain ⟨s, a, ϖ, v, hs, hϖ, hv, he⟩ := h
  obtain ⟨i, hi⟩ := TrivialisedTorsor.toClass_eq_iff.1 e
  refine ⟨s ≫ i.hom.hom, a, ϖ, v, ?_, hϖ, hv, ?_⟩
  · rw [Category.assoc, i.hom.hom_proj, hs]
  · rw [← Category.assoc, he, Category.assoc, i.hom.act_hom]
    simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, i.hom.act_hom, hi]

/-- The position on a disc that is identified with the given one. -/
theorem HasPositionOn.pullback {r : D ⟶ D'} {r₁ : D₁ ⟶ D₁'} {g : D ⟶ D₁} [IsIso g] {g' : D' ⟶ D₁'}
    (hg : r ≫ g' = g ≫ r₁) {E : TrivialisedTorsor (hopfGroup k H) (functionsTestHom X r)}
    (h : HasPositionOn P l r E)
    (w : functionsTestHom X g' ≫ functionsTestHom X r =
      functionsTestHom X r₁ ≫ functionsTestHom X g) :
    HasPositionOn P l r₁ (E.pullback (functionsTestHom X g) (functionsTestHom X g') w) := by
  obtain ⟨s, a, ϖ, v, hs, hϖ, hv, he⟩ := h
  let φ := PuncturedDiscData.functionsFunctor.map g
  let φ' := PuncturedDiscData.functionsFunctor.map g'
  have hE := E.torsor.isPullback_pullbackFst (functionsTestHom X g)
  have hs' : (functionsTestHom X g ≫ s) ≫ E.torsor.proj = 𝟙 _ ≫ functionsTestHom X g := by
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  refine ⟨hE.lift (functionsTestHom X g ≫ s) (𝟙 _) hs', functionsTestHom X g ≫ a, φ.hom ϖ,
    Units.map φ'.hom.toRingHom.toMonoidHom v, hE.lift_snd _ _ _, ?_, ?_, hE.hom_ext ?_ ?_⟩
  · let e := CommAlgCat.algEquivOfIso (PuncturedDiscData.functionsFunctor.mapIso (asIso g))
    have := Ideal.map_isMaximal_of_equiv e.toRingEquiv (p := Ideal.span {ϖ})
    rwa [Ideal.map_span, Set.image_singleton] at this
  · change φ'.hom v.val = (PuncturedDiscData.functionsFunctor.map r₁).hom (φ.hom ϖ)
    rw [hv]
    have e : PuncturedDiscData.functionsFunctor.map r ≫ φ' =
        φ ≫ PuncturedDiscData.functionsFunctor.map r₁ := by
      rw [← Functor.map_comp, hg, Functor.map_comp]
    exact congrArg (fun f => f.hom ϖ) e
  · have hj : functionsTestHom X r₁ ≫ functionsTestHom X g ≫ s =
        functionsTestHom X g' ≫ functionsTestHom X r ≫ s := by
      rw [← Category.assoc, ← w, Category.assoc]
    have hc : functionsTestHom X g' ≫ GrassmannianPoint.cocharacterPoint P l v = _ :=
      LanglandsTheory.cocharacterPoint_comp l v φ'
    have ha : functionsTestHom X r₁ ≫ functionsTestHom X g ≫ a =
        functionsTestHom X g' ≫ functionsTestHom X r ≫ a := by
      rw [← Category.assoc, ← w, Category.assoc]
    rw [Category.assoc, hE.lift_fst, hj, he, ha, ← hc]
    simp only [comp_lift_assoc, Category.assoc, SchemeTorsor.act_pullbackFst, lift_fst_assoc,
      lift_snd, IsPullback.lift_fst]
  · simp only [Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc, IsPullback.lift_snd,
      Category.comp_id]

omit [IsAlgClosed k] in
theorem functionsTestHom_inv_comp (g : D ⟶ D') [IsIso g] :
    functionsTestHom X (inv g) ≫ functionsTestHom X g = 𝟙 _ := by
  refine (ChainPoint.functionsTestHom_comp g (inv g) (𝟙 D)
    (congrArg PuncturedDiscData.Hom.map (IsIso.hom_inv_id g))).trans ?_
  rw [functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]

/-- The position can be read on a disc that is identified with the given one. -/
theorem hasPositionOn_iff {r : D ⟶ D'} {r₁ : D₁ ⟶ D₁'} {g : D ⟶ D₁} [IsIso g] {g' : D' ⟶ D₁'}
    [IsIso g'] (hg : r ≫ g' = g ≫ r₁)
    {E : TrivialisedTorsor (hopfGroup k H) (functionsTestHom X r)}
    {F : TrivialisedTorsor (hopfGroup k H) (functionsTestHom X r₁)}
    (w : functionsTestHom X g' ≫ functionsTestHom X r =
      functionsTestHom X r₁ ≫ functionsTestHom X g)
    (hF : F.toClass = E.toClass.pullback (functionsTestHom X g) (functionsTestHom X g') w) :
    HasPositionOn P l r E ↔ HasPositionOn P l r₁ F := by
  refine ⟨fun h => (h.pullback hg w).of_toClass_eq hF.symm, fun h => ?_⟩
  have hg₁ : r₁ ≫ inv g' = inv g ≫ r := by
    rw [IsIso.comp_inv_eq, Category.assoc, hg, IsIso.inv_hom_id_assoc]
  have w₁ : functionsTestHom X (inv g') ≫ functionsTestHom X r₁ =
      functionsTestHom X r ≫ functionsTestHom X (inv g) :=
    (ChainPoint.functionsTestHom_comp _ _ _ rfl).trans
      ((congrArg (functionsTestHom X) hg₁).trans (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm)
  refine (h.pullback hg₁ w₁).of_toClass_eq ?_
  rw [← TrivialisedTorsor.Class.pullback_toClass, hF, TrivialisedTorsor.Class.pullback_pullback,
    TrivialisedTorsor.Class.pullback_congr _ (functionsTestHom_inv_comp g)
      (functionsTestHom_inv_comp g'), TrivialisedTorsor.Class.pullback_id]

/-- The map from the punctured disc around a tuple to the disc. -/
abbrev tuplePunctureHom {ι : Type} [Finite ι] {R : CommAlgCat.{u} k} (x : ι → (testScheme R ⟶ X)) :
    tupleDisc x ∅ ⟶ tupleDisc x Set.univ :=
  tupleDiscHom (𝟙 R) (fun i => by rw [PuncturedDiscData.testHom_id, Category.id_comp])
    (Set.subset_univ ∅)

/-- The position of a geometric point of the Grassmannian is that of any bundle in its class. -/
theorem GrassmannianPoint.hasPosition_iff_hasPositionOn {ι : Type} [Unique ι] {R : CommAlgCat.{u} k}
    {A : GrassmannianPoint X (hopfGroup k H) ι R} {K : Type u} [Field K] [IsAlgClosed K]
    [Algebra k K] {f : R ⟶ CommAlgCat.of k K}
    {E : TrivialisedTorsor (hopfGroup k H) (tuplePuncture (A.map f).points)}
    (hE : E.toClass = (A.map f).bundle) :
    A.HasPosition f P l ↔ HasPositionOn P l (tuplePunctureHom (A.map f).points) E := by
  constructor
  · rintro ⟨F, s, a, ϖ, v, hF, hs, hϖ, hv, he⟩
    exact HasPositionOn.of_toClass_eq (E := F) ⟨s, a, ϖ, v, hs, hϖ, hv, he⟩ (hF.trans hE.symm)
  · rintro ⟨s, a, ϖ, v, hs, hϖ, hv, he⟩
    exact ⟨E, s, a, ϖ, v, hE, hs, hϖ, hv, he⟩

/-- Along an isomorphism of algebras the discs around a tuple are identified. -/
theorem hasPositionOn_tuple_iff {ι : Type} [Finite ι] {R R' : CommAlgCat.{u} k} (f : R ⟶ R')
    [IsIso f] {x : ι → (testScheme R ⟶ X)} {x' : ι → (testScheme R' ⟶ X)}
    (h : ∀ i, x' i = testHom f ≫ x i) {E : TrivialisedTorsor (hopfGroup k H) (tuplePuncture x)}
    {F : TrivialisedTorsor (hopfGroup k H) (tuplePuncture x')}
    (hF : F.toClass = E.toClass.pullback (tupleDiscMap f h ∅) (tupleDiscMap f h Set.univ)
      (tupleDiscMap_puncture f h)) :
    HasPositionOn P l (tuplePunctureHom x) E ↔ HasPositionOn P l (tuplePunctureHom x') F :=
  hasPositionOn_iff (PuncturedDiscData.Hom.ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)) (tupleDiscMap_puncture f h) hF

variable [Algebra.FiniteType k H]

/-- A point of the gerbe has the position of its second bundle. -/
theorem RootedGrassmannianPoint.hasPosition_map_iff {A : RootedGrassmannianPoint k H X 0}
    (e : A.point.chain.algebra ≅ CommAlgCat.of k k) :
    (A.toGrassmannianPoint.map e.hom : GrassmannianPoint X (hopfGroup k H) (Fin 1)
      (CommAlgCat.of k k)).HasPosition (𝟙 _) P l ↔
      HasPositionOn P l (ChainNode.discHom A.point.chain.disjoint
        ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)) A.modification := by
  rw [AdditionalLemmas.toGrassmannianPoint_eq]
  set B : GrassmannianPoint X (hopfGroup k H) (Fin 1) A.point.chain.algebra := ⟨_, _⟩
  obtain ⟨E₁, hE₁⟩ := TrivialisedTorsor.exists_toClass_eq B.bundle
  obtain ⟨E₂, hE₂⟩ := TrivialisedTorsor.exists_toClass_eq (B.map e.hom).bundle
  obtain ⟨E₃, hE₃⟩ := TrivialisedTorsor.exists_toClass_eq ((B.map e.hom).map (𝟙 _)).bundle
  refine (GrassmannianPoint.hasPosition_iff_hasPositionOn hE₃).trans ?_
  refine (hasPositionOn_tuple_iff (𝟙 _) (fun _ => rfl) (E := E₂)
    (by rw [hE₂]; exact hE₃)).symm.trans ?_
  refine (hasPositionOn_tuple_iff e.hom (fun _ => rfl) (E := E₁)
    (by rw [hE₁]; exact hE₂)).symm.trans ?_
  let g := A.point.chain.tupleHom (N := A.lastNode) A.labels.range_eq_univ (Set.image_empty _)
  let g' := A.point.chain.tupleHom (N := A.offNode) A.labels.range_eq_univ
    (Set.image_univ.trans A.labels.range_eq_univ)
  have hg : ChainNode.discHom A.point.chain.disjoint
        ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) ≫ g' =
      g ≫ tuplePunctureHom B.points := PuncturedDiscData.Hom.ext rfl
  exact (hasPositionOn_iff (E := A.modification) (F := E₁) (g := g) (g' := g') hg _ hE₁).symm

end LanglandsStatement
