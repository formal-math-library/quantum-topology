import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SlicePushforward
import Canon.Lemmas.ClassicalLanglands.Mukai.AffineConservative
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelProjectionFormula
import Canon.Lemmas.DerivedGeometry.Proofs.SchemeStackFunctors
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.FreeGenerate
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases

/-!
# Pushforward of sheaves along an affine morphism, on stacks

Let sheaves on the stacks of a family of schemes be their derived categories, compatibly with
pullback.  Pushforward along the stack map of an affine morphism is then conservative, as derived
direct image is.  Between perfect Artin stacks it also preserves small colimits, so every sheaf on
the source is a colimit of pullbacks.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10 and 4.7.

## Main results

* `DerivedGeometry.Prestack.exists_rightAdjoint_schemes`.
* `DerivedGeometry.Prestack.isConservative_pushforward_of_isAffineHom`.
* `DerivedGeometry.Prestack.forall_mem_of_pullback_values`: pullbacks generate.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DerivedGeometry.Prestack

section Schemes

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S] {E : SSet.{u + 1}}
  {q : E ⟶ Scheme.operatorBase (Scheme.quasicompactSeparated S)}
  {L : nerve (Scheme.KFlatTuple (Scheme.quasicompactSeparated S)) ⟶ E}

omit [S.IsSeparated] [CompactSpace S] in
/-- Over equivalences `u` compatible with pullback, a right adjoint of derived pullback goes to any
right adjoint of pullback on stacks. -/
theorem exists_rightAdjoint_schemes (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over S ⥤ Prestack k)
    (h : Scheme.IsDerivedQCohFamily (Scheme.quasicompactSeparated S) L q)
    {X Y : (Scheme.quasicompactSeparated S).FullSubcategory} (f : Y ⟶ X)
    {uX : (Scheme.familyValue q X : SSet.{u + 1}) ⟶ (QCoh (F.obj X.obj) : SSet.{u + 1})}
    {uY : (Scheme.familyValue q Y : SSet.{u + 1}) ⟶ (QCoh (F.obj Y.obj) : SSet.{u + 1})}
    (hX : InfinityCat.IsEquivalence uX) (hY : InfinityCat.IsEquivalence uY)
    {F₁ : (⟨_, h.quasicategory_derivedQCoh X⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨_, h.quasicategory_derivedQCoh Y⟩}
    (hp : AreNaturallyEquivalent (F₁.hom ≫ uY) (uX ≫ underlyingPullback (F.map f.hom)))
    {G : underlyingQCat (qcohMonoidal hM (F.obj Y.obj)) ⟶
      underlyingQCat (qcohMonoidal hM (F.obj X.obj))}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback (F.map f.hom))) G) :
    ∃ R, Nonempty (InfinityCat.Adjunction F₁ R) ∧
      AreNaturallyEquivalent (R.hom ≫ uX) (uY ≫ G.hom) := by
  have := fun Z : Prestack k => (underlyingQCat (qcohMonoidal hM Z)).property
  exact exists_rightAdjoint_square
    (C := ⟨(Scheme.familyValue q X : SSet.{u + 1}), _⟩)
    (D := ⟨(Scheme.familyValue q Y : SSet.{u + 1}), _⟩)
    F₁ adj (ΦC := ObjectProperty.homMk uX) (ΦD := ObjectProperty.homMk uY) hX hY hp

/-- **Pushforward along an affine morphism is conservative**, read on stacks: every right adjoint
of pullback along the stack map of an affine morphism of schemes reflects invertible edges. -/
theorem isConservative_pushforward_of_isAffineHom (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over S ⥤ Prestack k)
    (h : Scheme.IsDerivedQCohFamily (Scheme.quasicompactSeparated S) L q)
    (Φ : ∀ X, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (QCohTensor (F.obj X.obj) : SSet.{u + 1}))
    (hΦ : ∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X) ∧
      IsSymMonFunctor (Scheme.schemeFibreProj q X) (qcohProj (F.obj X.obj)) (Φ X) ∧
      InfinityCat.IsEquivalence (Φ X))
    (hn : ∀ X Y (f : Y ⟶ X), (∃ G, Scheme.IsSymMonPullback q f G) ∧
      ∀ G, Scheme.IsSymMonPullback q f G →
        AreNaturallyEquivalentOver (qcohProj (F.obj Y.obj)) (G ≫ Φ Y)
          (Φ X ≫ pullback (F.map f.hom)))
    {X Y : (Scheme.quasicompactSeparated S).FullSubcategory} (f : Y ⟶ X)
    [IsAffineHom f.hom.left]
    {G : underlyingQCat (qcohMonoidal hM (F.obj Y.obj)) ⟶
      underlyingQCat (qcohMonoidal hM (F.obj X.obj))}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback (F.map f.hom))) G) :
    IsConservative G.hom := by
  have hq := h.isCoCartesianFibration
  have := hq.1
  have : ∀ V : (Scheme.quasicompactSeparated S).FullSubcategory,
      SSet.Quasicategory (Scheme.familyValue q V : SSet.{u + 1}) := h.quasicategory_derivedQCoh
  have : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hM Z)).property
  obtain ⟨u, hu, -, hup, -⟩ := exists_schemeStackEquivalences hM F h Φ hΦ hn
  obtain ⟨K, hK, -⟩ := Scheme.IsDerivedQCohFamily.exists_kernelFunctors h
  obtain ⟨F₁, hX, hY, hF₁, -⟩ := (hK f).2
  obtain ⟨R, ⟨aR⟩, hR⟩ := exists_rightAdjoint_schemes hM F h f (hu X) (hu Y)
    (F₁ := ObjectProperty.homMk F₁) (hup f F₁ hF₁) adj
  have hc : IsConservative R.hom := h.isConservative_of_isAffineHom f
    (ObjectProperty.homMk F₁) R aR hF₁
  have hRu : IsConservative (R.hom ≫ u X) := fun _ _ a ha => hc a
    ((hu X).isInvertibleEdge_of_map _ (isInvertibleEdge_of_edge_eq
      (f := a.map (R.hom ≫ u X)) rfl ha))
  obtain ⟨-, -, v, hv₁, hv₂⟩ := id (hu Y)
  have hv : InfinityCat.IsEquivalence v := ⟨inferInstance, inferInstance, _, hv₂.symm, hv₁.symm⟩
  refine IsConservative.of_areNaturallyEquivalent (f := v ≫ R.hom ≫ u X) (fun _ _ a ha =>
    hv.isInvertibleEdge_of_map a (hRu _ (isInvertibleEdge_of_edge_eq
      (f := a.map (v ≫ R.hom ≫ u X)) rfl ha))) ?_
  refine (hR.comp_left v).trans ?_
  change AreNaturallyEquivalent (v ≫ u Y ≫ G.hom) G.hom
  simpa only [Category.assoc, Category.id_comp] using hv₂.comp_right G.hom

end Schemes

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k}

include hq in
/-- Pushforward along a map of perfect Artin stacks preserves small colimits, for the modules over
a field of characteristic zero. -/
theorem preservesSmallColimits_pushforward_field (f : X ⟶ Y)
    (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y)
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) G) :
    SSet.PreservesSmallColimits.{u} G.hom :=
  preservesSmallColimits_of_adjunction hq exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange f _ _ adj hX hY

include hq in
/-- **Pullbacks generate**: when a pushforward between perfect Artin stacks is conservative, a
collection of sheaves on the source holding the pullbacks and closed under small colimits holds
every sheaf. -/
theorem forall_mem_of_pullback_values (f : X ⟶ Y)
    (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y)
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) G)
    (hcons : IsConservative G.hom) {P : Set ((QCoh X : SSet.{u + 1}) _⦋0⦌)}
    (hfree : ∀ y, (underlyingPullback f).app _ y ∈ P)
    (hclosed : ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) →
      ∀ (c : K ⊗ Δ[1] ⟶ (QCoh X : SSet.{u + 1})) (x : (QCoh X : SSet.{u + 1}) _⦋0⦌),
        IsColimitCocone c x → (∀ k, (ι₀ ≫ c).app _ k ∈ P) → x ∈ P) :
    ∀ x, x ∈ P := by
  have hN : ∀ n, Small.{u} ((NDelta.{u + 1} 1).obj n) := small_NDelta_obj 1
  have := (underlyingQCat (qcohMonoidal hq X)).property
  have := (underlyingQCat (qcohMonoidal hq Y)).property
  exact adj.forall_mem_of_free hcons
    (hasColimitsOfShape_of_isCocomplete hX.2.1.2.1 hN)
    ((preservesSmallColimits_iff G.hom).1
      (preservesSmallColimits_pushforward_field hq f hX hY adj) _ hN)
    hfree (fun c y hc hk => hclosed _ hN c y hc hk)

end DerivedGeometry.Prestack

end
