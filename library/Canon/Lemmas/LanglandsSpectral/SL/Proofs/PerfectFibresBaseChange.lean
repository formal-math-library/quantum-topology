import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PerfectFibres
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.Mates
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.StrictSwap

/-!
# Base change for maps with perfect fibres

Pushforward along a map whose fibres over affines have perfect sheaves is pointwise, so it
commutes with pullback along any map, on the monoidal homotopy categories of sheaves.  This is
base change for evaluation at a tuple of points.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, Proposition 3.10.

## Main results

* `LanglandsSpectral.exists_adjunction_colourPullback`: pushforward.
* `LanglandsSpectral.nonempty_baseChange_of_perfect_fibres`: base change.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X U V : Prestack k} (g : U ⟶ V)
  (hg : ∀ (A : Prestack k) (a : A ⟶ V),
    (∃ y : (dgPoints A : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
      InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct a g) : SSet.{u + 1}) ∧
        ∀ x : (QCoh (fibreProduct a g) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
          InfinityCat.IsDualisable (qcohProj (fibreProduct a g)) x)

include hq hg in
/-- Pushforward along base changes of the slices is pointwise. -/
theorem hasPointwisePushforward_fst_slice (Z : Prestack k) (g₀ : Z ⟶ V)
    (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    HasPointwisePushforward (fibreProduct.fst (pointSlice.toBase Z z.1.1 ≫ g₀) g) :=
  have hy := pointSlice.isStronglyInitial_identityDGPoint Z z (isEquivalence_toAnimated k)
  have h := hg _ (pointSlice.toBase Z z.1.1 ≫ g₀) ⟨_, hy⟩
  hasPointwisePushforward_fst_of_isStronglyInitial hq hy _ g h.1 h.2

include hq hg in
/-- Pushforward from the path replacement is pointwise. -/
theorem hasPointwisePushforward_proj_of_perfect_fibres :
    HasPointwisePushforward (pathReplacement.proj g) := by
  have := quasicategory_dgPoints V
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  intro d
  obtain ⟨u, -, hu⟩ := (hasSliceFinals_fst g (𝟙 V) (isEquivalence_toAnimated k)
    (fun Z g₀ z _ => hasPointwisePushforward_fst_slice hq g hg Z g₀ z) (by
      rw [dgPointsMap_id]
      exact MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp
        _)).exists_isPointwiseFinal_toComma (hq.1.of_isPullback isPullback_moduleOneProj) d
  exact ⟨u, hu⟩

include hg in
/-- Pullback along base changes has a right adjoint on colours. -/
theorem exists_adjunction_colourPullback (f : X ⟶ V) :
    ∃ G, Nonempty (colourPullback hq (fibreProduct.fst f g) ⊣ G) := by
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_fst g f hq.1
    (hq.1.of_isPullback isPullback_moduleOneProj) (isEquivalence_toAnimated k)
    (fun Z g₀ z _ => hasPointwisePushforward_fst_slice hq g hg Z g₀ z)
    (underlyingQCat (qcohMonoidal hq (fibreProduct f g))).property
    (underlyingQCat (qcohMonoidal hq X)).property
  let adj₁ : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst f g)) G := adj
  have := isLeftAdjoint_colourFunctor
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst f g)) adj₁
  exact ⟨_, ⟨Adjunction.ofIsLeftAdjoint _⟩⟩

include hg in
/-- **Base change on colours**: pullback along any map commutes with pushforward along a map with
perfect fibres. -/
theorem nonempty_baseChange_of_perfect_fibres (f : X ⟶ V) {G}
    (adj : colourPullback hq g ⊣ G) {G'} (adj' : colourPullback hq (fibreProduct.fst f g) ⊣ G') :
    Nonempty (G ⋙ colourPullback hq f ≅ colourPullback hq (fibreProduct.snd f g) ⋙ G') := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨G₀, ⟨a₀⟩, -⟩ := exists_cocontinuous_pushforward_of_perfect_fibres g hg
    (underlyingQCat (qcohMonoidal hq U)).property (underlyingQCat (qcohMonoidal hq V)).property
  obtain ⟨G₁, a₁, -⟩ := exists_cocontinuous_pushforward_proj_of_perfect_fibres hq g hg
  obtain ⟨G₂, ⟨a₂⟩⟩ := exists_adjunction_fst g f hq.1
    (hq.1.of_isPullback isPullback_moduleOneProj) (isEquivalence_toAnimated k)
    (fun Z g₀ z _ => hasPointwisePushforward_fst_slice hq g hg Z g₀ z)
    (underlyingQCat (qcohMonoidal hq (fibreProduct f g))).property
    (underlyingQCat (qcohMonoidal hq X)).property
  let b₀ : InfinityCat.Adjunction (qcatPullback hq g) G₀ := a₀
  let b₁ : InfinityCat.Adjunction (qcatPullback hq (pathReplacement.proj g)) G₁ := a₁
  let b₂ : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst f g)) G₂ := a₂
  have hbc := isExchangeEquivalence_fibreProduct g f hq
    (hasPointwisePushforward_proj_of_perfect_fibres hq g hg) b₀ b₁ b₂
  have := isLeftAdjoint_colourFunctor
    (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.proj g)) b₁
  let adjP := Adjunction.ofIsLeftAdjoint (colourPullback hq (pathReplacement.proj g))
  obtain ⟨e, -⟩ := exists_iso_of_exchangeMap adjP adj' (colourSquare hq f g).hom
    fun N => isIso_exchangeMap_fst hq f g b₀ b₂ hbc adjP adj' N
  have := isEquivalence_qcohHo_map_incl g
  have := isEquivalence_colourPullback hq (pathReplacement.incl g)
  let E := (colourPullback hq (pathReplacement.incl g)).asEquivalence
  let q : colourPullback hq (pathReplacement.proj g) ⋙ E.functor ≅ colourPullback hq g :=
    colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq g)
      ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback (pathReplacement.incl_proj g)))
  let i : G ≅ E.inverse ⋙ (colourPullback hq (pathReplacement.proj g)).rightAdjoint :=
    adj.rightAdjointUniq ((adjP.comp E.toAdjunction).ofNatIsoLeft q)
  obtain ⟨j⟩ := nonempty_colourPullback_section hq (g := pathReplacement.incl g)
    (h := fibreProduct.snd (𝟙 V) g) (pathReplacement.incl_snd g)
  let s : E.inverse ≅ colourPullback hq (fibreProduct.snd (𝟙 V) g) :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight j.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫
        Functor.rightUnitor _
  exact ⟨Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft E.inverse e.symm ≪≫ Functor.isoWhiskerRight s _ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (colourMapComp _ _
        (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd f g))
        ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback
          (fibreProduct.toPathReplacement_snd f g)))) G'⟩

end LanglandsSpectral
