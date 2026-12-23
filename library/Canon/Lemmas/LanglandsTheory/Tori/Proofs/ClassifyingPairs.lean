import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.ClassifyingMap
import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassifyingPairs
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.InfinityCat.BaseProductFibres
import Canon.Lemmas.InfinityCat.RestrictsPullback

/-!
# Pairs of classifying stacks

If the points of a group are the pairs of points of two groups through two homomorphisms, the
product of classifying stacks of the two groups is a classifying stack of the group.  This is kept
apart from the local systems along such a splitting and from the stacks of schemes, whose imports
are much larger.

## Main results

* `LanglandsTheory.isPullback_classifying_of_bijective`: pairs of points of classifying prestacks
  along two jointly bijective homomorphisms;
* `LanglandsTheory.isDerivedStack_baseProd`: products of derived stacks over the base;
* `LanglandsTheory.isClassifyingStack_lift`: the product of the two stacks is a classifying stack.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityCat.LeftLocalization DerivedGeometry
  DerivedGeometry.ClassicalPrestack

noncomputable section

namespace LanglandsTheory

section Pairs

variable {k : Type u} [CommRing k] {G G₁ G₂ T : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {φ₁ : G ⟶ G₁} {φ₂ : G ⟶ G₂}
  (h : ∀ R, Function.Bijective ((φ₁.app R).hom.prod (φ₂.app R).hom))

/-- The homomorphism with the two given composites along a jointly bijective pair. -/
def pairInverse (a : T ⟶ G₁) (b : T ⟶ G₂) : T ⟶ G where
  app R := GrpCat.ofHom
    ((MulEquiv.ofBijective _ (h R)).symm.toMonoidHom.comp ((a.app R).hom.prod (b.app R).hom))
  naturality R S f := GrpCat.hom_ext (MonoidHom.ext fun x => (h S).1 (by
    have e := (MulEquiv.ofBijective _ (h R)).apply_symm_apply ((a.app R).hom x, (b.app R).hom x)
    refine ((MulEquiv.ofBijective _ (h S)).apply_symm_apply _).trans (Prod.ext ?_ ?_)
    · exact ((ConcreteCategory.congr_hom (a.naturality f) x).trans
        (congrArg (G₁.map f).hom (congrArg Prod.fst e).symm)).trans
          (ConcreteCategory.congr_hom (φ₁.naturality f) _).symm
    · exact ((ConcreteCategory.congr_hom (b.naturality f) x).trans
        (congrArg (G₂.map f).hom (congrArg Prod.snd e).symm)).trans
          (ConcreteCategory.congr_hom (φ₂.naturality f) _).symm))

/-- The first composite of the homomorphism. -/
theorem pairInverse_fst (a : T ⟶ G₁) (b : T ⟶ G₂) : pairInverse h a b ≫ φ₁ = a :=
  NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun _ =>
    congrArg Prod.fst ((MulEquiv.ofBijective _ (h R)).apply_symm_apply _)))

/-- The second composite of the homomorphism. -/
theorem pairInverse_snd (a : T ⟶ G₁) (b : T ⟶ G₂) : pairInverse h a b ≫ φ₂ = b :=
  NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun _ =>
    congrArg Prod.snd ((MulEquiv.ofBijective _ (h R)).apply_symm_apply _)))

include h in
/-- **Along two jointly bijective homomorphisms the points of a classifying prestack are the pairs
of points of the two others over the same algebras**: they are a retract of its own pairs. -/
theorem isPullback_classifying_of_bijective :
    IsPullback (pointsMap (classifyingHom φ₂)) (pointsMap (classifyingHom φ₁))
      (classifying G₂).pointsProjection (classifying G₁).pointsProjection := by
  let i₁ : G₁ ⟶ G := pairInverse h (𝟙 G₁) (groupOne G₂)
  let i₂ : G₂ ⟶ G := pairInverse h (groupOne G₁) (𝟙 G₂)
  let j : G ⟶ groupSquare G := groupPair (φ₁ ≫ i₁) (φ₂ ≫ i₂)
  let r : groupSquare G ⟶ G := pairInverse h (groupFst G ≫ φ₁) (groupSnd G ≫ φ₂)
  have hj₁ : j ≫ groupFst G = φ₁ ≫ i₁ := rfl
  have hj₂ : j ≫ groupSnd G = φ₂ ≫ i₂ := rfl
  have hr₁ : r ≫ φ₁ = groupFst G ≫ φ₁ := pairInverse_fst h _ _
  have hr₂ : r ≫ φ₂ = groupSnd G ≫ φ₂ := pairInverse_snd h _ _
  have hjr : j ≫ r = 𝟙 G := by
    have e₁ : (j ≫ r) ≫ φ₁ = φ₁ := by
      rw [Category.assoc, hr₁, ← Category.assoc, hj₁, Category.assoc, pairInverse_fst,
        Category.comp_id]
    have e₂ : (j ≫ r) ≫ φ₂ = φ₂ := by
      rw [Category.assoc, hr₂, ← Category.assoc, hj₂, Category.assoc, pairInverse_snd,
        Category.comp_id]
    exact NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun x => (h R).1 (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ R) x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ R) x))))
  let P {A B : CommAlgCat.{u} k ⥤ GrpCat.{u}} (a : A ⟶ B) := pointsMap (classifyingHom a)
  have hP : ∀ {A B C : CommAlgCat.{u} k ⥤ GrpCat.{u}} (a : A ⟶ B) (b : B ⟶ C),
      P a ≫ P b = P (a ≫ b) := fun _ _ => rfl
  have hP₁ : ∀ A : CommAlgCat.{u} k ⥤ GrpCat.{u}, P (𝟙 A) = 𝟙 _ := fun _ => rfl
  have hK := isPullback_classifyingPairs G
  refine IsPullback.mk' rfl (fun Z s t hs ht => ?_) fun Z s t hst => ?_
  · have e : s ≫ P j = t ≫ P j := hK.hom_ext
      (by rw [Category.assoc, Category.assoc, hP, hj₂, ← hP]; exact congrArg (· ≫ P i₂) hs)
      (by rw [Category.assoc, Category.assoc, hP, hj₁, ← hP]; exact congrArg (· ≫ P i₁) ht)
    have e' := congrArg (· ≫ P r) e
    simpa only [Category.assoc, hP, hjr, hP₁, Category.comp_id] using e'
  · obtain ⟨w, hw₂, hw₁⟩ := hK.exists_lift (s ≫ P i₂) (t ≫ P i₁) hst
    refine ⟨w ≫ P r, ?_, ?_⟩
    · rw [Category.assoc, hP, hr₂, ← hP, ← Category.assoc]
      refine (congrArg (· ≫ P φ₂) hw₂).trans ?_
      rw [Category.assoc, hP, pairInverse_snd, hP₁, Category.comp_id]
    · rw [Category.assoc, hP, hr₁, ← hP, ← Category.assoc]
      refine (congrArg (· ≫ P φ₁) hw₁).trans ?_
      rw [Category.assoc, hP, pairInverse_fst, hP₁, Category.comp_id]

end Pairs

/-- **A product of derived stacks over the base is a derived stack.** -/
theorem isDerivedStack_baseProd {k : Type u} [CommRing k]
    {Y Z : Over (animatedAlgebras k : SSet.{u + 1})} (hY : IsDerivedStack Y)
    (hZ : IsDerivedStack Z) : IsDerivedStack (baseProd Y Z) := by
  have := animatedAlgebras.quasicategory k
  have hid : leftFibrations (𝟙 (animatedAlgebras k : SSet.{u + 1})) :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  refine (isDerivedStack_iff (baseProd.leftFibrations_hom hY.1 hZ.1)).2 fun c =>
    isLocalAlong_of_restricts (baseProd.leftFibrations_hom hY.1 hZ.1) ?_
  have hc {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : IsDerivedStack W) :
      Restricts c.inclusion W :=
    (isLocalAlong_iff_restricts c.inclusion hW.1).1 ((isDerivedStack_iff hW.1).1 hW c)
  have e := Restricts.pullback (Over.homMk Y.hom (Category.comp_id _) :
    Y ⟶ Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) hY.1 hY.1 hid Z.hom (hc hY)
    (restricts_of_rlp _ (MorphismProperty.rlp_of_isIso _ (𝟙 _)))
    (by
      change Restricts c.inclusion (Over.mk (Z.hom ≫ 𝟙 _))
      rw [Category.comp_id]
      exact hc hZ)
  change Restricts c.inclusion (Over.mk (pullback.snd Y.hom Z.hom ≫ Z.hom ≫ 𝟙 _)) at e
  rwa [Category.comp_id] at e

variable {k : Type u} [Field k] [CharZero k] {H H₁ H₂ : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  {Z₁ Z₂ : Prestack k}
  {η₁ : classifyingPoints k H₁ ⟶ Z₁.obj} {η₂ : classifyingPoints k H₂ ⟶ Z₂.obj}
  {π₁ : H₁ →ₐc[k] H} {π₂ : H₂ →ₐc[k] H}

/-- The map into the product given by the composites of the two maps of classifying prestacks
with the classifying maps is a classifying stack. -/
theorem isClassifyingStack_lift (h₁ : IsClassifyingStack k H₁ η₁)
    (h₂ : IsClassifyingStack k H₂ η₂)
    (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k H R =>
      (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p)) :
    IsClassifyingStack k H (Z := Prestack.prod Z₁ Z₂)
      (baseProd.lift (classifyingPointsMap π₁ ≫ η₁) (classifyingPointsMap π₂ ≫ η₂)) := by
  let φ₁ : affineGroupFunctor k H ⟶ affineGroupFunctor k H₁ :=
    { app := fun R => GrpCat.ofHom (pointsPrecomp π₁ R)
      naturality := fun _ _ _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl) }
  let φ₂ : affineGroupFunctor k H ⟶ affineGroupFunctor k H₂ :=
    { app := fun R => GrpCat.ofHom (pointsPrecomp π₂ R)
      naturality := fun _ _ _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl) }
  have hs : IsDerivedStack (Prestack.prod Z₁ Z₂).obj := isDerivedStack_baseProd h₁.2.1 h₂.2.1
  refine ⟨hs.1, hs, fun W hW hW' => ?_⟩
  exact (classifying (affineGroupFunctor k H₁)).isLocalAlong_pairs_of_isUniversalMapTo
    (isEquivalence_toAnimated k) (fun _ => inferInstance)
    (isPullback_classifying_of_bijective (φ₁ := φ₁) (φ₂ := φ₂) hπ) h₁ h₂ hW
    (fun Y hY => isDerivedStack_mappingFibration_of_isEquivalence (isEquivalence_toAnimated k)
      hY hW')
    _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end LanglandsTheory

end
