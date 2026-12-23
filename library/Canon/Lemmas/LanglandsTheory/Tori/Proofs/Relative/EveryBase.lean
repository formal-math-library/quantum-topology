import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Adjointable
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Detection

/-!
# Relative transforms over every base

Let the transform of a line bundle on `W × D` be an equivalence, `W` a perfect stack with a
rational point and `T` any prestack.  Sheaves on the slices of `T` times `W` and times `D` detect
isomorphisms, and restriction to the slices keeps universal arrows, as `D` is universally left
adjointable, and couniversal ones, as pushforward along `W` is pointwise.  So the agreement of the
two kinds of arrows descends from affine bases and the transform over `T` is an equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4; Ben-Zvi,
Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10 and 4.7.

## Main results

* `LanglandsTheory.isEquivalence_relativeKernel`: the relative transform is an equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The kernel map commutes with a change of the base. -/
theorem prodMap_middleMap {W D T U : Prestack k} (r : U ⟶ T) :
    prod.map (𝟙 W) (prod.map r (𝟙 D)) ≫ middleMap W T D =
      middleMap W U D ≫ prod.map r (𝟙 W) := by
  refine prod.hom_ext ?_ ?_
  · simp only [Category.assoc, prod.lift_fst, prod.map_fst]
    rw [← Category.assoc, prod.map_snd, Category.assoc, prod.map_fst, ← Category.assoc,
      ← Category.assoc, prod.lift_fst, Category.assoc]
  · simp only [Category.assoc, prod.lift_snd, prod.map_snd]
    rw [prod.map_fst, Category.comp_id, ← Category.assoc, prod.lift_snd, Category.comp_id]

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))

omit [Quasicategory (DGAlgebra k)] in
/-- A change of the base carries the pulled back class to the pulled back class. -/
theorem pullbackClass_prodMap {W D T U : Prestack k} (r : U ⟶ T)
    {K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌}
    {K₁ : (QCoh (prod W (prod T D)) : SSet.{u + 1}) _⦋0⦌}
    (hK₁ : sheafClass K₁ = pullbackClass (prod.map (𝟙 W) (prod.snd T D)) (sheafClass K)) :
    pullbackClass (prod.map (𝟙 W) (prod.map r (𝟙 D))) (sheafClass K₁) =
      pullbackClass (prod.map (𝟙 W) (prod.snd U D)) (sheafClass K) := by
  have e : prod.map (𝟙 W) (prod.map r (𝟙 D)) ≫ prod.map (𝟙 W) (prod.snd T D) =
      prod.map (𝟙 W) (prod.snd U D) := by
    rw [prod.map_id_comp, prod.map_snd, Category.comp_id]
  rw [← e, hK₁, pullbackClass_sheafClass, pullbackClass_sheafClass, pullbackClass_sheafClass,
    underlyingPullback_comp]
  rfl

omit [Quasicategory (DGAlgebra k)] in
include hq in
/-- **Universal arrows are kept by a change of the base.** -/
theorem isUniversalArrowTo_restrict {W D T U : Prestack k} (r : U ⟶ T)
    (hu : IsUniversallyLeftAdjointable (middleMap W T D))
    {T₁ : (QCoh (prod W (prod T D)) : SSet.{u + 1}) ⊗ (QCoh (prod W (prod T D)) : SSet.{u + 1}) ⟶
      (QCoh (prod W (prod T D)) : SSet.{u + 1})}
    {K₁ : (QCoh (prod W (prod T D)) : SSet.{u + 1}) _⦋0⦌} [(twist T₁ K₁).IsEquivalence]
    {T₂ : (QCoh (prod W (prod U D)) : SSet.{u + 1}) ⊗ (QCoh (prod W (prod U D)) : SSet.{u + 1}) ⟶
      (QCoh (prod W (prod U D)) : SSet.{u + 1})}
    {K₂ : (QCoh (prod W (prod U D)) : SSet.{u + 1}) _⦋0⦌} [(twist T₂ K₂).IsEquivalence]
    (c : twist T₁ K₁ ⋙ sheafPullback (prod.map (𝟙 W) (prod.map r (𝟙 D))) ≅
      sheafPullback (prod.map (𝟙 W) (prod.map r (𝟙 D))) ⋙ twist T₂ K₂)
    {Y : qcohHo.obj (op (prod W (prod T D)))} {N : qcohHo.obj (op (prod T W))}
    (θ : Y ⟶ (twist T₁ K₁).obj ((sheafPullback (middleMap W T D)).obj N))
    (hθ : (sheafPullback (middleMap W T D) ⋙ twist T₁ K₁).IsUniversalArrowTo θ) :
    (sheafPullback (middleMap W U D) ⋙ twist T₂ K₂).IsUniversalArrowTo
      ((sheafPullback (prod.map (𝟙 W) (prod.map r (𝟙 D)))).map θ ≫
        (squareIso (sheafPullback_square (prodMap_middleMap r)) c).hom.app N) := by
  have := hq.1.1
  have := quasicategory_moduleFamily k
  have hml : SSet.leftFibrations (Hom.points (middleMap W T D)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (isPullback_points_middleMap W T D).flip D.property
  have sq : CategoryTheory.IsPullback (Hom.points (prod.map (𝟙 W) (prod.map r (𝟙 D))))
      (Hom.points (middleMap W U D)) (Hom.points (middleMap W T D))
      (Hom.points (prod.map r (𝟙 W))) :=
    isPullback_points_of_bases (isPullback_points_middleMap W T D)
      (isPullback_points_middleMap W U D) (prodMap_middleMap r) (by
        rw [← Category.assoc, prod.map_snd, Category.assoc, prod.map_snd, Category.comp_id])
  exact isUniversalArrowTo_push_comp_equivalence (sheafPullback_square (prodMap_middleMap r)) c
    (fun _ _ η hη => (hu.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback hml sq
      (prodMap_middleMap r) hη) θ hθ

include hq in
/-- **Arrows with invertible transpose are kept by a change of the base**, read with the
isomorphism of the square of the projections. -/
theorem exists_iso_restrict_homEquiv {W D T U : Prestack k} (hW : IsPerfectArtinStack W)
    (r : U ⟶ T) (hr : SSet.leftFibrations (Hom.points r)) :
    ∃ a : sheafPullback (prod.snd W (prod T D)) ⋙
        sheafPullback (prod.map (𝟙 W) (prod.map r (𝟙 D))) ≅
      sheafPullback (prod.map r (𝟙 D)) ⋙ sheafPullback (prod.snd W (prod U D)),
      ∀ {R : qcohHo.obj (op (prod W (prod T D))) ⥤ qcohHo.obj (op (prod T D))}
        (A : sheafPullback (prod.snd W (prod T D)) ⊣ R)
        {R' : qcohHo.obj (op (prod W (prod U D))) ⥤ qcohHo.obj (op (prod U D))}
        (A' : sheafPullback (prod.snd W (prod U D)) ⊣ R')
        {Z : qcohHo.obj (op (prod T D))} {X : qcohHo.obj (op (prod W (prod T D)))}
        {X' : qcohHo.obj (op (prod W (prod U D)))}
        (θ : (sheafPullback (prod.snd W (prod T D))).obj Z ⟶ X)
        (_ : IsIso (A.homEquiv _ _ θ))
        (i : (sheafPullback (prod.map (𝟙 W) (prod.map r (𝟙 D)))).obj X ⟶ X') [IsIso i],
        IsIso (A'.homEquiv _ _ (a.inv.app Z ≫
          (sheafPullback (prod.map (𝟙 W) (prod.map r (𝟙 D)))).map θ ≫ i)) :=
  ⟨eqToIso (sheafPullback_square (prod.map_snd (𝟙 W) (prod.map r (𝟙 D)))),
    fun A _ A' _ _ _ θ hθ i _ =>
      isIso_homEquiv_push (hasPointwisePushforward_prodSnd hq hW _)
        (leftFibrations_dgPointsMap _ (MorphismProperty.of_isPullback
          (P := SSet.leftHornInclusions.{u + 1}.rlp)
          (isPullback_points_of_bases (isPullback_points_prodFst T D)
            (isPullback_points_prodFst U D) (prod.map_fst r (𝟙 D))
            ((prod.map_snd _ _).trans (Category.comp_id _))).flip hr))
        (isPullback_dgPoints_of_bases (isPullback_points_prodSnd W (prod T D))
          (isPullback_points_prodSnd W (prod U D)) (prod.map_snd _ _)
          ((prod.map_fst _ _).trans (Category.comp_id _))) (prod.map_snd _ _) A A' θ hθ i⟩

include hq in
/-- **The agreement of universal and couniversal arrows descends from a cover of the base.** -/
theorem universal_iff_isIso_of_bases {W D T : Prestack k} (hW : IsPerfectArtinStack W)
    {ι : Type (u + 1)} {U : ι → Prestack k} (r : ∀ j, U j ⟶ T)
    (hr : ∀ j, SSet.leftFibrations (Hom.points (r j)))
    (hu : IsUniversallyLeftAdjointable (middleMap W T D))
    {T₁ : (QCoh (prod W (prod T D)) : SSet.{u + 1}) ⊗ (QCoh (prod W (prod T D)) : SSet.{u + 1}) ⟶
      (QCoh (prod W (prod T D)) : SSet.{u + 1})}
    {K₁ : (QCoh (prod W (prod T D)) : SSet.{u + 1}) _⦋0⦌} [(twist T₁ K₁).IsEquivalence]
    {T' : ∀ j, (QCoh (prod W (prod (U j) D)) : SSet.{u + 1}) ⊗
      (QCoh (prod W (prod (U j) D)) : SSet.{u + 1}) ⟶
        (QCoh (prod W (prod (U j) D)) : SSet.{u + 1})}
    {K' : ∀ j, (QCoh (prod W (prod (U j) D)) : SSet.{u + 1}) _⦋0⦌}
    [∀ j, (twist (T' j) (K' j)).IsEquivalence]
    (c : ∀ j, twist T₁ K₁ ⋙ sheafPullback (prod.map (𝟙 W) (prod.map (r j) (𝟙 D))) ≅
      sheafPullback (prod.map (𝟙 W) (prod.map (r j) (𝟙 D))) ⋙ twist (T' j) (K' j))
    {R : qcohHo.obj (op (prod W (prod T D))) ⥤ qcohHo.obj (op (prod T D))}
    (A : sheafPullback (prod.snd W (prod T D)) ⊣ R)
    {R' : ∀ j, qcohHo.obj (op (prod W (prod (U j) D))) ⥤ qcohHo.obj (op (prod (U j) D))}
    (A' : ∀ j, sheafPullback (prod.snd W (prod (U j) D)) ⊣ R' j)
    [∀ j, ((sheafPullback (middleMap W (U j) D) ⋙ twist (T' j) (K' j)) ⋙ R' j).IsEquivalence]
    (hσ : ∀ {X Y : qcohHo.obj (op (prod T W))} (f : X ⟶ Y),
      (∀ j, IsIso ((sheafPullback (prod.map (r j) (𝟙 W))).map f)) → IsIso f)
    (hτ : ∀ {X Y : qcohHo.obj (op (prod T D))} (f : X ⟶ Y),
      (∀ j, IsIso ((sheafPullback (prod.map (r j) (𝟙 D))).map f)) → IsIso f)
    (hex : ∀ Z, ∃ (N : qcohHo.obj (op (prod T W)))
      (θ : (sheafPullback (prod.snd W (prod T D))).obj Z ⟶
        (sheafPullback (middleMap W T D) ⋙ twist T₁ K₁).obj N),
      (sheafPullback (middleMap W T D) ⋙ twist T₁ K₁).IsUniversalArrowTo θ)
    (Z : qcohHo.obj (op (prod T D))) (N : qcohHo.obj (op (prod T W)))
    (θ : (sheafPullback (prod.snd W (prod T D))).obj Z ⟶
      (sheafPullback (middleMap W T D) ⋙ twist T₁ K₁).obj N) :
    (sheafPullback (middleMap W T D) ⋙ twist T₁ K₁).IsUniversalArrowTo θ ↔
      IsIso (A.homEquiv _ _ θ) := by
  choose a ha using fun j => exists_iso_restrict_homEquiv hq hW (D := D) (r j) (hr j)
  exact universal_iff_isIso_of_restrictions A
    (qj := fun j => sheafPullback (middleMap W (U j) D) ⋙ twist (T' j) (K' j)) A'
    (σ := fun j => sheafPullback (prod.map (r j) (𝟙 W)))
    (τ := fun j => sheafPullback (prod.map (r j) (𝟙 D)))
    (ρ := fun j => sheafPullback (prod.map (𝟙 W) (prod.map (r j) (𝟙 D))))
    a (fun j => squareIso (sheafPullback_square (prodMap_middleMap (r j))) (c j)) hex
    (fun _ _ θ hθ j => (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      (isUniversalArrowTo_restrict hq (r j) hu (c j) θ hθ))
    (fun _ _ θ hθ j => ha j A (A' j) θ hθ _)
    (fun j _ _ θ => universal_iff_isIso_of_isEquivalence (A' j) θ) hσ hτ Z N θ

variable {W D : Prestack k}
  (hW : IsPerfectArtinStack W) (w₀ : point k ⟶ W)
  {K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle (prod W D) K)
  {S₀ : underlyingQCat (qcohMonoidal hq (prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
  (adj₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) S₀)
  {T₀ : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
    (QCoh (prod W D) : SSet.{u + 1})}
  (hT₀ : (qcohMonoidal hq (prod W D)).IsTensorProduct T₀)
  (hΦ : InfinityCat.IsEquivalence (X := (QCoh W : SSet.{u + 1})) (Y := (QCoh D : SSet.{u + 1}))
    (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T₀) ≫ S₀.hom))
  (T : Prestack k)
  {T₁ : (QCoh (prod W (prod T D)) : SSet.{u + 1}) ⊗ (QCoh (prod W (prod T D)) : SSet.{u + 1}) ⟶
    (QCoh (prod W (prod T D)) : SSet.{u + 1})}
  (hT₁ : (qcohMonoidal hq (prod W (prod T D))).IsTensorProduct T₁)
  {K₁ : (QCoh (prod W (prod T D)) : SSet.{u + 1}) _⦋0⦌}
  (hK₁ : sheafClass K₁ = pullbackClass (prod.map (𝟙 W) (prod.snd T D)) (sheafClass K))

include hW w₀ hK adj₀ hT₀ hΦ hT₁ hK₁ in
/-- The relative transform is an equivalence on homotopy categories. -/
theorem isEquivalence_relativeKernel_ho
    {R : qcohHo.obj (op (prod W (prod T D))) ⥤ qcohHo.obj (op (prod T D))}
    (A : sheafPullback (prod.snd W (prod T D)) ⊣ R) :
    ((sheafPullback (middleMap W T D) ⋙ twist T₁ K₁) ⋙ R).IsEquivalence := by
  have := hq.1.1
  have := quasicategory_moduleFamily k
  have hL : IsLineBundle (prod W (prod T D)) K₁ :=
    isLineBundle_of_sheafClass_pullback hq _ hK hK₁
  have := isEquivalence_twist hq hT₁ hL
  have hu : IsUniversallyLeftAdjointable (middleMap W T D) :=
    (isUniversallyLeftAdjointable_toPoint_of_kernel hq hW w₀ hK adj₀ hT₀ hΦ).of_isPullback
      (g := toPoint (prod T W)) D.property (isPullback_points_middleMap W T D).flip
  have : (sheafPullback (middleMap W T D)).IsRightAdjoint :=
    Functor.IsUniversalArrowTo.isRightAdjoint fun M => by
      obtain ⟨N, η, hη, -⟩ := hu.exists_isKeptUniversal (isEquivalence_toAnimated k) M
      exact ⟨N, η, hη⟩
  let q := sheafPullback (middleMap W T D) ⋙ twist T₁ K₁
  have hex : ∀ Z : qcohHo.obj (op (prod T D)), ∃ (N : qcohHo.obj (op (prod T W)))
      (θ : (sheafPullback (prod.snd W (prod T D))).obj Z ⟶ q.obj N),
      q.IsUniversalArrowTo θ := fun Z =>
    ⟨_, _, (Adjunction.ofIsRightAdjoint q).isUniversalArrowTo_unit _⟩
  -- the slices
  let U := fun t : (dgPoints T : SSet.{u + 1}) _⦋0⦌ => pointSlice T t.1.1
  let r : ∀ t, U t ⟶ T := fun t => pointSlice.toBase T t.1.1
  let ρ := fun t => prod.map (𝟙 W) (prod.map (r t) (𝟙 D))
  choose S adjS hS using fun t => exists_cocontinuous_pushforward_prodSnd hq hW (prod (U t) D)
  choose T' hT' using fun t =>
    FoundationalLemmas.exists_isTensorProduct (qcohMonoidal hq (prod W (prod (U t) D)))
  let K' := fun t => (underlyingPullback (ρ t)).app (op ⦋0⦌) K₁
  have hc := fun t => nonempty_twist_comp_sheafPullback_iso hq (ρ t) hT₁ (hT' t) (K' := K' t)
    (pullbackClass_sheafClass (ρ t) K₁).symm
  let c := fun t => (hc t).some
  let R' : ∀ t, qcohHo.obj (op (prod W (prod (U t) D))) ⥤ qcohHo.obj (op (prod (U t) D)) :=
    fun t => HoCat.functor (S t)
  let A' : ∀ t, sheafPullback (prod.snd W (prod (U t) D)) ⊣ R' t :=
    fun t => (adjS t).homotopyCategoryAdjunction
  have := fun t => isEquivalence_twist hq (hT' t) (hL.pullback (ρ t))
  have : ∀ t, ((sheafPullback (middleMap W (U t) D) ⋙ twist (T' t) (K' t)) ⋙
      R' t).IsEquivalence := fun t =>
    isEquivalence_relativeKernel_affine hq hW hK adj₀ hT₀ hΦ
      (pointSlice.isStronglyInitial_identityDGPoint T t (isEquivalence_toAnimated k)) (adjS t)
      (hS t) (hT' t)
      ((pullbackClass_sheafClass (ρ t) K₁).symm.trans (pullbackClass_prodMap (r t) hK₁))
  exact isEquivalence_of_universal_iff A hex (universal_iff_isIso_of_bases hq hW r
    (fun t => pointSlice.leftFibrations_points T t.1.1) hu c A A'
    (fun f hf => isIso_of_forall_sheafPullback_slice_prod f hf)
    (fun f hf => isIso_of_forall_sheafPullback_slice_prod f hf) hex)

include hW w₀ hK adj₀ hT₀ hΦ hT₁ hK₁ in
/-- **The relative transform over every base is an equivalence.** -/
theorem isEquivalence_relativeKernel
    {S : underlyingQCat (qcohMonoidal hq (prod W (prod T D))) ⟶
      underlyingQCat (qcohMonoidal hq (prod T D))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod T D))
      (D := qcohMonoidal hq (prod W (prod T D)))
      (isSymMonFunctor_pullback hq (prod.snd W (prod T D)))) S) :
    InfinityCat.IsEquivalence (X := (QCoh (prod T W) : SSet.{u + 1}))
      (Y := (QCoh (prod T D) : SSet.{u + 1}))
      (underlyingPullback (middleMap W T D) ≫ (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S.hom) := by
  have hQ : ∀ X : Prestack k, Quasicategory (QCoh X : SSet.{u + 1}) :=
    fun X => (underlyingQCat (qcohMonoidal hq X)).property
  have := hQ (prod T W)
  have := hQ (prod T D)
  have := hQ (prod W (prod T D))
  have hL : IsLineBundle (prod W (prod T D)) K₁ :=
    isLineBundle_of_sheafClass_pullback hq _ hK hK₁
  obtain ⟨-, K', -, hK'⟩ := isLineBundle_iff_sheafClass.1 hL
  obtain ⟨e⟩ := sheafClass_mul_eq_one_iff.1 hK'
  obtain ⟨S', adj', hS'⟩ := exists_cocontinuous_pushforward_prodSnd hq hW (prod T D)
  have hco : ∀ X : Prestack k, SSet.IsCocomplete.{u} (QCoh X : SSet.{u + 1}) := isCocomplete_qcoh
  have hS : SSet.PreservesSmallColimits.{u} S.hom :=
    preservesSmallColimits_of_areNaturallyEquivalent
      (fun K hK => hasColimitsOfShape_of_isCocomplete (hco (prod T D)) hK) hS'
      (adj'.areNaturallyEquivalent_right adj (areNaturallyEquivalent_refl _))
  let F : underlyingQCat (qcohMonoidal hq (prod T W)) ⟶
      underlyingQCat (qcohMonoidal hq (prod T D)) :=
    ObjectProperty.homMk (underlyingPullback (middleMap W T D) ≫
      (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S.hom)
  have hF : SSet.PreservesSmallColimits.{u} F.hom :=
    PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_underlyingPullback_field _)
      (PresentableObj.preservesSmallColimits_comp
        (LanglandsSpectral.RankOne.isEquivalence_tensor_const
          (C := qcohMonoidal hq (prod W (prod T D))) hT₁ e).preservesSmallColimits hS)
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (prod T W))).obj := hQ _
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (prod T D))).obj := hQ _
  have hb : ∀ n m, Small.{u} ((∂Δ[n + 1] : SSet.{u + 1}).obj m) := fun n m => inferInstance
  refine isEquivalence_of_homotopyCategory F
    (fun n => hasColimitsOfShape_of_isCocomplete (hco (prod T W)) (hb n))
    (fun n => (preservesSmallColimits_iff _).1 hF _ (hb n)) ?_
  let R : qcohHo.obj (op (prod W (prod T D))) ⥤ qcohHo.obj (op (prod T D)) := HoCat.functor S
  have h : ((sheafPullback (middleMap W T D) ⋙ twist T₁ K₁) ⋙ R).IsEquivalence :=
    isEquivalence_relativeKernel_ho hq hW w₀ hK adj₀ hT₀ hΦ T hT₁ hK₁
      adj.homotopyCategoryAdjunction
  have he := hoFunctor_map_kernel (middleMap W T D) T₁ K₁ S.hom
  change (hoFunctor.map (underlyingPullback (middleMap W T D) ≫
    (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S.hom)).toFunctor.IsEquivalence
  rw [he]
  exact h

end LanglandsTheory
