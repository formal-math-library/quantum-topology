import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.AdjointableOfRightAdjoint
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Affine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CouniversalBaseChange

/-!
# The dual of a perfect stack is universally left adjointable

Let the transform of a line bundle on `W × D` be an equivalence, `W` a perfect stack with a
rational point.  Over an affine `U` every sheaf then has a universal arrow to pullback to
`W × (U × D)` followed by the twist.  Restricted along the point these give left adjoints of
pullback along `U × D ⟶ U`, so `D` is universally left adjointable over the point.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2;
Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsTheory.isRightAdjoint_sheafPullback_prodFst_affine`: the left adjoints over affines.
* `LanglandsTheory.isUniversallyLeftAdjointable_toPoint_of_kernel`: universal left adjointability.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

omit [Quasicategory (DGAlgebra k)] in
include hq in
/-- Arrows kept by the change to the path replacement are kept by the strict base change along a
left fibration. -/
theorem isKeptUniversal_of_toPathReplacement {X U V T : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
    {a : T ⟶ X} {b : T ⟶ U} (hf : SSet.leftFibrations f.hom.left)
    (h : CategoryTheory.IsPullback a.hom.left b.hom.left f.hom.left g.hom.left)
    (w : a ≫ f = b ≫ g) {M : qcohHo.obj (op X)} {N : qcohHo.obj (op V)}
    {η : M ⟶ (sheafPullback f).obj N}
    (hη : IsKeptUniversal (fibreProduct.toPathReplacement_proj f g).symm η) :
    IsKeptUniversal w η := by
  have := hq.1.1
  have := quasicategory_moduleFamily k
  have := (isPointwiseEquivalence_lift_left hf h w).isEquivalence_qcohHo_map
  have := isEquivalence_qcohHo_map_incl g
  have key := (isKeptUniversal_cube_iff (κ := 𝟙 X) (ι := 𝟙 V)
    (κ' := fibreProduct.lift a b w) (ι' := pathReplacement.incl g)
    (fibreProduct.toPathReplacement_proj f g).symm w (by simp)
    (lift_toPathReplacement g f a b w) (by rw [fibreProduct.lift_fst, Category.comp_id])
    ((pathReplacement.incl_proj g).trans (Category.comp_id g).symm) η).2 hη
  rw [IsKeptUniversal] at key ⊢
  have hn := CategoryTheory.Functor.congr_hom (sheafPullback_id X) η
  simp only [hn, Functor.map_comp, eqToHom_map, Functor.id_map, Category.assoc,
    eqToHom_trans] at key
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).1 key

variable {W D U : Prestack k} (hW : IsPerfectArtinStack W) (w₀ : point k ⟶ W)
  {K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle (prod W D) K)
  {S₀ : underlyingQCat (qcohMonoidal hq (prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
  (adj₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) S₀)
  {T₀ : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
    (QCoh (prod W D) : SSet.{u + 1})}
  (hT₀ : (qcohMonoidal hq (prod W D)).IsTensorProduct T₀)
  (hΦ : InfinityCat.IsEquivalence (X := (QCoh W : SSet.{u + 1})) (Y := (QCoh D : SSet.{u + 1}))
    (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T₀) ≫ S₀.hom))

include w₀ hW hK hT₀ adj₀ hΦ in
/-- **Pullback from an affine prestack to its product with `D` has a left adjoint.** -/
theorem isRightAdjoint_sheafPullback_prodFst_affine {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) : (sheafPullback (prod.fst U D)).IsRightAdjoint := by
  have := hq.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨S, adj, hS⟩ := exists_cocontinuous_pushforward_prodSnd hq hW (prod U D)
  obtain ⟨T₁, hT₁⟩ := FoundationalLemmas.exists_isTensorProduct (qcohMonoidal hq (prod W (prod U D)))
  let γ := prod.lift (𝟙 U) (toPoint U ≫ w₀)
  let γ' := prod.lift (toPoint (prod U D) ≫ w₀) (𝟙 (prod U D))
  obtain ⟨T', hT'⟩ := FoundationalLemmas.exists_isTensorProduct (qcohMonoidal hq (prod U D))
  let K₁ := (underlyingPullback (prod.map (𝟙 W) (prod.snd U D))).app (op ⦋0⦌) K
  let K' := (underlyingPullback γ').app (op ⦋0⦌) K₁
  have hK₁ : IsLineBundle (prod W (prod U D)) K₁ := hK.pullback _
  have := isEquivalence_twist hq hT₁ hK₁
  have := isEquivalence_twist hq hT' (hK₁.pullback γ')
  obtain ⟨c⟩ := nonempty_twist_comp_sheafPullback_iso hq γ' hT₁ hT' (K' := K')
    (pullbackClass_sheafClass γ' K₁).symm
  let R : qcohHo.obj (op (prod W (prod U D))) ⥤ qcohHo.obj (op (prod U D)) := HoCat.functor S
  let A : sheafPullback (prod.snd W (prod U D)) ⊣ R := adj.homotopyCategoryAdjunction
  have hΦU : ((sheafPullback (middleMap W U D) ⋙ twist T₁ K₁) ⋙ R).IsEquivalence :=
    isEquivalence_relativeKernel_affine hq hW hK adj₀ hT₀ hΦ hy adj hS hT₁
      (pullbackClass_sheafClass _ K).symm
  -- the section is kept
  have wγ : γ' ≫ middleMap W U D = prod.fst U D ≫ γ := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst, Category.comp_id,
        ← Category.assoc, prod.lift_snd, Category.id_comp]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd, prod.lift_fst,
        ← Category.assoc]
      exact congrArg (· ≫ w₀) (toPoint_ext _ _)
  have sγ : CategoryTheory.IsPullback (Hom.points γ') (Hom.points (prod.fst U D))
      (Hom.points (middleMap W U D)) (Hom.points γ) :=
    isPullback_points_of_bases (isPullback_points_middleMap W U D) (isPullback_points_prodFst U D)
      wγ (by rw [← Category.assoc, prod.lift_snd, Category.id_comp])
  have hγ : HasPointwisePushforward (pathReplacement.proj γ) := by
    have hT := isEquivalence_toAnimated k
    have hP := InfinityCat.pathFibreProduct.trivialFibrations_snd_id γ.hom (prod U W).property
    have hR : ∃ x : (pathReplacement γ).points _⦋0⦌, IsStronglyInitial x := by
      refine ⟨(Hom.points (pathReplacement.incl γ)).app _ y.1.1,
        (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration hP _).1 ?_⟩
      exact (congrArg (fun m : U ⟶ U => IsStronglyInitial ((Hom.points m).app (op ⦋0⦌) y.1.1))
        (pathReplacement.incl_snd γ)).mpr
          ((isEquivalence_dgPoints_fst hT U).isStronglyInitial_app hy)
    have hl := pathReplacement.leftFibrations_dgPoints γ
    obtain ⟨-, -, -, h, -⟩ := exists_affinePushforward (pathReplacement.proj γ) hl
      (isAffineMorphism_dgPointsMap_of_isStronglyInitial hT
        (isPerfectArtinStack_prod (isPerfectArtinStack_of_isStronglyInitial hy) hW).1.2.1 _ hl hR)
      (underlyingQCat (qcohMonoidal hq (prod U W))).property
      (underlyingQCat (qcohMonoidal hq (pathReplacement γ))).property
    exact h
  have hr : (sheafPullback (prod.fst U D) ⋙ twist T' K').IsRightAdjoint := by
    refine Functor.IsUniversalArrowTo.isRightAdjoint fun Z => ?_
    obtain ⟨N, θ, hθ⟩ := exists_universal_of_isEquivalence A
      (q := sheafPullback (middleMap W U D) ⋙ twist T₁ K₁) Z
    have e : sheafPullback (prod.snd W (prod U D)) ⋙ sheafPullback γ' = 𝟭 _ := by
      rw [← sheafPullback_comp, prod.lift_snd, sheafPullback_id]
    have hu := isUniversalArrowTo_push_comp_equivalence (sheafPullback_square wγ) c
      (fun _ _ η hη => isKeptUniversal_of_toPathReplacement hq
        (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
          (isPullback_points_middleMap W U D).flip D.property) sγ wγ
        (isKeptUniversal_of_hasPointwisePushforward hq.1
          (hq.1.of_isPullback isPullback_moduleOneProj) _ γ hγ hη)) θ hθ
    exact ⟨_, _, (Functor.IsUniversalArrowTo.precomp_iff
      (eqToHom (CategoryTheory.Functor.congr_obj e Z).symm) _).2 hu⟩
  let E := (twist T' K').asEquivalence
  exact Functor.isRightAdjoint_of_iso
    (Functor.associator (sheafPullback (prod.fst U D)) (twist T' K') E.inverse ≪≫
      Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫ Functor.rightUnitor _)

include hW hK hT₀ adj₀ hΦ w₀ in
/-- **`D` is universally left adjointable over the point.** -/
theorem isUniversallyLeftAdjointable_toPoint_of_kernel :
    IsUniversallyLeftAdjointable (toPoint D) := by
  have := hq.1.1
  have := quasicategory_moduleFamily k
  refine IsUniversallyLeftAdjointable.of_isRightAdjoint (isEquivalence_toAnimated k) fun A t => ?_
  obtain rfl : t = toPoint (Spec A) := toPoint_ext _ _
  obtain ⟨c, hc, -⟩ := exists_iso_fibreProduct_prod (W := Spec A) (toPoint D)
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated k)
    (Y := Spec A) ⟨_, InfinityCat.HomInitial.isStronglyInitial_identity A⟩
  have := isRightAdjoint_sheafPullback_prodFst_affine hq hW w₀ hK adj₀ hT₀ hΦ hy
  have : (sheafPullback c.hom).IsEquivalence :=
    (Cat.equivOfIso (qcohHo.mapIso c.op)).isEquivalence_functor
  rw [← hc, sheafPullback_comp]
  infer_instance

end LanglandsTheory
