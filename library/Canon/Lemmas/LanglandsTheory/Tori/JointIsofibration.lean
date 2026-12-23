import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.LanglandsTheory.Tori.KeepPair
import Canon.Lemmas.LanglandsTheory.Tori.SatakeTransfer
import Canon.Lemmas.LanglandsTheory.Tori.ScalarsIsofibration

/-!
# Colours and scalars of the automorphic family jointly form an isofibration

On all sheaves on the global spaces, restriction to the colours of the factorisation part and to
the scalars, over the operators, is fibred in isofibrations, and half-twistedness passes along the
invertible edges of a fibre.  So when the automorphic family is a coCartesian fibration, its
colours and scalars jointly form an isofibration.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4; Lurie,
*Higher Topos Theory*, 2.4.6.5.

## Main results

* `LanglandsTheory.isIsofibration_automorphicJoint`: the isofibration.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

omit [CharZero k] in
/-- Colours and scalars are different positions. -/
theorem algebraEmbedding_ne_scalarEmbedding (X : HeckeActionOperad.{u + 1}) :
    ∀ a b, HeckeActionOperad.algebraEmbedding.toFun X a ≠
      HeckeActionOperad.scalarEmbedding.toFun X b := fun a b h => by
  have h' := congrArg Fin.val h
  change a.val = X.points.index.card + b.val at h'
  have : a.val < X.points.index.card := a.isLt
  omega

omit [CharZero k] in
/-- The kept scalar dg points are among the global ones. -/
theorem mono_keptScalarDgPoints : Mono (keptScalarDgPoints χ hχ) :=
  mono_of_scalarPoints _ (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)

/-- Restriction of all sheaves to colours and scalars, over the operators. -/
abbrev allSheavesPair : globalHeckeSheaves χ hχ ⟶
    pullback (pullback.snd (scalarFamily.proj k) (nerveMap HeckeActionOperad.scalarPart.{u + 1}) ≫
      nerveMap HeckeActionOperad.algebraPart.{u + 1}) (localProjection k H X) :=
  keepPair HeckeActionOperad.algebraEmbedding HeckeActionOperad.scalarEmbedding (moduleFamilyProj k)
    (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (keptScalarDgPoints χ hχ) (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)

/-- Colours and scalars of the automorphic family, over the operators. -/
abbrev automorphicJoint : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
    pullback (pullback.snd (scalarFamily.proj k) (nerveMap HeckeActionOperad.scalarPart.{u + 1}) ≫
      nerveMap HeckeActionOperad.algebraPart.{u + 1}) (automorphicFamily.proj k H X) :=
  pullback.lift (automorphicScalarBase hχ) (globalAutomorphicFamily.keepColours χ hχ)
    (automorphicScalarBase_algebraPart hχ)

/-- It lies over the operators. -/
theorem automorphicJoint_proj :
    automorphicJoint χ hχ ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
      globalAutomorphicFamily.proj χ hχ := by
  rw [pullback.lift_fst_assoc]
  exact automorphicScalarBase_snd hχ

/-- The half-twisted colours among all, next to the scalars. -/
abbrev jointInclusion (k H : Type u) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] :
    pullback (pullback.snd (scalarFamily.proj k) (nerveMap HeckeActionOperad.scalarPart.{u + 1}) ≫
        nerveMap HeckeActionOperad.algebraPart.{u + 1}) (automorphicFamily.proj k H X) ⟶
      pullback (pullback.snd (scalarFamily.proj k) (nerveMap HeckeActionOperad.scalarPart.{u + 1}) ≫
        nerveMap HeckeActionOperad.algebraPart.{u + 1}) (localProjection k H X) :=
  pullback.map _ _ _ _ (𝟙 _) (automorphicFamily k H X).ι (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans rfl)

/-- The half-twisted colours are among all. -/
theorem mono_jointInclusion (k H : Type u) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] :
    Mono (jointInclusion k H X) := by
  have h₁ : jointInclusion k H X ≫ pullback.fst _ _ = pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have h₂ : jointInclusion k H X ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (automorphicFamily k H X).ι := pullback.lift_snd _ _ _
  refine ⟨fun a b h => pullback.hom_ext ?_ ((cancel_mono (automorphicFamily k H X).ι).1 ?_)⟩
  · exact (congrArg (a ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) h).trans ((Category.assoc _ _ _).trans
        (congrArg (b ≫ ·) h₁))))
  · exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) h₂.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) h).trans
        ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) h₂).trans
          (Category.assoc _ _ _).symm)))))

/-- The restriction of the family followed by the inclusion is that of all sheaves. -/
theorem automorphicJoint_comp_inclusion :
    automorphicJoint χ hχ ≫ jointInclusion k H X =
      (globalAutomorphicFamily χ hχ).ι ≫ allSheavesPair χ hχ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.comp_id _).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm)
    refine pullback.hom_ext ?_ ?_
    · exact (pullback.lift_fst _ _ _).trans (Eq.symm ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))
    · exact (pullback.lift_snd _ _ _).trans (Eq.symm ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (Subcomplex.lift_ι _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm)

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

include hG hL in
/-- Restriction of all sheaves to colours and scalars is an inner fibration. -/
theorem innerFibration_allSheavesPair : InnerFibration (allSheavesPair χ hχ) :=
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := mono_keptColourDgPoints χ hχ
  have := mono_keptScalarDgPoints χ hχ
  innerFibration_keepPair HeckeActionOperad.algebraEmbedding HeckeActionOperad.scalarEmbedding
    (moduleFamilyProj k) (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
    (pullback.lift_snd _ _ _) (keptScalarDgPoints χ hχ) (keptScalarDgPoints_operations χ hχ)
    (pullback.lift_snd _ _ _) algebraEmbedding_ne_scalarEmbedding
    (isCoCartesianFibration_moduleFamilyProj k)
    (fun _ _ h₀ hn _ => extendsFromParts_horn _ _ (leftFibrations_globalOperations χ hχ hG)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
      h₀ hn)
    (fun _ _ h₀ hn _ => extendsFromParts_horn _ _ (leftFibrations_localOperations hL)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
      h₀ hn)
    (fun _ _ h₀ hn _ => extendsFromParts_horn _ _ leftFibrations_scalarPairs
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
      h₀ hn)

include hG hL in
/-- Colours and scalars of the automorphic family are jointly an inner fibration. -/
theorem innerFibration_automorphicJoint : InnerFibration (automorphicJoint χ hχ) := by
  have := innerFibration_allSheavesPair χ hχ hG hL
  have := mono_jointInclusion k H X
  have : InnerFibration (globalAutomorphicFamily χ hχ).ι := innerFibration_fullSubcomplex_ι _
  have : InnerFibration (automorphicJoint χ hχ ≫ jointInclusion k H X) :=
    ⟨(automorphicJoint_comp_inclusion χ hχ).symm ▸
      innerFibrations.comp_mem (globalAutomorphicFamily χ hχ).ι _
        InnerFibration.mem InnerFibration.mem⟩
  exact innerFibration_of_comp_mono _ (jointInclusion k H X)

include hG hL in
/-- **Colours and scalars of the automorphic family jointly form an isofibration** when the family
is a coCartesian fibration over the operators. -/
theorem isIsofibration_automorphicJoint
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) :
    InfinityCat.IsIsofibration (automorphicJoint χ hχ) := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := mono_keptColourDgPoints χ hχ
  have := mono_keptScalarDgPoints χ hχ
  have := innerFibration_allSheavesPair χ hχ hG hL
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have hL' : InnerFibration (localProjection k H X) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
  have : InnerFibration (globalProjection χ hχ) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_globalOperations χ hχ hG)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
  have := innerFibration_scalarFamily_proj k
  have hB : InnerFibration (automorphicFamily.proj k H X) := by
    have : InnerFibration (automorphicFamily k H X).ι := innerFibration_fullSubcomplex_ι _
    exact ⟨innerFibrations.comp_mem (automorphicFamily k H X).ι (localProjection k H X)
      InnerFibration.mem hL'.mem⟩
  have := innerFibration_automorphicJoint χ hχ hG hL
  have : InnerFibration (pullback.fst (pullback.snd (scalarFamily.proj k)
      (nerveMap HeckeActionOperad.scalarPart.{u + 1}) ≫
        nerveMap HeckeActionOperad.algebraPart.{u + 1}) (automorphicFamily.proj k H X) ≫
      pullback.snd _ _) :=
    ⟨innerFibrations.comp_mem _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip InnerFibration.mem)
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) InnerFibration.mem)⟩
  refine Sections.isIsofibration_of_fibrewise _ (automorphicJoint_proj χ hχ) hA fun s => ?_
  have := hA.1
  refine ⟨inferInstance, inferInstance, innerFibration_fibreMap_of_comp _ _ s, fun x y f hf => ?_⟩
  obtain ⟨-, -, -, hlift⟩ := isIsofibration_fibreMap_keepPair HeckeActionOperad.algebraEmbedding
    HeckeActionOperad.scalarEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (keptScalarDgPoints χ hχ)
    (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    algebraEmbedding_ne_scalarEmbedding (isCoCartesianFibration_moduleFamilyProj k) s
  -- the edge among all sheaves
  let jA : (fibre (globalAutomorphicFamily.proj χ hχ) s : SSet.{u + 1}) ⟶
      tupleFibre (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
        (moduleFamilyProj k) s :=
    fibreMap (globalAutomorphicFamily χ hχ).ι rfl s
  let m := jointInclusion k H X
  have hm : m ≫ pullback.fst _ _ ≫ pullback.snd _ _ = pullback.fst _ _ ≫ pullback.snd _ _ :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.snd _ _) ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))
  let jB := fibreMap m hm s
  have hj : fibreMap (automorphicJoint χ hχ) (automorphicJoint_proj χ hχ) s ≫ jB =
      jA ≫ fibreMap (allSheavesPair χ hχ) (keepPair_proj _ _ _ _ _ _ _ _ _) s :=
    fibreMap_square _ _ _ _ (automorphicJoint_comp_inclusion χ hχ) s
  have hn := fun {d : SimplexCategoryᵒᵖ} (z : (fibre (globalAutomorphicFamily.proj χ hχ) s :
      SSet.{u + 1}).obj d) => ConcreteCategory.congr_hom (NatTrans.congr_app hj d) z
  obtain ⟨I⟩ := hf
  obtain ⟨x', e, ⟨J⟩, hef⟩ := hlift (jA.app _ x) (jB.app _ y) ((f.map jB).ofEq (hn x) rfl)
    ⟨(I.map jB).ofEq rfl⟩
  -- its end is half-twisted
  obtain ⟨v, hv⟩ := exists_toFibre_eq (jA.app _ x)
  obtain ⟨v', rfl⟩ := exists_toFibre_eq x'
  obtain ⟨γ, hγ, -⟩ := exists_toFibre_homMk_eq (e.ofEq hv.symm rfl) ⟨J.ofEq rfl⟩
  have hxA : IsHalfTwistedOnCurve χ hχ (jA.app _ x).1 ∧
      IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ (jA.app _ x).1) := by
    have h := x.1.2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h
  let x'' := (toFibre (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
    (moduleFamilyProj k) s).app _ v'
  have hkeep : IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x''.1) := by
    have h₁ : (allSheavesPair χ hχ).app _ x''.1 = m.app _ y.1 :=
      congrArg Subtype.val ((congrArg _ e.tgt_eq.symm).trans ((δ_naturality_apply _ 0
        e.edge).trans ((congrArg _ hef).trans ((f.map jB).ofEq (hn x) rfl).tgt_eq)))
    have k₁ : allSheavesPair χ hχ ≫ pullback.snd _ _ = globalHeckeSheaves.keepColours χ hχ :=
      pullback.lift_snd _ _ _
    have k₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (automorphicFamily k H X).ι :=
      pullback.lift_snd _ _ _
    have h₂ := (ConcreteCategory.congr_hom (NatTrans.congr_app k₁ _) x''.1).symm.trans
      ((congrArg ((pullback.snd (pullback.snd (scalarFamily.proj k)
          (nerveMap HeckeActionOperad.scalarPart.{u + 1}) ≫
            nerveMap HeckeActionOperad.algebraPart.{u + 1}) (localProjection k H X)).app
              (op ⦋0⦌)) h₁).trans (ConcreteCategory.congr_hom (NatTrans.congr_app k₂ _) y.1))
    have h₃ := ((pullback.snd (pullback.snd (scalarFamily.proj k)
      (nerveMap HeckeActionOperad.scalarPart.{u + 1}) ≫
        nerveMap HeckeActionOperad.algebraPart.{u + 1}) (automorphicFamily.proj k H X)).app _
          y.1).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h₃
    exact Eq.mpr (congrArg IsHalfTwisted h₂) h₃
  have hx' : IsHalfTwistedOnCurve χ hχ x''.1 :=
    isHalfTwistedOnCurve_toFibre χ hχ γ hγ (hv.symm ▸ hxA.1)
  -- the lift in the automorphic family
  let E₀ := e.map (fibre (correspondenceFamily.proj (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
    (moduleFamilyProj k)) s).ι
  have hmem : e.edge.1 ∈ (globalAutomorphicFamily χ hχ).obj _ :=
    mem_fullSubcomplex_of_edge E₀ hxA ⟨hx', hkeep⟩
  let a : (fibre (globalAutomorphicFamily.proj χ hχ) s : SSet.{u + 1}) _⦋1⦌ :=
    ⟨⟨e.edge.1, hmem⟩, e.edge.2⟩
  let d : Edge x ((fibre (globalAutomorphicFamily.proj χ hχ) s : SSet.{u + 1}).δ 0 a) :=
    Edge.mk a (Subtype.ext (Subtype.ext (congrArg Subtype.val e.src_eq :))) rfl
  refine ⟨_, d, IsCoCartesianEdge.invStruct_fibre d ?_, Subtype.ext ?_⟩
  · have hi : InfinityCat.IsInvertibleEdge (Edge.mk' a.1) := by
      refine isInvertibleEdge_fullSubcomplex a.1 ?_
      exact isInvertibleEdge_of_edge_eq (f := E₀) rfl
        ⟨(J.map _).inv, (J.map _).inv, ⟨(J.map _).homInvId⟩, ⟨(J.map _).invHomId⟩⟩
    have : Quasicategory (globalAutomorphicFamily χ hχ : SSet.{u + 1}) :=
      quasicategory_of_innerFibration (globalAutomorphicFamily.proj χ hχ)
    obtain ⟨K⟩ := InfinityCat.IsInvertibleEdge.nonempty_invStruct hi
    exact isCoCartesianEdge_of_isInvertibleEdge hA.1 (Edge.mk' a.1) ⟨K.ofEq rfl⟩
  · have : Mono jB := by
      have : Mono m := mono_jointInclusion k H X
      have : jB ≫ (fibre _ s).ι = (fibre _ s).ι ≫ m := Subcomplex.lift_ι _ _
      exact mono_of_mono_fac this
    exact congrArg Subtype.val ((mono_iff_injective (jB.app _)).1 inferInstance
      ((hn a).trans (hef.trans rfl)))

end LanglandsTheory

end
