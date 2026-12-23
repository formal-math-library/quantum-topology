import Canon.Lemmas.LanglandsSatake.Convolution.AssociatorUnique

/-!
# Classes on the threefold product

Let `P × Q ⟶ U`, `U × R ⟶ W` and `Q × R ⟶ V`, `P × V ⟶ W` be multiplications that agree on
`P × Q × R`.  Classes `μ^* M_W → M_U ⊠ M_R` and `μ^* M_U → M_P ⊠ M_Q` have a composite
`μ^* M_W → M_P ⊠ M_Q ⊠ M_R` on the threefold product, and so have those of the other bracketing.

## Main definitions

* `LanglandsSatake.IsLeftComposite`, `LanglandsSatake.IsRightComposite`: the composites.

## Main results

* `LanglandsSatake.bijOn_gradedComp_externalProduct_left`: composition with the product of a
  universal family and an object is a bijection.
* `LanglandsSatake.existsUnique_isLeftComposite`, `LanglandsSatake.existsUnique_isRightComposite`
* `LanglandsSatake.isAssociatedPairings_iff_of_isComposite`: classes are associated along a map that
  carries one composite to the other.
* `LanglandsSatake.IsLeftComposite.bijOn`: the composite of universal classes is universal.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement SatakeTheory

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_prod
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

section Comparisons

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [CharZero k]

/-- The comparisons `(g × 1)^* (N ⊠ C) ⟶ g^* N ⊠ C` form a natural map, over smooth spaces. -/
private theorem exists_comparison_left_of_eq {P U Q : SmoothSpace k} (hP : P.toOver = X)
    (hU : U.toOver = Y) (hQ : Q.toOver = Z) (μ : P ⟶ U) (g : X ⟶ Y) (hg : HEq μ.map g)
    (C : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ Θ : (externalProduct Y Z).flip.obj C ⋙ modulePullback (prod.map g (𝟙 Z)) ⟶
      modulePullback g ⋙ (externalProduct X Z).flip.obj C,
      ∀ N, IsPairingPullback (a := g) (b := 𝟙 Z) (prod.map g (𝟙 Z)) (externalPairing Y Z N C)
        (externalPairing X Z (transferPullback g N) C) (fun _ => transferUnitOn g N le_rfl)
        (fun _ => AddMonoidHom.id _) (Θ.app N) := by
  subst hP hU hQ
  cases hg
  have e := smoothExternalSystem_tmap_map μ (𝟙 Q)
  rw [SmoothSpace.id_map] at e
  exact exists_comparison_of_eq_map_id μ.map e
    ((smoothExternalSystem k).thetaLeft μ C) fun M => isPairingPullback_thetaLeft μ M C

/-- The comparisons `(g × 1)^* (N ⊠ C) ⟶ g^* N ⊠ C` form a natural map. -/
theorem exists_comparison_left (g : X ⟶ Y) [Smooth g.left]
    (C : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ Θ : (externalProduct Y Z).flip.obj C ⋙ modulePullback (prod.map g (𝟙 Z)) ⟶
      modulePullback g ⋙ (externalProduct X Z).flip.obj C,
      ∀ N, IsPairingPullback (a := g) (b := 𝟙 Z) (prod.map g (𝟙 Z)) (externalPairing Y Z N C)
        (externalPairing X Z (transferPullback g N) C) (fun _ => transferUnitOn g N le_rfl)
        (fun _ => AddMonoidHom.id _) (Θ.app N) := by
  obtain ⟨P, U, hP, hU, μ, h⟩ := exists_smoothSpace_hom g
  obtain ⟨Q, hQ⟩ : ∃ Q : SmoothSpace k, Q.toOver = Z := ⟨⟨Z, inferInstance⟩, rfl⟩
  exact exists_comparison_left_of_eq hP hU hQ μ g h C

end Comparisons

section Classes

variable {k : Type u} [Field k] [CharZero k] {X Y Z D : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [Smooth D.hom] [IsAlgClosed k]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]

/-- Following the product of a universal family with an object is a bijection of the families graded
by codimension. -/
theorem bijOn_gradedComp_externalProduct_left
    (hX : smoothSeparated k X) (hY : smoothSeparated k Y) (hZ : smoothSeparated k Z)
    (g : X ⟶ Y) [Smooth g.left] [Smooth (prod.map g (𝟙 Z)).left] (f : Y ⨯ Z ⟶ D) [Smooth f.left]
    {C : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hC : isQuasicoherentDModule Z C)
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} (hK : isQuasicoherentDModule X K)
    {V : SheafOfModules.{u} (differentialOperatorSheaf Y)} (δ δ' : ℕ)
    (hge : ((directImage g).obj ((singleFunctor _ 0).obj K)).IsGE (-(δ' : ℤ)))
    (hle : ∃ b : ℤ, ((directImage g).obj ((singleFunctor _ 0).obj K)).IsLE b)
    {ψ : ∀ n, Abelian.Ext ((modulePullback g).obj V) K n}
    (hψ : ψ ∈ codimensionClasses g δ' V K)
    (huniv : ∀ W, Set.BijOn (fun h : W ⟶ V => gradedPre ((modulePullback g).map h) ψ) Set.univ
      (codimensionClasses g δ' W K : Set _))
    (hq : ∀ q, ((directImage f).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage (prod.map g (𝟙 Z))).obj ((singleFunctor _ 0).obj
        (((externalProduct X Z).obj K).obj C)))))).IsGE (-(δ : ℤ)))
    {θ : (modulePullback (prod.map g (𝟙 Z))).obj (((externalProduct Y Z).obj V).obj C) ⟶
      ((externalProduct X Z).obj ((modulePullback g).obj V)).obj C}
    (hθ : IsPairingPullback (prod.map g (𝟙 Z)) (externalPairing Y Z V C)
      (externalPairing X Z (transferPullback g V) C) (fun _ => transferUnitOn g V le_rfl)
      (fun O => restrictDSection C (le_of_eq rfl : (𝟙 Z : Z ⟶ Z).left ⁻¹ᵁ O ≤ O)) θ)
    (W : SheafOfModules.{u} (differentialOperatorSheaf D))
    {γ : (modulePullback (prod.map g (𝟙 Z) ≫ f)).obj W ⟶
      (modulePullback (prod.map g (𝟙 Z))).obj ((modulePullback f).obj W)} [IsIso γ] :
    Set.BijOn (fun y : ∀ n, Abelian.Ext ((modulePullback f).obj W)
          (((externalProduct Y Z).obj V).obj C) n =>
        gradedComp (gradedPre γ (gradedPost
          (gradedMap (modulePullback (prod.map g (𝟙 Z))) y) θ))
          (gradedMap ((externalProduct X Z).flip.obj C) ψ))
      (codimensionClasses f δ W (((externalProduct Y Z).obj V).obj C) : Set _)
      (codimensionClasses (prod.map g (𝟙 Z) ≫ f) (δ' + δ) W
        (((externalProduct X Z).flip.obj C).obj K) : Set _) := by
  have : ∀ T : Over (Spec (CommRingCat.of k)),
      (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint :=
    fun T => by
      have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T)
      exact isLeftAdjoint_Qh_sheafOfModules _
  have := hX.2.1
  have := hX.2.2
  have := hY.2.1
  have := hZ.2.1
  have := compactSpace_of_smoothSeparated hX
  have := compactSpace_of_smoothSeparated (smoothSeparated_prod hX hZ)
  have := compactSpace_of_smoothSeparated (smoothSeparated_prod hY hZ)
  obtain ⟨b, hb⟩ := hle
  obtain ⟨Θ, hΘ⟩ := exists_comparison_left g C
  have hV : θ = Θ.app V :=
    (existsUnique_isPairingPullback_left V C g).unique hθ fun W U V' m n h h' =>
      (hΘ V W U V' m n h h').trans (congrArg (fun z => restrictDSection
        (((externalProduct X Z).obj (transferPullback g V)).obj C) h'
          ((externalPairing X Z (transferPullback g V) C).app _ _ (transferUnitOn g V le_rfl m) z))
            (LanglandsSatake.restrictDSection_self C _ n).symm)
  subst hV
  have hb := bijOn_gradedComp_codimensionClasses_of_square g (prod.map g (𝟙 Z)) f Θ δ δ' (bd := b)
    (K := K) (V := V) (fun r => ?_) (fun r h e => ?_) (fun r => ?_) hψ huniv hq W γ
  · refine hb.congr fun y _ => ?_
    simp only [gradedPre_gradedComp, gradedPost_gradedComp]
  · refine (externalProduct_map_clopenProjection_app K C _
      (isClosed_relativeDimensionPart g r)).trans ?_
    exact congrArg (fun t : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Z))) ⟶ 𝟭 _ =>
      t.app _) (clopenProjection_congr (relativeDimensionPart_prod_map_id g r).symm _ _)
  · exact h ((relativeDimensionPart_prod_map_id g r).trans (by rw [e]; rfl))
  · exact isIso_app_congr (isIso_derivedMate_map_id g hC Θ hΘ
      (isQuasicoherentDModule_extendFromOpen_of_isClosed
        (isClosed_relativeDimensionPart g r.1) hK) _) rfl rfl HEq.rfl rfl

end Classes

section Threefold

variable {k : Type u} [Field k] [CharZero k] {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom] [Smooth W.hom]
  {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}

/-- The external product `(M_P ⊠ M_Q) ⊠ M_R` on the threefold product. -/
abbrev tripleProduct (MP : SheafOfModules.{u} (differentialOperatorSheaf P))
    (MQ : SheafOfModules.{u} (differentialOperatorSheaf Q))
    (MR : SheafOfModules.{u} (differentialOperatorSheaf R)) :
    SheafOfModules.{u} (differentialOperatorSheaf ((P ⨯ Q) ⨯ R)) :=
  ((externalProduct (P ⨯ Q) R).flip.obj MR).obj (((externalProduct P Q).obj MP).obj MQ)

/-- The family `z` on the threefold product is the **composite for the bracketing** `(P Q) R` of the
classes `y : μ^* M_W → M_U ⊠ M_R` and `x : μ^* M_U → M_P ⊠ M_Q`: the class `y` pulled back along
`μ × 1`, followed by `x ⊠ M_R`. -/
structure IsLeftComposite [Smooth (prod.map μPQ (𝟙 R)).left]
    (x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((externalProduct P Q).obj MP).obj MQ) i)
    (y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((externalProduct U R).obj MU).obj MR) i)
    (z : ∀ i, Abelian.Ext ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW)
      (tripleProduct MP MQ MR) i) : Prop where
  /-- It is formed with the comparison maps. -/
  exists_eq : ∃
    (θ : (modulePullback (prod.map μPQ (𝟙 R))).obj (((externalProduct U R).obj MU).obj MR) ⟶
      ((externalProduct (P ⨯ Q) R).flip.obj MR).obj ((modulePullback μPQ).obj MU))
    (γ : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW ⟶
      (modulePullback (prod.map μPQ (𝟙 R))).obj ((modulePullback μUR).obj MW)),
    IsPairingPullback (prod.map μPQ (𝟙 R)) (externalPairing U R MU MR)
      (externalPairing (P ⨯ Q) R ((modulePullback μPQ).obj MU) MR)
      (fun _ => transferUnitOn μPQ MU le_rfl)
      (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ ∧
    IsPullbackComposition (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW γ ∧
    z = gradedComp (gradedPre γ (gradedPost
        (gradedMap (modulePullback (prod.map μPQ (𝟙 R))) y) θ))
      (gradedMap ((externalProduct (P ⨯ Q) R).flip.obj MR) x)

/-- The family `z` on the threefold product is the **composite for the bracketing** `P (Q R)` of the
classes `y : μ^* M_W → M_P ⊠ M_V` and `x : μ^* M_V → M_Q ⊠ M_R`: the class `y` pulled back along
`1 × μ`, followed by `M_P ⊠ x` and carried over by the associator `(P × Q) × R ≅ P × (Q × R)`. -/
structure IsRightComposite [Smooth (prod.map (𝟙 P) μQR).left]
    (hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV = prod.map μPQ (𝟙 R) ≫ μUR)
    (x : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((externalProduct Q R).obj MQ).obj MR) i)
    (y : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW) (((externalProduct P V).obj MP).obj MV) i)
    (z : ∀ i, Abelian.Ext ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW)
      (tripleProduct MP MQ MR) i) : Prop where
  /-- It is formed with the comparison maps. -/
  exists_eq : ∃
    (θ : (modulePullback (prod.map (𝟙 P) μQR)).obj (((externalProduct P V).obj MP).obj MV) ⟶
      ((externalProduct P (Q ⨯ R)).obj MP).obj ((modulePullback μQR).obj MV))
    (γ : (modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW ⟶
      (modulePullback (prod.map (𝟙 P) μQR)).obj ((modulePullback μPV).obj MW))
    (γT : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW ⟶
      (modulePullback (prod.associator P Q R).hom).obj
        ((modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW))
    (a : (modulePullback (prod.associator P Q R).hom).obj
      (((externalProduct P (Q ⨯ R)).obj MP).obj (((externalProduct Q R).obj MQ).obj MR)) ⟶
        tripleProduct MP MQ MR),
    IsPairingPullback (prod.map (𝟙 P) μQR) (externalPairing P V MP MV)
      (externalPairing P (Q ⨯ R) MP ((modulePullback μQR).obj MV))
      (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn μQR MV le_rfl) θ ∧
    IsPullbackComposition (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW γ ∧
    IsPullbackComposition hμ MW γT ∧
    IsPairingAssociator (prod.associator P Q R).hom (externalPairing P Q MP MQ)
      (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj MP).obj MQ) MR)
      (externalPairing Q R MQ MR)
      (externalPairing P (Q ⨯ R) MP (((externalProduct Q R).obj MQ).obj MR)) a ∧
    z = gradedPre γT (gradedPost (gradedMap (modulePullback (prod.associator P Q R).hom)
      (gradedComp (gradedPre γ (gradedPost (gradedMap (modulePullback (prod.map (𝟙 P) μQR)) y) θ))
        (gradedMap ((externalProduct P (Q ⨯ R)).obj MP) x))) a)

variable
  {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV = prod.map μPQ (𝟙 R) ≫ μUR}
  {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((externalProduct P Q).obj MP).obj MQ) i}
  {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((externalProduct U R).obj MU).obj MR) i}
  {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((externalProduct Q R).obj MQ).obj MR) i}
  {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((externalProduct P V).obj MP).obj MV) i}
  {u : ∀ i, Abelian.Ext ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW)
      (tripleProduct MP MQ MR) i}
  {v : ∀ i, Abelian.Ext ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW')
      (tripleProduct MP MQ MR) i}

set_option maxHeartbeats 4000000 in
-- products of modules are compared by unfolding
/-- Classes are associated along a map when it carries the composite of one bracketing to that of
the other. -/
theorem isAssociatedPairings_iff_of_isComposite [Smooth (prod.map μPQ (𝟙 R)).left]
    [Smooth (prod.map (𝟙 P) μQR).left] (hu : IsLeftComposite x y u)
    (hv : IsRightComposite hμ x' y' v) (α : MW ⟶ MW') :
    IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
        x y x' y' α ↔
      u = gradedPre ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).map α) v := by
  obtain ⟨θ, γ, hθ, hγ, rfl⟩ := hu
  obtain ⟨θ', γ', γT, a, hθ', hγ', hγT, ha, rfl⟩ := hv
  exact (isAssociatedPairings_iff hθ hθ' hγ hγ' hγT ha).trans
    (iff_of_eq (congrArg (Eq _) (gradedPre_gradedPre _ _ _).symm))

set_option maxHeartbeats 4000000 in
-- products of modules are compared by unfolding
/-- Two classes have exactly one composite for the bracketing `(P Q) R`. -/
theorem existsUnique_isLeftComposite [Smooth (prod.map μPQ (𝟙 R)).left]
    (x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((externalProduct P Q).obj MP).obj MQ) i)
    (y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((externalProduct U R).obj MU).obj MR) i) :
    ∃! z, IsLeftComposite x y z := by
  obtain ⟨θ, hθ, hθu⟩ := existsUnique_isPairingPullback_left MU MR μPQ
  obtain ⟨γ, hγ, hγu⟩ :=
    existsUnique_isPullbackComposition (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW
  refine ⟨_, ⟨θ, γ, hθ, hγ, rfl⟩, ?_⟩
  rintro _ ⟨θ', γ', hθ', hγ', rfl⟩
  obtain rfl := hθu θ' hθ'
  obtain rfl := hγu γ' hγ'
  rfl

set_option maxHeartbeats 4000000 in
-- products of modules are compared by unfolding
omit [Smooth U.hom] in
/-- Two classes have exactly one composite for the bracketing `P (Q R)`. -/
theorem existsUnique_isRightComposite [Smooth (prod.map (𝟙 P) μQR).left]
    (hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV = prod.map μPQ (𝟙 R) ≫ μUR)
    (x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((externalProduct Q R).obj MQ).obj MR) i)
    (y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW')
      (((externalProduct P V).obj MP).obj MV) i) : ∃! z, IsRightComposite hμ x' y' z := by
  obtain ⟨θ, hθ, hθu⟩ := existsUnique_isPairingPullback_right MP MV μQR
  obtain ⟨γ, hγ, hγu⟩ :=
    existsUnique_isPullbackComposition (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW'
  obtain ⟨γT, hγT, hγTu⟩ := existsUnique_isPullbackComposition hμ MW'
  obtain ⟨a, ha, hau⟩ := existsUnique_isPairingAssociator MP MQ MR
  refine ⟨_, ⟨θ, γ, γT, a, hθ, hγ, hγT, ha, rfl⟩, ?_⟩
  rintro _ ⟨θ', γ', γT', a', hθ', hγ', hγT', ha', rfl⟩
  obtain rfl := hθu θ' hθ'
  obtain rfl := hγu γ' hγ'
  obtain rfl := hγTu γT' hγT'
  obtain rfl := hau a' ha'
  rfl

variable [IsAlgClosed k] [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]

set_option maxHeartbeats 4000000 in
-- products of modules are compared by unfolding
/-- The composite of two universal families is universal. -/
theorem IsLeftComposite.bijOn [Smooth μPQ.left] [Smooth μUR.left] [Smooth (prod.map μPQ (𝟙 R)).left]
    (hu : IsLeftComposite x y u)
    (hPQ : smoothSeparated k (P ⨯ Q)) (hU : smoothSeparated k U) (hR : smoothSeparated k R)
    (hMR : isQuasicoherentDModule R MR)
    (hMPQ : isQuasicoherentDModule (P ⨯ Q) (((externalProduct P Q).obj MP).obj MQ)) (δ δ' : ℕ)
    (hge : ((directImage μPQ).obj ((singleFunctor _ 0).obj
      (((externalProduct P Q).obj MP).obj MQ))).IsGE (-(δ' : ℤ)))
    (hle : ∃ b : ℤ, ((directImage μPQ).obj ((singleFunctor _ 0).obj
      (((externalProduct P Q).obj MP).obj MQ))).IsLE b)
    (hx : x ∈ codimensionClasses μPQ δ' MU (((externalProduct P Q).obj MP).obj MQ))
    (hxu : ∀ N, Set.BijOn (fun h : N ⟶ MU => gradedPre ((modulePullback μPQ).map h) x) Set.univ
      (codimensionClasses μPQ δ' N (((externalProduct P Q).obj MP).obj MQ) : Set _))
    (hq : ∀ q, ((directImage μUR).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage (prod.map μPQ (𝟙 R))).obj ((singleFunctor _ 0).obj
        (((externalProduct (P ⨯ Q) R).obj (((externalProduct P Q).obj MP).obj MQ)).obj
          MR)))))).IsGE (-(δ : ℤ)))
    (hyu : ∀ N, Set.BijOn (fun h : N ⟶ MW => gradedPre ((modulePullback μUR).map h) y) Set.univ
      (codimensionClasses μUR δ N (((externalProduct U R).obj MU).obj MR) : Set _))
    (N : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    Set.BijOn (fun h : N ⟶ MW =>
        gradedPre ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).map h) u) Set.univ
      (codimensionClasses (prod.map μPQ (𝟙 R) ≫ μUR) (δ' + δ) N (tripleProduct MP MQ MR) :
        Set _) := by
  obtain ⟨θ, γ, hθ, hγ, rfl⟩ := hu
  obtain ⟨γ₀, hγi, hγ₀⟩ := exists_isPullbackComposition (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) N
  have h := (bijOn_gradedComp_externalProduct_left hPQ hU hR μPQ μUR hMR hMPQ δ δ' hge hle hx hxu hq
    hθ N (γ := γ₀)).comp (hyu N)
  refine h.congr fun f _ => ?_
  exact (gradedPre_gradedComp_moved (modulePullback (prod.map μPQ (𝟙 R)))
    (comp_isPullbackComposition f hγ₀ hγ) y θ _).symm

end Threefold

end LanglandsSatake

end
