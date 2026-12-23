import Canon.Lemmas.CategoryTheory.Bicategory.MateExtension
import Canon.Lemmas.InfinityCat.CocontinuousComposition
import Canon.Lemmas.InfinityCat.MateEquivalence
import Canon.Lemmas.InfinityCat.Proofs.GenerationDetects
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.Proofs.TensorGenerated
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance
import Canon.Lemmas.InfinityCat.TensorAdjunction

/-!
# Composition exhibits functor categories as tensor products

Let evaluation at `S` identify colimit-preserving functors out of `U` with their targets, as for
spectra, and let `C` be generated under small colimits by the values of left adjoints
`j i : U ⟶ C` whose right adjoints preserve colimits and detect invertible edges, as for compact
generators.  Then composition `Fun^L(U, C) × Fun^L(A, U) ⟶ Fun^L(A, C)` is a tensor product:
its extension to the tensor product commutes with the two families of adjunctions with invertible
mates, both families of right adjoints are jointly conservative, so it is an equivalence.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.3.2.

## Main results

* `InfinityCat.isStableTensorProduct_compositionHom_unit`: the case `C = U`.
* `InfinityCat.isStableTensorProduct_compositionHom`: the theorem.
-/

universe v w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

/-- Maps named by isomorphic vertices of a simplicial set of maps are naturally equivalent. -/
theorem areNaturallyEquivalent_homOfVertex {Y Z : SSet.{u}} [Quasicategory Z]
    {a b : ((ihom Y).obj Z) _⦋0⦌} (h : ((ihom Y).obj Z).VertexIso a b) :
    AreNaturallyEquivalent ((homVertexEquiv Y Z).symm a) ((homVertexEquiv Y Z).symm b) := by
  rw [areNaturallyEquivalent_iff_vertexIso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h

/-- Rows at equivalent objects are naturally equivalent. -/
theorem areNaturallyEquivalent_row {X Y Z : SSet.{u}} [Quasicategory Z] (F : X ⊗ Y ⟶ Z)
    {x x' : X _⦋0⦌} (h : X.VertexIso x x') :
    AreNaturallyEquivalent (lift (SSet.const x) (𝟙 Y) ≫ F) (lift (SSet.const x') (𝟙 Y) ≫ F) := by
  let G : X ⟶ (ihom Y).obj Z := MonoidalClosed.curry ((β_ Y X).hom ≫ F)
  have e : ∀ v : X _⦋0⦌,
      (homVertexEquiv Y Z).symm (G.app _ v) = lift (SSet.const v) (𝟙 Y) ≫ F := fun v => by
    refine (homOfVertex_app_eq G v).trans ?_
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc, lift_braiding_hom]
  rw [← e, ← e]
  exact areNaturallyEquivalent_homOfVertex (nonempty_hoIso_map G h)

/-- Composing on the inside with the identity is the identity. -/
theorem lift_diagramVertex_id_compositionMap (A U : SSet.{u}) :
    lift (SSet.const (SSet.diagramVertex (𝟙 U))) (𝟙 _) ≫ compositionMap A U U =
      𝟙 ((ihom A).obj U) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, compositionMap, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_id_eq_ev]
  have e : lift (𝟙 U) (SSet.const (SSet.diagramVertex (𝟙 U))) ≫ (ihom.ev U).app U = 𝟙 U := by
    rw [← MonoidalClosed.uncurry_id_eq_ev, ← homOfVertex_app_eq]
    exact SSet.homOfVertex_diagramVertex_eq (𝟙 U)
  have e' := congrArg ((ihom.ev A).app U ≫ ·) e
  refine Eq.trans ?_ (e'.trans (Category.comp_id _))
  ext m ⟨a, g⟩
  rfl

variable {U A : SSet.{u}} [Quasicategory U] [Quasicategory A] {S : U _⦋0⦌}

/-- **Composition with endomorphisms of `U`** is a tensor product. -/
theorem isStableTensorProduct_compositionHom_unit
    (hev : ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ SSet.evalAt E S))
    (hUp : IsPresentable.{w} U) (hUs : SSet.IsStableCategory U)
    (hWp : IsPresentable.{w} (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u}))
    (hWs : SSet.IsStableCategory (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u})) :
    IsStableTensorProduct.{w} (compositionHom.{w} A U U) := by
  let V : SSet.{u} := (fullSubcomplex _ (cocontinuousMaps.{w} U U) : SSet.{u})
  let W : SSet.{u} := (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u})
  have : Quasicategory V := inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  have : Quasicategory W := inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  have hcU : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K U :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hUp.1 hK
  let ev : V ⟶ U := (fullSubcomplex _ (cocontinuousMaps.{w} U U)).ι ≫ SSet.evalAt U S
  have hev' : IsEquivalence ev := hev U inferInstance hUp hUs
  obtain ⟨-, -, κ, h₁, h₂⟩ := id hev'
  have hκ : IsEquivalence κ := ⟨inferInstance, inferInstance, ev, h₂.symm, h₁.symm⟩
  let K : V ⊗ W ⟶ W := compositionHom.{w} A U U
  let idv : V _⦋0⦌ := ⟨SSet.diagramVertex (𝟙 U), (vertex_mem_fullSubcomplex_iff _).2 (by
    change SSet.PreservesSmallColimits.{w} (homOfVertex _)
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact PresentableObj.preservesSmallColimits_id U)⟩
  let a : U ⊗ W ⟶ W := (κ ▷ W) ≫ K
  have hK : PreservesColimitsInEachVariable.{w} K :=
    preservesColimitsInEachVariable_compositionHom hcU hcU
  have ha : PreservesColimitsInEachVariable.{w} a :=
    hK.whiskerRight_comp (IsEquivalence.preservesSmallColimits hκ)
  have hK₁ : lift (SSet.const idv) (𝟙 W) ≫ K = 𝟙 W := by
    refine (cancel_mono (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι).1 ?_
    rw [Category.assoc, compositionHom_ι, Category.id_comp]
    refine Eq.trans ?_ ((congrArg ((fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι ≫ ·)
      (lift_diagramVertex_id_compositionMap A U)).trans (Category.comp_id _))
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ compositionMap A U U) ?_
    ext m x <;> rfl
  have hv : V.VertexIso (κ.app _ S) idv := by
    have h := vertexIso_app_of_areNaturallyEquivalent h₁.symm idv
    have e : ev.app _ idv = S := (SSet.evalAt_app_diagramVertex (𝟙 U) S)
    rw [NatTrans.comp_app_apply, e] at h
    exact h
  have hrow : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 W) ≫ a) (𝟙 W) := by
    have e : lift (SSet.const S) (𝟙 W) ≫ a = lift (SSet.const (κ.app _ S)) (𝟙 W) ≫ K := by
      simp only [a, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rw [e]
    have := areNaturallyEquivalent_row K hv
    rwa [hK₁] at this
  refine ((isStableTensorProduct_of_unit ha hrow hWp hWs hev).precomp_equivalence
    hev').of_areNaturallyEquivalent ?_
  rw [← Category.assoc, ← comp_whiskerRight]
  simpa only [MonoidalCategory.id_whiskerRight, Category.id_comp] using
    ((h₁.whiskerRight W).comp_right K).symm

end InfinityCat

namespace InfinityCat

open TwoCells (timesQCat timesMap)

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

variable {U A C C' : SSet.QCat.{u}}

/-- Composition on the outside with a cocontinuous functor preserves colimits. -/
theorem preservesSmallColimits_cocontinuousPostcomp
    (hC : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K C.obj)
    (hC' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K C'.obj)
    {F : C ⟶ C'} (hF : SSet.PreservesSmallColimits.{w} F.hom) :
    SSet.PreservesSmallColimits.{w} (cocontinuousPostcomp A hF).hom := by
  refine (preservesSmallColimits_fullSubcomplex_lift_iff
    (fun K hK => hasColimitsOfShape_functors (hC' K hK)) (cocontinuousMaps.{w} A.obj C'.obj)
    (cocontinuousMaps_closed hC') _).2 ?_
  refine (preservesSmallColimits_into_functors_iff hC' _).2 fun a => ?_
  have e : ((cocontinuousPostcomp.{w} A hF).hom ≫
      (fullSubcomplex _ (cocontinuousMaps.{w} A.obj C'.obj)).ι) ≫ SSet.evalAt C'.obj a =
        ((fullSubcomplex _ (cocontinuousMaps.{w} A.obj C.obj)).ι ≫ SSet.evalAt C.obj a) ≫
          F.hom := by
    ext m x
    rfl
  exact (congrArg SSet.PreservesSmallColimits.{w} e).mpr
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_cocontinuous_ι hC a) hF)

/-- **Composition exhibits `Fun^L(A, C)` as the tensor product of `C` with `Fun^L(A, U)`.** -/
theorem isStableTensorProduct_compositionHom {S : U.obj _⦋0⦌}
    (hev : ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U.obj E).ι ≫ SSet.evalAt E S))
    (hUp : IsPresentable.{w} U.obj) (hUs : SSet.IsStableCategory U.obj)
    (hCp : IsPresentable.{w} C.obj) (hCs : SSet.IsStableCategory C.obj)
    (hWp : IsPresentable.{w} (cocontinuousQCat.{w} A U).obj)
    (hWs : SSet.IsStableCategory (cocontinuousQCat.{w} A U).obj)
    (hMp : IsPresentable.{w} (cocontinuousQCat.{w} A C).obj)
    (hMs : SSet.IsStableCategory (cocontinuousQCat.{w} A C).obj)
    (hex : ∃ (T : SSet.{u}) (P : C.obj ⊗ (cocontinuousQCat.{w} A U).obj ⟶ T),
      IsStableTensorProduct.{w} P)
    (haft : ∀ (X Y : SSet.QCat.{u}) (F : X ⟶ Y), IsPresentable.{w} X.obj →
      IsPresentable.{w} Y.obj → SSet.PreservesSmallColimits.{w} F.hom →
      ∃ G, Nonempty (InfinityCat.Adjunction F G))
    {ι : Type v} (j : ι → (U ⟶ C)) (m : ι → (C ⟶ U))
    (adj : ∀ i, InfinityCat.Adjunction (j i) (m i))
    (hj : ∀ i, SSet.PreservesSmallColimits.{w} (j i).hom)
    (hm : ∀ i, SSet.PreservesSmallColimits.{w} (m i).hom)
    (hmc : ∀ ⦃x y : C.obj _⦋0⦌⦄ (s : Edge x y),
      (∀ i, IsInvertibleEdge (s.map (m i).hom)) → IsInvertibleEdge s)
    (hgenC : ∀ Q : Set (C.obj _⦋0⦌), (∀ i n, (j i).hom.app _ n ∈ Q) →
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (c : K ⊗ Δ[1] ⟶ C.obj)
        (x : C.obj _⦋0⦌), IsColimitCocone c x → (∀ k, (ι₀ ≫ c).app _ k ∈ Q) → x ∈ Q) →
      ∀ x, x ∈ Q)
    (hgenT : ∀ (T : SSet.{u}) (P : C.obj ⊗ (cocontinuousQCat.{w} A U).obj ⟶ T),
      IsStableTensorProduct.{w} P → ∀ Q : Set (T _⦋0⦌), (∀ v, P.app _ v ∈ Q) →
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (c : K ⊗ Δ[1] ⟶ T)
        (x : T _⦋0⦌), IsColimitCocone c x → (∀ k, (ι₀ ≫ c).app _ k ∈ Q) → x ∈ Q) →
      ∀ x, x ∈ Q) :
    IsStableTensorProduct.{w} (compositionHom.{w} A.obj U.obj C.obj) := by
  let W := cocontinuousQCat.{w} A U
  let M := cocontinuousQCat.{w} A C
  have hcU : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K U.obj :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hUp.1 hK
  have hcC : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K C.obj :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hCp.1 hK
  obtain ⟨T₀, P₀, hP₀⟩ := hex
  obtain ⟨⟨hTq, hTp⟩, hTs, hP₀c, -⟩ := id hP₀
  let T : SSet.QCat.{u} := ⟨T₀, hTq⟩
  let ev : (cocontinuousQCat.{w} U C).obj ⟶ C.obj :=
    (fullSubcomplex _ (cocontinuousMaps.{w} U.obj C.obj)).ι ≫ SSet.evalAt C.obj S
  have hevC : IsEquivalence ev := hev C.obj C.property hCp hCs
  let P : timesQCat (cocontinuousQCat.{w} U C) W ⟶ T := ObjectProperty.homMk ((ev ▷ W.obj) ≫ P₀)
  have hP : IsStableTensorProduct.{w} (C := (cocontinuousQCat.{w} U C).obj) (D := W.obj) P.hom :=
    hP₀.precomp_equivalence hevC
  have hKU : IsStableTensorProduct.{w} (C := (cocontinuousQCat.{w} U U).obj) (D := W.obj)
      (cocontinuousComposition.{w} A U U).hom :=
    isStableTensorProduct_compositionHom_unit hev hUp hUs hWp hWs
  -- the extension of composition to the tensor product
  obtain ⟨Φ, hΦ, eΦ⟩ := IsStableTensorProduct.exists_extension (T := T) (E := M) hP hMp hMs
    (preservesColimitsInEachVariable_compositionHom (A := A.obj) hcC hcU)
  obtain ⟨ρ⟩ := InfinityCat.nonempty_iso_of_areNaturallyEquivalent (f := P ≫ Φ)
    (g := cocontinuousComposition.{w} A U C) eΦ
  obtain ⟨r, ⟨adjΦ₀⟩⟩ := haft T M Φ hTp hMp hΦ
  obtain ⟨adjΦ⟩ := (Adjunction.nonempty_iff_bicategory Φ r).1 ⟨adjΦ₀⟩
  -- the two families of adjunctions
  have key : ∀ i, ∃ (f : W ⟶ T) (g : T ⟶ W) (adj₁ : Bicategory.Adjunction f g)
      (adj₂ : Bicategory.Adjunction (cocontinuousPostcomp.{w} A (hj i))
        (cocontinuousPostcomp.{w} A (hm i)))
      (σ : cocontinuousPostcomp.{w} A (hj i) ≅ f ≫ Φ),
      IsIso (Bicategory.mateEquiv adj₁ adj₂
        ((Bicategory.leftUnitor (cocontinuousPostcomp.{w} A (hj i))).hom ≫ σ.hom)) ∧
      Nonempty (cocontinuousComposition.{w} A U U ≫ f ≅
        timesMap (cocontinuousPostcomp.{w} U (hj i)) W ≫ P) := fun i => by
    obtain ⟨adj₀, adj₂, hmate⟩ := (adj i).exists_cocontinuousPostcomp_pair (A := A) (U := U)
      (hj i) (hm i)
    obtain ⟨f, g, adj₁, α, β, hf, hg, hη⟩ := IsStableTensorProduct.exists_adjunction
      (P := cocontinuousComposition.{w} A U U) (P' := P) hKU hP adj₀
      (preservesSmallColimits_cocontinuousPostcomp hcU hcC (hj i))
      (preservesSmallColimits_cocontinuousPostcomp hcC hcU (hm i))
    have hL : SSet.PreservesSmallColimits.{w} (cocontinuousPostcomp.{w} A (hj i)).hom :=
      preservesSmallColimits_cocontinuousPostcomp hcU hcC (hj i)
    have hR : SSet.PreservesSmallColimits.{w} (cocontinuousPostcomp.{w} A (hm i)).hom :=
      preservesSmallColimits_cocontinuousPostcomp hcC hcU (hm i)
    have hfΦ : SSet.PreservesSmallColimits.{w} (f ≫ Φ).hom :=
      PresentableObj.preservesSmallColimits_comp hf hΦ
    have bU : ∀ {p q : W ⟶ M}, SSet.PreservesSmallColimits.{w} p.hom →
        SSet.PreservesSmallColimits.{w} q.hom → Function.Bijective fun x : p ⟶ q =>
          Bicategory.whiskerLeft (cocontinuousComposition.{w} A U U) x :=
      fun hp hq => IsStableTensorProduct.bijective_whiskerLeft hKU hMp hMs hp hq
    obtain ⟨σ, hσ⟩ := Bicategory.exists_iso_whiskerLeft_eq (cocontinuousComposition.{w} A U U)
      (bU hL hfΦ).2 (bU hfΦ hL).2 (bU hL hL).1 (bU hfΦ hfΦ).1
      (eqToIso (cocontinuousComposition_postcomp (hj i)) ≪≫
        Bicategory.whiskerLeftIso _ ρ.symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerRightIso α.symm Φ ≪≫ Bicategory.associator _ _ _)
    have hμ := Bicategory.Adjunction.isIso_whiskerLeft_mateEquiv_extension adj₀ α β adj₁ hη adj₂ ρ
      (eqToHom (cocontinuousComposition_postcomp (hj i))) σ.hom hσ
    refine ⟨f, g, adj₁, adj₂, σ, ?_, ⟨α⟩⟩
    let μ := Bicategory.mateEquiv adj₁ adj₂
      ((Bicategory.leftUnitor (cocontinuousPostcomp.{w} A (hj i))).hom ≫ σ.hom)
    have hg' : SSet.PreservesSmallColimits.{w} (g ≫ 𝟙 W).hom :=
      PresentableObj.preservesSmallColimits_comp hg (PresentableObj.preservesSmallColimits_id _)
    have hΦR : SSet.PreservesSmallColimits.{w} (Φ ≫ cocontinuousPostcomp.{w} A (hm i)).hom :=
      PresentableObj.preservesSmallColimits_comp hΦ hR
    have bP : ∀ {p q : T ⟶ W}, SSet.PreservesSmallColimits.{w} p.hom →
        SSet.PreservesSmallColimits.{w} q.hom → Function.Bijective fun x : p ⟶ q =>
          Bicategory.whiskerLeft P x :=
      fun hp hq => IsStableTensorProduct.bijective_whiskerLeft hP hWp hWs hp hq
    obtain ⟨θ, hθ⟩ := Bicategory.exists_iso_whiskerLeft_eq P (bP hg' hΦR).2 (bP hΦR hg').2
      (bP hg' hg').1 (bP hΦR hΦR).1 (@asIso _ _ _ _ (Bicategory.whiskerLeft P μ) hμ)
    have : μ = θ.hom := (bP hg' hΦR).1 hθ.symm
    change IsIso μ
    rw [this]
    infer_instance
  choose f g adj₁ adj₂ σ hmate hα using key
  have hΦe : IsEquivalence Φ.hom := by
    have : ∀ i, IsIso (Bicategory.mateEquiv (adj₁ i) (adj₂ i)
        ((Bicategory.leftUnitor (cocontinuousPostcomp.{w} A (hj i))).hom ≫ (σ i).hom)) := hmate
    have : ∀ i, IsIso ((Bicategory.leftUnitor (cocontinuousPostcomp.{w} A (hj i))).hom ≫
        (σ i).hom) := fun i => @IsIso.comp_isIso _ _ _ _ _ _ _
          (Bicategory.leftUnitor (cocontinuousPostcomp.{w} A (hj i))).isIso_hom (σ i).isIso_hom
    refine TwoCells.isEquivalence_of_isIso_mates adjΦ adj₁ adj₂
      (fun i => (Bicategory.leftUnitor (cocontinuousPostcomp.{w} A (hj i))).hom ≫ (σ i).hom)
      ?_ ?_
    · -- exterior products generate, so the right adjoints into `W` detect
      intro x y s hs
      have a₁ : ∀ i, Nonempty (InfinityCat.Adjunction (f i) (g i)) := fun i =>
        (Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj₁ i⟩
      refine InfinityCat.Adjunction.isInvertibleEdge_of_map_of_generated_family
        (C := fun _ : ι => W) (fun i => (a₁ i).some) {K | ∀ n, Small.{w} (K.obj n)} ?_ s hs
      intro Q hQ hcQ
      have hQiso : ∀ {p q : T.obj _⦋0⦌}, T.obj.VertexIso p q → p ∈ Q → q ∈ Q :=
        fun ⟨e⟩ hp => StableGeneration.prop_of_iso (P := fun t => t ∈ Q) hcQ e hp
      refine hgenT T₀ P₀ hP₀ Q ?_ hcQ
      rintro ⟨c, v⟩
      have hrow : ∀ c : C.obj _⦋0⦌, (lift (𝟙 C.obj) (SSet.const v) ≫ P₀).app _ c =
          P₀.app _ (c, v) := fun c =>
        congrArg (fun z => P₀.app _ (c, z)) (SSet.const_app_vertex v c)
      refine hgenC {c | P₀.app _ (c, v) ∈ Q} (fun i n => ?_) (fun K hK h c hc hk => ?_) c
      · -- a value of `j i` is a value of `f i`
        obtain ⟨-, -, κ, -, h₂⟩ := hev U.obj U.property hUp hUs
        let h₀ : (cocontinuousQCat.{w} U U).obj _⦋0⦌ := κ.app _ n
        have hn := vertexIso_app_of_areNaturallyEquivalent h₂ n
        obtain ⟨e, he⟩ := TwoCells.exists_invertible_edge_app (hα i).some
          ((h₀, v) : (timesQCat (cocontinuousQCat.{w} U U) W).obj _⦋0⦌)
        have h' : T.obj.VertexIso ((f i).hom.app _ ((cocontinuousComposition.{w} A U U).hom.app _
            (h₀, v))) (P₀.app _ ((j i).hom.app _ ((SSet.evalAt U.obj S).app _ h₀.1), v)) :=
          ⟨@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated)
            ((isInvertibleEdge_iff_isIso_class e).1 he)⟩
        refine (congrArg (· ∈ Q) (hrow _)).mp (hQiso (nonempty_hoIso_map
          (lift (𝟙 C.obj) (SSet.const v) ≫ P₀) (nonempty_hoIso_map (j i).hom hn)) ?_)
        exact (congrArg (· ∈ Q) (hrow _)).mpr (hQiso h' (hQ i _))
      · refine (congrArg (· ∈ Q) (hrow c)).mp (hcQ K hK _ _
          ((preservesSmallColimits_iff _).1 (hP₀c.1 v) K hK h c hc) fun k => ?_)
        exact (congrArg (· ∈ Q) (hrow _)).mpr (hk k)
    · intro x y s hs
      have hc : ∀ a : A.obj _⦋0⦌,
          C.obj.IsInvertibleEdge ((SSet.evalAt C.obj a).app _ s.edge.1) := fun a => by
        let sa : Edge (X := C.obj) _ _ :=
          (s.map (fullSubcomplex _ (cocontinuousMaps.{w} A.obj C.obj)).ι).map
            (SSet.evalAt C.obj a)
        refine (SSet.isInvertibleEdge_iff_isIso_homMk sa).2
          ((isInvertibleEdge_iff_isIso_class _).1 (hmc sa fun i => ?_))
        exact isInvertibleEdge_of_edge_eq
          (f := ((s.map (cocontinuousPostcomp.{w} A (hm i)).hom).map
            (fullSubcomplex _ (cocontinuousMaps.{w} A.obj U.obj)).ι).map (SSet.evalAt U.obj a))
          rfl (((hs i).map _).map _)
      obtain ⟨I⟩ := isInvertibleEdge_of_components
        (Edge.mk' (X := (ihom A.obj).obj C.obj) s.edge.1) hc
      refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (X := M.obj) s.edge) rfl
        (isInvertibleEdge_fullSubcomplex _ ?_)
      exact isInvertibleEdge_of_edge_eq (f := Edge.mk' s.edge.1) rfl
        ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  -- transport along `Φ`
  refine IsStableTensorProduct.of_areNaturallyEquivalent (P := P.hom ≫ Φ.hom)
    (IsStableTensorProduct.comp_equivalence hP hMp hMs hΦe) eΦ

end InfinityCat
