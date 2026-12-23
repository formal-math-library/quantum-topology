import Canon.Bridge.Proofs.InfinityCat.Dualisable.StableInputs
import Canon.Lemmas.InfinityCat.CocontinuousComposition
import Canon.Lemmas.InfinityCat.CocontinuousYoneda
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance
import Canon.Lemmas.InfinityCat.Proofs.TensorStableUnit
import Canon.Lemmas.InfinityCat.RestrictionFamilies
import Canon.Lemmas.InfinityCat.TensorAdjunction

/-!
# The tensor product of presentable stable infinity-categories is associative

Functors out of a tensor product `A ⊗ B` that depend on a parameter `z` of `Z` are determined by
their values on exterior products, and every functor on `(A × B) × Z` that preserves colimits in
each of the three variables extends.  So the tensor products `A ⊗ (B ⊗ C)` and `(A ⊗ B) ⊗ C` are
equivalent, compatibly with the exterior products of three objects.

See more: Lurie, *Higher algebra*, Section 4.8.1.

## Main results

* `InfinityCat.IsStableTensorProduct.areNaturallyEquivalent_of_whiskerRight`: uniqueness.
* `InfinityCat.IsStableTensorProduct.exists_extension_whiskerRight`: existence.
* `InfinityCat.IsStableTensorProduct.exists_associator`: associativity.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- The functors from `Z` to `E` that preserve colimits are evaluated by a functor that preserves
colimits in each variable. -/
theorem preservesColimitsInEachVariable_braiding_uncurry_ι {Z E : SSet.{u}} [Quasicategory Z]
    [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    PreservesColimitsInEachVariable.{w}
      ((β_ (fullSubcomplex _ (cocontinuousMaps.{w} Z E) : SSet.{u}) Z).hom ≫
        uncurry (fullSubcomplex _ (cocontinuousMaps.{w} Z E)).ι) := by
  refine ⟨fun x => ?_, fun f => ?_⟩
  · rw [← Category.assoc, lift_braiding_hom, ← comp_evalAt]
    exact preservesSmallColimits_cocontinuous_ι hE x
  · rw [← Category.assoc, lift_braiding_hom, ← homOfVertex_app_eq]
    exact (vertex_mem_fullSubcomplex_iff _).1 f.2

namespace IsStableTensorProduct

section Uniqueness

variable {A B T Z E : SSet.{u}} [Quasicategory E] {P : A ⊗ B ⟶ T}

/-- **Uniqueness with a parameter.**  Functors out of `T × Z` that preserve colimits in the first
variable are naturally equivalent when they are so on exterior products. -/
theorem areNaturallyEquivalent_of_whiskerRight (hP : IsStableTensorProduct.{w} P)
    (hE : IsPresentable.{w} E) (hEs : IsStableCategory E) {F G : T ⊗ Z ⟶ E}
    (hF : ∀ z : Z _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 T) (SSet.const z) ≫ F))
    (hG : ∀ z : Z _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 T) (SSet.const z) ≫ G))
    (e : AreNaturallyEquivalent ((P ▷ Z) ≫ F) ((P ▷ Z) ≫ G)) : AreNaturallyEquivalent F G := by
  obtain ⟨R₀, hR₀, hR₀e⟩ := hP.2.2.2 E inferInstance hE hEs
  obtain ⟨R, hR, -, -, S, hS, -⟩ := exists_isEquivalence_rowFunctors
    (P := cocontinuousMaps.{w} T E) (Q := separatelyCocontinuousMaps.{w} A B E) hR₀ hR₀e Z
  let v : ∀ H : T ⊗ Z ⟶ E,
      (∀ z : Z _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 T) (SSet.const z) ≫ H)) →
      (fullSubcomplex _ (rowFunctors (cocontinuousMaps.{w} T E) Z) : SSet.{u}) _⦋0⦌ := fun H hH =>
    ⟨SSet.diagramVertex ((β_ Z T).hom ≫ H), (vertex_mem_fullSubcomplex_iff _).2 fun z => by
      change SSet.PreservesSmallColimits.{w} (homOfVertex _)
      rw [SSet.homOfVertex_diagramVertex_eq, SSet.homOfVertex_diagramVertex_eq, ← Category.assoc,
        lift_braiding_hom]
      exact hH z⟩
  have hv : ∀ H hH, (R.app _ (v H hH)).1 =
      homVertexEquiv _ E ((β_ Z (A ⊗ B)).hom ≫ (P ▷ Z) ≫ H) := fun H hH => by
    change ((fullSubcomplex _ _).ι.app _ (R.app _ (v H hH))) = _
    rw [← NatTrans.comp_app_apply, hR, NatTrans.comp_app_apply, ← Category.assoc,
      ← BraidedCategory.braiding_naturality_right, Category.assoc]
    exact SSet.pre_app_diagramVertex _ _
  have h' : ((ihom (Z ⊗ A ⊗ B)).obj E).VertexIso (R.app _ (v F hF)).1 (R.app _ (v G hG)).1 := by
    rw [hv F hF, hv G hG]
    exact areNaturallyEquivalent_iff_vertexIso.1 (e.comp_left _)
  obtain ⟨m⟩ := nonempty_hoIso_map S (vertexIso_fullSubcomplex h')
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v F hF)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v G hG)
  have h := (areNaturallyEquivalent_iff_vertexIso (f := (β_ Z T).hom ≫ F)
    (g := (β_ Z T).hom ≫ G)).2 (nonempty_hoIso_map (fullSubcomplex _ _).ι ⟨a ≪≫ m ≪≫ b.symm⟩)
  simpa using h.comp_left (β_ T Z).hom

end Uniqueness

section Existence

variable {A B T Z E : SSet.{w + 1}} [Quasicategory A] [Quasicategory B] [Quasicategory Z]
  [Quasicategory E] {P : A ⊗ B ⟶ T}

/-- **Existence with a parameter.**  A functor on `(A × B) × Z` that preserves colimits in each of
the three variables extends to `T × Z`. -/
theorem exists_extension_whiskerRight (hP : IsStableTensorProduct.{w} P) (hZ : IsPresentable.{w} Z)
    (hE : IsPresentable.{w} E) (hEs : IsStableCategory E) {K : (A ⊗ B) ⊗ Z ⟶ E}
    (hK : ∀ z : Z _⦋0⦌, PreservesColimitsInEachVariable.{w} (lift (𝟙 _) (SSet.const z) ≫ K))
    (hK' : ∀ x : (A ⊗ B : SSet.{w + 1}) _⦋0⦌,
      SSet.PreservesSmallColimits.{w} (lift (SSet.const x) (𝟙 Z) ≫ K)) :
    ∃ G : T ⊗ Z ⟶ E, PreservesColimitsInEachVariable.{w} G ∧
      AreNaturallyEquivalent ((P ▷ Z) ≫ G) K := by
  have hcE : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E :=
    fun K hK => hE.hasColimitsOfShape hK
  obtain ⟨⟨hTq, -⟩, -⟩ := id hP
  obtain ⟨hVp, hVs⟩ := isPresentable_and_isStableCategory_cocontinuousMaps hZ hE hEs
  let V : SSet.QCat.{w + 1} := ⟨(fullSubcomplex _ (cocontinuousMaps.{w} Z E) : SSet.{w + 1}),
    inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{w + 1}))⟩
  let ev : V.obj ⊗ Z ⟶ E :=
    (β_ V.obj Z).hom ≫ uncurry (fullSubcomplex _ (cocontinuousMaps.{w} Z E)).ι
  have hev : PreservesColimitsInEachVariable.{w} ev :=
    preservesColimitsInEachVariable_braiding_uncurry_ι hcE
  have hr : ∀ x, (curry ((β_ Z (A ⊗ B)).hom ≫ K)).app _ x ∈ cocontinuousMaps.{w} Z E := fun x => by
    change SSet.PreservesSmallColimits.{w} (homOfVertex _)
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry, ← Category.assoc, lift_braiding_hom]
    exact hK' x
  let k : A ⊗ B ⟶ V.obj := Subcomplex.lift _ (range_le_fullSubcomplex _ hr)
  have hkι : k ≫ (fullSubcomplex _ (cocontinuousMaps.{w} Z E)).ι =
    curry ((β_ Z (A ⊗ B)).hom ≫ K) := Subcomplex.lift_ι _ _
  have hkz : ∀ z : Z _⦋0⦌, k ≫ (fullSubcomplex _ (cocontinuousMaps.{w} Z E)).ι ≫
      SSet.evalAt E z = lift (𝟙 _) (SSet.const z) ≫ K := fun z => by
    rw [← Category.assoc, hkι, comp_evalAt, MonoidalClosed.uncurry_curry, ← Category.assoc,
      lift_braiding_hom]
  have hcV : ∀ {Y : SSet.{w + 1}} [Quasicategory Y] (f : Y ⟶ A ⊗ B),
      (∀ z : Z _⦋0⦌, SSet.PreservesSmallColimits.{w} (f ≫ lift (𝟙 _) (SSet.const z) ≫ K)) →
        SSet.PreservesSmallColimits.{w} (f ≫ k) := fun f hf => by
    refine (preservesSmallColimits_fullSubcomplex_lift_iff
      (fun K hK => hasColimitsOfShape_functors (hcE K hK)) (cocontinuousMaps.{w} Z E)
      (cocontinuousMaps_closed hcE) _).2 ?_
    refine (preservesSmallColimits_into_functors_iff hcE _).2 fun z => ?_
    rw [Category.assoc, Category.assoc, hkz]
    exact hf z
  have hk : PreservesColimitsInEachVariable.{w} k :=
    ⟨fun b => hcV _ fun z => (hK z).1 b, fun a => hcV _ fun z => (hK z).2 a⟩
  obtain ⟨φ, hφ, e⟩ := exists_extension (T := ⟨T, hTq⟩) (E := V) hP hVp hVs hk
  have h : (k ▷ Z) ≫ ev = K := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← MonoidalClosed.uncurry_natural_left, hkι, MonoidalClosed.uncurry_curry]
    exact SymmetricCategory.symmetry_assoc _ _ _
  refine ⟨(φ.hom ▷ Z) ≫ ev, hev.whiskerRight_comp hφ, ?_⟩
  rw [← Category.assoc, ← comp_whiskerRight]
  exact h ▸ (e.whiskerRight Z).comp_right ev

end Existence

end IsStableTensorProduct

section ThreeVariables

variable {A B C E : SSet.{u}}

/-- A functor of three variables *preserves small colimits in each variable* when it does so in the
first two for every fixed object of the third and in the third for every fixed pair. -/
def PreservesColimitsInThreeVariables (K : (A ⊗ B) ⊗ C ⟶ E) : Prop :=
  (∀ c : C _⦋0⦌, PreservesColimitsInEachVariable.{w} (lift (𝟙 _) (SSet.const c) ≫ K)) ∧
    ∀ x : (A ⊗ B : SSet.{u}) _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (SSet.const x) (𝟙 C) ≫ K)

/-- The variables of a product of three factors in the opposite order. -/
def reverseThree (A B C : SSet.{u}) : (A ⊗ B) ⊗ C ⟶ (C ⊗ B) ⊗ A :=
  lift (lift (snd _ _) (fst _ _ ≫ snd _ _)) (fst _ _ ≫ fst _ _)

/-- Reversing the variables keeps the preservation of colimits. -/
theorem PreservesColimitsInThreeVariables.reverse {K : (A ⊗ B) ⊗ C ⟶ E}
    (hK : PreservesColimitsInThreeVariables.{w} K) :
    PreservesColimitsInThreeVariables.{w} (reverseThree C B A ≫ K) := by
  refine ⟨fun a => ⟨fun b => ?_, fun c => ?_⟩, fun x => ?_⟩
  · exact hK.2 (a, b)
  · exact (hK.1 c).2 a
  · exact (hK.1 x.1).1 x.2

end ThreeVariables

namespace IsStableTensorProduct

section Associativity

/-- **The tensor product is symmetric.** -/
theorem braiding_comp {A B T : SSet.{u}} [Quasicategory A] [Quasicategory B] {P : A ⊗ B ⟶ T}
    (hP : IsStableTensorProduct.{w} P) : IsStableTensorProduct.{w} ((β_ B A).hom ≫ P) :=
  hP.precomp_of_respects (ψ := (β_ A B).hom)
    ((SymmetricCategory.symmetry B A).symm ▸ areNaturallyEquivalent_refl _)
    ((SymmetricCategory.symmetry A B).symm ▸ areNaturallyEquivalent_refl _)
    (fun hG => (preservesColimitsInEachVariable_braiding_comp_iff _).2 hG)
    fun hG => (preservesColimitsInEachVariable_braiding_comp_iff _).2 hG

variable {A B C AB BC X E : SSet.{w + 1}} [Quasicategory A] [Quasicategory B] [Quasicategory C]
  [Quasicategory E] {P : B ⊗ C ⟶ BC} {Q : A ⊗ B ⟶ AB}

omit [Quasicategory A] [Quasicategory B] [Quasicategory C] in
/-- Exterior products of three objects preserve colimits in each variable. -/
theorem preservesColimitsInThreeVariables (hQ : IsStableTensorProduct.{w} Q) {R : AB ⊗ C ⟶ X}
    (hR : IsStableTensorProduct.{w} R) :
    PreservesColimitsInThreeVariables.{w} ((Q ▷ C) ≫ R) := by
  refine ⟨fun c => ?_, fun x => ?_⟩
  · have e : lift (𝟙 (A ⊗ B)) (SSet.const c) ≫ (Q ▷ C) ≫ R =
        Q ≫ lift (𝟙 AB) (SSet.const c) ≫ R := by
      rw [lift_whiskerRight_assoc, ← Category.assoc Q, comp_lift, SSet.comp_const, Category.comp_id,
        Category.id_comp]
    rw [e]
    exact hQ.2.2.1.comp (hR.2.2.1.1 c)
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact hR.2.2.1.2 _

/-- **`(A ⊗ B) ⊗ C` is universal for functors of three variables**: existence. -/
theorem exists_factor_three (hQ : IsStableTensorProduct.{w} Q) {R : AB ⊗ C ⟶ X}
    (hR : IsStableTensorProduct.{w} R) (hC : IsPresentable.{w} C) (hE : IsPresentable.{w} E)
    (hEs : IsStableCategory E) {K : (A ⊗ B) ⊗ C ⟶ E}
    (hK : PreservesColimitsInThreeVariables.{w} K) :
    ∃ f : X ⟶ E, SSet.PreservesSmallColimits.{w} f ∧
      AreNaturallyEquivalent ((Q ▷ C) ≫ R ≫ f) K := by
  obtain ⟨⟨hX, -⟩, -⟩ := id hR
  obtain ⟨G, hG, e⟩ := hQ.exists_extension_whiskerRight hC hE hEs hK.1 hK.2
  obtain ⟨f, hf, e'⟩ := exists_extension (T := ⟨X, hX⟩) (E := ⟨E, inferInstance⟩) hR hE hEs hG
  exact ⟨f.hom, hf, (e'.comp_left _).trans e⟩

omit [Quasicategory A] [Quasicategory B] [Quasicategory C] in
/-- **`(A ⊗ B) ⊗ C` is universal for functors of three variables**: uniqueness. -/
theorem areNaturallyEquivalent_three (hQ : IsStableTensorProduct.{w} Q) {R : AB ⊗ C ⟶ X}
    (hR : IsStableTensorProduct.{w} R) (hE : IsPresentable.{w} E) (hEs : IsStableCategory E)
    {f g : X ⟶ E} (hf : SSet.PreservesSmallColimits.{w} f) (hg : SSet.PreservesSmallColimits.{w} g)
    (e : AreNaturallyEquivalent ((Q ▷ C) ≫ R ≫ f) ((Q ▷ C) ≫ R ≫ g)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨S, hS, hSe⟩ := hR.2.2.2 E inferInstance hE hEs
  refine CocontinuousRestriction.areNaturallyEquivalent hS hSe hf hg
    (hQ.areNaturallyEquivalent_of_whiskerRight hE hEs (fun c => ?_) (fun c => ?_) e)
  · rw [← Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp (hR.2.2.1.1 c) hf
  · rw [← Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp (hR.2.2.1.1 c) hg

omit [Quasicategory E] in
/-- **The tensor product is associative**: a tensor product `A ⊗ (B ⊗ C)` is also one of `A ⊗ B`
and `C`, so that the two exterior products of three objects agree. -/
theorem exists_associator (hP : IsStableTensorProduct.{w} P) (hQ : IsStableTensorProduct.{w} Q)
    (hA : IsPresentable.{w} A) (hC : IsPresentable.{w} C) (hCs : IsStableCategory C)
    {L : A ⊗ BC ⟶ X} (hL : IsStableTensorProduct.{w} L) :
    ∃ R : AB ⊗ C ⟶ X, IsStableTensorProduct.{w} R ∧
      AreNaturallyEquivalent ((α_ A B C).hom ≫ (A ◁ P) ≫ L) ((Q ▷ C) ≫ R) := by
  obtain ⟨⟨_, hX⟩, hXs, -⟩ := id hL
  obtain ⟨⟨_, hAB⟩, -⟩ := id hQ
  obtain ⟨⟨_, -⟩, -⟩ := id hP
  obtain ⟨X₀, R₀, hR₀⟩ := exists_isStableTensorProduct hAB hC hCs
  obtain ⟨⟨_, hX₀⟩, hX₀s, -⟩ := id hR₀
  have hP' := hP.braiding_comp
  have hL' := hL.braiding_comp
  have hK : (α_ A B C).hom ≫ (A ◁ P) ≫ L = reverseThree A B C ≫ (((β_ C B).hom ≫ P) ▷ A) ≫
      (β_ BC A).hom ≫ L := rfl
  obtain ⟨g, hg, eg⟩ := hQ.exists_factor_three hR₀ hC hX hXs
    (hP'.preservesColimitsInThreeVariables hL').reverse
  obtain ⟨h, hh, eh⟩ := hP'.exists_factor_three hL' hA hX₀ hX₀s
    (hQ.preservesColimitsInThreeVariables hR₀).reverse
  have hgh : IsEquivalence g := by
    refine ⟨inferInstance, inferInstance, h, ?_, ?_⟩
    · refine hQ.areNaturallyEquivalent_three hR₀ hX₀ hX₀s
        (PresentableObj.preservesSmallColimits_id _)
        (PresentableObj.preservesSmallColimits_comp hg hh) ?_
      exact ((eg.comp_right h).trans (eh.comp_left (reverseThree A B C))).symm
    · refine hP'.areNaturallyEquivalent_three hL' hX hXs
        (PresentableObj.preservesSmallColimits_comp hh hg)
        (PresentableObj.preservesSmallColimits_id _) ?_
      exact (eh.comp_right g).trans (eg.comp_left (reverseThree C B A))
  exact ⟨R₀ ≫ g, hR₀.comp_equivalence hX hXs hgh, hK ▸ eg.symm⟩

end Associativity

end IsStableTensorProduct

end InfinityCat
