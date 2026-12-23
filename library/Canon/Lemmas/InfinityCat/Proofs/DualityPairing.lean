import Canon.InfinityCat.StableDuality
import Canon.Lemmas.InfinityCat.Proofs.CompositionTensor
import Canon.Lemmas.InfinityCat.UnitConstraintExistence

/-!
# A perfect pairing is a duality

Let evaluation at `S` identify colimit-preserving functors out of `U` with their targets, as for
spectra.  A pairing `e : A' × A ⟶ U` that preserves colimits in each variable exhibits `A'` as the
dual of `A` as soon as `d ↦ e (d, -)` is an equivalence from `A'` to `Fun^L(A, U)` and composition
`Fun^L(U, A) × Fun^L(A, U) ⟶ Fun^L(A, A)` is a tensor product: then `A ⊗ A'` is `Fun^L(A, A)`,
the coevaluation is the identity, the first triangle identity holds on the nose and the second
follows from linearity over `U`, as a linear functor is determined by its value at `S`.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.3.2.

## Main results

* `InfinityCat.areNaturallyEquivalent_braiding_of_unit`: the action of `U` on itself is symmetric.
* `InfinityCat.exists_hasTriangleIdentities_compositionHom`: the triangle identities.
* `InfinityCat.exists_hasTriangleIdentities_of_isEquivalence`: the stable case.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- Evaluation of a transpose, on simplices. -/
theorem ev_app_curry_apply {X Y E : SSet.{u}} (f : X ⊗ Y ⟶ E) (m : SimplexCategoryᵒᵖ)
    (x : X.obj m) (y : Y.obj m) :
    ((ihom.ev X).app E).app m (x, (MonoidalClosed.curry f).app m y) = f.app m (x, y) :=
  congrArg (fun φ : X ⊗ Y ⟶ E => φ.app m (x, y))
    (MonoidalClosed.whiskerLeft_curry_ihom_ev_app X E f)

variable {U : SSet.{u}} [Quasicategory U] {S : U _⦋0⦌}

omit [Quasicategory U] in
/-- Functors out of `U` that preserve colimits and agree at `S` are naturally equivalent. -/
theorem areNaturallyEquivalent_of_evalAt {E : SSet.{u}} [Quasicategory E]
    (h : IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ SSet.evalAt E S)) {f g : U ⟶ E}
    (hf : SSet.PreservesSmallColimits.{w} f) (hg : SSet.PreservesSmallColimits.{w} g)
    (e : E.VertexIso (f.app _ S) (g.app _ S)) : AreNaturallyEquivalent f g := by
  have h' : IsEquivalence ((fullSubcomplex _ (cocontinuousMaps.{w} U E)).ι ≫ SSet.evalAt E S) := h
  obtain ⟨-, -, κ, h₁, -⟩ := h'
  let v : ∀ χ : U ⟶ E, SSet.PreservesSmallColimits.{w} χ →
      (fullSubcomplex _ (cocontinuousMaps.{w} U E) : SSet.{u}) _⦋0⦌ := fun χ hχ =>
    ⟨SSet.diagramVertex χ, (vertex_mem_fullSubcomplex_iff _).2
      (show SSet.PreservesSmallColimits.{w} (homOfVertex (SSet.diagramVertex χ)) from
        (SSet.homOfVertex_diagramVertex_eq χ).symm ▸ hχ)⟩
  have hv : ∀ χ hχ, ((fullSubcomplex _ (cocontinuousMaps.{w} U E)).ι ≫ SSet.evalAt E S).app _
      (v χ hχ) = χ.app _ S := fun χ hχ => by
    rw [NatTrans.comp_app_apply]
    exact SSet.evalAt_app_diagramVertex χ S
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent h₁ (v f hf)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent h₁ (v g hg)
  have e' : E.VertexIso
      (((fullSubcomplex _ (cocontinuousMaps.{w} U E)).ι ≫ SSet.evalAt E S).app _ (v f hf))
      (((fullSubcomplex _ (cocontinuousMaps.{w} U E)).ι ≫ SSet.evalAt E S).app _ (v g hg)) := by
    rw [hv f hf, hv g hg]
    exact e
  obtain ⟨m⟩ := nonempty_hoIso_map κ e'
  exact areNaturallyEquivalent_iff_vertexIso.2
    (nonempty_hoIso_map (fullSubcomplex _ (cocontinuousMaps.{w} U E)).ι ⟨a ≪≫ m ≪≫ b.symm⟩)

/-- **The unital action of `U` on itself is symmetric.** -/
theorem areNaturallyEquivalent_braiding_of_unit {a : U ⊗ U ⟶ U}
    (ha : PreservesColimitsInEachVariable.{w} a)
    (hη : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 U) ≫ a) (𝟙 U))
    (h : IsEquivalence ((cocontinuousFunctors.{w} U U).ι ≫ SSet.evalAt U S)) :
    AreNaturallyEquivalent a ((β_ U U).hom ≫ a) := by
  refine areNaturallyEquivalent_of_evaluation h ha.1 (fun y => ?_) ?_
  · rw [← Category.assoc, lift_braiding_hom]
    exact ha.2 y
  refine hη.trans (AreNaturallyEquivalent.symm ?_)
  rw [← Category.assoc, lift_braiding_hom]
  refine areNaturallyEquivalent_of_evalAt h (ha.1 S) (PresentableObj.preservesSmallColimits_id U) ?_
  rw [app_lift_const_comm]
  exact vertexIso_app_of_areNaturallyEquivalent hη S

omit [Quasicategory U] in
/-- The composite of `c ↦ a (c, x)` and `y ↦ e (d, y)`, as a functor of `y`, `x` and `d`. -/
theorem uncurry_comp_compositionHom_ι {A A' : SSet.{u}} {a : U ⊗ A ⟶ A} {e : A' ⊗ A ⟶ U}
    {κ : A ⟶ (fullSubcomplex _ (cocontinuousMaps.{w} U A) : SSet.{u})}
    (hκ : κ ≫ (fullSubcomplex _ (cocontinuousMaps.{w} U A)).ι = curry a)
    {k : A' ⟶ (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u})}
    (hk : k ≫ (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι = curry ((β_ A A').hom ≫ e)) :
    uncurry (((κ ▷ A') ≫ (_ ◁ k) ≫ compositionHom.{w} A U A) ≫
        (fullSubcomplex _ (cocontinuousMaps.{w} A A)).ι) =
      lift (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ e) (snd _ _ ≫ fst _ _) ≫ a := by
  have e₁ : ((κ ▷ A') ≫ (_ ◁ k) ≫ compositionHom.{w} A U A) ≫
        (fullSubcomplex _ (cocontinuousMaps.{w} A A)).ι =
      ((κ ≫ (fullSubcomplex _ (cocontinuousMaps.{w} U A)).ι) ⊗ₘ
        (k ≫ (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι)) ≫ compositionMap A U A := by
    simp only [Category.assoc, compositionHom_ι]
    ext m p
    rfl
  rw [e₁, hκ, hk, MonoidalClosed.uncurry_natural_left, compositionMap,
    MonoidalClosed.uncurry_curry]
  ext m ⟨c, ⟨x, d⟩⟩
  exact (ev_app_curry_apply a m _ x).trans (congrArg (fun q : U.obj m => a.app m (q, x))
    (ev_app_curry_apply ((β_ A A').hom ≫ e) m c d))

/-- **The triangle identities of a perfect pairing**, for any unital actions of `U`.  They hold
for composition `Fun^L(U, A) × Fun^L(A, U) ⟶ Fun^L(A, A)`, read as a functor on `A × A'`. -/
theorem exists_hasTriangleIdentities_compositionHom {A A' : SSet.{u}} [Quasicategory A]
    [Quasicategory A'] (hUp : IsPresentable.{w} U) (hAp : IsPresentable.{w} A)
    (hevA : IsEquivalence ((cocontinuousFunctors.{w} U A).ι ≫ SSet.evalAt A S))
    (hevU : IsEquivalence ((cocontinuousFunctors.{w} U U).ι ≫ SSet.evalAt U S))
    (e : A' ⊗ A ⟶ U) (he : PreservesColimitsInEachVariable.{w} e)
    (k : A' ⟶ (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u}))
    (hk : k ≫ (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι = curry ((β_ A A').hom ≫ e))
    (hke : IsEquivalence k) {aA : U ⊗ A ⟶ A} {aA' : U ⊗ A' ⟶ A'}
    (haA : PreservesColimitsInEachVariable.{w} aA)
    (hηA : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 A) ≫ aA) (𝟙 A))
    (haA' : PreservesColimitsInEachVariable.{w} aA')
    (hηA' : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 A') ≫ aA') (𝟙 A')) :
    ∃ (κ : A ⟶ (fullSubcomplex _ (cocontinuousMaps.{w} U A) : SSet.{u}))
      (u : (fullSubcomplex _ (cocontinuousMaps.{w} A A) : SSet.{u}) _⦋0⦌),
      κ ≫ (fullSubcomplex _ (cocontinuousMaps.{w} U A)).ι = curry aA ∧ IsEquivalence κ ∧
        HasTriangleIdentities.{w} ((κ ▷ A') ≫ (_ ◁ k) ≫ compositionHom.{w} A U A) aA aA' e u := by
  have hcA : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K A :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hAp.1 hK
  have hcU : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K U :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hUp.1 hK
  obtain ⟨aU, ηU, haU, hηU⟩ := exists_isUnitConstraint hUp hevU
  let V : SSet.{u} := (fullSubcomplex _ (cocontinuousMaps.{w} U A) : SSet.{u})
  let W : SSet.{u} := (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u})
  let T : SSet.{u} := (fullSubcomplex _ (cocontinuousMaps.{w} A A) : SSet.{u})
  have : Quasicategory V := inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  have : Quasicategory W := inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  have : Quasicategory T := inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))
  -- `A` is `Fun^L(U, A)`
  have hκA : ∀ x, (curry aA).app _ x ∈ cocontinuousMaps.{w} U A := fun x => by
    change SSet.PreservesSmallColimits.{w} (homOfVertex _)
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry]
    exact haA.1 x
  let κ : A ⟶ V :=
    Subcomplex.lift (curry aA) (range_le_fullSubcomplex (P := cocontinuousMaps.{w} U A) _ hκA)
  have hκ : κ ≫ (fullSubcomplex _ (cocontinuousMaps.{w} U A)).ι = curry aA :=
    Subcomplex.lift_ι _ _
  have hκe : IsEquivalence κ := by
    refine IsEquivalence.of_comp_right (F' := (fullSubcomplex _ (cocontinuousMaps.{w} U A)).ι ≫
      SSet.evalAt A S) hevA ((isEquivalence_of_isIso_map (𝟙 A)).of_areNaturallyEquivalent ?_)
    rw [reassoc_of% hκ, comp_evalAt, MonoidalClosed.uncurry_curry]
    exact hηA.symm
  -- composition and the identity
  let P : A ⊗ A' ⟶ T := (κ ▷ A') ≫ (V ◁ k) ≫ compositionHom.{w} A U A
  let u : T _⦋0⦌ := ⟨SSet.diagramVertex (𝟙 A), (vertex_mem_fullSubcomplex_iff _).2 (by
    change SSet.PreservesSmallColimits.{w} (homOfVertex _)
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact PresentableObj.preservesSmallColimits_id A)⟩
  refine ⟨κ, u, hκ, hκe, ?_, ?_⟩
  · -- the first triangle identity
    let Q : T ⊗ A ⟶ A := (β_ T A).hom ≫ uncurry (fullSubcomplex _ (cocontinuousMaps.{w} A A)).ι
    refine ⟨Q, ⟨fun x => ?_, fun f => ?_⟩, ?_, ?_⟩
    · rw [← Category.assoc, lift_braiding_hom, ← comp_evalAt]
      exact preservesSmallColimits_cocontinuous_ι hcA x
    · rw [← Category.assoc, lift_braiding_hom, ← homOfVertex_app_eq]
      exact (vertex_mem_fullSubcomplex_iff _).1 f.2
    · have h' : (P ▷ A) ≫ Q = contractLeft aA e := by
        have e₂ : (P ▷ A) ≫ Q = (β_ (A ⊗ A') A).hom ≫
            uncurry (P ≫ (fullSubcomplex _ (cocontinuousMaps.{w} A A)).ι) := by
          rw [MonoidalClosed.uncurry_natural_left, ← BraidedCategory.braiding_naturality_left_assoc]
        rw [e₂, uncurry_comp_compositionHom_ι hκ hk]
        ext m p
        rfl
      exact h' ▸ areNaturallyEquivalent_refl _
    · rw [← Category.assoc, lift_braiding_hom, ← homOfVertex_app_eq]
      have : homOfVertex ((fullSubcomplex _ (cocontinuousMaps.{w} A A)).ι.app _ u) = 𝟙 A :=
        SSet.homOfVertex_diagramVertex_eq (𝟙 A)
      rw [this]
      exact areNaturallyEquivalent_refl _
  · -- the second triangle identity
    obtain ⟨-, -, k', h₁, h₂⟩ := id hke
    have hk' : IsEquivalence k' := ⟨inferInstance, inferInstance, k, h₂.symm, h₁.symm⟩
    let pre : T ⊗ W ⟶ W := (β_ T W).hom ≫ compositionHom.{w} A A U
    have hpre : PreservesColimitsInEachVariable.{w} pre := by
      have h := preservesColimitsInEachVariable_compositionHom.{w} (A := A) (U := A) hcU hcA
      refine ⟨fun y => ?_, fun x => ?_⟩
      · rw [← Category.assoc, lift_braiding_hom]
        exact h.2 y
      · rw [← Category.assoc, lift_braiding_hom]
        exact h.1 x
    let Q : T ⊗ A' ⟶ A' := (T ◁ k) ≫ pre ≫ k'
    refine ⟨Q, ?_, ?_, ?_⟩
    · exact (hpre.comp (IsEquivalence.preservesSmallColimits hk')).whiskerLeft_comp
        (IsEquivalence.preservesSmallColimits hke)
    · -- linearity and symmetry
      let L : U ⊗ (A' ⊗ A) ⟶ U :=
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ aA) ≫ e
      let R : U ⊗ (A' ⊗ A) ⟶ U :=
        lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ aA') (snd _ _ ≫ snd _ _) ≫ e
      let M : U ⊗ (A' ⊗ A) ⟶ U := (U ◁ e) ≫ aU
      have hM : ∀ q, SSet.PreservesSmallColimits.{w} (lift (𝟙 U) (SSet.const q) ≫ M) := fun q => by
        rw [lift_whiskerLeft_assoc, SSet.const_comp]
        exact haU.1 _
      have hMS : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 _) ≫ M) e := by
        have : lift (SSet.const S) (𝟙 (A' ⊗ A)) ≫ M = e ≫ lift (SSet.const S) (𝟙 U) ≫ aU := by
          ext m q
          rfl
        rw [this]
        simpa only [Category.comp_id] using AreNaturallyEquivalent.comp_left ⟨ηU, hηU⟩ e
      have hL : AreNaturallyEquivalent L M := by
        refine areNaturallyEquivalent_of_evaluation hevU ?_ hM (AreNaturallyEquivalent.trans ?_
          hMS.symm)
        · rintro ⟨d, x⟩
          have : lift (𝟙 U) (SSet.const ((d, x) : (A' ⊗ A : SSet.{u}) _⦋0⦌)) ≫ L =
              (lift (𝟙 U) (SSet.const x) ≫ aA) ≫ lift (SSet.const d) (𝟙 A) ≫ e := by
            ext m q
            rfl
          rw [this]
          exact PresentableObj.preservesSmallColimits_comp (haA.1 x) (he.2 d)
        · have : lift (SSet.const S) (𝟙 (A' ⊗ A)) ≫ L =
              (A' ◁ (lift (SSet.const S) (𝟙 A) ≫ aA)) ≫ e := by
            ext m q
            rfl
          rw [this]
          simpa only [MonoidalCategory.whiskerLeft_id, Category.id_comp] using
            (hηA.whiskerLeft A').comp_right e
      have hR : AreNaturallyEquivalent R M := by
        refine areNaturallyEquivalent_of_evaluation hevU ?_ hM (AreNaturallyEquivalent.trans ?_
          hMS.symm)
        · rintro ⟨d, x⟩
          have : lift (𝟙 U) (SSet.const ((d, x) : (A' ⊗ A : SSet.{u}) _⦋0⦌)) ≫ R =
              (lift (𝟙 U) (SSet.const d) ≫ aA') ≫ lift (𝟙 A') (SSet.const x) ≫ e := by
            ext m q
            rfl
          rw [this]
          exact PresentableObj.preservesSmallColimits_comp (haA'.1 d) (he.1 x)
        · have : lift (SSet.const S) (𝟙 (A' ⊗ A)) ≫ R =
              ((lift (SSet.const S) (𝟙 A') ≫ aA') ▷ A) ≫ e := by
            ext m q
            rfl
          rw [this]
          simpa only [MonoidalCategory.id_whiskerRight, Category.id_comp] using
            (hηA'.whiskerRight A).comp_right e
      let Z : SSet.{u} := A ⊗ ((A ⊗ A') ⊗ A')
      let dy : Z ⟶ A' ⊗ A := lift (snd _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _)
      let dx : Z ⟶ A' ⊗ A := lift (snd _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _ ≫ fst _ _)
      have hX : AreNaturallyEquivalent (lift (dy ≫ e) dx ≫ L) (lift (dx ≫ e) dy ≫ R) := by
        refine (hL.comp_left _).trans (AreNaturallyEquivalent.trans ?_ (hR.comp_left _).symm)
        simp only [M, lift_whiskerLeft_assoc]
        have h := (areNaturallyEquivalent_braiding_of_unit haU ⟨ηU, hηU⟩ hevU).comp_left
          (lift (dy ≫ e) (dx ≫ e))
        rwa [← Category.assoc, lift_braiding_hom] at h
      have hc : AreNaturallyEquivalent (curry (lift (dy ≫ e) dx ≫ L))
          (curry (lift (dx ≫ e) dy ≫ R)) := by
        simp only [MonoidalClosed.curry_eq]
        exact (hX.ihom_map A).comp_left _
      let ι := (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι
      have e₁ : ((P ▷ A') ≫ (T ◁ k) ≫ pre) ≫ ι = curry (lift (dy ≫ e) dx ≫ L) := by
        have e₀ : ((P ▷ A') ≫ (T ◁ k) ≫ pre) ≫ ι =
            lift (snd _ _ ≫ k ≫ ι) (fst _ _ ≫ (κ ⊗ₘ k) ≫
              ((fullSubcomplex _ (cocontinuousMaps.{w} U A)).ι ⊗ₘ ι) ≫ compositionMap A U A) ≫
                compositionMap A A U := by
          simp only [pre, ι, P, Category.assoc, compositionHom_ι]
          ext m p
          rfl
        have e₃ : (κ ⊗ₘ k) ≫ ((fullSubcomplex _ (cocontinuousMaps.{w} U A)).ι ⊗ₘ ι) =
            curry aA ⊗ₘ curry ((β_ A A').hom ≫ e) := by
          rw [← hκ, ← hk, MonoidalCategory.tensorHom_comp_tensorHom]
        rw [e₀, reassoc_of% e₃, show k ≫ ι = curry ((β_ A A').hom ≫ e) from hk]
        refine MonoidalClosed.uncurry_injective ?_
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
        simp only [compositionMap, MonoidalClosed.uncurry_curry]
        ext m ⟨y, ⟨x, d⟩, d'⟩
        have key : ((ihom.ev A).app A).app m (y, (compositionMap A U A).app m
            ((curry aA).app m x, (curry ((β_ A A').hom ≫ e)).app m d)) =
              aA.app m (e.app m (d, y), x) := by
          rw [compositionMap]
          exact (ev_app_curry_apply _ m y _).trans ((ev_app_curry_apply aA m _ x).trans
            (congrArg (fun q : U.obj m => aA.app m (q, x))
              (ev_app_curry_apply ((β_ A A').hom ≫ e) m y d)))
        exact (ev_app_curry_apply ((β_ A A').hom ≫ e) m _ d').trans
          (congrArg (fun q : A.obj m => e.app m (d', q)) key)
      have e₂ : (contractRight aA' e ≫ k) ≫ ι = curry (lift (dx ≫ e) dy ≫ R) := by
        rw [Category.assoc, show k ≫ ι = curry ((β_ A A').hom ≫ e) from hk,
          ← MonoidalClosed.curry_natural_left, contractRight]
        refine congrArg curry ?_
        ext m ⟨y, ⟨x, d⟩, d'⟩
        rfl
      have hW : AreNaturallyEquivalent ((P ▷ A') ≫ (T ◁ k) ≫ pre) (contractRight aA' e ≫ k) := by
        refine areNaturallyEquivalent_of_comp_ι ?_
        rw [e₁, e₂]
        exact hc
      have hfin := (hW.comp_right k').trans
        (show AreNaturallyEquivalent ((contractRight aA' e ≫ k) ≫ k') (contractRight aA' e) by
          simpa only [Category.assoc, Category.comp_id] using
            h₁.symm.comp_left (contractRight aA' e))
      simpa only [Q, Category.assoc] using hfin
    · have e₀ : lift (SSet.const u) (𝟙 W) ≫ pre = 𝟙 W := by
        rw [← Category.assoc, lift_braiding_hom]
        refine (cancel_mono (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι).1 ?_
        rw [Category.assoc, compositionHom_ι, Category.id_comp]
        refine MonoidalClosed.uncurry_injective ?_
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
          compositionMap, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
        have e' : lift (𝟙 A) (SSet.const (SSet.diagramVertex (𝟙 A))) ≫ (ihom.ev A).app A = 𝟙 A := by
          rw [← MonoidalClosed.uncurry_id_eq_ev, ← homOfVertex_app_eq]
          exact SSet.homOfVertex_diagramVertex_eq (𝟙 A)
        ext m ⟨y, g⟩
        exact congrArg (fun q : A.obj m => ((ihom.ev A).app U).app m (q, g.1))
          (congrArg (fun φ : A ⟶ A => φ.app m y) e')
      have e₁ : lift (SSet.const u) (𝟙 A') ≫ Q = (k ≫ lift (SSet.const u) (𝟙 W) ≫ pre) ≫ k' := by
        ext m q
        rfl
      rw [e₁, e₀, Category.comp_id]
      exact h₁.symm

/-- **The triangle identities of a perfect pairing of stable categories**, for any unital actions
of `U`. -/
theorem exists_hasTriangleIdentities_of_isEquivalence {A A' : SSet.{u}} [Quasicategory A]
    [Quasicategory A']
    (hev : ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ SSet.evalAt E S))
    (hUp : IsPresentable.{w} U) (hUs : SSet.IsStableCategory U)
    (hAp : IsPresentable.{w} A) (hAs : SSet.IsStableCategory A)
    (e : A' ⊗ A ⟶ U) (he : PreservesColimitsInEachVariable.{w} e)
    (k : A' ⟶ (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u}))
    (hk : k ≫ (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι = curry ((β_ A A').hom ≫ e))
    (hke : IsEquivalence k)
    (hT : IsStableTensorProduct.{w} (compositionHom.{w} A U A))
    {aA : U ⊗ A ⟶ A} {aA' : U ⊗ A' ⟶ A'} (haA : PreservesColimitsInEachVariable.{w} aA)
    (hηA : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 A) ≫ aA) (𝟙 A))
    (haA' : PreservesColimitsInEachVariable.{w} aA')
    (hηA' : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 A') ≫ aA') (𝟙 A')) :
    ∃ (T : SSet.{u}) (P : A ⊗ A' ⟶ T) (u : T _⦋0⦌),
      IsStableTensorProduct.{w} P ∧ HasTriangleIdentities.{w} P aA aA' e u := by
  obtain ⟨κ, u, -, hκ, h⟩ := exists_hasTriangleIdentities_compositionHom hUp hAp
    (hev A inferInstance hAp hAs) (hev U inferInstance hUp hUs) e he k hk hke haA hηA haA' hηA'
  exact ⟨_, _, u, (hT.precomp_equivalence_right hke).precomp_equivalence hκ, h⟩

end InfinityCat
