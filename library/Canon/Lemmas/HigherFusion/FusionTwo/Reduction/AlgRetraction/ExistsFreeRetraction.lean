/-
The free retraction of augmented objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Adjoints
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.CutPairScalar
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.CutRetract
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.LiftAdjoint
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.ScalarModification
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.TransMonadLinear

/-!
# The free retraction of augmented objects

A module 2-functor `free` from the regular module to augmented objects, with a module
transformation `ν` from `free` followed by forgetting to the identity that has the same adjoint `σ`
on both sides, gives a free retraction: `sect` and `retr` are the compatible parts of `σ` and `ν`
along forgetting, and between unit and counit they give a scalar, nonzero as it is at a generator.

* `HigherFusion.Reduction.exists_freeRetraction`: the free retraction, with adjoints and with the
  components of `retr` as the compatible parts of those of `ν`.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

section Bicat

variable {D : Type*} [Bicategory D] {a b : D}

/-- An equivalence has one inverse that is adjoint to it on both sides. -/
theorem exists_inverse_adjoint {f : a ⟶ b} (h : IsEquivalence f) :
    ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) ∧ Nonempty (f ⊣ g) ∧
      Nonempty (g ⊣ f) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  let e := Equivalence.mkOfAdjointifyCounit η ε
  let e' := Equivalence.mkOfAdjointifyCounit ε.symm η.symm
  exact ⟨g, ⟨η⟩, ⟨ε⟩, ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩,
    ⟨⟨e'.unit.hom, e'.counit.hom, e'.left_triangle_hom, e'.right_triangle_hom⟩⟩⟩

/-- A splitting of an idempotent moves along an isomorphism. -/
theorem splitting_transport {C : Type*} [Category C] {X Y Q : C} (j : X ≅ Y) {i : Q ⟶ X}
    {p : X ⟶ Q} {c : X ⟶ X} {c' : Y ⟶ Y} (h : i ≫ p = 𝟙 Q) (h' : p ≫ i = c)
    (hc : c ≫ j.hom = j.hom ≫ c') :
    ∃ (i' : Q ⟶ Y) (p' : Y ⟶ Q), i' ≫ p' = 𝟙 Q ∧ p' ≫ i' = c' := by
  refine ⟨i ≫ j.hom, j.inv ≫ p, by simp [h], ?_⟩
  rw [Category.assoc, ← Category.assoc p, h', hc, Iso.inv_hom_id_assoc]

/-- A sandwich through the parts of two 1-morphisms contracts to the idempotents. -/
theorem sandwich_contract {θ q : a ⟶ b} {ψ q' : b ⟶ a} (Γ : 𝟙 a ⟶ θ ≫ ψ) (o : θ ⟶ q)
    (o' : ψ ⟶ q') (i : q ⟶ θ) (i' : q' ⟶ ψ) (Δ : θ ≫ ψ ⟶ 𝟙 a) :
    (Γ ≫ o ▷ ψ ≫ q ◁ o') ≫ i ▷ q' ≫ θ ◁ i' ≫ Δ = Γ ≫ (o ≫ i) ▷ ψ ≫ θ ◁ (o' ≫ i') ≫ Δ := by
  simp only [Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc]

end Bicat

open ModuleTwoFunctor

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  {a : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} {μ : a ≫ a ⟶ a} {η : 𝟙 MC.tensorUnit.unit ⟶ a}
  {c₀ : 𝟙 MC.tensorUnit.unit ⟶ a ≫ a} {k : Type w₀} [Field k] [IsAlgClosed k]
  [∀ p q : M, Preadditive (p ⟶ q)] [∀ p q : M, Linear k (p ⟶ q)] [LocallyLinear k M]
  [∀ p q : M, IsIdempotentComplete (p ⟶ q)]

omit [IsAlgClosed k] [LocallyLinear k M] [∀ p q : M, IsIdempotentComplete (p ⟶ q)] in
/-- The forgetful module 2-functor is linear. -/
theorem forgetModule_isLinear : (forgetModule MC μ η).toPseudofunctor.IsLinear k where
  additive a b := inferInstanceAs (TransMonad.homVal a b).Additive
  linear a b := inferInstanceAs ((TransMonad.homVal a b).Linear k)

variable (hc₀ : IsCasimir μ η c₀) (hlin : MC.IsLinear k)
  (hC : IsFiniteSemisimpleTwoCategory M k)
  (hA : IsFiniteSemisimpleTwoCategory (endMonad MC.toTensorAssociator μ η).Alg k)

include hc₀ hlin hC hA in
/-- **The free retraction of augmented objects, with adjoints.** -/
theorem exists_freeRetraction
    (free : ModuleTwoFunctor (ModuleTwoCategory.regular MC) (algModule MC μ η))
    (hfree : free.toPseudofunctor.IsLinear k)
    {ν : free.comp (forgetModule MC μ η) ⟶ ModuleTwoFunctor.id (ModuleTwoCategory.regular MC)}
    {σ : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ free.comp (forgetModule MC μ η)}
    (adj : Bicategory.Adjunction σ ν) (adj' : Bicategory.Adjunction ν σ)
    {J : (endMonad MC.toTensorAssociator μ η).Alg} [Simple (𝟙 J)]
    (hgen : ∀ m : (endMonad MC.toTensorAssociator μ η).Alg, ¬ IsZero (𝟙 m) →
      ∃ (c : M) (f : (algModule MC μ η).actObj c J ⟶ m), ¬ IsZero f)
    (hν : IsCutSimple MC c₀ k (n := free.obj J.obj) (m := J) (ν.trans.app J.obj)) :
    ∃ (sect : ModuleTwoFunctor.id (algModule MC μ η) ⟶ (forgetModule MC μ η).comp free)
      (retr : (forgetModule MC μ η).comp free ⟶ ModuleTwoFunctor.id (algModule MC μ η))
      (incl : 𝟙 (ModuleTwoFunctor.id (algModule MC μ η)) ⟶ sect ≫ retr)
      (proj : sect ≫ retr ⟶ 𝟙 (ModuleTwoFunctor.id (algModule MC μ η))),
      incl ≫ proj = 𝟙 _ ∧ HasAdjoints sect ∧ HasAdjoints retr ∧
      ∀ m : (endMonad MC.toTensorAssociator μ η).Alg,
        ∃ (i : (retr.trans.app m).1 ⟶ ν.trans.app m.obj) (p : ν.trans.app m.obj ⟶ (retr.trans.app m).1),
          i ≫ p = 𝟙 _ ∧ p ≫ i = cut MC c₀ (free.obj m.obj) m (ν.trans.app m.obj) := by
  let U := forgetModule MC μ η
  let A := algModule MC μ η
  have := isLinear_regular k hlin
  have := algModule_isLinear μ η k hlin
  let l₁ : (ModuleTwoFunctor.id A).comp U ⟶ U := leftUnitTransformation U
  let r₁ : U ⟶ U.comp (ModuleTwoFunctor.id (ModuleTwoCategory.regular MC)) :=
    rightUnitTransformationInv U
  let s₁ : U.comp (free.comp U) ⟶ (U.comp free).comp U := assocTransformationInv U free U
  have hl : IsEquivalence (l₁ ≫ r₁) := isEquivalence_of_app _ fun m =>
    IsEquivalence.comp (isEquivalence_id _) (isEquivalence_id _)
  have hs : IsEquivalence s₁ := isEquivalence_of_app _ fun m => isEquivalence_id _
  obtain ⟨L', ⟨iL⟩, -, ⟨aL⟩, ⟨aL'⟩⟩ := exists_inverse_adjoint hl
  obtain ⟨S', ⟨iS⟩, -, ⟨aS⟩, ⟨aS'⟩⟩ := exists_inverse_adjoint hs
  let θs := (l₁ ≫ r₁) ≫ preTransformation U σ ≫ s₁
  let θr := (S' ≫ preTransformation U ν) ≫ L'
  let adj₁ : Bicategory.Adjunction θs θr := aL.comp ((preAdjunction U adj).comp aS)
  let adj₂ : Bicategory.Adjunction θr θs := (aS'.comp (preAdjunction U adj')).comp aL'
  let incl := cutPairIn hc₀ hlin adj₁.unit
  let raw := cutPairOut hc₀ hlin adj₂.counit
  -- the components of `θr` are those of `ν`
  let j : ∀ m, θr.trans.app m ≅ ν.trans.app m.obj := fun m =>
    let iL₀ : 𝟙 m.obj ≅ L'.trans.app m :=
      ⟨iL.hom.1.as.app m, iL.inv.1.as.app m, congrArg (fun t => t.1.as.app m) iL.hom_inv_id,
        congrArg (fun t => t.1.as.app m) iL.inv_hom_id⟩ ≪≫
        whiskerRightIso (λ_ _) _ ≪≫ λ_ _
    let iS₀ : 𝟙 (free.obj m.obj).obj ≅ S'.trans.app m :=
      ⟨iS.hom.1.as.app m, iS.inv.1.as.app m, congrArg (fun t => t.1.as.app m) iS.hom_inv_id,
        congrArg (fun t => t.1.as.app m) iS.inv_hom_id⟩ ≪≫ λ_ _
    ((ρ_ _).symm ≪≫ whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso iS₀ _) _ ≪≫
      whiskerLeftIso _ iL₀).symm
  have hJ : IsCutSimple MC c₀ k (n := free.obj J.obj) (m := J) (θr.trans.app J) :=
    hν.of_iso (j J).symm
  have h0 := hJ.pair_ne_zero hc₀ (appAdjunction adj₁ J) (appAdjunction adj₂ J)
    (hC.isFiniteSemisimple _ _)
  have hval : (incl ≫ raw).1.as.app J = adj₁.unit.1.as.app J ≫
      cut MC c₀ J (free.obj J.obj) (θs.trans.app J) ▷ θr.trans.app J ≫
      θs.trans.app J ◁ cut MC c₀ (free.obj J.obj) J (θr.trans.app J) ≫
      adj₂.counit.1.as.app J := by
    refine Eq.trans ?_ ((sandwich_contract (adj₁.unit.1.as.app J)
      ((cutLiftOut θs hc₀ hlin).1.as.app J) ((cutLiftOut θr hc₀ hlin).1.as.app J)
      ((cutLiftIn θs hc₀ hlin).1.as.app J) ((cutLiftIn θr hc₀ hlin).1.as.app J)
      (adj₂.counit.1.as.app J)).trans ?_)
    · exact congrArg₂ (fun x y => x ≫ y) ((Category.id_comp _).trans (Category.comp_id _))
        ((Category.id_comp _).trans (Category.comp_id _))
    · exact congrArg₂ (fun x y => adj₁.unit.1.as.app J ≫ x ▷ θr.trans.app J ≫
        θs.trans.app J ◁ y ≫ adj₂.counit.1.as.app J)
        (cutLiftOut_cutLiftIn θs hc₀ hlin J) (cutLiftOut_cutLiftIn θr hc₀ hlin J)
  have hk := SemisimpleAbelian.exists_smul_id_of_division k
    (fun g : 𝟙 J ⟶ 𝟙 J => (eq_or_ne g 0).imp_right
      (hA.isFiniteSemisimple J J).isIso_of_ne_zero)
    ((hA.isFiniteSemisimple J J).2.1 _ _)
  obtain ⟨t, ht⟩ := hk ((incl ≫ raw).1.as.app J)
  have ht0 : t ≠ 0 := fun h => h0 <| by
    rw [h, zero_smul] at ht
    exact hval.symm.trans ht
  have hΓ := modification_app_eq_smul hA hgen (incl ≫ raw) ht
  have hincl : incl ≫ smulModification k t⁻¹ raw = 𝟙 _ := modification_ext fun m => by
    change incl.1.as.app m ≫ (t⁻¹ • raw.1.as.app m) = 𝟙 _
    rw [Linear.comp_smul]
    exact (congrArg (t⁻¹ • ·) (hΓ m)).trans (inv_smul_smul₀ ht0 (𝟙 (𝟙 m)))
  have := isIdempotentComplete_hom k ((ModuleTwoFunctor.id A).comp U) ((U.comp free).comp U)
  have := isIdempotentComplete_hom k ((U.comp free).comp U) ((ModuleTwoFunctor.id A).comp U)
  have key : ∀ {F G : ModuleTwoFunctor A A} [IsIdempotentComplete (G.comp U ⟶ F.comp U)]
      (θ : F.comp U ⟶ G.comp U), HasAdjoints θ → HasAdjoints (cutLift θ hc₀ hlin) := by
    intro F G _ θ h
    obtain ⟨⟨φ, ⟨a₁⟩⟩, φ', ⟨a₂⟩⟩ := h.of_retract
      (⟨cutLiftIn θ hc₀ hlin, cutLiftOut θ hc₀ hlin,
        modification_ext (cutLiftIn_cutLiftOut θ hc₀ hlin)⟩ :
        Retract (cutTransformation θ hc₀ hlin) θ)
    have hm₁ := fun m => TransMonad.mem_rightAdjoint (appAdjunction a₁ m)
      (mem_cutTransformation θ hc₀ hlin m)
    have hm₂ := fun m => TransMonad.mem_leftAdjoint (appAdjunction a₂ m)
      (mem_cutTransformation θ hc₀ hlin m)
    exact ⟨⟨_, ⟨liftForgetAdjunction (mem_cutTransformation θ hc₀ hlin) hm₁ a₁⟩⟩, _,
      ⟨liftForgetAdjunction hm₂ (mem_cutTransformation θ hc₀ hlin) a₂⟩⟩
  refine ⟨_, _, incl, smulModification k t⁻¹ raw, hincl, key θs ⟨⟨θr, ⟨adj₁⟩⟩, θr, ⟨adj₂⟩⟩,
    key θr ⟨⟨θs, ⟨adj₂⟩⟩, θs, ⟨adj₁⟩⟩, fun m => ?_⟩
  exact splitting_transport (j m) (cutLiftIn_cutLiftOut θr hc₀ hlin m)
    (cutLiftOut_cutLiftIn θr hc₀ hlin m) (cut_natural MC c₀ (j m).hom)

end HigherFusion.Reduction
