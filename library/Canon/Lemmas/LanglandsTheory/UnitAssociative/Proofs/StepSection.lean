import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.PointsDescend
import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepCuts

/-!
# The section of trivial first steps

A chain of two steps with roots whose first step is trivial receives one over a reduced algebra
of finite type whose first step is trivial, along an injection.  Over the whole of that one it
gives a section of the chains of two steps, and every chain there with trivial first step receives
a morphism from the section at its parameter.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_steps_descend`: descent;
* `LanglandsTheory.UnitAssociative.exists_section_of_firstStepExtends`: the section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation LanglandsSpectral DerivedGeometry
open LanglandsTheory.Translations (stepsOperation stepSlice stepSliceParams)
open LanglandsTheory.LoopFamilies (nodeAt)
open LanglandsTheory.Hecke (RootedFibre forgetObj forgetMap outputPart toOutputPart sliceForget
  chainBase_exists_lift chainBase_existsUnique_factor)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Trivial first steps pass along morphisms over the operations. -/
theorem FirstStepExtends.map {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (f : ChainPoint.Hom A B) {e : stepsOperation.{u} 1 = A.operation}
    {e' : stepsOperation.{u} 1 = B.operation} (hf : f.operation = eqToHom (e.symm.trans e'))
    (h : FirstStepExtends A e) : FirstStepExtends B e' := by
  have key : ∀ {σ τ : FactorisationOperation.{u + 1}} (e : stepsOperation.{u} 1 = σ)
      (e' : stepsOperation.{u} 1 = τ) (o : σ ⟶ τ), o = eqToHom (e.symm.trans e') →
      Function.Surjective (labelMap o) ∧
        ∀ c, aroundAll (nodeAt e c) ∅ ≤ (aroundAll (nodeAt e' c) ∅).lift o := by
    rintro σ τ e e' o rfl
    subst e e'
    exact ⟨fun i => ⟨i, labelMap_id i⟩, fun c => (ChainNode.lift_id _).ge⟩
  obtain ⟨hl, hle⟩ := key e e' f.operation hf
  exact UnitLocus.CutsExtend.map f hl (hle _) (hle _) h

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Injective morphisms over the operations reflect trivial first steps. -/
theorem FirstStepExtends.of_injective {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (f : ChainPoint.Hom A B) {e : stepsOperation.{u} 1 = A.operation}
    {e' : stepsOperation.{u} 1 = B.operation} (hf : f.operation = eqToHom (e.symm.trans e'))
    (hinj : Function.Injective f.map.hom) (h : FirstStepExtends B e') : FirstStepExtends A e := by
  have key : ∀ {σ τ : FactorisationOperation.{u + 1}} (e : stepsOperation.{u} 1 = σ)
      (e' : stepsOperation.{u} 1 = τ) (o : σ ⟶ τ), o = eqToHom (e.symm.trans e') →
      Function.Surjective (labelMap o) ∧
        ∀ c, aroundAll (nodeAt e c) ∅ ≤ (aroundAll (nodeAt e' c) ∅).lift o := by
    rintro σ τ e e' o rfl
    subst e e'
    exact ⟨fun i => ⟨i, labelMap_id i⟩, fun c => (ChainNode.lift_id _).ge⟩
  obtain ⟨hl, hle⟩ := key e e' f.operation hf
  exact (UnitLocus.cutsExtend_iff_of_injective f hl (hle _) (hle _) hinj).2 h

include hH in
/-- **Chains with trivial first step come from algebras of finite type.** -/
theorem exists_steps_descend (x : RootedFibre k H X (stepsOperation.{u} 1))
    (hx : IsReduced x.1.chain.algebra) (h : FirstStepExtends x.1.chain x.2.symm) :
    ∃ w : RootedFibre k H X (stepsOperation.{u} 1), Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k w.1.chain.algebra ∧ IsReduced w.1.chain.algebra ∧
        FirstStepExtends w.1.chain w.2.symm := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨C, f, hC, hf, hft, -⟩ := exists_chainPoint_descend hμ x.1.chain
  have : IsIso f.operation := hf ▸ inferInstance
  obtain ⟨B, m, g, hB, hBt, hinj, hgm, hg⟩ := exists_rootedChainPoint_descend
    (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') x.1 f hft
  have hm : (RootedChainPoint.Hom.chain m).operation = eqToHom (hB.trans hC) := by
    have h : g.operation ≫ (RootedChainPoint.Hom.chain m).operation = eqToHom hC :=
      (congrArg ChainPoint.Hom.operation hgm).trans hf
    rw [hg] at h
    rw [← cancel_epi (eqToHom hB.symm), h, eqToHom_trans]
  let w : RootedFibre k H X (stepsOperation.{u} 1) := ⟨B, (hB.trans hC).trans x.2⟩
  refine ⟨w, ⟨⟨m, IsHomLift.of_fac' _ _ _ w.2 x.2 ?_⟩⟩, hBt, isReduced_of_injective _ hinj,
    h.of_injective (RootedChainPoint.Hom.chain m) hm hinj⟩
  change (RootedChainPoint.Hom.chain m).operation = _
  rw [hm]
  simp only [Category.id_comp]
  exact (eqToHom_trans _ _).symm

variable (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)

include hH in
/-- **The section of a chain with trivial first step**: over the whole of the chain it is a point
whose section receives from it, and every chain over the whole with trivial first step receives a
morphism from the section at its parameter. -/
theorem exists_section_of_firstStepExtends (w : RootedFibre k H X (stepsOperation.{u} 1))
    (h : FirstStepExtends w.1.chain w.2.symm) :
    let TR := operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation.{u} 1))
    let v := forgetObj (TR.obj w)
    ∃ G : (ClassicalPrestack.ofFunctor (coyoneda.obj (Opposite.op v.1.algebra))).toBasedCategory ⥤ᵇ
        (stepSlice 1 v).toBasedCategory,
      G.comp (stepSliceParams 1 v) = BasedFunctor.id _ ∧
      ∀ z : (stepSlice 1 v).obj, FirstStepExtends z.1.1 z.1.2.symm →
        Nonempty (G.obj ((stepSliceParams 1 v).obj z) ⟶ z) := by
  intro TR v
  let a := (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart (stepsOperation.{u} 1)) (TR.obj w)).obj
      (⟨w, 𝟙 (TR.obj w)⟩ : (TR.toFunctor ⋙ coyoneda.obj (Opposite.op (TR.obj w))).Elements)
  have : IsIso a.2 := by
    change IsIso (forgetMap (𝟙 (TR.obj w)) ≫ _)
    rw [show forgetMap (𝟙 (TR.obj w)) = 𝟙 _ from Subtype.ext rfl, Category.id_comp]
    infer_instance
  have : IsIso a.2.1 := Functor.map_isIso
    (Functor.Fiber.fiberInclusion (p := Hecke.chainBase k H X ⋙ CategoryTheory.Prod.fst _ _)) a.2
  have : IsIso (ClassicalPrestack.valueAt (stepSliceParams 1 v) a) := by
    rw [Hecke.valueAt_sliceParams]
    have : IsIso (((Hecke.chainBase k H X).map a.2.1).2) :=
      Functor.map_isIso (Hecke.chainBase k H X ⋙ CategoryTheory.Prod.snd _ _) a.2.1
    infer_instance
  obtain ⟨G, hG, hφ⟩ := exists_section_of_point (stepSliceParams 1 v) a
    (asIso (ClassicalPrestack.valueAt (stepSliceParams 1 v) a)) rfl
  refine ⟨G, hG, fun z hz => ?_⟩
  let b := G.obj ((stepSliceParams 1 v).obj z)
  obtain ⟨φ, -, -⟩ := hφ ((stepSliceParams 1 v).obj z)
  have hb : FirstStepExtends b.1.1 b.1.2.symm := by
    refine FirstStepExtends.map φ.1.1 ?_ (h : FirstStepExtends a.1.1 a.1.2.symm)
    exact fiber_map_fst (Hecke.chainBase k H X) φ.1
  obtain ⟨K⟩ := hH.nonempty_matrixModel
  have he : b.1.1.algebra = z.1.1.algebra :=
    (G.w_obj _).trans ((stepSliceParams 1 v).w_obj z)
  have hval : Hecke.sliceParam (Hecke.chainBase k H X) chainBase_exists_lift
        chainBase_existsUnique_factor (toOutputPart (stepsOperation.{u} 1)) v b ≫ eqToHom he =
      Hecke.sliceParam (Hecke.chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor
        (toOutputPart (stepsOperation.{u} 1)) v z := by
    have h₁ : ClassicalPrestack.valueAt (G.comp (stepSliceParams 1 v))
        ((stepSliceParams 1 v).obj z) = _ :=
      congrArg (fun F => ClassicalPrestack.valueAt F ((stepSliceParams 1 v).obj z)) hG
    rw [ClassicalPrestack.valueAt_comp] at h₁
    have key : ∀ {A B C D : CommAlgCat.{u} k} (f : D ⟶ A) (g : D ⟶ B) (p : A = B) (p' : B = C)
        (r : A = C), f ≫ eqToHom p = g → f ≫ eqToHom r = g ≫ eqToHom p' := by
      rintro A B C D f g rfl rfl r rfl
      simp
    rw [← Hecke.valueAt_sliceParams, ← Hecke.valueAt_sliceParams]
    exact key _ _ _ _ he (h₁.trans (Functor.map_id_apply _ _ _))
  obtain ⟨χ, -⟩ := exists_sliceHom_of_firstStepExtends K.isComatrix K.adjoin_eq_top he hval hb hz
  exact ⟨χ⟩

end LanglandsTheory.UnitAssociative

end
