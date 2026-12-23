import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.FurtherNotions.SelfModule.ActionFunctors
import Canon.Lemmas.FurtherNotions.SelfModule.Basic

/-!
# The tensor product as the action of a symmetric monoidal infinity-category on itself

The objects over `{1, …, n}` of a symmetric monoidal infinity-category over itself are the families
of `n + 1` objects, the marked one being the last.  In these terms letting one point act is the
tensor product.  So a symmetric monoidal infinity-category is a module over itself in presentable
infinity-categories exactly when it is presentably symmetric monoidal, that is a commutative algebra
among them.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.1.

## Main results

* `FurtherNotions.exists_isEquivalence_sources`
* `FurtherNotions.areNaturallyEquivalent_tensor`
* `FurtherNotions.isPresentableCommutativeModule_selfModule_iff`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **The objects of `q` over itself at `{1, …, n}` are the families of `n + 1` objects**, by the
source of the edge. -/
theorem exists_isEquivalence_sources (hq : IsCoCartesianFibration q) (n : ℕ) :
    ∃ S : (fibre (selfModule.toBase q) (NMarked.pt n) : SSet.{u}) ⟶ fibre q (NFin.pt (n + 1)),
      IsEquivalence S ∧ S ≫ (fibre q (NFin.pt (n + 1))).ι =
        (fibre (selfModule.toBase q) (NMarked.pt n)).ι ≫ selfModule.arrow q ≫ arrowEnd V 0 := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have hT : IsCoCartesianFibration (selfModule.toBase q) :=
    TransformationArrows.isCoCartesianFibration_toBase (α := MarkedFin.forgetMarked) hq
  have := hT.1
  have : Quasicategory (nerve (MarkedFin.{u} Unit)) := inferInstance
  have := quasicategory_fibre (selfModule.toBase q) (NMarked.pt.{u} (ι := Unit) n)
  have := quasicategory_fibre q (NFin.pt (n + 1))
  have hw : (nerveMap MarkedFin.withMarked.{u}).app _ (NMarked.pt n) = NFin.pt (n + 1) :=
    ComposableArrows.ext₀ rfl
  refine ⟨TransformationArrows.fibreStart (p := q) (α := MarkedFin.forgetMarked) _ _ hw,
    isEquivalence_of_trivialFibration _ fun k => TransformationArrows.rlp_fibreStart hq _ _ hw _
      (MorphismProperty.monomorphisms.infer_property (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι),
    TransformationArrows.fibreStart_ι _ _ _⟩

section Tensor

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
  {S : (fibre (selfModule.toBase C.proj) (NMarked.pt 0) : SSet.{u}) ⟶ underlying C.proj}
  {P : (fibre (selfModule.toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶ underlying C.proj}
  {F D : (fibre (selfModule.toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶
    fibre (selfModule.toBase C.proj) (NMarked.pt 0)}

/-- **Letting one point act is the tensor product**: on the families of one entry and a marked one,
the source of the image is the tensor product of the entry and of the marked entry. -/
theorem areNaturallyEquivalent_tensor (hT : C.IsTensorProduct T)
    (hS : S ≫ (underlying C.proj).ι =
      (fibre (selfModule.toBase C.proj) (NMarked.pt 0)).ι ≫ selfModule.arrow C.proj ≫
        arrowEnd C.total 0)
    (hP : P ≫ (underlying C.proj).ι =
      (fibre (selfModule.toBase C.proj) (NMarked.pt 1)).ι ≫ selfModule.toAlgebra C.proj)
    (hF : IsAssociatedFunctor (selfModule.toBase C.proj) (NMarked.forgetEdge Unit 1) F)
    (hD : IsAssociatedFunctor (selfModule.toBase C.proj) (nerve.edgeMk
      (fun _ => MarkedPos.marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D) :
    AreNaturallyEquivalent (D ≫ S) (lift P (F ≫ S) ≫ T) := by
  obtain ⟨A, G, hA, hG, hAG⟩ := hT
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre C.proj (NFin.pt m)
  obtain ⟨S₁, -, hS₁⟩ := exists_isEquivalence_sources hc 1
  -- the value of a functor associated to an edge, read at the source
  have key : ∀ (φ : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)
      (ψ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1), MarkedFin.withMarked.map φ = ψ →
      ∀ {A' : (fibre C.proj (NFin.pt 2) : SSet.{u}) ⟶ underlying C.proj},
      IsAssociatedFunctor C.proj (nerve.edgeMk ψ : Edge (NFin.pt 2) (NFin.pt 1)) A' →
      ∀ {F' : (fibre (selfModule.toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶
        fibre (selfModule.toBase C.proj) (NMarked.pt 0)},
      IsAssociatedFunctor (selfModule.toBase C.proj)
        (nerve.edgeMk φ : Edge (NMarked.pt 1) (NMarked.pt 0)) F' →
      AreNaturallyEquivalent (F' ≫ S) (S₁ ≫ A') := by
    intro φ ψ e A' hA' F' hF'
    obtain ⟨h, hh, hh₀, hh₁⟩ := hF'
    refine areNaturallyEquivalent_of_transformation hc hA'
      (h := h ≫ selfModule.arrow C.proj ≫ arrowEnd C.total 0) ?_ ?_ ?_
    · have e' : (nerveMap MarkedFin.withMarked.{u}).app _
          (nerve.edgeMk φ : Edge (NMarked.pt 1) (NMarked.pt 0)).edge =
          (nerve.edgeMk ψ : Edge (NFin.pt 2) (NFin.pt 1)).edge :=
        (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ e)
      exact e' ▸ isCoCartesianTransformation_sources hc hh
    · rw [reassoc_of% hh₀]
      exact hS₁.symm
    · rw [reassoc_of% hh₁]
      exact congrArg (F' ≫ ·) hS.symm
  have h₁ : AreNaturallyEquivalent P (S₁ ≫ G 0) := by
    have e : MarkedFin.forgetMarked.app (MarkedFin.of.{u} 1) = FinPtd.rho 2 0 := by
      funext i
      fin_cases i <;> rfl
    refine areNaturallyEquivalent_of_transformation hc (hG 0)
      (h := (fibre (selfModule.toBase C.proj) (NMarked.pt 1)).ι ▷ Δ[1] ≫
        TransformationArrows.homotopy C.proj MarkedFin.forgetMarked) ?_ ?_ ?_
    · have := isCoCartesianTransformation_fibreHomotopy (p := C.proj)
        (α := MarkedFin.forgetMarked) (MarkedFin.of.{u} 1)
      rw [e] at this
      exact this
    · exact (ι₀_comp_assoc _ _).trans
        ((congrArg ((fibre (selfModule.toBase C.proj) (NMarked.pt 1)).ι ≫ ·)
          (TransformationArrows.ι₀_homotopy C.proj _)).trans hS₁.symm)
    · exact (ι₁_comp_assoc _ _).trans
        ((congrArg ((fibre (selfModule.toBase C.proj) (NMarked.pt 1)).ι ≫ ·)
          (selfModule.ι₁_homotopy C.proj)).trans hP.symm)
  have h₂ : AreNaturallyEquivalent (F ≫ S) (S₁ ≫ G 1) := key _ _ (withMarked_map_forget 1) (hG 1) hF
  have h₃ : AreNaturallyEquivalent (D ≫ S) (S₁ ≫ A) := key _ _ withMarked_map_act hA hD
  refine h₃.trans ((hAG.comp_left S₁).trans ?_)
  rw [← Category.assoc, comp_lift]
  exact (h₁.symm.prod_lift h₂.symm).comp_right T

end Tensor

/-- **A symmetric monoidal infinity-category is a module over itself in presentable
infinity-categories exactly when it is presentably symmetric monoidal.** -/
theorem isPresentableCommutativeModule_selfModule_iff (C : SymmetricMonoidalInfinityCategory.{u}) :
    IsPresentableCommutativeModule.{w} C.proj (selfModule.toBase C.proj)
      (selfModule.toAlgebra C.proj) ↔ C.IsPresentablySymmetricMonoidal.{w} := by
  have hq := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  have hm := isCommutativeModule_selfModule hq
  have hs := hm.isCoCartesianFibration
  have := hc.1
  have := hs.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre (selfModule.toBase C.proj) (NMarked.pt.{u} (ι := Unit) m)
  have hU : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨S, hSe, hS⟩ : ∃ S : (fibre (selfModule.toBase C.proj) (NMarked.pt 0) : SSet.{u}) ⟶
      underlying C.proj, _ := exists_isEquivalence_sources hc 0
  let P : (fibre (selfModule.toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶ underlying C.proj :=
    fibreMapOver NMarked.collapse (selfModule.toAlgebra C.proj) (selfModule.toAlgebra_comp C.proj)
      (NMarked.pt 1)
  rw [isPresentableCommutativeModule_iff hm (P := P) (Subcomplex.lift_ι _ _)]
  have hi : IsEquivalence (𝟙 (underlying C.proj : SSet.{u})) := isEquivalence_of_isIso _
  have mul : ∀ {X : SSet.{u}} {f g : X ⟶ (underlying C.proj : SSet.{u})},
      AreNaturallyEquivalent f g → AreNaturallyEquivalent
        (𝟙 (underlying C.proj : SSet.{u}) ⊗ₘ f) (𝟙 (underlying C.proj : SSet.{u}) ⊗ₘ g) := by
    intro X f g h
    have e : ∀ k : X ⟶ (underlying C.proj : SSet.{u}), (𝟙 (underlying C.proj : SSet.{u}) ⊗ₘ k) =
        lift (fst _ _) (snd _ _ ≫ k) := fun k =>
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [e, e]
    exact (areNaturallyEquivalent_refl _).prod_lift (h.comp_left _)
  constructor
  · rintro ⟨⟨_, hp⟩, hT⟩
    refine ⟨⟨hU, hSe.isPresentable_iff.1 hp⟩, fun TC hTC => ?_⟩
    obtain ⟨F, hF⟩ := hs.exists_isAssociatedFunctor (NMarked.forgetEdge Unit 1)
    obtain ⟨D, hD⟩ : ∃ D : (fibre (selfModule.toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶
        fibre (selfModule.toBase C.proj) (NMarked.pt 0), _ :=
      hs.exists_isAssociatedFunctor (nerve.edgeMk (fun _ => MarkedPos.marked () :
        MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
    have hten := areNaturallyEquivalent_tensor hTC hS (P := P) (Subcomplex.lift_ι _ _) hF hD
    obtain ⟨-, -, S', h₁, h₂⟩ := hSe
    have hS' : IsEquivalence S' := ⟨hU, inferInstance, S, h₂.symm, h₁.symm⟩
    have hT' := hT F D ((𝟙 _ ⊗ₘ S) ≫ TC ≫ S') hF hD (by
      have := h₁.comp_left D
      rw [Category.comp_id] at this
      refine this.trans ?_
      have := hten.comp_right S'
      rw [lift_map_assoc, Category.comp_id]
      simpa only [Category.assoc] using this)
    refine preservesColimitsInEachVariable_of_isEquivalence
      (fun K hK => hp.hasColimitsOfShape hK) hT' hi hS' hS' ?_
    have := (mul h₂).comp_right (TC ≫ S')
    have e : (𝟙 (underlying C.proj : SSet.{u}) ⊗ₘ S') ≫
        (𝟙 (underlying C.proj : SSet.{u}) ⊗ₘ S) ≫ TC ≫ S' =
          (𝟙 (underlying C.proj : SSet.{u}) ⊗ₘ (S' ≫ S)) ≫ TC ≫ S' := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
    rw [e]
    simpa using this.symm
  · rintro ⟨⟨_, hp⟩, hT⟩
    refine ⟨⟨inferInstance, hSe.isPresentable_iff.2 hp⟩, fun F D T hF hD hDT => ?_⟩
    obtain ⟨TC, hTC⟩ := FoundationalLemmas.exists_isTensorProduct C
    have hten := areNaturallyEquivalent_tensor hTC hS (P := P) (Subcomplex.lift_ι _ _) hF hD
    obtain ⟨F₁, hF₁, hE⟩ := hm.segal 1
    have hE' : IsEquivalence (lift P F) := by
      have := hE.2.1
      exact hE.of_areNaturallyEquivalent ((areNaturallyEquivalent_refl _).prod_lift
        (IsAssociatedFunctor.areNaturallyEquivalent hs rfl hF₁ hF))
    refine preservesColimitsInEachVariable_of_isEquivalence
      (fun K hK => hp.hasColimitsOfShape hK) (hT TC hTC) hi hSe hSe
      (hE'.cancel_left ?_)
    have e : lift P F ≫ (𝟙 _ ⊗ₘ S) ≫ TC = lift P (F ≫ S) ≫ TC := by
      rw [lift_map_assoc, Category.comp_id]
    rw [e, ← Category.assoc]
    exact (hDT.comp_right S).symm.trans hten

end FurtherNotions
