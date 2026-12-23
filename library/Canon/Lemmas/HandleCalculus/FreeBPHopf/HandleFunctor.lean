/-
The functor from the free category on a BP Hopf algebra given by a BP Hopf algebra of handles.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Evaluation
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Uniqueness

/-!
# The functor of a BP Hopf algebra of handles

A BP Hopf algebra on the genus one handlebody evaluates the words of the free category, giving a
braided functor that carries the generating algebra to it.  Any two braided functors carrying the
generating algebra to the same one are monoidally isomorphic.
-/

universe v w

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory PROB PROB.Presented FreeBPHopfCat Kirby
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonObj ComonObj HopfObj

/-- The values of the operations of a BP Hopf algebra on the genus one handlebody. -/
def opValue (H : BPHopfObj HandlebodyCat.one) :
    {a b : ℕ} → Op a b → ((HandlebodyCat.mk a) ⟶ ⟨b⟩)
  | _, _, .mul => letI := H.hopf; μ[HandlebodyCat.one]
  | _, _, .unit => letI := H.hopf; η[HandlebodyCat.one]
  | _, _, .comul => letI := H.hopf; Δ[HandlebodyCat.one]
  | _, _, .counit => letI := H.hopf; ε[HandlebodyCat.one]
  | _, _, .antipode => letI := H.hopf; HopfObj.antipode (X := HandlebodyCat.one)
  | _, _, .antipodeInv => H.antipodeInv
  | _, _, .integral => H.integral
  | _, _, .cointegral => H.cointegral
  | _, _, .ribbon => H.ribbon.hom
  | _, _, .ribbonInv => H.ribbon.inv
  | _, _, .copairing => H.copairing

section Words

variable (H : BPHopfObj HandlebodyCat.one)

/-- The associator of a row of handles is trivial. -/
theorem handle_associator (a b c : ℕ) :
    (α_ (HandlebodyCat.mk a) ⟨b⟩ ⟨c⟩).hom =
      eqToHom (congrArg HandlebodyCat.mk (Nat.add_assoc a b c)) := rfl

/-- The value of the middle insertion of the copairing. -/
theorem evalWord_insert :
    evalWord (opValue H) ((iw.tensor ww).tensor iw) =
      BPHopfObj.insertCopairing (X := HandlebodyCat.one) H.copairing := by
  simp only [BPHopfObj.insertCopairing, evalWord, opValue]
  erw [Category.id_comp, Category.comp_id, Category.comp_id, id_tensorHom, tensorHom_id]

/-- The value of the monodromy word. -/
theorem evalWord_monodromy :
    letI := H.hopf
    evalWord (opValue H) monodromyWord =
      BPHopfObj.monodromy (X := HandlebodyCat.one) H.copairing := by
  let := H.hopf
  rw [BPHopfObj.monodromy, ← evalWord_insert]
  simp only [evalWord, opValue]

/-- The values of the operations satisfy the relations of a BP Hopf algebra. -/
theorem opValue_relation {a b : ℕ} {f g : Word Op a b} (h : Relation a b f g) :
    evalWord (opValue H) f = evalWord (opValue H) g := by
  let := H.hopf
  cases h with
  | mul_assoc =>
    have h := MonObj.mul_assoc HandlebodyCat.one
    rw [handle_associator] at h
    simp only [evalWord, opValue, tensorHom_id, id_tensorHom]
    exact h.trans (Category.id_comp _)
  | one_mul =>
    simp only [evalWord, opValue, tensorHom_id]
    exact MonObj.one_mul HandlebodyCat.one
  | mul_one =>
    simp only [evalWord, opValue, id_tensorHom]
    exact MonObj.mul_one HandlebodyCat.one
  | comul_assoc =>
    have h := ComonObj.comul_assoc HandlebodyCat.one
    rw [handle_associator] at h
    simp only [evalWord, opValue, tensorHom_id, id_tensorHom]
    exact h.trans ((Category.assoc _ _ _).symm.trans (Category.comp_id _))
  | counit_comul =>
    simp only [evalWord, opValue, tensorHom_id]
    exact ComonObj.counit_comul HandlebodyCat.one
  | comul_counit =>
    simp only [evalWord, opValue, id_tensorHom]
    exact ComonObj.comul_counit HandlebodyCat.one
  | mul_comul =>
    refine (BimonObj.mul_comul HandlebodyCat.one).trans ?_
    refine congrArg ((Δ[HandlebodyCat.one] ⊗ₘ Δ[HandlebodyCat.one]) ≫ ·) ?_
    refine congrArg (· ≫ (μ[HandlebodyCat.one] ⊗ₘ μ[HandlebodyCat.one])) ?_
    simp only [tensorμ, evalWord, tensorHom_id, id_tensorHom]
    have h₁ : HandlebodyCat.one ◁ (α_ HandlebodyCat.one HandlebodyCat.one HandlebodyCat.one).inv =
        𝟙 _ := MonoidalCategory.whiskerLeft_id _ _
    have h₂ : HandlebodyCat.one ◁ (α_ HandlebodyCat.one HandlebodyCat.one HandlebodyCat.one).hom =
        𝟙 _ := MonoidalCategory.whiskerLeft_id _ _
    have hw := whisker_assoc HandlebodyCat.one
      (β_ HandlebodyCat.one HandlebodyCat.one).hom HandlebodyCat.one
    rw [h₁, h₂]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact (Category.id_comp _).symm.trans hw.symm
  | one_comul =>
    refine (BimonObj.one_comul HandlebodyCat.one).trans ?_
    exact Category.id_comp _
  | mul_counit =>
    refine (BimonObj.mul_counit HandlebodyCat.one).trans ?_
    exact Category.comp_id (ε[HandlebodyCat.one] ⊗ₘ ε[HandlebodyCat.one])
  | one_counit => exact BimonObj.one_counit HandlebodyCat.one
  | antipode_left =>
    simp only [evalWord, opValue, tensorHom_id]
    exact HopfObj.antipode_left HandlebodyCat.one
  | antipode_right =>
    simp only [evalWord, opValue, id_tensorHom]
    exact HopfObj.antipode_right HandlebodyCat.one
  | antipode_antipodeInv => exact H.antipode_antipodeInv
  | antipodeInv_antipode => exact H.antipodeInv_antipode
  | ribbon_ribbonInv => exact H.ribbon.hom_inv_id
  | ribbonInv_ribbon => exact H.ribbon.inv_hom_id
  | comul_integral =>
    refine Eq.trans ?_ H.comul_integral
    simp only [evalWord, opValue, id_tensorHom]
    exact congrArg _ (Category.comp_id _).symm
  | cointegral_mul =>
    refine Eq.trans ?_ H.cointegral_mul
    simp only [evalWord, opValue, tensorHom_id]
    exact (Category.id_comp _).symm
  | cointegral_integral => exact H.cointegral_integral
  | cointegral_antipode => exact H.cointegral_antipode
  | antipode_integral => exact H.antipode_integral
  | ribbon_antipode => exact H.ribbon_antipode
  | ribbon_counit => exact H.ribbon_counit
  | ribbon_mul =>
    simp only [evalWord, opValue, tensorHom_id]
    exact H.ribbon_mul
  | copairing_eq => exact H.copairing_eq
  | copairing_comul =>
    refine Eq.trans ?_ (H.copairing_comul.trans ?_)
    · simp only [evalWord, opValue, id_tensorHom]
    · rw [← evalWord_insert]
      simp only [evalWord, opValue]
      exact congrArg _ (congrArg _ (tensorHom_id _ _).symm)
  | ribbonInv_comul =>
    refine H.ribbonInv_comul.trans ?_
    rw [← evalWord_monodromy]
    rfl
  | braiding_eq =>
    refine Eq.trans ?_ H.braiding_eq
    simp only [BPHopfObj.braidingComposite, ← evalWord_monodromy, BPHopfObj.leftCoaction,
      BPHopfObj.rightCoaction, evalWord, opValue, tensorHom_id, id_tensorHom]
    have h₁ : HandlebodyCat.one ◁ (α_ HandlebodyCat.one HandlebodyCat.one HandlebodyCat.one).inv =
        𝟙 _ := MonoidalCategory.whiskerLeft_id _ _
    have h₂ : HandlebodyCat.one ◁ (α_ HandlebodyCat.one HandlebodyCat.one HandlebodyCat.one).hom =
        𝟙 _ := MonoidalCategory.whiskerLeft_id _ _
    rw [h₁, h₂]
    have h₃ : (α_ HandlebodyCat.one HandlebodyCat.one
        (HandlebodyCat.one ⊗ HandlebodyCat.one)).hom = 𝟙 _ := rfl
    have h₄ : (α_ HandlebodyCat.one HandlebodyCat.one
        (HandlebodyCat.one ⊗ HandlebodyCat.one)).inv = 𝟙 _ := rfl
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
    rw [h₃, h₄]
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
    refine congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) ?_ rfl)
    exact (Category.comp_id _).symm.trans
      ((associator_naturality _ _ _).trans (Category.id_comp _))

/-- The functor on the free category given by a BP Hopf algebra of handles. -/
abbrev handleFunctor : FreeBPHopfCat ⥤ HandlebodyCat :=
  evalFunctor (opValue H) fun h => opValue_relation H h

/-- The functor carries the generating BP Hopf algebra to the given one. -/
theorem handleFunctor_isMappedTo :
    BPHopfObj.IsMappedTo (handleFunctor H) FreeBPHopfCat.bpHopfObj H := by
  let := H.hopf
  have h2 : (𝟙 HandlebodyCat.one ⊗ₘ 𝟙 HandlebodyCat.one) =
      𝟙 (HandlebodyCat.one ⊗ HandlebodyCat.one) := id_tensorHom_id _ _
  refine ⟨Iso.refl HandlebodyCat.one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Iso.refl_hom]
  · exact (Category.id_comp _).trans
      ((Category.comp_id _).trans ((congrArg (· ≫ μ[HandlebodyCat.one]) h2).trans
        (Category.id_comp _)).symm)
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · exact (congrArg (_ ≫ _ ≫ ·) h2).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · exact (Category.id_comp _).trans ((congrArg (_ ≫ _ ≫ ·) h2).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)))

end Words

end HandleCalculus.FreeBP
