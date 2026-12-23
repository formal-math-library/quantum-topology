/-
Symmetric monoidal left Kan extension and restriction are an adjoint equivalence.
-/
import Canon.HomologyTheories.Proofs.Currying.AdjointEquivalenceCriterion
import Canon.HomologyTheories.Proofs.Currying.Restriction
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Formal.Uniqueness
import Canon.Lemmas.InfinityCat.FunTensorRestriction

/-!
# The adjoint equivalence of algebras and extended functors

Let `π : X ⟶ N(Fin_*)` be a symmetric monoidal infinity-category with a full part `D` from which
symmetric monoidal left Kan extensions exist, and let `E` be a property that singles out these
extensions among the symmetric monoidal functors on `X`.  Then left Kan extension and restriction
are an adjoint equivalence between the symmetric monoidal functors on `D` and those on `X` with the
property `E`.  With manifolds for `X`, disks for `D` and excision for `E` this is the theorem of
Ayala and Francis.

## Main results

* `exists_restriction`: restriction to the part is a functor.
* `HasMonoidalExtensions.exists_adjointEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat HomologyTheories

noncomputable section

namespace FurtherTheory.GluedHomology

section Restriction

variable {X D V : SSet.{u}} {π : X ⟶ NFin.{u}} {j : D ⟶ X}

/-- Restriction along a symmetric monoidal functor is a functor on the symmetric monoidal
functors. -/
theorem exists_restriction (hj : IsSymMonFunctor (j ≫ π) π j) (q : V ⟶ NFin.{u}) :
    ∃ res : (FunTensor π q : SSet.{u}) ⟶ (FunTensor (j ≫ π) q : SSet.{u}),
      res ≫ (FunTensor (j ≫ π) q).ι = (FunTensor π q).ι ≫ (MonoidalClosed.pre j).app V :=
  ⟨Subcomplex.lift _ (range_pre_le_funTensor hj q), Subcomplex.lift_ι _ _⟩

end Restriction

variable {X V : SSet.{u + 1}} {π : X ⟶ NFin.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {P : X _⦋0⦌ → Prop} {E : (X ⟶ V) → Prop}

/-- **Left Kan extension and restriction are an adjoint equivalence** between the symmetric
monoidal functors on a full part and those symmetric monoidal functors on the whole that are left
Kan extensions from the part. -/
theorem HasMonoidalExtensions.exists_adjointEquivalence [hq : IsSymmetricMonoidal q]
    (h : HasMonoidalExtensions π q P)
    (hE : ∀ {F : X ⟶ V}, IsSymMonFunctor π q F → (E F ↔ IsExtendedFrom π q P F))
    {D : SSet.{u + 1}} {j : D ⟶ X} (e : (X.fullSubcomplex_o P : SSet.{u + 1}) ≅ D)
    (he : e.hom ≫ j = (X.fullSubcomplex_o P).ι) :
    ∃ (int : (⟨(FunTensor (j ≫ π) q : SSet.{u + 1}), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨functorsWith π q E, inferInstance⟩)
      (ev : (⟨functorsWith π q E, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(FunTensor (j ≫ π) q : SSet.{u + 1}), inferInstance⟩)
      (adj : InfinityCat.Adjunction int ev),
      (∀ A, IsExtendedFrom π q P (functorsWith.toHom π q E (int.hom.app _ A)) ∧
        IsSymMonFunctor π q (functorsWith.toHom π q E (int.hom.app _ A)) ∧
          j ≫ functorsWith.toHom π q E (int.hom.app _ A) = (homVertexEquiv D V).symm A.1) ∧
      (∃ res : (FunTensor π q : SSet.{u + 1}) ⟶ (FunTensor (j ≫ π) q : SSet.{u + 1}),
        res ≫ (FunTensor (j ≫ π) q).ι = (FunTensor π q).ι ≫ (MonoidalClosed.pre j).app V ∧
          ev.hom = (InfinityCat.fullSubcomplex _ _).ι ≫ res) ∧
      adj.IsAdjointEquivalence := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  let A : SSet.{u + 1} := (FunTensor (j ≫ π) q : SSet.{u + 1})
  let B : SSet.{u + 1} := functorsWith π q E
  let evA : D ⊗ A ⟶ V := MonoidalClosed.uncurry (FunTensor (j ≫ π) q).ι
  have hevA : ∀ a : A _⦋0⦌, atVertex a ≫ evA = (homVertexEquiv D V).symm a.1 := fun a =>
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry (FunTensor (j ≫ π) q).ι a).symm
  have hsym : ∀ F : B _⦋0⦌, IsSymMonFunctor π q (functorsWith.toHom π q E F) := fun F =>
    (vertex_mem_fullSubcomplex_iff _).1 F.1.2.2
  have hj : IsSymMonFunctor (j ≫ π) π j := by
    have hs := ChainFactorization.isSymMonFunctor_iso_over e.symm
      (p := j ≫ π) (q := (X.fullSubcomplex_o P).ι ≫ π)
      (by rw [Iso.symm_hom, ← he, Category.assoc, Iso.inv_hom_id_assoc])
    have hj' : j = e.inv ≫ (X.fullSubcomplex_o P).ι := by rw [← he, Iso.inv_hom_id_assoc]
    refine ⟨rfl, fun a ha => ?_⟩
    have := h.isCoCartesianEdge_ι _ (hs.2 a ha)
    rw [hj']
    exact this
  -- all algebras extend at once
  obtain ⟨G, hG, hres, hGk⟩ := h.exists_extension e he evA (uncurry_funTensor_ι_comp _ q)
    fun a => (hevA a).symm ▸ (vertex_mem_fullSubcomplex_iff _).1 a.2.2
  obtain ⟨φ, hφ⟩ := exists_toFunctorsWith (E := E) G hG (fun a => (hGk a).1)
    fun a => (hE (hGk a).1).2 (hGk a).2
  obtain ⟨res, hpre⟩ := exists_restriction hj q
  let ev : B ⟶ A := (InfinityCat.fullSubcomplex _ _).ι ≫ res
  have hval : ∀ a, functorsWith.toHom π q E (φ.app _ a) = atVertex a ≫ G := fun a =>
    ((congrArg (atVertex a ≫ ·) hφ).symm.trans (lift_const_whiskerLeft_evalWith φ a)).symm
  have hevAB : D ◁ ev ≫ evA = j ▷ B ≫ evalWith π q E :=
    whiskerLeft_comp_uncurry_eq ((Category.assoc _ _ _).trans ((congrArg _ hpre).trans
      (Category.assoc _ _ _).symm))
  have hid : φ ≫ ev = 𝟙 A := by
    refine (cancel_mono (FunTensor (j ≫ π) q).ι).1 (MonoidalClosed.uncurry_injective ?_)
    refine (MonoidalClosed.uncurry_natural_left _ _).trans ?_
    refine Eq.trans ?_ (congrArg MonoidalClosed.uncurry (Category.id_comp _).symm)
    show D ◁ (φ ≫ ev) ≫ evA = evA
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hevAB, whisker_exchange_assoc, hφ, hres]
  have hcounit : AreNaturallyEquivalent (ev ≫ φ) (𝟙 B) := by
    refine areNaturallyEquivalent_of_evalWith ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    have h₁ : ∀ F, atVertex F ≫ X ◁ ev ≫ G = atVertex (ev.app _ F) ≫ G := fun F => by
      rw [lift_whiskerLeft_assoc, SSet.const_comp]
    have h₂ : ∀ F, atVertex F ≫ evalWith π q E = functorsWith.toHom π q E F :=
      lift_const_evalWith π q E
    refine h.areNaturallyEquivalentOver_of_restrict e he
      (by rw [Category.assoc, hG, whiskerLeft_fst_assoc]) (evalWith_comp π q E)
      (fun F => h₁ F ▸ (hGk _).1) (fun F => h₂ F ▸ hsym F)
      (fun F => h₁ F ▸ (hGk _).2)
      (fun F => h₂ F ▸ (hE (hsym F)).1 (functorsWith.prop π q E F)) ?_
    have e' : j ▷ B ≫ X ◁ ev ≫ G = j ▷ B ≫ evalWith π q E := by
      rw [← hevAB, ← hres, whisker_exchange_assoc]
    exact e' ▸ AreNaturallyEquivalentOver.refl_of_quasicategory q _
  have hunit : AreNaturallyEquivalent (𝟙 A) (φ ≫ ev) :=
    ⟨fst _ _ ≫ 𝟙 _, ι₀_fst_assoc _ _, (ι₁_fst_assoc _ _).trans hid.symm,
      isInvertibleTransformation_fst _⟩
  obtain ⟨adj, hadj⟩ := exists_isAdjointEquivalence
    (ObjectProperty.homMk φ : (⟨A, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ ⟨B, inferInstance⟩)
    (ObjectProperty.homMk ev) hunit hcounit
  refine ⟨_, _, adj, fun a => ⟨?_, hsym _, ?_⟩, ⟨res, hpre, rfl⟩, hadj⟩
  · exact (hval a).symm ▸ (hGk a).2
  · refine (congrArg (j ≫ ·) (hval a)).trans ?_
    rw [← hevA a, ← hres, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc,
      Category.comp_id, SSet.comp_const]

end FurtherTheory.GluedHomology

end
