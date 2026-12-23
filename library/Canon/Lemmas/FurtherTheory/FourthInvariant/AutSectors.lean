/-
Flux sectors of all braided autoequivalences and identifications of their products.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorChoices

/-!
# Flux sectors over `Aut^br(C)`

* `FurtherTheory.FourthInvariant.AutSectors.exists_identifications`: over a non-degenerate braided
  fusion category the flux sectors of all braided autoequivalences exist, with identifications.
* `FurtherTheory.FourthInvariant.AutSectors.Identifications.nonempty_associators`: identifications
  associate over the tetrahedra of the nerve.
* `FurtherTheory.FourthInvariant.AutSectors.Identifications.exists_equivalence_isInduced`: any two
  choices of sectors and identifications are joined by equivalences.
* `FurtherTheory.FourthInvariant.AutSectors.Identifications.lift`: along a monoidal functor from a
  group they are flux sectors of that functor with identifications.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory IsCategoricalGroup

open SemisimpleModuleCat (TransportData)

universe w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [inst : BraidedCategory C.carrier] [IsFusion k C.carrier]

namespace AutSectors

omit [IsAlgClosed k] [CharZero k] in
/-- Identifications match the morphisms of the triangles. -/
theorem Identifications.exists_tensors {S : AutSectors C} (t : S.Identifications)
    (D : SectorFamily.RevData S)
    {F F' F'' : BraidedAutGroupoid k C.carrier} (e : F ⊗ F' ⟶ F'') :
    ∃ ν, @TransportData.Tensors k _ C (reverseBraiding C.carrier) _ _ _ (D.data F) (D.data F')
        (D.data F'') (t.1 e) ν ∧
      ν ≫ D.hom F'' = (D.hom F ⊗ₘ D.hom F') ≫ revTriangle e := by
  have h₄ := (t.2 e).2
  obtain ⟨ν, hν⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data F) (D.data F') (D.data F'') (t.1 e)
  refine ⟨ν, hν, (@TransportData.component_product_iff k _ C (reverseBraiding C.carrier) _ _ _ _ _
    _ _ _ _ _ (D.hom F) (D.hom F') (D.hom F'') _ hν _).1 fun x a b => ?_⟩
  simp only [D.component_eq]
  exact h₄ x a b

/-- A presentation of `Aut^br(C)` as the Picard categorical group of `C`. -/
abbrev PicardPresentation (hC : HasTrivialMugerCenter C.carrier) :=
  (@picardClass k _ _ _ C (reverseBraiding C.carrier) _
    (hasTrivialMugerCenter_reverseBraiding hC)).GroupPresentation (BraidedAutGroupoid k C.carrier)

/-- `Aut^br(C)` presents the Picard categorical group, and the presentation gives flux sectors of
all braided autoequivalences with identifications. -/
theorem exists_picardPresentation (hC : HasTrivialMugerCenter C.carrier) :
    ∃ (p : PicardPresentation hC) (S : AutSectors C) (t : S.Identifications)
      (Φ : ∀ F, (p.obj F).1.revBimod ⟶ (S.module F).revBimod),
      (∀ F, (Φ F).toFunctor.IsEquivalence) ∧
        ∀ {F F' F'' : BraidedAutGroupoid k C.carrier} (e : F ⊗ F' ⟶ F''),
          (p.tensor F F').IsInduced (t.1 e) (Φ F) (Φ F') (p.map e ≫ Φ F'') := by
  have hC' := hasTrivialMugerCenter_reverseBraiding hC
  let Φ := reverseFunctor C
  let _ : Φ.Monoidal := inferInstanceAs (reverseFunctor C).Monoidal
  have : Φ.IsEquivalence := inferInstanceAs (reverseFunctor C).IsEquivalence
  let := reverseBraiding C.carrier
  obtain ⟨D⟩ := NamedPresentation.nonempty hC' Φ
  let tw (F) (b : C.carrier) (m : (D.pres.obj F).1.carrier) := TransportData.component (D.hom F) b m
  have h₁ (F) {b b' : C.carrier} {m m' : (D.pres.obj F).1.carrier} (u : b ⟶ b') (v : m ⟶ m') :=
    TransportData.component_naturality (D.hom F) u v
  have h₂ (F) := TransportData.component_action (D.hom F)
  have h₃ (F) := TransportData.component_tensor (D.hom F)
  have h₄ {F F' F''} (e : F ⊗ F' ⟶ F'') :=
    (TransportData.component_product_iff (fM := D.hom F) (fN := D.hom F') (fQ := D.hom F'')
      (D.tensors_postcomp e) (show Φ.obj F ⊗ Φ.obj F' ⟶ Φ.obj F'' from Φ.map e)).2 (by
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        exact congrArg (_ ≫ ·) (Category.id_comp _))
  have h₅ {F F' F''} (e : F ⊗ F' ⟶ F'') := SemisimpleModuleCat.isModuleComposite_postcomp
    (D.pres.tensor_isComposite F F') (D.pres.map_isEquiv e).1.1 (D.pres.map_isEquiv e).2
  let pr := D.pres
  let := inst
  exact ⟨pr, ⟨⟨inferInstance, hC⟩, fun F => (pr.obj F).1, fun F => InducedAut.ofTwist
      ⟨inferInstance, hC⟩ (pr.obj F).2 (tw F) (fun {_ _ _ _} u v => h₁ F u v)
        (fun b a m => h₂ F b a m) fun b b' m => h₃ F b b' m⟩,
    ⟨fun F F' _ e => (pr.tensor F F').postcomp (pr.map e) (pr.map_isEquiv e).2,
      fun _ _ _ e => ⟨h₅ e, fun b m n => h₄ e b m n⟩⟩, fun F => 𝟙 _,
    fun F => inferInstanceAs (𝟭 _).IsEquivalence,
    fun {F F' F''} e => IsInducedFunctor.of_iso (Bicategory.rightUnitor _).symm
      ((pr.tensor F F').isInduced_postcomp (pr.map e) (pr.map_isEquiv e).2)⟩

/-- **Flux sectors of all braided autoequivalences exist**, with identifications. -/
theorem exists_identifications (hC : HasTrivialMugerCenter C.carrier) :
    ∃ S : AutSectors C, Nonempty S.Identifications := by
  obtain ⟨-, S, t, -⟩ := exists_picardPresentation hC
  exact ⟨S, ⟨t⟩⟩

namespace Identifications

variable {S S' : AutSectors C}

/-- **Identifications associate over the tetrahedra of the nerve.** -/
theorem nonempty_associators (t : S.Identifications) : Nonempty t.Associators := by
  obtain ⟨D⟩ := SectorFamily.nonempty_revData S
  refine ⟨fun A B D₀ AB BD X p q p' q' h => Nonempty.some ?_⟩
  obtain ⟨νP, hνP, eP⟩ := t.exists_tensors D p
  obtain ⟨νX, hνX, eX⟩ := t.exists_tensors D p'
  obtain ⟨νQ, hνQ, eQ⟩ := t.exists_tensors D q
  obtain ⟨νY, hνY, eY⟩ := t.exists_tensors D q'
  have hP := (t.2 p).1
  have hX := (t.2 p').1
  have hQ := (t.2 q).1
  have hY := (t.2 q').1
  have hC' := hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2
  have hT := congrArg revAutMap h
  rw [revAutMap_comp, revAutMap_comp, revAutMap_comp, revAutMap_associator, revAutMap_whiskerLeft,
    revAutMap_whiskerRight] at hT
  let := reverseBraiding C.carrier
  refine TransportData.nonempty_assocIso_of_eq hC' hP hX hQ hY hνP hνX hνQ hνY
    (assoc_of_matching eP eX eQ eY ?_)
  exact hT.symm

/-- **Any two choices are joined by equivalences that carry products to products.** -/
theorem exists_equivalence_isInduced (t : S.Identifications) (t' : S'.Identifications) :
    ∃ Φ : ∀ F, (S.module F).revBimod ⟶ (S'.module F).revBimod,
      (∀ F, (Φ F).toFunctor.IsEquivalence) ∧
        ∀ {F F' F'' : BraidedAutGroupoid k C.carrier} (e : F ⊗ F' ⟶ F''),
          (t.1 e).IsInduced (t'.1 e) (Φ F) (Φ F') (Φ F'') := by
  obtain ⟨D⟩ := SectorFamily.nonempty_revData S
  obtain ⟨D'⟩ := SectorFamily.nonempty_revData S'
  have hC' := hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2
  have hS := S.isInvertible
  have hS' := S'.isInvertible
  have hc {F F' F''} (e : F ⊗ F' ⟶ F'') := (t.2 e).1
  have hc' {F F' F''} (e : F ⊗ F' ⟶ F'') := (t'.2 e).1
  choose ν hν hνT using fun {g h m} (e : g ⊗ h ⟶ m) => t.exists_tensors D e
  choose ν' hν' hνT' using fun {g h m} (e : g ⊗ h ⟶ m) => t'.exists_tensors D' e
  let χ (F) := D.hom F ≫ inv (D'.hom F)
  choose Φ hΦ hΦ' hΦn using fun F => @TransportData.exists_equivalence_names k _ C
    (reverseBraiding C.carrier) _ _ (D.data F) (D'.data F) _ _ _ hC'
    (@TransportData.isEquivalent_of_hom k _ _ _ C (reverseBraiding C.carrier) _ hC' _ _ (hS F)
      (hS' F) (D.data F) (D'.data F) (χ F)) (χ F)
  refine ⟨Φ, hΦ', fun {g h m} e => ?_⟩
  obtain ⟨H, hH, hH'⟩ := FinBimodCat.Composite.exists_isInduced_isEquivalence
    (t.1 e) (t'.1 e) (Φ g) (Φ h) (hΦ' g) (hΦ' h)
  obtain ⟨u, hu⟩ := @TransportData.exists_names k _ C (reverseBraiding C.carrier) _ _
    (D.data m) (D'.data m) H hH'
  have hn := @TransportData.tensors_naturality k _ C (reverseBraiding C.carrier) _ _ _ _ _ _
    (D.data g) (D.data h) (D.data m) (D'.data g) (D'.data h) (D'.data m) _ _ _ _ _ (hΦ g) hH' hH
    _ _ _ (hΦn g) (hΦn h) hu _ _ (hν e) (hν' e)
  obtain rfl : u = χ m := by
    rw [← cancel_epi (ν e), hn]
    simp only [χ, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
    rw [← Category.assoc (ν e), hνT e, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← cancel_mono (D'.hom m), Category.assoc, hνT' e, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, tensorHom_comp_tensorHom_assoc]
    simp
  obtain ⟨i⟩ := @TransportData.nonempty_iso_of_names k _ C (reverseBraiding C.carrier) _ _
    (D.data m) (D'.data m) _ _ _ _ _ hC'
    (@SemisimpleModuleCat.isModuleFunctor_of_isInduced k _ C (reverseBraiding C.carrier) _ _ _ _ _ _
      _ _ _ _ _ (hc e) (hc' e) (hΦ g) (hΦ h) hH)
    (hΦ m) hH' (hΦ' m) hu (hΦn m)
  exact IsInducedFunctor.of_iso i hH

/-- **The choices come from an isomorphism of the categorical groups** `Aut^br(C)` and `Pic(C)`: it
gives the sectors and their products up to equivalence. -/
theorem exists_presentation (t : S.Identifications) :
    ∃ (p : PicardPresentation S.isNondegenerate.2)
      (Φ : ∀ F, (p.obj F).1.revBimod ⟶ (S.module F).revBimod),
      (∀ F, (Φ F).toFunctor.IsEquivalence) ∧
        ∀ {F F' F'' : BraidedAutGroupoid k C.carrier} (e : F ⊗ F' ⟶ F''),
          (p.tensor F F').IsInduced (t.1 e) (Φ F) (Φ F') (p.map e ≫ Φ F'') := by
  obtain ⟨p, S₀, t₀, Φ, hΦ, h⟩ := exists_picardPresentation S.isNondegenerate.2
  obtain ⟨Ψ, hΨ, h'⟩ := t₀.exists_equivalence_isInduced t
  refine ⟨p, fun F => Φ F ≫ Ψ F, fun F => ?_, fun {F F' F''} e => ?_⟩
  · have := hΦ F
    have := hΨ F
    exact inferInstanceAs ((Φ F).toFunctor ⋙ (Ψ F).toFunctor).IsEquivalence
  · exact IsInducedFunctor.of_iso (Bicategory.associator (p.map e) (Φ F'') (Ψ F''))
      (IsInducedFunctor.comp (h e) (h' e))

variable {G : Type t} [Group G]

/-- **Along a monoidal functor from a group** they are flux sectors with identifications. -/
def lift (t : S.Identifications)
    (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) : LiftRealisation L where
  isNondegenerate := S.isNondegenerate
  module g := S.module (L.obj ⟨g⟩)
  isInvertible g := S.isInvertible (L.obj ⟨g⟩)
  twist g b m := S.twist (L.obj ⟨g⟩) b m
  twist_naturality g {_ _ _ _} f f' := (S.alpha (L.obj ⟨g⟩)).twist_naturality f f'
  twist_action g b a m := (S.alpha (L.obj ⟨g⟩)).twist_action b a m
  twist_tensor g b b' m := (S.alpha (L.obj ⟨g⟩)).twist_tensor b b' m
  product e := t.1 (compTo (functorFamily L) e)
  product_isModuleComposite e := (t.2 (compTo (functorFamily L) e)).1
  twist_product e b m n := by
    rw [autTensorator_eq]
    exact (t.2 (compTo (functorFamily L) e)).2 b m n

end Identifications

end AutSectors

end FurtherTheory.FourthInvariant

end
