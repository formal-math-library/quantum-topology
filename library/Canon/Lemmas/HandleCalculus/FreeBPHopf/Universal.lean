/-
The universal property of the free category on a BP Hopf algebra, among 2-handlebodies.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.HandleFunctor
import Mathlib.CategoryTheory.EssentialImage

/-!
# Braided functors carrying the generating BP Hopf algebra

Two braided functors on the free category that carry the generating BP Hopf algebra to the same
one are monoidally isomorphic.  So it is enough that the evaluation functor of the handles is full
and faithful for all these functors to be equivalences.
-/

universe v w

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory PROB PROB.Presented FreeBPHopfCat Kirby
open scoped MonObj ComonObj HopfObj

variable {D : Type w} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

omit [MonoidalCategory D] [BraidedCategory D] in
/-- Inverses of intertwined isomorphisms are intertwined. -/
theorem intertwine_inverse {P Q : D} {e : P ≅ Q} {a a' : P ⟶ P} {b b' : Q ⟶ Q}
    (h : a ≫ e.hom = e.hom ≫ b) (ha : a' ≫ a = 𝟙 P) (hb : b ≫ b' = 𝟙 Q) :
    a' ≫ e.hom = e.hom ≫ b' := by
  calc a' ≫ e.hom = a' ≫ e.hom ≫ b ≫ b' := by rw [hb, Category.comp_id]
    _ = e.hom ≫ b' := by rw [← reassoc_of% h, reassoc_of% ha]

/-- Two braided functors carrying the generating BP Hopf algebra to the same BP Hopf algebra are
monoidally isomorphic. -/
theorem exists_monoidal_iso_of_isMappedTo {Y : D} {B : BPHopfObj Y}
    {F F' : FreeBPHopfCat ⥤ D} [F.Braided] [F'.Braided]
    (hF : BPHopfObj.IsMappedTo F FreeBPHopfCat.bpHopfObj B)
    (hF' : BPHopfObj.IsMappedTo F' FreeBPHopfCat.bpHopfObj B) :
    ∃ i : F ≅ F', NatTrans.IsMonoidal i.hom := by
  let := B.hopf
  obtain ⟨e, hm, hu, hd, hc, hs, hr, hl, hL, hw⟩ := hF
  obtain ⟨e', hm', hu', hd', hc', hs', hr', hl', hL', hw'⟩ := hF'
  let k : F.obj (⟨1⟩ : FreeBPHopfCat) ≅ F'.obj ⟨1⟩ := e ≪≫ e'.symm
  have h₁ : (powerIso k 1).hom = e.hom ≫ e'.inv := powerIso_one k
  have h₂ : (powerIso k 2).hom = Functor.OplaxMonoidal.δ F gen gen ≫ (e.hom ⊗ₘ e.hom) ≫ (e'.inv ⊗ₘ e'.inv) ≫
      Functor.LaxMonoidal.μ F' gen gen := by
    rw [powerIso_succ, h₁, tensorHom_comp_tensorHom_assoc]
    rfl
  have hS : F.map (homMk Sw) ≫ (powerIso k 1).hom = (powerIso k 1).hom ≫ F'.map (homMk Sw) := by
    rw [h₁, Category.assoc, ← cancel_mono e'.hom, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, e'.inv_hom_id, Category.comp_id]
    erw [hs, hs']
    rw [Iso.inv_hom_id_assoc]
  have hV : F.map (homMk vw) ≫ (powerIso k 1).hom = (powerIso k 1).hom ≫ F'.map (homMk vw) := by
    rw [h₁, Category.assoc, ← cancel_mono e'.hom, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, e'.inv_hom_id, Category.comp_id]
    erw [hr, hr']
    rw [Iso.inv_hom_id_assoc]
  refine exists_monoidal_iso_of_op k ?_
  intro a b g
  cases g with
  | mul =>
    rw [h₁, h₂, ← cancel_epi (Functor.LaxMonoidal.μ F gen gen)]
    simp only [Category.assoc]
    erw [Functor.Monoidal.μ_δ_assoc]
    rw [← cancel_mono e'.hom]
    simp only [Category.assoc]
    erw [e'.inv_hom_id, Category.comp_id, hm, hm']
    simp only [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.comp_id]
  | unit =>
    rw [h₁, ← cancel_epi (Functor.LaxMonoidal.ε F), powerIso_zero]
    simp only [Category.assoc]
    erw [Functor.Monoidal.ε_η_assoc]
    rw [← cancel_mono e'.hom]
    simp only [Category.assoc]
    erw [e'.inv_hom_id, Category.comp_id, hu, hu']
  | comul =>
    rw [h₁, h₂]
    simp only [Category.assoc]
    erw [reassoc_of% hd]
    rw [← cancel_mono (Functor.OplaxMonoidal.δ F' gen gen)]
    simp only [Category.assoc]
    rw [← cancel_mono (e'.hom ⊗ₘ e'.hom)]
    simp only [Category.assoc]
    erw [Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, e'.inv_hom_id, id_tensorHom_id,
      Category.comp_id, hd', Iso.inv_hom_id_assoc]
  | counit =>
    rw [h₁, powerIso_zero]
    erw [reassoc_of% hc]
    rw [← cancel_mono (Functor.OplaxMonoidal.η F')]
    simp only [Category.assoc]
    erw [Functor.Monoidal.ε_η, Category.comp_id, hc', Iso.inv_hom_id_assoc]
  | antipode => exact hS
  | antipodeInv =>
    exact intertwine_inverse hS
      (by rw [← F.map_comp, show homMk S'w ≫ homMk Sw = 𝟙 gen from
        homMk_sound (.rel .antipodeInv_antipode), F.map_id])
      (by rw [← F'.map_comp, show homMk Sw ≫ homMk S'w = 𝟙 gen from
        homMk_sound (.rel .antipode_antipodeInv), F'.map_id])
  | integral =>
    rw [h₁, powerIso_zero]
    erw [reassoc_of% hl]
    rw [← cancel_mono (Functor.OplaxMonoidal.η F')]
    simp only [Category.assoc]
    erw [Functor.Monoidal.ε_η, Category.comp_id, hl', Iso.inv_hom_id_assoc]
  | cointegral =>
    rw [h₁, ← cancel_epi (Functor.LaxMonoidal.ε F), powerIso_zero]
    simp only [Category.assoc]
    erw [Functor.Monoidal.ε_η_assoc]
    rw [← cancel_mono e'.hom]
    simp only [Category.assoc]
    erw [e'.inv_hom_id, Category.comp_id, hL, hL']
  | ribbon => exact hV
  | ribbonInv =>
    exact intertwine_inverse hV
      (by rw [← F.map_comp, show homMk v'w ≫ homMk vw = 𝟙 gen from
        homMk_sound (.rel .ribbonInv_ribbon), F.map_id])
      (by rw [← F'.map_comp, show homMk vw ≫ homMk v'w = 𝟙 gen from
        homMk_sound (.rel .ribbon_ribbonInv), F'.map_id])
  | copairing =>
    rw [powerIso_zero, h₂]
    simp only [Category.assoc]
    rw [← cancel_epi (Functor.LaxMonoidal.ε F)]
    erw [reassoc_of% hw]
    rw [← cancel_mono (Functor.OplaxMonoidal.δ F' gen gen)]
    simp only [Category.assoc]
    rw [← cancel_mono (e'.hom ⊗ₘ e'.hom)]
    simp only [Category.assoc]
    erw [Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, e'.inv_hom_id, id_tensorHom_id,
      Category.comp_id, Functor.Monoidal.ε_η_assoc, hw']

/-- A functor to handlebodies that carries each rank to an isomorphic genus is essentially
surjective. -/
theorem handleFunctor_essSurj (H : BPHopfObj HandlebodyCat.one) : (handleFunctor H).EssSurj :=
  ⟨fun Y => ⟨⟨Y.genus⟩, ⟨Iso.refl _⟩⟩⟩

/-- When the evaluation functor is full and faithful, every braided functor carrying the
generating algebra to the given one is an equivalence. -/
theorem isEquivalence_of_isMappedTo {H : BPHopfObj HandlebodyCat.one}
    (hfull : (handleFunctor H).Full) (hfaith : (handleFunctor H).Faithful)
    (F : FreeBPHopfCat ⥤ HandlebodyCat) [F.Braided]
    (hF : BPHopfObj.IsMappedTo F FreeBPHopfCat.bpHopfObj H) :
    F.IsEquivalence ∧ F.Full ∧ F.Faithful := by
  obtain ⟨i, -⟩ := exists_monoidal_iso_of_isMappedTo (handleFunctor_isMappedTo H) hF
  have := handleFunctor_essSurj H
  have : (handleFunctor H).IsEquivalence := { }
  have : F.IsEquivalence := Functor.isEquivalence_of_iso i
  exact ⟨this, inferInstance, inferInstance⟩

/-- The presentation of handlebodies follows from fullness and faithfulness of the evaluation
functor. -/
theorem presentation_of_full_of_faithful {H : BPHopfObj HandlebodyCat.one}
    (hfull : (handleFunctor H).Full) (hfaith : (handleFunctor H).Faithful) :
    (∃ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) (_ : Φ.Braided),
        BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H) ∧
      ∀ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) [Φ.Braided],
        BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H →
          (Φ.IsEquivalence ∧ Φ.Full ∧ Φ.Faithful) ∧
          ∀ (Ψ : FreeBPHopfCat ⥤ HandlebodyCat) [Ψ.Braided],
            BPHopfObj.IsMappedTo Ψ FreeBPHopfCat.bpHopfObj H →
              ∃ e : Φ ≅ Ψ, NatTrans.IsMonoidal e.hom :=
  ⟨⟨handleFunctor H, inferInstance, handleFunctor_isMappedTo H⟩, fun Φ _ hΦ =>
    ⟨isEquivalence_of_isMappedTo hfull hfaith Φ hΦ, fun _ _ hΨ =>
      exists_monoidal_iso_of_isMappedTo hΦ hΨ⟩⟩

end HandleCalculus.FreeBP
