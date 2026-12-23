import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.MeetFamiliesCut
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveEquivalent

/-!
# Tensor products of pullbacks of families of objects of a category

Let the nerve of a category over the nerve of pointed finite sets have the nerves of the tuples
of objects of a category `A` as fibres, with the members of the tuples as functors of the edges
`ρ`.  In a pullback along a map that cuts `[2]` into two points, a tensor product is the nerve of
a functor on pairs: pairs go to tuples with the two components as members, followed by the
functor of the fold.

## Main results

* `FoundationalLemmas.GoodTypes.exists_functor_of_isMonoidalProduct`.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FoundationalLemmas.GoodTypes

/-- A tensor product of such a pullback is, through an isomorphism of the underlying
infinity-category with the nerve of `A`, the nerve of a functor that factors through tuples with
the two components as members and a functor isomorphic to that of the fold. -/
theorem exists_functor_of_isMonoidalProduct {A E : Type 1} [Category.{0} A] [Category.{0} E]
    {π : E ⥤ FinPtd.{1}} (hπ : IsCoCartesianFibration (nerveMap π)) {m : ℕ}
    (under : nerve A ≅ (underlying (nerveMap π) : SSet.{1}))
    (fib : nerve (Fin m → A) ≅ (fibre (nerveMap π) (NFin.pt m) : SSet.{1}))
    (heval : ∀ (i : Fin m) {F : (fibre (nerveMap π) (NFin.pt m) : SSet.{1}) ⟶
      underlying (nerveMap π)}, IsAssociatedFunctor (nerveMap π) (NFin.rho m i) F →
        ∃ Φ : (Fin m → A) ⥤ A, Nonempty (Φ ≅ Pi.eval (fun _ : Fin m => A) i) ∧
          F = fib.inv ≫ nerveMap Φ ≫ under.hom)
    {S : (Fin m → A) ⥤ A}
    (hfold : ∀ {F : (fibre (nerveMap π) (NFin.pt m) : SSet.{1}) ⟶ underlying (nerveMap π)},
      IsAssociatedFunctor (nerveMap π) (NFin.fold m) F →
        ∃ Φ : (Fin m → A) ⥤ A, Nonempty (Φ ≅ S) ∧ F = fib.inv ≫ nerveMap Φ ≫ under.hom)
    {V : SSet.{1}} {t : V ⟶ nerve E} {p : V ⟶ NDelta.{1} 1}
    {g : NDelta.{1} 1 ⟶ NFin.{1}} {i₀ i₁ : Fin m} (sq : IsPullback t p (nerveMap π) g)
    (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{1}) ⊗ (deltaUnderlying 1 p : SSet.{1}) ⟶
      (deltaUnderlying 1 p : SSet.{1})} (hT : IsMonoidalProduct p T) :
    ∃ (u : (deltaUnderlying 1 p : SSet.{1}) ≅ nerve A) (Γ : A × A ⥤ (Fin m → A))
      (Φ : A × A ⥤ A),
      Nonempty (Γ ⋙ Pi.eval (fun _ : Fin m => A) i₀ ≅ CategoryTheory.Prod.fst A A) ∧
      Nonempty (Γ ⋙ Pi.eval (fun _ : Fin m => A) i₁ ≅ CategoryTheory.Prod.snd A A) ∧
      Nonempty (Φ ≅ Γ ⋙ S) ∧
        AreNaturallyEquivalent
          (((u ⊗ᵢ u) ≪≫ (nerveProdIso A A).symm).hom ≫ nerveMap Φ ≫ u.inv) T := by
  obtain ⟨hp, F₀, F₁, D, G, h₀, h₁, hD, -, hε, hT⟩ := hT
  have := hp.isCoCartesianFibration.1
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq hg.app_corolla
  obtain ⟨e₂, he₂⟩ := exists_fibre_iso_of_isPullback sq hg.app_pt
  have hdesc : ∀ c : V _⦋1⦌, IsCoCartesianEdge p c →
      IsCoCartesianEdge (nerveMap π) (t.app _ c) := fun c hc =>
    isCoCartesianEdge_app_of_isPullback π sq hπ hc
  obtain ⟨Φ₀, ⟨a₀⟩, k₀⟩ := heval i₀
    (h₀.of_isPullback_of_forall_of_eq sq hdesc _ (NFin.rho m i₀) hg.app_pt hg.app_corolla
      hg.app_cellEdge_zero e₂ he₂ e₁ he₁)
  obtain ⟨Φ₁, ⟨a₁⟩, k₁⟩ := heval i₁
    (h₁.of_isPullback_of_forall_of_eq sq hdesc _ (NFin.rho m i₁) hg.app_pt hg.app_corolla
      hg.app_cellEdge_one e₂ he₂ e₁ he₁)
  obtain ⟨ΦD, ⟨aD⟩, kD⟩ := hfold
    (hD.of_isPullback_of_forall_of_eq sq hdesc _ (NFin.fold m) hg.app_pt hg.app_corolla
      hg.app_edgeMk e₂ he₂ e₁ he₁)
  let u := e₁ ≪≫ under.symm
  let P := (u ⊗ᵢ u) ≪≫ (nerveProdIso A A).symm
  let Γ := functorOfNerveMap (P.inv ≫ G ≫ e₂.hom ≫ fib.inv)
  have hΓ : nerveMap Γ = P.inv ≫ G ≫ e₂.hom ≫ fib.inv := nerveMap_functorOfNerveMap _
  have key : ∀ (F : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{1}) ⟶
      (deltaUnderlying 1 p : SSet.{1})) (Φ : (Fin m → A) ⥤ A),
      e₂.inv ≫ F ≫ e₁.hom = fib.inv ≫ nerveMap Φ ≫ under.hom →
      nerveMap (Γ ⋙ Φ) = P.inv ≫ (G ≫ F) ≫ u.hom := fun F Φ hF => by
    replace hF := (Iso.inv_comp_eq _).1 hF
    have hu : F ≫ u.hom = e₂.hom ≫ fib.inv ≫ nerveMap Φ :=
      (Category.assoc F e₁.hom under.inv).symm.trans
        ((congrArg (fun f => f ≫ under.inv) hF).trans
          (by
            erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]))
    rw [nerveMap_comp', hΓ, Category.assoc G, hu]
    simp only [Category.assoc]
  have hP₀ : P.inv ≫ fst _ _ ≫ u.hom = nerveMap (CategoryTheory.Prod.fst A A) := by
    simp only [P, Iso.trans_inv, Iso.symm_inv, tensorIso_inv, Category.assoc]
    rw [tensorHom_fst_assoc, Iso.inv_hom_id, Category.comp_id]
    exact lift_fst _ _
  have hP₁ : P.inv ≫ snd _ _ ≫ u.hom = nerveMap (CategoryTheory.Prod.snd A A) := by
    simp only [P, Iso.trans_inv, Iso.symm_inv, tensorIso_inv, Category.assoc]
    rw [tensorHom_snd_assoc, Iso.inv_hom_id, Category.comp_id]
    exact lift_snd _ _
  obtain ⟨a⟩ : Nonempty (Γ ⋙ Φ₀ ≅ CategoryTheory.Prod.fst A A) := by
    refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    rw [key F₀ Φ₀ k₀, ← hP₀]
    have h := (hε.comp_right (fst _ _)).comp_right u.hom |>.comp_left P.inv
    rwa [Category.assoc G, lift_fst, Category.id_comp] at h
  obtain ⟨b⟩ : Nonempty (Γ ⋙ Φ₁ ≅ CategoryTheory.Prod.snd A A) := by
    refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    rw [key F₁ Φ₁ k₁, ← hP₁]
    have h := (hε.comp_right (snd _ _)).comp_right u.hom |>.comp_left P.inv
    rwa [Category.assoc G, lift_snd, Category.id_comp] at h
  refine ⟨u, Γ, Γ ⋙ ΦD, ⟨(Functor.isoWhiskerLeft Γ a₀).symm ≪≫ a⟩,
    ⟨(Functor.isoWhiskerLeft Γ a₁).symm ≪≫ b⟩, ⟨Functor.isoWhiskerLeft Γ aD⟩, ?_⟩
  change AreNaturallyEquivalent (P.hom ≫ _ ≫ u.inv) T
  rw [key D ΦD kD]
  simpa using hT

end FoundationalLemmas.GoodTypes
