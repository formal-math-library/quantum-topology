import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence

/-!
# Equivalences of symmetric monoidal infinity-categories are seen on the underlying categories

A symmetric monoidal functor commutes, up to natural equivalence, with the functors associated to
the maps `ρ^i`.  By the Segal condition it is therefore an equivalence on the fibre over every
`{*, 1, …, n}`, hence an equivalence, as soon as it is one on the fibre over `{*, 1}`
(Lurie, *Higher algebra*, Remark 2.1.3.8).

## Main results

* `InfinityCat.IsEquivalence.piMap`: products of equivalences.
* `InfinityCat.IsSymMonFunctor.isEquivalence_of_underlying`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite

namespace InfinityCat

/-- A product of equivalences is an equivalence. -/
theorem IsEquivalence.piMap {ι : Type*} {Y Z : ι → SSet.{u}} [HasProduct Y] [HasProduct Z]
    {F : ∀ i, Y i ⟶ Z i} (h : ∀ i, IsEquivalence (F i))
    (hY : Quasicategory (∏ᶜ Y)) (hZ : Quasicategory (∏ᶜ Z)) : IsEquivalence (Limits.Pi.map F) := by
  choose _ _ G h₁ h₂ using h
  refine ⟨hY, hZ, Limits.Pi.map G, ?_, ?_⟩
  · have e₁ : 𝟙 (∏ᶜ Y) = Pi.lift fun i => Pi.π Y i ≫ 𝟙 (Y i) :=
      Pi.hom_ext _ _ fun i => by simp
    have e₂ : Limits.Pi.map F ≫ Limits.Pi.map G = Pi.lift fun i => Pi.π Y i ≫ F i ≫ G i :=
      Pi.hom_ext _ _ fun i => by simp
    rw [e₁, e₂]
    exact AreNaturallyEquivalent.pi_lift fun i => (h₁ i).comp_left _
  · have e₁ : Limits.Pi.map G ≫ Limits.Pi.map F = Pi.lift fun i => Pi.π Z i ≫ G i ≫ F i :=
      Pi.hom_ext _ _ fun i => by simp
    have e₂ : 𝟙 (∏ᶜ Z) = Pi.lift fun i => Pi.π Z i ≫ 𝟙 (Z i) :=
      Pi.hom_ext _ _ fun i => by simp
    rw [e₁, e₂]
    exact AreNaturallyEquivalent.pi_lift fun i => (h₂ i).comp_left _

/-- A symmetric monoidal functor that is an equivalence of underlying infinity-categories is an
equivalence. -/
theorem IsSymMonFunctor.isEquivalence_of_underlying {C D : SSet.{u}} {p : C ⟶ NFin.{u}}
    {q : D ⟶ NFin.{u}} {F : C ⟶ D} (hF : IsSymMonFunctor p q F) (hp : IsSymmetricMonoidal p)
    (hq : IsSymmetricMonoidal q) (h₁ : IsEquivalence (fibreMap F hF.1 (NFin.pt 1))) :
    IsEquivalence F := by
  obtain ⟨rfl, hc⟩ := hF
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine isEquivalence_of_fibrewise hq.isCoCartesianFibration hp.isCoCartesianFibration hc
    fun s => ?_
  obtain ⟨n, rfl⟩ : ∃ n, s = NFin.pt n := ⟨_, (nerveEquiv.symm_apply_apply s).symm⟩
  obtain ⟨G, hG, hGe⟩ := hp.segal n
  obtain ⟨G', hG', hGe'⟩ := hq.segal n
  refine IsEquivalence.of_comp_right hGe' ?_
  have e : fibreMap F rfl (NFin.pt n) ≫ Pi.lift G' =
      Pi.lift fun i => fibreMap F rfl (NFin.pt n) ≫ G' i :=
    Pi.hom_ext _ _ fun i => by simp
  have e' : Pi.lift G ≫ Limits.Pi.map (fun _ : Fin n => fibreMap F rfl (NFin.pt 1)) =
      Pi.lift fun i => G i ≫ fibreMap F rfl (NFin.pt 1) :=
    Pi.hom_ext _ _ fun i => by simp
  rw [e]
  refine IsEquivalence.of_areNaturallyEquivalent
    (e' ▸ hGe.comp (IsEquivalence.piMap (fun _ => h₁) hGe.2.1 hGe'.2.1)) ?_
  have : Quasicategory (fibre q (NFin.pt 1) : SSet.{u}) := h₁.2.1
  refine AreNaturallyEquivalent.pi_lift fun i => ?_
  have h : AreNaturallyEquivalent (fibreMap F (rfl : F ≫ q = F ≫ q) (NFin.pt n) ≫ G' i)
      (G i ≫ fibreMap F (rfl : F ≫ q = F ≫ q) (NFin.pt 1)) :=
    (hG i).areNaturallyEquivalent_fibreMap hq.isCoCartesianFibration F rfl hc (hG' i)
  exact h.symm

end InfinityCat
