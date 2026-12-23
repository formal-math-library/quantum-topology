import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCoproduct
import Canon.Lemmas.InfinityCat.MarkedDescent.EquivalenceOverDescends

/-!
# Descent along equivalences over the base, summand by summand

A map that respects decompositions of two spaces over a base and is on each summand an
equivalence over the base has an inverse up to homotopies over the base.  So sections along any
map out of the base descend along it.

See more: Lurie, *Higher topos theory*, 2.1.2 and 3.1.2.

## Main results

* `LanglandsTheory.descends_of_summands`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.MarkedPair

namespace LanglandsTheory

variable {B K K' : SSet.{u}}

/-- Maps out of a space with summands are determined on the summands. -/
theorem hom_ext_of_summands {ι : Type u} {Ks : ι → SSet.{u}} (a : ∀ i, Ks i ⟶ K)
    (ha : ∀ n, Function.Bijective fun x : Σ i, (Ks i).obj n => (a x.1).app n x.2) {X : SSet.{u}}
    {f f' : K ⟶ X} (h : ∀ i, a i ≫ f = a i ≫ f') : f = f' :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => by
    obtain ⟨⟨i, x⟩, rfl⟩ := (ha n).2 z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) n) x

/-- **Sections descend along a map that is an equivalence over the base on each summand.** -/
theorem descends_of_summands {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    (hq : InnerFibration q) {ι : Type u} {Ks Ks' : ι → SSet.{u}} (a : ∀ i, Ks i ⟶ K)
    (a' : ∀ i, Ks' i ⟶ K')
    (ha : ∀ n, Function.Bijective fun x : Σ i, (Ks i).obj n => (a x.1).app n x.2)
    (ha' : ∀ n, Function.Bijective fun x : Σ i, (Ks' i).obj n => (a' x.1).app n x.2)
    {v : K ⟶ B} {v' : K' ⟶ B} {g : K' ⟶ K} (hg : g ≫ v = v') {gs : ∀ i, Ks' i ⟶ Ks i}
    (hgs : ∀ i, gs i ≫ a i = a' i ≫ g)
    (h : ∀ i, IsEquivalenceOver (a' i ≫ v') (a i ≫ v) (gs i)) (j : B ⟶ S) :
    Descends q (v ≫ j) g := by
  choose _ ss hss h₁ h₂ using h
  choose _ Φ hΦ₀ hΦ₁ hΦ _ using h₁
  choose _ Ψ hΨ₀ hΨ₁ hΨ _ using h₂
  obtain ⟨s₀, hs₀⟩ := exists_whiskerRight_comp_eq a ha (L := (Δ[0] : SSet.{u}))
    fun i => fst (Ks i) (Δ[0] : SSet.{u}) ≫ ss i ≫ a' i
  let s : K ⟶ K' := lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ s₀
  have hs : ∀ i, a i ≫ s = ss i ≫ a' i := fun i => by
    have e : a i ≫ lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
        lift (𝟙 (Ks i)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
          a i ▷ (Δ[0] : SSet.{u}) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, e, Category.assoc, hs₀, lift_fst_assoc, Category.id_comp]
  have hs' : s ≫ v' = v := hom_ext_of_summands a ha fun i => by
    rw [reassoc_of% (hs i), hss i]
  obtain ⟨H, hH⟩ := exists_whiskerRight_comp_eq a' ha' fun i => Φ i ≫ a' i
  obtain ⟨H', hH'⟩ := exists_whiskerRight_comp_eq a ha fun i => Ψ i ≫ a i
  have hH₀ : ι₀ ≫ H = 𝟙 K' := hom_ext_of_summands a' ha' fun i => by
    rw [← ι₀_comp_assoc, hH, reassoc_of% (hΦ₀ i), Category.comp_id]
  have hH₁ : ι₁ ≫ H = g ≫ s := hom_ext_of_summands a' ha' fun i => by
    rw [← ι₁_comp_assoc, hH, reassoc_of% (hΦ₁ i), ← hs i, reassoc_of% (hgs i)]
  have hHv : H ≫ v' = fst _ _ ≫ v' := whiskerRight_comp_jointly_injective a' ha' fun i => by
    rw [reassoc_of% (hH i), hΦ i, whiskerRight_fst_assoc, Category.id_comp]
  have hH'₀ : ι₀ ≫ H' = s ≫ g := hom_ext_of_summands a ha fun i => by
    rw [← ι₀_comp_assoc, hH', reassoc_of% (hΨ₀ i), hgs i, ← reassoc_of% (hs i)]
  have hH'₁ : ι₁ ≫ H' = 𝟙 K := hom_ext_of_summands a ha fun i => by
    rw [← ι₁_comp_assoc, hH', reassoc_of% (hΨ₁ i), Category.comp_id]
  have hH'v : H' ≫ v = fst _ _ ≫ v := whiskerRight_comp_jointly_injective a ha fun i => by
    rw [reassoc_of% (hH' i), hΨ i, whiskerRight_fst_assoc, Category.assoc, reassoc_of% (hgs i), hg,
      hss i]
  have hg₂ : g ≫ v ≫ j = v' ≫ j := by rw [reassoc_of% hg]
  have hs₂ : s ≫ v' ≫ j = v ≫ j := by rw [reassoc_of% hs']
  have := quasicategory_sectionsOver hq (v ≫ j)
  have := quasicategory_sectionsOver hq (v' ≫ j)
  rw [descends_iff_isEquivalence hg₂]
  refine ⟨inferInstance, inferInstance, restriction q s hs₂, ?_, ?_⟩
  · rw [restriction_comp hg₂ hs₂]
    have e := areNaturallyEquivalent_restriction hq H' (v := v ≫ j) (u := v ≫ j)
      (by rw [reassoc_of% hH'v]) hH'₀ hH'₁ (by rw [Category.assoc, hg₂, hs₂])
      (Category.id_comp _)
    rw [restriction_id] at e
    exact e.symm
  · rw [restriction_comp hs₂ hg₂]
    have e := areNaturallyEquivalent_restriction hq H (v := v' ≫ j) (u := v' ≫ j)
      (by rw [reassoc_of% hHv]) hH₀ hH₁ (Category.id_comp _)
      (by rw [Category.assoc, hs₂, hg₂])
    rw [restriction_id] at e
    exact e.symm

end LanglandsTheory
