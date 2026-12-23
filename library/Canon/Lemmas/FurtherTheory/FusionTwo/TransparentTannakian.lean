/-
Tannakian and super-Tannakian categories along braided equivalences, and super vector spaces as
the simplest super-Tannakian category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.TensorCat.SVec

/-!
# Tannakian and super-Tannakian Müger centres

Being Tannakian and being super-Tannakian are invariant under braided equivalence.  So for a
braided category whose objects are all transparent it is the same to ask either of the category or
of its Müger centre.  Super vector spaces are super-Tannakian.

## Main results

* `FurtherTheory.isTannakian_congr`, `FurtherTheory.isSuperTannakian_congr`
* `FurtherTheory.isTannakian_mugerCenter_iff`, `FurtherTheory.isSuperTannakian_mugerCenter_iff`
* `FurtherTheory.isTannakian_mugerCenter_congr`, `FurtherTheory.fermionic_mugerCenter_congr`
* `FurtherTheory.IsSupergroupRep`: the category is `Rep(G, u)` for some finite supergroup `(G, u)`.
* `FurtherTheory.isSupergroupRep_iff`: these are the Tannakian and the super-Tannakian categories.
* `FurtherTheory.isSuperTannakian_sVec`
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherTheory

/-- A braided linear category is the category of representations of a finite supergroup when it is
`Rep(G, u)` for a finite group `G` and a central element `u` with `u ^ 2 = 1`. Here `u = 1` is
allowed, so that Tannakian categories are included. -/
def IsSupergroupRep (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  ∃ (G : Type w) (_ : Group G) (_ : Finite G) (u : G) (hu : u ∈ Subgroup.center G), u ^ 2 = 1 ∧
    ∃ (e : C ≌ FDRep k G) (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y : C,
      Functor.LaxMonoidal.μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
        FDRep.superBraiding u hu (e.functor.obj X) (e.functor.obj Y) ≫
          Functor.LaxMonoidal.μ e.functor Y X

section Invariance

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D]

/-- A category that is braided equivalent to a Tannakian one is Tannakian. -/
theorem isTannakian_of_isBraidedEquivalent (h : IsBraidedEquivalent k C D)
    (hD : IsTannakian k D) : IsTannakian k C := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h
  obtain ⟨G, hG, hF, e, he, hl⟩ := hD
  exact ⟨G, hG, hF, F.asEquivalence.trans e, inferInstanceAs (F ⋙ e.functor).Braided,
    inferInstanceAs ((F ⋙ e.functor).Linear k)⟩

/-- If a category is `Rep(G, u)`, then so is every category that is braided equivalent to it. -/
theorem exists_signedEquivalence_of_isBraidedEquivalent (h : IsBraidedEquivalent k C D)
    {G : Type w} [Group G] {u : G} {hu : u ∈ Subgroup.center G}
    (hD : ∃ (e : D ≌ FDRep k G) (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y : D,
      Functor.LaxMonoidal.μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
        FDRep.superBraiding u hu (e.functor.obj X) (e.functor.obj Y) ≫
          Functor.LaxMonoidal.μ e.functor Y X) :
    ∃ (e : C ≌ FDRep k G) (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y : C,
      Functor.LaxMonoidal.μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
        FDRep.superBraiding u hu (e.functor.obj X) (e.functor.obj Y) ≫
          Functor.LaxMonoidal.μ e.functor Y X := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h
  obtain ⟨e, he, hl, hb⟩ := hD
  refine ⟨F.asEquivalence.trans e, inferInstanceAs (F ⋙ e.functor).Monoidal,
    inferInstanceAs ((F ⋙ e.functor).Linear k), fun X Y => ?_⟩
  change Functor.LaxMonoidal.μ (F ⋙ e.functor) X Y ≫ e.functor.map (F.map (β_ X Y).hom) =
    FDRep.superBraiding u hu (e.functor.obj (F.obj X)) (e.functor.obj (F.obj Y)) ≫
      Functor.LaxMonoidal.μ (F ⋙ e.functor) Y X
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc, ← e.functor.map_comp,
    Functor.LaxBraided.braided, e.functor.map_comp, ← Category.assoc, hb, Category.assoc]

/-- A category that is braided equivalent to a super-Tannakian one is super-Tannakian. -/
theorem isSuperTannakian_of_isBraidedEquivalent (h : IsBraidedEquivalent k C D)
    (hD : IsSuperTannakian k D) : IsSuperTannakian k C :=
  let ⟨G, hG, hF, u, hu, hu2, he⟩ := hD
  ⟨G, hG, hF, u, hu, hu2, exists_signedEquivalence_of_isBraidedEquivalent k h he⟩

/-- A category that is braided equivalent to the representations of a finite supergroup is such a
category. -/
theorem isSupergroupRep_of_isBraidedEquivalent (h : IsBraidedEquivalent k C D)
    (hD : IsSupergroupRep k D) : IsSupergroupRep k C :=
  let ⟨G, hG, hF, u, hu, hu2, he⟩ := hD
  ⟨G, hG, hF, u, hu, hu2, exists_signedEquivalence_of_isBraidedEquivalent k h he⟩

/-- Braided equivalent categories are Tannakian together. -/
theorem isTannakian_congr (h : IsBraidedEquivalent k C D) : IsTannakian k C ↔ IsTannakian k D :=
  ⟨isTannakian_of_isBraidedEquivalent k h.symm, isTannakian_of_isBraidedEquivalent k h⟩

/-- Braided equivalent categories are super-Tannakian together. -/
theorem isSuperTannakian_congr (h : IsBraidedEquivalent k C D) :
    IsSuperTannakian k C ↔ IsSuperTannakian k D :=
  ⟨isSuperTannakian_of_isBraidedEquivalent k h.symm, isSuperTannakian_of_isBraidedEquivalent k h⟩

/-- Braided equivalent categories are together those of representations of a finite supergroup. -/
theorem isSupergroupRep_congr (h : IsBraidedEquivalent k C D) :
    IsSupergroupRep k C ↔ IsSupergroupRep k D :=
  ⟨isSupergroupRep_of_isBraidedEquivalent k h.symm, isSupergroupRep_of_isBraidedEquivalent k h⟩

/-- When every object is transparent, the Müger centre is Tannakian with the category. -/
theorem isTannakian_mugerCenter_iff (h : ∀ X : C, mugerCenter C X) :
    IsTannakian k (mugerCenter C).FullSubcategory ↔ IsTannakian k C :=
  isTannakian_congr k (isBraidedEquivalent_mugerCenter k C h)

/-- When every object is transparent, the Müger centre is super-Tannakian with the category. -/
theorem isSuperTannakian_mugerCenter_iff (h : ∀ X : C, mugerCenter C X) :
    IsSuperTannakian k (mugerCenter C).FullSubcategory ↔ IsSuperTannakian k C :=
  isSuperTannakian_congr k (isBraidedEquivalent_mugerCenter k C h)

/-- The Müger centres of braided equivalent categories are Tannakian together. -/
theorem isTannakian_mugerCenter_congr (h : IsBraidedEquivalent k C D) :
    IsTannakian k (mugerCenter C).FullSubcategory ↔ IsTannakian k (mugerCenter D).FullSubcategory :=
  isTannakian_congr k h.mugerCenter

/-- For braided equivalent categories it is the same to ask that the Müger centre be
super-Tannakian and not Tannakian. -/
theorem fermionic_mugerCenter_congr (h : IsBraidedEquivalent k C D) :
    IsSuperTannakian k (mugerCenter C).FullSubcategory ∧
        ¬ IsTannakian k (mugerCenter C).FullSubcategory ↔
      IsSuperTannakian k (mugerCenter D).FullSubcategory ∧
        ¬ IsTannakian k (mugerCenter D).FullSubcategory :=
  and_congr (isSuperTannakian_congr k h.mugerCenter)
    (not_congr (isTannakian_mugerCenter_congr k h))

/-- Representations of a finite group with the plain flip are Tannakian. -/
theorem isTannakian_fdRep (G : Type w) [Group G] [Finite G] : IsTannakian k (FDRep k G) :=
  ⟨G, inferInstance, inferInstance, CategoryTheory.Equivalence.refl,
    inferInstanceAs (𝟭 (FDRep k G)).Braided, inferInstanceAs ((𝟭 (FDRep k G)).Linear k)⟩

variable [NeZero (2 : k)]

/-- For `u = 1` the signed flip is the flip. -/
theorem superBraiding_one {G : Type w} [Group G] (X Y : FDRep k G) :
    FDRep.superBraiding 1 (Subgroup.one_mem _) X Y = (β_ X Y).hom := by
  have hp : ∀ Z : FDRep k G, FDRep.parity 1 (Subgroup.one_mem _) Z = 𝟙 Z := fun Z =>
    Action.Hom.ext (map_one (Action.ρ Z))
  rw [FDRep.superBraiding, hp, hp, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    add_sub_cancel_right, Preadditive.add_comp, Category.id_comp, ← two_smul k, smul_smul,
    inv_mul_cancel₀ (two_ne_zero (α := k)), one_smul]

variable {k} in
/-- The representations of finite supergroups are the Tannakian and the super-Tannakian
categories. -/
theorem isSupergroupRep_iff : IsSupergroupRep k C ↔ IsTannakian k C ∨ IsSuperTannakian k C := by
  constructor
  · rintro ⟨G, hG, hF, u, hu, hu2, e, he, hl, hb⟩
    obtain rfl | h1 := eq_or_ne u 1
    · refine Or.inl ⟨G, hG, hF, e, { toMonoidal := he, braided := fun X Y => ?_ }, hl⟩
      rw [hb, superBraiding_one]
    · exact Or.inr ⟨G, hG, hF, u, hu, orderOf_eq_prime hu2 h1, e, he, hl, hb⟩
  · rintro (⟨G, hG, hF, e, he, hl⟩ | ⟨G, hG, hF, u, hu, hu2, h⟩)
    · refine ⟨G, hG, hF, 1, Subgroup.one_mem _, one_pow 2, e, inferInstance, hl, fun X Y => ?_⟩
      rw [superBraiding_one]
      exact Functor.LaxBraided.braided X Y
    · exact ⟨G, hG, hF, u, hu, hu2 ▸ pow_orderOf_eq_one u, h⟩

end Invariance

/-- Super vector spaces are super-Tannakian. -/
theorem isSuperTannakian_sVec : IsSuperTannakian ℂ SVec.1 := by
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, Multiplicative.ofAdd 1,
    Subgroup.mem_center_iff.2 fun g => mul_comm g _, orderOf_eq_prime (by decide) (by decide),
    CategoryTheory.Equivalence.refl (C := FDRep ℂ (Multiplicative (ZMod 2))),
    inferInstanceAs (𝟭 (FDRep ℂ (Multiplicative (ZMod 2)))).Monoidal,
    inferInstanceAs ((𝟭 (FDRep ℂ (Multiplicative (ZMod 2)))).Linear ℂ), fun X Y => ?_⟩
  refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
  exact Linear.smul_comp (R := ℂ) _ _ _ _ _ _

end FurtherTheory
