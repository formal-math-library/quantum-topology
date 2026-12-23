/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.LinearFunctors.ExtendingSections
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport

/-!
# Restriction of sections with a given part

Let `q : N ⟶ S` be an inner fibration.  Restriction along a monomorphism `i : A ⟶ M` over `S` is an
isofibration from the sections of `q` over `M` to those over `A`, and its fibre over `B : A ⟶ N`
consists of the sections that restrict to `B`.  So if restriction along `c : M' ⟶ M` is an
equivalence, and restriction along a map `j : A' ⟶ A` of the parts is one, then restriction along
`c` is an equivalence of the sections that restrict to `B` and those that restrict to `j ≫ B`.

## Main results

* `InfinityCat.fibreRestrictionIso`: its fibres.
* `InfinityCat.isEquivalence_relativeSections`: the equivalence of sections with a given part.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite FieldTheoryResults.DefectTriple

noncomputable section

namespace InfinityCat

variable {A M N S : SSet.{u}} {q : N ⟶ S} {m : M ⟶ S} {a : A ⟶ S}
  {P : (M ⟶ N) → Prop} {Q : (A ⟶ N) → Prop} {i : A ⟶ M}

/-- **The fibres of restriction** are the sections with a given restriction. -/
def fibreRestrictionIso (hi : i ≫ m = a) (hPQ : ∀ G : M ⟶ N, G ≫ q = m → P G → Q (i ≫ G))
    (B : A ⟶ N) (hB : B ≫ q = a) (hQ : Q B) :
    (fibre (sectionsPrecomposition (π := q) hi hPQ) (sectionsWithVertex B hB hQ) : SSet.{u}) ≅
      (relativeSections q m P i B : SSet.{u}) where
  hom := Subcomplex.lift ((fibre _ _).ι ≫ (sectionsWith q m P).ι) (le_inf (by
    rintro n _ ⟨x, rfl⟩
    exact x.1.2) (range_le_fibre _ _ _ (by
      rw [Category.assoc, ← sectionsPrecomposition_ι hi hPQ, ← Category.assoc, fibre_ι_comp,
        const_comp]
      rfl)))
  inv := Subcomplex.lift (Subcomplex.homOfLE inf_le_left) (range_le_fibre _ _ _ (by
    rw [← cancel_mono (sectionsWith q a Q).ι, Category.assoc, sectionsPrecomposition_ι,
      Subcomplex.homOfLE_ι_assoc, const_comp, ← Subcomplex.homOfLE_ι (inf_le_right :
        relativeSections q m P i B ≤ fibre ((pre i).app N) (homVertexEquiv A N B)),
      Category.assoc, fibre_ι_comp, comp_const]
    rfl))
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {A' M' : SSet.{u}} {m' : M' ⟶ S} {a' : A' ⟶ S} {P' : (M' ⟶ N) → Prop}
  {Q' : (A' ⟶ N) → Prop} {i' : A' ⟶ M'} {c : M' ⟶ M} {j : A' ⟶ A}

/-- Restriction carries the sections with a given part to such sections. -/
theorem exists_relativeSections_restriction (w : i' ≫ c = j ≫ i) (hc : c ≫ m = m')
    (hPP' : ∀ G : M ⟶ N, G ≫ q = m → P G → P' (c ≫ G)) {B : A ⟶ N} {B' : A' ⟶ N}
    (hB' : j ≫ B = B') : ∃ φ : (relativeSections q m P i B : SSet.{u}) ⟶
      (relativeSections q m' P' i' B' : SSet.{u}), φ ≫ (relativeSections q m' P' i' B').ι =
        (relativeSections q m P i B).ι ≫ (pre c).app N := by
  refine ⟨Subcomplex.lift _ (le_inf ?_ (range_le_fibre _ _ _ ?_)), Subcomplex.lift_ι _ _⟩
  · rw [← Subcomplex.homOfLE_ι (inf_le_left : relativeSections q m P i B ≤ sectionsWith q m P),
      Category.assoc, ← sectionsPrecomposition_ι (π := q) hc hPP']
    rintro n _ ⟨x, rfl⟩
    exact (((Subcomplex.homOfLE inf_le_left ≫ sectionsPrecomposition (π := q) hc hPP').app _ x)).2
  · rw [Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, w, MonoidalClosed.pre_map,
      NatTrans.comp_app, ← Subcomplex.homOfLE_ι (inf_le_right :
        relativeSections q m P i B ≤ fibre ((pre i).app N) (homVertexEquiv A N B)),
      Category.assoc, ← Category.assoc _ _ ((pre j).app N), fibre_ι_comp, const_comp, comp_const]
    refine congrArg SSet.const ((homVertexEquiv A' N).symm.injective ?_)
    rw [homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hB']

/-- **Restriction of the sections with a given part** is an equivalence, if restriction of all
sections is one, and restriction of the parts. -/
theorem isEquivalence_relativeSections [Mono i] [Mono i'] [InnerFibration q] [Quasicategory S]
    (hi : i ≫ m = a) (hi' : i' ≫ m' = a') (w : i' ≫ c = j ≫ i)
    (hP : ∀ F G, AreNaturallyEquivalentOver q F G → P F → P G)
    (hP' : ∀ F G, AreNaturallyEquivalentOver q F G → P' F → P' G)
    (hPQ : ∀ G : M ⟶ N, G ≫ q = m → P G → Q (i ≫ G))
    (hPQ' : ∀ G : M' ⟶ N, G ≫ q = m' → P' G → Q' (i' ≫ G))
    {hc : c ≫ m = m'} {hPP' : ∀ G : M ⟶ N, G ≫ q = m → P G → P' (c ≫ G)}
    (hcE : IsEquivalence (sectionsPrecomposition (π := q) hc hPP'))
    {hj : j ≫ a = a'} {hQQ' : ∀ G : A ⟶ N, G ≫ q = a → Q G → Q' (j ≫ G)}
    (hjE : IsEquivalence (sectionsPrecomposition (π := q) hj hQQ'))
    {B : A ⟶ N} {B' : A' ⟶ N} (hB : B ≫ q = a) (hQ : Q B) (hB' : j ≫ B = B')
    {φ : (relativeSections q m P i B : SSet.{u}) ⟶ (relativeSections q m' P' i' B' : SSet.{u})}
    (hφ : φ ≫ (relativeSections q m' P' i' B').ι =
      (relativeSections q m P i B).ι ≫ (pre c).app N) : IsEquivalence φ := by
  subst hB'
  let I := fibreRestrictionIso hi hPQ B hB hQ
  let I' := fibreRestrictionIso hi' hPQ' (j ≫ B) (by rw [Category.assoc, hB, hj]) (hQQ' B hB hQ)
  have h : IsEquivalence (I.hom ≫ φ ≫ I'.inv) := by
    refine isEquivalence_fibre_of_square (isIsofibration_sectionsPrecomposition hi hPQ hP)
      (isIsofibration_sectionsPrecomposition hi' hPQ' hP') hcE hjE ?_ (Subtype.ext ?_) ?_
    · rw [← cancel_mono (sectionsWith q a' Q').ι]
      simp only [Category.assoc, sectionsPrecomposition_ι, sectionsPrecomposition_ι_assoc]
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        ← MonoidalClosed.pre_map, w]
    · exact (homVertexEquiv A' N).symm.injective ((homVertexEquiv_symm_pre_app j _).trans
        ((congrArg (j ≫ ·) (Equiv.symm_apply_apply _ _)).trans (Equiv.symm_apply_apply _ _).symm))
    · rw [← cancel_mono (sectionsWith q m' P').ι]
      change I.hom ≫ φ ≫ (relativeSections q m' P' i' (j ≫ B)).ι = _
      rw [hφ]
      rfl
  have e : φ = I.inv ≫ (I.hom ≫ φ ≫ I'.inv) ≫ I'.hom := by simp
  rw [e]
  exact h.iso_comp_iso I.symm I'

/-- Restriction of the sections with a given part along a map that is the identity on that part is
an equivalence, if restriction of all sections is one. -/
theorem isEquivalence_relativeSections_of_comp_eq {i' : A ⟶ M'} [Mono i] [Mono i']
    [InnerFibration q] [Quasicategory S] (w : i' ≫ c = i)
    (hP : ∀ F G, AreNaturallyEquivalentOver q F G → P F → P G)
    (hP' : ∀ F G, AreNaturallyEquivalentOver q F G → P' F → P' G)
    {hc : c ≫ m = m'} {hPP' : ∀ G : M ⟶ N, G ≫ q = m → P G → P' (c ≫ G)}
    (hcE : IsEquivalence (sectionsPrecomposition (π := q) hc hPP'))
    {B : A ⟶ N} (hB : B ≫ q = i ≫ m)
    {φ : (relativeSections q m P i B : SSet.{u}) ⟶ (relativeSections q m' P' i' B : SSet.{u})}
    (hφ : φ ≫ (relativeSections q m' P' i' B).ι =
      (relativeSections q m P i B).ι ≫ (pre c).app N) : IsEquivalence φ := by
  have h : sectionsPrecomposition (π := q) (P := fun _ ↦ True) (Q := fun _ ↦ True)
      (Category.id_comp (i ≫ m)) (fun _ _ _ ↦ trivial) = 𝟙 _ := by
    rw [← cancel_mono (sectionsWith q (i ≫ m) fun _ ↦ True).ι, sectionsPrecomposition_ι,
      MonoidalClosed.pre_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact isEquivalence_relativeSections (Q := fun _ ↦ True) (Q' := fun _ ↦ True) (j := 𝟙 A) rfl
    (by rw [← hc, reassoc_of% w]) (w.trans (Category.id_comp i).symm) hP hP'
    (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) hcE (h ▸ isEquivalence_of_isIso (𝟙 _)) hB trivial
    (Category.id_comp B) hφ

end InfinityCat
