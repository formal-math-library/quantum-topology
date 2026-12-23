/-
A 1-morphism as a sum of shifted images of one idempotent.
-/
import Canon.Lemmas.Bicategory.ShiftedSumRetract
import Canon.Lemmas.FoamCategories.Invariance.Summands

/-!
# A 1-morphism as a sum of shifted images of one idempotent

Orthogonal homogeneous 2-morphisms `proj j`, `incl j` that split a 1-morphism into copies of the
image of an idempotent compose horizontally and give, in the completed category of shifted
1-morphisms, a decomposition with known shifts.

## Main results

* `FoamCat.SplitsInto`: such a splitting with a list of degrees.
* `FoamCat.SplitsInto.hcomp`, `FoamCat.SplitsInto.of_eq`: composites and transport.
* `FoamCat.SplitsInto.nonempty_decomposition`: the decomposition of every shift.
* `FoamCat.idKaroubi`: the embedding of 1-morphisms into the completed category.
-/

open CategoryTheory CategoryTheory.Bicategory Idempotents

universe w v u

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] {a b c : B}

/-- The 1-morphisms as objects of the category completed by formal sums and images of
idempotents. -/
@[simps]
noncomputable def idKaroubi (a b : B) : (a ⟶ b) ⥤ Karoubi (Mat_ (a ⟶ b)) where
  obj f := karOfIdem f (𝟙 f) (Category.id_comp _)
  map {f g} m := ⟨matOfMap m, by
    show matOfMap (𝟙 f) ≫ matOfMap m ≫ matOfMap (𝟙 g) = matOfMap m
    rw [matOfMap_comp, matOfMap_comp, Category.id_comp, Category.comp_id]⟩
  map_id _ := rfl
  map_comp m m' := Karoubi.hom_ext _ _ (matOfMap_comp m m').symm

instance (a b : B) : (idKaroubi a b).Additive where
  map_add := Karoubi.hom_ext _ _ (matOfMap_add _ _)

variable [Grading B]

/-- The identity of `f` splits orthogonally into copies of the idempotent `e`, the projections
having the degrees `d j`. -/
def SplitsInto (f : a ⟶ b) (e : f ⟶ f) {κ : Type} [Fintype κ] [DecidableEq κ] (d : κ → ℤ) : Prop :=
  ∃ proj incl : κ → (f ⟶ f), (∀ j, proj j ∈ Grading.deg f f (d j)) ∧
    (∀ j, incl j ∈ Grading.deg f f (-d j)) ∧
    (∀ j j', incl j ≫ proj j' = if j = j' then e else 0) ∧ ∑ j, proj j ≫ incl j = 𝟙 f

namespace SplitsInto

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {d : κ → ℤ}
  {d' : κ' → ℤ}

/-- A splitting is carried along an equality of 1-morphisms. -/
theorem of_eq {f f' : a ⟶ b} (hff : f' = f) {e : f ⟶ f} {e' : f' ⟶ f'}
    (he : e' = eqToHom hff ≫ e ≫ eqToHom hff.symm) (h : SplitsInto f e d) :
    SplitsInto f' e' d := by
  subst hff
  obtain rfl : e' = e := by simpa using he
  exact h

/-- Splittings compose horizontally, and their degrees add. -/
theorem hcomp {f : a ⟶ b} {g : b ⟶ c} {e : f ⟶ f} {e' : g ⟶ g} (hf : SplitsInto f e d)
    (hg : SplitsInto g e' d') :
    SplitsInto (f ≫ g) (e ▷ g ≫ f ◁ e') (fun j : κ × κ' => d j.1 + d' j.2) := by
  obtain ⟨p, q, hp, hq, ho, hs⟩ := hf
  obtain ⟨p', q', hp', hq', ho', hs'⟩ := hg
  refine ⟨fun j => hcomp₂B (p j.1) (p' j.2), fun j => hcomp₂B (q j.1) (q' j.2),
    fun j => Grading.comp_mem (Grading.whiskerRight_mem g (hp j.1))
      (Grading.whiskerLeft_mem f (hp' j.2)),
    fun j => Grading.mem_of_eq (by ring)
      (Grading.comp_mem (Grading.whiskerRight_mem g (hq j.1))
        (Grading.whiskerLeft_mem f (hq' j.2))), ?_, ?_⟩
  · rintro ⟨j, l⟩ ⟨j', l'⟩
    rw [← hcomp₂_comp, ho, ho']
    by_cases hj : j = j'
    · by_cases hl : l = l'
      · rw [if_pos hj, if_pos hl, if_pos (by rw [hj, hl])]
        rfl
      · rw [if_neg hl, if_neg fun e => hl (congrArg Prod.snd e)]
        simp [hcomp₂B, Bicategory.whiskerLeft_zero]
    · rw [if_neg hj, if_neg fun e => hj (congrArg Prod.fst e)]
      simp [hcomp₂B, Bicategory.zero_whiskerRight]
  · simp only [← hcomp₂_comp]
    rw [Fintype.sum_prod_type]
    simp only [← hcomp₂_sum_right, ← hcomp₂_sum_left, hs, hs', hcomp₂_idB]

/-- A splitting decomposes every shift of `f` into shifts of the image of the idempotent. -/
theorem nonempty_decomposition {f : a ⟶ b} {e : f ⟶ f} (h : SplitsInto f e d) (he : e ≫ e = e)
    (hd : e ∈ Grading.deg f f 0) (t : ℤ) :
    Nonempty (Decomposition (Finset.univ : Finset κ) (fun j => Shifted.idemObj f (t - d j) e he hd)
      (𝟙 ((idKaroubi (Shifted.mk a) (Shifted.mk b)).obj (Shifted.Hom.mk f t)))) := by
  obtain ⟨proj, incl, hp, hq, ho, hs⟩ := h
  have hsum : ∑ j, proj j ≫ e ≫ incl j = 𝟙 f := by
    have h3 : ∀ j, proj j ≫ e ≫ incl j = (proj j ≫ incl j) ≫ ∑ j', proj j' ≫ incl j' := by
      intro j
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · rw [Category.assoc, ← Category.assoc (incl j), ho j j, if_pos rfl]
      · intro j' _ hne
        rw [Category.assoc, ← Category.assoc (incl j), ho j j', if_neg (Ne.symm hne)]
        simp
      · exact fun hn => absurd (Finset.mem_univ j) hn
    rw [Finset.sum_congr rfl fun j _ => h3 j, ← Preadditive.sum_comp, hs, Category.id_comp]
  let F : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b := Shifted.Hom.mk f t
  let Z : κ → ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b) := fun j => Shifted.Hom.mk f (t - d j)
  let E : ∀ j, Z j ⟶ Z j := fun j => ⟨e, Grading.mem_of_eq (sub_self _).symm hd⟩
  let P : ∀ j, F ⟶ Z j := fun j =>
    ⟨proj j ≫ e, Grading.mem_of_eq (by ring) (Grading.comp_mem (hp j) hd)⟩
  let Qm : ∀ j, Z j ⟶ F := fun j =>
    ⟨e ≫ incl j, Grading.mem_of_eq (by ring) (Grading.comp_mem hd (hq j))⟩
  refine ⟨{
    incl := fun j => ⟨matOfMap (Qm j), ?_⟩
    proj := fun j => ⟨matOfMap (P j), ?_⟩
    incl_proj_self := fun j _ => Karoubi.hom_ext _ _ ?_
    incl_proj_of_ne := fun j _ l _ hne => Karoubi.hom_ext _ _ ?_
    sum_proj_incl := Karoubi.hom_ext _ _ ?_ }⟩
  · show matOfMap (E j) ≫ matOfMap (Qm j) ≫ matOfMap (𝟙 F) = matOfMap (Qm j)
    rw [matOfMap_comp, matOfMap_comp, Category.comp_id]
    exact congrArg matOfMap (Subtype.ext (by
      show e ≫ e ≫ incl j = e ≫ incl j
      rw [← Category.assoc, he]))
  · show matOfMap (𝟙 F) ≫ matOfMap (P j) ≫ matOfMap (E j) = matOfMap (P j)
    rw [matOfMap_comp, matOfMap_comp, Category.id_comp]
    exact congrArg matOfMap (Subtype.ext (by
      show (proj j ≫ e) ≫ e = proj j ≫ e
      rw [Category.assoc, he]))
  · show matOfMap (Qm j) ≫ matOfMap (P j) = matOfMap (E j)
    rw [matOfMap_comp]
    exact congrArg matOfMap (Subtype.ext (by
      show (e ≫ incl j) ≫ proj j ≫ e = e
      rw [Category.assoc, ← Category.assoc (incl j), ho, if_pos rfl, he, he]))
  · show matOfMap (Qm j) ≫ matOfMap (P l) = 0
    rw [matOfMap_comp]
    refine (congrArg matOfMap (Subtype.ext (a2 := (0 : Z j ⟶ Z l)) ?_)).trans rfl
    show (e ≫ incl j) ≫ proj l ≫ e = 0
    rw [Category.assoc, ← Category.assoc (incl j), ho, if_neg hne]
    simp
  · rw [Karoubi.sum_hom]
    show ∑ j, matOfMap (P j) ≫ matOfMap (Qm j) = matOfMap (𝟙 F)
    simp only [matOfMap_comp]
    have hm : ∀ s : Finset κ, matOfMap (∑ j ∈ s, P j ≫ Qm j) = ∑ j ∈ s, matOfMap (P j ≫ Qm j) :=
      fun s => map_sum (AddMonoidHom.mk' (matOfMap (f := F) (g := F)) matOfMap_add) _ s
    rw [← hm]
    refine congrArg matOfMap (Subtype.ext ((AddSubgroup.val_finsetSum _ _ _).trans ?_))
    show ∑ j, (proj j ≫ e) ≫ e ≫ incl j = 𝟙 f
    simp only [Category.assoc, reassoc_of% he, hsum]

end SplitsInto

end FoamCat
