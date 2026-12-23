/-
Ladders and the foams between them among all sl2 webs and foams.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.OverRing
import Canon.Lemmas.FurtherTheory.Sl2Foam.Faithful
import Canon.Lemmas.FoamCategories.PresentedCoarser
import Canon.Lemmas.FoamCategories.PresentedFunctor.TranslateOverRing
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Fullness
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.SphereMultiples
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.ParameterZero
import Canon.Lemmas.FoamCategories.Sl2.IsotopyValues

/-!
# Ladders as webs

A ladder is a web all of whose rows are those of rungs, and a foam between ladders is one between
their webs. The labels of the uprights have to be `0`, `1` or `2` on the way, as otherwise the
ladder is zero while the same rows may be those of a web.

* `FoamCat.Sl2.AllWebs.isLadderRelations`, `FoamCat.Sl2.AllWebs.isLadderRelations_zero`: the
  relations between ladders are those between their webs.
* `FoamCat.Sl2.AllWebs.ladderTranslation`: ladders and their foams as webs and foams between webs.
* `FoamCat.Sl2.AllWebs.bijective_map₂_ladderTranslation`: **it is bijective on foams.**
-/

open CategoryTheory PresentedBicategory
open Finsupp (single)
open FurtherTheory.PresentedBaseChange

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {m : ℕ} {x : Option (Labels m)} {u v : List (Rung m)}

/-! ### Relations over the integers -/

/-- The integral relations `R` of foams between ladders are those of `AllWebs.relations Z` between
their webs. -/
def IsLadderRelations (R : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Sl2.Cell m))
    (Z : Prop) : Prop :=
  ∀ {x : Option (Labels m)} {u v : List (Rung m)} {c : Sl2.Cell m}, wordAct Rung.act u x ≠ none →
    c ∈ foamCells x u v →
      (ladderCell ℤ c ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations Z) (x.map labelLevel)
        (u.map rungRow) (v.map rungRow) ↔
      c ∈ ideal ℤ Rung.act Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod R x u v)

/-- **The relations of foams between ladders** are those of the foams between their webs. -/
theorem isLadderRelations : IsLadderRelations (m := m) Sl2.relations False := by
  intro x u v c hu hc
  obtain ⟨ℓ', hℓ'⟩ := Option.ne_none_iff_exists'.1 hu
  rcases x with _ | ℓ
  · exact (hu (NonzeroTranslation.wordAct_of_absorbing (fun _ => rfl) u)).elim
  rw [mem_ideal_iff_evaluation (ladderCell_mem_cells hc)]
  refine Iff.trans ⟨fun h s hs => ?_, fun h s hs => ?_⟩
    (FurtherTheory.Sl2Foam.mem_foamIdeal_iff_invisible Colouring.genericVar_ne
      Colouring.genericVar_add (fun _ => Colouring.eq_zero_of_eval₂_genericVar) hc).symm
  · exact (Colouring.evaluation_eq_zero_iff Colouring.genericVar_ne hc hs).1
      ((evaluation_ladderCell_eq_zero_iff hc hs).1 (h _ ((isPath_map_rungRow hℓ').2 ⟨s, hs, rfl⟩)))
  · obtain ⟨t, ht, rfl⟩ := (isPath_map_rungRow hℓ').1 hs
    exact (evaluation_ladderCell_eq_zero_iff hc ht).2
      ((Colouring.evaluation_eq_zero_iff Colouring.genericVar_ne hc ht).2 (h t ht))

/-- The sphere with three dots is the same between ladders and between webs. -/
theorem ladderCell_paramAt :
    ladderCell ℤ (paramAt x u) = foamCell (x.map labelLevel) (u.map rungRow) .sphere [] := by
  have e : ladderCell ℤ (Sl2.foamCell x [] .param []) =
      foamCell (x.map labelLevel) [] .sphere [] := by
    rcases x with _ | ℓ
    · exact map_zero _
    · have h : (Sl2.Piece.param : Sl2.Piece m [] []).IsFoam ℓ := ⟨rfl, rfl, trivial⟩
      exact (congrArg _ (dif_pos h)).trans ((ladderCell_ι _).trans (whisk_nil _))
  rw [paramAt, ladderCell_whisk, e]
  simpa using whisk_foamCell (z := x.map labelLevel) (k := ℤ) (u.map rungRow) [] [] .sphere []

/-- The sphere with three dots between ladders vanishes where it is a relation. -/
theorem paramAt_mem_idealZero (x : Option (Labels m)) (u : List (Rung m)) : paramAt x u ∈
    ideal ℤ Rung.act Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod relationsZero x u u := by
  have h : Sl2.foamCell x [] .param [] ∈
      ideal ℤ (Rung.act (m := m)) Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod relationsZero x [] [] :=
    mem_ideal_of_mem (.inr ⟨rfl, rfl, rfl⟩) (Sl2.foamCell_mem_cells [] .param [])
  simpa [paramAt] using whisk_mem_ideal (a := x) u [] h

/-- The sphere with three dots between webs vanishes where it is a relation. -/
theorem sphere_mem_ideal (z : Option Level) (u : List Row) : foamCell z u .sphere [] ∈
    ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations True) z u u := by
  have h : foamCell z [] .sphere [] ∈
      ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations True) z [] [] :=
    mem_ideal_of_mem (.inr ⟨trivial, rfl, rfl, rfl⟩) (foamCell_mem_cells [] .sphere [])
  have e : whisk ℤ u [] (foamCell z [] .sphere []) = foamCell z u .sphere [] := by
    simpa using whisk_foamCell (z := z) (k := ℤ) u [] [] .sphere []
  simpa [e] using whisk_mem_ideal (a := z) u [] h

/-- **The relations of foams between ladders in which the sphere with three dots is zero** are those
of the foams between their webs. -/
theorem isLadderRelations_zero : IsLadderRelations (m := m) relationsZero True := by
  intro x u v c hu hc
  constructor
  · intro h
    by_cases huv : wordAct Rung.act u x = wordAct Rung.act v x
    swap
    · rw [eq_zero_of_mem_cells_of_wordAct_ne hc huv]
      exact zero_mem _
    obtain ⟨c₁, hc₁, h₁⟩ := exists_sphere_mul h
    obtain ⟨c₂, hc₂, h₂⟩ := exists_ladderCell hu huv.symm hc₁
    rw [← ladderCell_paramAt] at h₁
    have h₃ : c - paramAt x u * c₂ ∈
        ideal ℤ Rung.act Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod Sl2.relations x u v := by
      refine (isLadderRelations hu (sub_mem hc (mul_mem_cells paramAt_mem hc₂))).1 ?_
      have h := sub_mem h₁ (mul_mem_ideal_of_mem_cells' (ladderCell_mem_cells paramAt_mem) h₂)
      rw [map_sub, map_mul]
      convert h using 1
      noncomm_ring
    rw [← sub_add_cancel c (paramAt x u * c₂)]
    exact add_mem (ideal_le_of_rel_subset (fun _ _ _ _ => .inl) _ _ _ h₃)
      (mul_mem_ideal_of_mem_cells (paramAt_mem_idealZero x u) hc₂)
  · intro h
    obtain ⟨_, ⟨γ, hγ, rfl⟩, i, hi, rfl⟩ := Submodule.mem_sup.1 (mem_paramMultiples_of_mem_ideal h)
    rw [map_add, LinearMap.mulLeft_apply, map_mul, ladderCell_paramAt]
    exact add_mem (mul_mem_ideal_of_mem_cells (sphere_mem_ideal _ _) (ladderCell_mem_cells hγ))
      (ideal_le_of_rel_subset (fun _ _ _ _ => Or.imp_right fun h => h.1.elim) _ _ _
        ((isLadderRelations hu (ideal_le_cells _ _ _ hi)).2 hi))

/-! ### Relations over a ring -/

/-- The relations of foams between ladders are combinations of foams between their two ladders. -/
theorem _root_.FoamCat.Sl2.mem_foamCells_of_mem_relations {ρ : Sl2.Cell m}
    (h : ρ ∈ Sl2.relations x u v) : ρ ∈ foamCells x u v := by
  have key (h : LocalRelation x u v ρ) : ρ ∈ foamCells x u v := by
    obtain ⟨σ, hσ, -, -, rfl⟩ := h
    rwa [toRing_int]
  rcases h with h | h | ⟨-, rfl, rfl, rfl⟩
  exacts [key h.localRelation, key h, one_mem_cells _ _]

/-- The relations of foams between ladders over `k` are the integral ones. -/
theorem _root_.FoamCat.Sl2.relationsOver_relations {k : Type} [CommRing k] :
    relationsOver k (Rung.act (m := m)) Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod Sl2.relations =
      Sl2.relations := by
  funext x u v
  exact (congrArg (toRing k '' ·) (Set.ext fun ρ =>
    and_iff_left_of_imp mem_foamCells_of_mem_relations)).trans
      FurtherTheory.Sl2Foam.image_relations

/-- The same where the sphere with three dots is zero. -/
theorem _root_.FoamCat.Sl2.relationsOver_relationsZero {k : Type} [CommRing k] :
    relationsOver k (Rung.act (m := m)) Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod relationsZero =
      relationsZero := by
  funext x u v
  refine (congrArg (toRing k '' ·) (Set.ext fun ρ => and_iff_left_of_imp ?_)).trans
    FurtherTheory.Sl2Foam.image_relationsZero
  rintro (h | ⟨rfl, rfl, rfl⟩)
  exacts [mem_foamCells_of_mem_relations h, Sl2.foamCell_mem_cells [] .param []]

/-! ### The translation -/

/-- A web from the level of `x` to the zero object. -/
def toZero : Option (Labels m) → List Row
  | none => []
  | some _ => [single 0 3]

/-- Its end is the zero object, as no edge can be labelled `3`. -/
theorem wordAct_toZero (x : Option (Labels m)) :
    wordAct Row.act (toZero x) (x.map labelLevel) = none := by
  rcases x with _ | ℓ
  · rfl
  · exact if_neg fun h => absurd (h 0).2.1 (by simp)

variable {R : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Sl2.Cell m)} {Z : Prop}
  (hR : IsLadderRelations R Z)

/-- The ladders and the integral combinations of foams between them as webs and foams between
webs. -/
def intTranslation : NonzeroTranslation Rung.act Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod R Row.act
    Gen.reg Gen.dom Gen.cod (relations Z) none (Option.map labelLevel) where
  letter := rungRow
  diag := ladderCell ℤ
  toZero := toZero
  act_zero _ := rfl
  act_obj_zero _ := rfl
  one_mem := one_mem_relations rfl
  wordAct_toZero := wordAct_toZero
  wordAct_map {u x} h := by
    obtain ⟨ℓ', h'⟩ := Option.ne_none_iff_exists'.1 h
    rcases x with _ | ℓ
    · exact (h (NonzeroTranslation.wordAct_of_absorbing (fun _ => rfl) u)).elim
    · rw [h']
      exact wordAct_map_rungRow h'
  diag_whisk := ladderCell_whisk
  diag_mem _ := ladderCell_mem_cells
  diag_ideal h hm := (hR h (ideal_le_cells _ _ _ hm)).2 hm

/-- Foams between ladders with integral coefficients are foams between their webs. -/
theorem bijective_map₂_intTranslation
    {a b : PresentedBicategory ℤ (Rung.act (m := m)) Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod R}
    (f g : a ⟶ b) (hb : b.as ≠ none) :
    Function.Bijective fun η : f ⟶ g => (intTranslation hR).map₂ η := by
  refine (NonzeroTranslation.bijective_map₂_iff _ f g hb).2
    ⟨fun c hc => (hR (f.2.trans_ne hb) hc).1, fun c' hc' => ?_⟩
  obtain ⟨c, hc, h⟩ := exists_ladderCell (f.2.trans_ne hb) (g.2.trans f.2.symm) hc'
  exact ⟨c, hc, ideal_le_of_rel_subset (fun _ _ _ _ => Or.imp_right fun h => h.1.elim) _ _ _ h⟩

variable {k : Type} [CommRing k]
  {Rₖ : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Sl2.Cell m k)}
  (hk : Rₖ = relationsOver k Rung.act Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod R)

/-- **Ladders and the foams between them as webs and foams between webs.** -/
def ladderTranslation : NonzeroTranslation Rung.act Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod Rₖ Row.act
    Gen.reg Gen.dom Gen.cod (relations Z) none (Option.map labelLevel) :=
  (intTranslation hR).overRing hk relationsOver_relations.symm

/-- Combinations of foams between ladders go to the same ones between their webs. -/
theorem diag_ladderTranslation : (ladderTranslation hR hk).diag = ladderCell k :=
  FreeAlgebra.hom_ext <| funext fun l => ((intTranslation hR).diagOver_ι l).trans <|
    (toRing_ladderCell _).trans (congrArg _ (toRing_ι k l))

variable {a b : PresentedBicategory k (Rung.act (m := m)) Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod Rₖ}
  {f g : a ⟶ b} (hb : b.as ≠ none)
include hb

/-- **Foams between ladders are foams between their webs.** -/
theorem bijective_map₂_ladderTranslation :
    Function.Bijective fun η : f ⟶ g => (ladderTranslation hR hk).map₂ η :=
  (intTranslation hR).bijective_overRing_map₂ hk relationsOver_relations.symm
    (bijective_map₂_intTranslation hR) f g hb

/-- The image of a combination of foams between ladders. -/
theorem map₂_ladderTranslation {c : Sl2.Cell m k}
    (hc : c ∈ cells k Rung.act Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod a.as f.1 g.1) :
    ∃ h, (ladderTranslation hR hk).map₂ (cell f g c hc) = cell _ _ (ladderCell k c) h := by
  have e : (ladderTranslation hR hk).unit b.as * (ladderTranslation hR hk).diag c =
      ladderCell k c := by
    rw [NonzeroTranslation.unit_of_ne _ hb, one_mul, diag_ladderTranslation]
  exact ⟨e ▸ (ladderTranslation hR hk).unit_mul_mem hc, cell_congr e⟩

end FoamCat.Sl2.AllWebs
