/-
The circles of a web of thickness at most two, and its colourings by two pigments.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb
import Mathlib.Logic.Relation

/-!
# Circles of a web

The segments of thickness one of a web coloured by two pigments form circles.  Exchanging the
pigments on some of the circles turns colourings into colourings, and all of them arise in this way
from one.

## Main definitions

* `FoamCat.KhRTwo.IsCircleMap`: a map that sends every segment of thickness one to its circle.
* `FoamCat.KhRTwo.exchange`: the pigments exchanged on some circles.

## Main results

* `FoamCat.KhRTwo.IsCircleMap.isColouring_exchange`, `FoamCat.KhRTwo.IsCircleMap.exists_exchange`,
  `FoamCat.KhRTwo.IsCircleMap.exchange_injective`.
-/

open GlFoam GlFoam.PlaneWeb

namespace FoamCat.KhRTwo

variable {Γ : PlaneWeb} {C : Type*}

/-- Two segments of thickness one share an end. -/
def Touches (e f : {e : Fin Γ.numEdges // Γ.thickness e = 1}) : Prop :=
  ∃ p, e.1 ∈ Γ.segmentsThrough p ∧ f.1 ∈ Γ.segmentsThrough p

/-- The map sends every segment of thickness one to its circle: the circles are the components of
the union of these segments. -/
structure IsCircleMap (c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C) : Prop where
  /-- Every circle has a segment. -/
  surjective : Function.Surjective c
  /-- Circles are components. -/
  eq_iff : ∀ e f, c e = c f ↔ Relation.EqvGen Touches e f

/-- **At a vertex** two segments of thickness one with complementary pigments meet a third. -/
theorem eq_compl_of_split {γ : Fin Γ.numEdges → Finset (Fin 2)} (hγ : Γ.IsColouring γ)
    {p : ℝ × ℝ} {a b c : Fin Γ.numEdges} (hA : Γ.segmentsThrough p = {a, b, c}) (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (hth : Γ.thickness a = Γ.thickness b + Γ.thickness c) :
    Γ.thickness b = 1 ∧ Γ.thickness c = 1 ∧ γ c = (γ b)ᶜ := by
  obtain ⟨a', b', c', hA', -, hbc', -, hor, hth'⟩ :=
    exists_split (hA ▸ Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
  have hle : ∀ e, Γ.thickness e ≤ 2 := fun e =>
    (hγ.1 e).symm.trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 2))
  have hb := Γ.thickness_pos b
  have hc := Γ.thickness_pos c
  have hb' := Γ.thickness_pos b'
  have hc' := Γ.thickness_pos c'
  have ha := hle a
  have ha' := hle a'
  refine ⟨by omega, by omega, ?_⟩
  have hm : ∀ e ∈ ({a, b, c} : Finset _), e = a' ∨ e = b' ∨ e = c' := fun e he => by
    simpa [hA'] using hA.ge he
  have k : γ c' = (γ b')ᶜ := by
    have main : ∀ s t : Finset (Fin 2), s.card = 1 → t.card = 1 → Disjoint s t → t = sᶜ := by
      decide
    exact main _ _ ((hγ.1 b').trans (by omega)) ((hγ.1 c').trans (by omega))
      (Finset.disjoint_left.2 fun i hb hc => (hγ.mem_thick_iff hA' hbc' hor i).2 ⟨hb, hc⟩)
  rcases hm b (by simp) with h | h | h <;> rcases hm c (by simp) with h' | h' | h' <;>
    rw [h] at hb hth hbc ⊢ <;> rw [h'] at hc hth hbc ⊢ <;> first
      | omega
      | exact absurd rfl hbc
      | exact k
      | rw [k, compl_compl]

/-- **Segments that share an end are exchanged together.** -/
theorem Touches.eq_iff {e f : {e : Fin Γ.numEdges // Γ.thickness e = 1}} (h : Touches e f)
    {γ γ' : Fin Γ.numEdges → Finset (Fin 2)} (hγ : Γ.IsColouring γ) (hγ' : Γ.IsColouring γ') :
    γ e = γ' e ↔ γ f = γ' f := by
  obtain ⟨p, he, hf⟩ := h
  rcases card_segmentsThrough he with hc | hc
  · rw [hγ.eq_of_card_two he hc _ hf, hγ'.eq_of_card_two he hc _ hf]
  · obtain ⟨a, b, c, hA, hab, hbc, hac, -, hth⟩ := exists_split hc
    obtain ⟨hb, hc, h⟩ := eq_compl_of_split hγ hA hab hbc hac hth
    have h' := (eq_compl_of_split hγ' hA hab hbc hac hth).2.2
    have m : γ b = γ' b ↔ γ c = γ' c := by rw [h, h', compl_inj_iff]
    have h₁ := e.2
    have h₂ := f.2
    rw [hA] at he hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
    rcases he with he | he | he <;> rcases hf with hf | hf | hf <;> rw [he] at h₁ ⊢ <;>
      rw [hf] at h₂ ⊢ <;> first | omega | exact m | exact m.symm

variable [DecidableEq C]

/-- The pigments exchanged on the circles in `T`. -/
def exchange (c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C)
    (γ : Fin Γ.numEdges → Finset (Fin 2)) (T : Finset C) (e : Fin Γ.numEdges) :
    Finset (Fin 2) :=
  if h : Γ.thickness e = 1 then if c ⟨e, h⟩ ∈ T then (γ e)ᶜ else γ e else γ e

namespace IsCircleMap

variable {c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C}
  {γ : Fin Γ.numEdges → Finset (Fin 2)}

omit [DecidableEq C] in
/-- Segments that share an end are of one circle. -/
theorem eq_of_touches (hc : IsCircleMap c) {e f : {e : Fin Γ.numEdges // Γ.thickness e = 1}}
    (h : Touches e f) : c e = c f :=
  (hc.eq_iff e f).2 (.rel _ _ h)

omit [DecidableEq C] in
/-- Two colourings agree along a circle or nowhere on it. -/
theorem eq_iff_eq (hc : IsCircleMap c) {e f : {e : Fin Γ.numEdges // Γ.thickness e = 1}}
    (h : c e = c f) {γ' : Fin Γ.numEdges → Finset (Fin 2)} (hγ : Γ.IsColouring γ)
    (hγ' : Γ.IsColouring γ') : γ e = γ' e ↔ γ f = γ' f := by
  have h' := (hc.eq_iff e f).1 h
  clear h
  induction h' with
  | rel e f h => exact h.eq_iff hγ hγ'
  | refl e => rfl
  | symm e f _ ih => exact ih.symm
  | trans e f g _ _ ih ih' => exact ih.trans ih'

/-- **Exchanged colourings are colourings.** -/
theorem isColouring_exchange (hc : IsCircleMap c) (hγ : Γ.IsColouring γ) (T : Finset C) :
    Γ.IsColouring (exchange c γ T) := by
  refine isColouring_of_local (fun e => ?_) (fun p hp e he e' he' => ?_)
    fun p a b d hA hab hbd had hth => ?_
  · unfold exchange
    split_ifs with h
    · rw [Finset.card_compl, hγ.1, h, Fintype.card_fin]
    · exact hγ.1 e
    · exact hγ.1 e
  · have h := hγ.eq_of_card_two he hp e' he'
    have ht : Γ.thickness e' = Γ.thickness e := by rw [← hγ.1, h, hγ.1]
    unfold exchange
    by_cases h₁ : Γ.thickness e = 1
    · rw [dif_pos h₁, dif_pos (ht.trans h₁), h,
        hc.eq_of_touches (e := ⟨e, h₁⟩) (f := ⟨e', ht.trans h₁⟩) ⟨p, he, he'⟩]
    · rw [dif_neg h₁, dif_neg fun h' => h₁ (ht.symm.trans h'), h]
  · obtain ⟨hb, hd, h⟩ := eq_compl_of_split hγ hA hab hbd had hth
    have ha : γ a = Finset.univ := (Finset.card_eq_iff_eq_univ _).1 <| by
      rw [hγ.1, hth, hb, hd, Fintype.card_fin]
    unfold exchange
    rw [dif_neg (by omega), dif_pos hb, dif_pos hd, ha, h, hc.eq_of_touches (e := ⟨b, hb⟩)
      (f := ⟨d, hd⟩) ⟨p, by simp [hA], by simp [hA]⟩]
    split_ifs
    · rw [compl_compl, Finset.union_comm, Finset.union_compl]
    · rw [Finset.union_compl]

/-- **Every colouring arises from one by exchanges.** -/
theorem exists_exchange [Fintype C] (hc : IsCircleMap c) (hγ : Γ.IsColouring γ)
    {γ' : Fin Γ.numEdges → Finset (Fin 2)} (hγ' : Γ.IsColouring γ') :
    ∃ T, exchange c γ T = γ' := by
  classical
  refine ⟨Finset.univ.filter fun x => ∃ e, c e = x ∧ γ e ≠ γ' e, funext fun e => ?_⟩
  unfold exchange
  split_ifs with h h'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h'
    obtain ⟨f, hf, hne⟩ := h'
    have hne' : γ e ≠ γ' e := fun h' => hne ((hc.eq_iff_eq hf hγ hγ').2 h')
    have main : ∀ s t : Finset (Fin 2), s.card = 1 → t.card = 1 → s ≠ t → sᶜ = t := by decide
    exact main _ _ ((hγ.1 e).trans h) ((hγ'.1 e).trans h) hne'
  · by_contra hne
    exact h' (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e, h⟩, rfl, hne⟩)
  · have ht := hγ.1 e
    have ht' := hγ'.1 e
    have main : ∀ s t : Finset (Fin 2), s.card = t.card → s.card ≠ 1 → 0 < s.card → s = t := by
      decide
    exact main _ _ (ht.trans ht'.symm) (ht.trans_ne h) (ht.symm ▸ Γ.thickness_pos e)

/-- Different exchanges give different colourings. -/
theorem exchange_injective (hc : IsCircleMap c) : Function.Injective (exchange c γ) := by
  intro T T' h
  ext x
  obtain ⟨e, rfl⟩ := hc.surjective x
  have he := congr_fun h e.1
  have main : ∀ s : Finset (Fin 2), s ≠ sᶜ := by decide
  simp only [exchange, dif_pos e.2] at he
  by_cases h₁ : c e ∈ T <;> by_cases h₂ : c e ∈ T' <;> simp only [h₁, h₂, if_true, if_false] at he ⊢
  · exact absurd he.symm (main _)
  · exact absurd he (main _)

end IsCircleMap

end FoamCat.KhRTwo
