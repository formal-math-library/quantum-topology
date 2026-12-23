/-
Webs without certain pictures, by labellings of the strands.
-/
import Canon.Lemmas.WebCategory.Vanishing

/-!
# Labellings of planar webs

A web is evaluated by labelling its strands, with a weight at every cup, cap and vertex.  When the
weights respect zigzags and the turn of vertices the sum over the labellings is an invariant of
isotopy, and a web in which it does not vanish contains no picture in which it does.

* `FurtherTheory.G2Spider.IsLabelling`: such weights.
* `FurtherTheory.G2Spider.IsLabelling.not_contains`: the criterion.
-/

universe u v

open PresentedBicategory Skein Skein.PlanarWebSignature Skein.StateSum

namespace FurtherTheory.G2Spider

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {Λ : Type v} [DecidableEq Λ]

/-- All coefficients of a list of weighted states vanish. -/
def Vanishes (l : List (K × List Λ)) : Prop :=
  ∀ o ∈ l.map Prod.snd, coeffOf l o = 0

instance [DecidableEq K] (l : List (K × List Λ)) : Decidable (Vanishes l) :=
  inferInstanceAs (Decidable (∀ o ∈ l.map Prod.snd, coeffOf l o = 0))

/-- Weights of the pieces of webs, on strands whose labels are restricted by their colours, that
respect planar isotopy. -/
structure IsLabelling (ok : S.Colour → Λ → Prop) (f : S.Piece → List Λ → List (K × List Λ)) :
    Prop where
  /-- The labels made by a cup are allowed. -/
  cup : ∀ c, ∀ q ∈ f (.cup c) [], List.Forall₂ ok [c, S.dual c] q.2
  /-- A cap leaves no label. -/
  cap : ∀ c a b, ok c a → ok (S.dual c) b → ∀ q ∈ f (.cap c) [a, b], q.2 = []
  /-- The labels made by a vertex are allowed. -/
  vertex : ∀ v, ∀ q ∈ f (.vertex v) [], List.Forall₂ ok (S.legs v) q.2
  /-- A zigzag with the cup on the left is straight. -/
  zigzagLeft : ∀ c a, ok c a → Vanishes (evalTerms f
    [(1, [([], .cup c, [c]), ([c], .cap (S.dual c), [])]), (-1, [])] [a])
  /-- A zigzag with the cup on the right is straight. -/
  zigzagRight : ∀ c a, ok c a → Vanishes (evalTerms f
    [(1, [([c], .cup (S.dual c), []), ([], .cap c, [c])]), (-1, [])] [a])
  /-- A bent vertex is a turned one. -/
  turn : ∀ v, ∀ c ∈ (S.legs v).head?, Vanishes (evalTerms f
    [(1, [([], .cup (S.dual c), []), ([S.dual c], .vertex v, [c]),
        ([], .cap (S.dual c), (S.legs v).tail ++ [c])]), (-1, [([], .vertex (S.turn v), [])])] [])

namespace IsLabelling

variable {ok : S.Colour → Λ → Prop} {f : S.Piece → List Λ → List (K × List Λ)}

/-- The strand model of a labelling. -/
noncomputable def model (h : IsLabelling ok f) :
    StrandModel K Piece.dom (Piece.cod (S := S)) Λ where
  ok := ok
  loc := locOf f
  loc_mem p t ht := by
    have key : ∀ q ∈ f p t, List.Forall₂ ok p.cod q.2 := by
      rcases p with c | c | e
      · obtain rfl := List.forall₂_nil_left_iff.1 ht
        exact h.cup c
      · match t, ht with
        | [a, b], .cons ha (.cons hb .nil) =>
          exact fun q hq => (h.cap c a b ha hb q hq).symm ▸ List.Forall₂.nil
      · obtain rfl := List.forall₂_nil_left_iff.1 ht
        exact h.vertex e
    rw [locOf, toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_mem_supported K _ (key q hq)

/-- The weights respect isotopy. -/
theorem isotopy (h : IsLabelling ok f) {x y : List S.Colour} {ρ : S.Diagram K}
    (hρ : ρ ∈ S.isotopyRelations K x y) {s : List Λ} (hs : s ∈ h.model.states x) :
    stateOp h.model.loc ρ (Finsupp.single s 1) = 0 := by
  obtain ⟨u, w, hm, rfl⟩ := hρ
  cases hm with
  | exchange a p b p' c =>
    refine h.model.stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
      (y := a ++ p.cod ++ b ++ p'.cod ++ c)
      ⟨a, p, b, p', c, ⟨rfl, rfl, by simp [List.append_assoc], rfl, rfl,
        by simp [List.append_assoc], by simp [isDiag_nil_iff]⟩, ⟨rfl, rfl,
        by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc],
        by simp [isDiag_nil_iff]⟩, ?_⟩ hs
    simp [layerProd]
  | zigzagLeft c =>
    obtain ⟨a, t, ha, ht, rfl⟩ := List.forall₂_cons_left_iff.1 hs
    obtain rfl := List.forall₂_nil_left_iff.1 ht
    exact stateOp_eq_zero_of_evalTerms f _ _
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) (h.zigzagLeft c a ha)
  | zigzagRight c =>
    obtain ⟨a, t, ha, ht, rfl⟩ := List.forall₂_cons_left_iff.1 hs
    obtain rfl := List.forall₂_nil_left_iff.1 ht
    exact stateOp_eq_zero_of_evalTerms f _ _
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) (h.zigzagRight c a ha)
  | turn e c t he =>
    obtain rfl := List.forall₂_nil_left_iff.1 hs
    have := h.turn e c (by rw [he]; rfl)
    rw [he] at this
    exact stateOp_eq_zero_of_evalTerms f _ _
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) this

/-- A web whose evaluation does not vanish contains no picture whose evaluation does. -/
theorem not_contains (h : IsLabelling ok f) {s t s' t' : List S.Colour} {d : S.Web s t}
    {w : S.Web s' t'} {σ : List Λ} (hσ : List.Forall₂ ok s σ) (o : List Λ)
    (hd : coeffOf (evalLayers f d.1 σ) o ≠ 0)
    (hw : ∀ τ, List.Forall₂ ok s' τ → Vanishes (evalTerms f [(1, w.1)] τ)) : ¬ Contains d w := by
  refine not_contains_of_stateOp_eq_zero h.model (fun x y ρ hρ _ s hs => h.isotopy hρ hs) hσ
    (fun e => hd ?_) fun τ hτ => stateOp_eq_zero_of_evalTerms f _ _ (by simp [layerProd]) (hw τ hτ)
  rw [← toFinsupp_apply, ← stateOp_prod]
  exact DFunLike.congr_fun e o

end IsLabelling

end FurtherTheory.G2Spider
