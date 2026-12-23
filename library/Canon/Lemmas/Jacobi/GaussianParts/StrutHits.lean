import Canon.Lemmas.Jacobi.GaussianParts.Matchings
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Attaching legs to legs and to the ends of struts

Attaching the legs `L` of one graph injectively to the legs `M` of another and to the ends of
struts numbered by `J` pairs some of the legs `L` and `M`: a leg attached to a leg of `M` with
that leg, and two legs attached to the two ends of one strut with each other. The attachments
with one pairing are given by a strut and an end for every pair inside `L` and every leg of `L`
that is left free.

## Main definitions and results

* `Jacobi.GaussianParts.hitPairs`: the pairing of an attachment.
* `Jacobi.GaussianParts.Items`: the pairs inside `L` and the free legs of `L`.
* `Jacobi.GaussianParts.attach`: the attachment given by struts and ends for them.
* `Jacobi.GaussianParts.sum_filter_hitPairs`: the attachments with one pairing.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

variable {L M J : Type} [Fintype L] [DecidableEq L] [DecidableEq M] [DecidableEq J]

/-- The end of a strut opposite to an end, a leg of `M` being its own opposite. -/
def oppositeEnd : M ⊕ J × Bool → M ⊕ J × Bool :=
  Sum.map id fun x => (x.1, !x.2)

omit [DecidableEq M] [DecidableEq J] in
/-- The opposite of the opposite end is the end. -/
theorem oppositeEnd_oppositeEnd (y : M ⊕ J × Bool) : oppositeEnd (oppositeEnd y) = y := by
  rcases y with e | ⟨j, b⟩ <;> simp [oppositeEnd]

variable (φ : L ↪ M ⊕ J × Bool)

/-- The partner of a leg of `L`: the leg of `M` to which it is attached, the leg attached to the
other end of its strut, or itself. -/
def hitPartner (l : L) : L ⊕ M :=
  Sum.elim Sum.inr (fun x =>
    if h : ∃ l', φ l' = Sum.inr (x.1, !x.2) then Sum.inl (φ.invOfMemRange ⟨_, h⟩)
    else Sum.inl l) (φ l)

omit [DecidableEq L] in
/-- A leg attached to a leg is paired with it. -/
theorem hitPartner_of_inl {l : L} {e : M} (h : φ l = Sum.inl e) :
    hitPartner φ l = Sum.inr e := by
  rw [hitPartner, h]
  rfl

omit [DecidableEq L] in
/-- Legs attached to both ends of one strut are paired. -/
theorem hitPartner_of_opposite {l l' : L} {x : J × Bool} (h : φ l = Sum.inr x)
    (h' : φ l' = Sum.inr (x.1, !x.2)) : hitPartner φ l = Sum.inl l' := by
  rw [hitPartner, h, Sum.elim_inr, dif_pos ⟨l', h'⟩]
  congr 1
  refine φ.injective ?_
  rw [Function.Embedding.left_inv_of_invOfMemRange, h']

omit [DecidableEq L] in
/-- A leg attached to a strut whose other end is not hit stays free. -/
theorem hitPartner_of_free {l : L} {x : J × Bool} (h : φ l = Sum.inr x)
    (h' : ∀ l', φ l' ≠ Sum.inr (x.1, !x.2)) : hitPartner φ l = Sum.inl l := by
  rw [hitPartner, h, Sum.elim_inr, dif_neg fun ⟨l', hl'⟩ => h' l' hl']

/-- The pairing of an attachment. -/
def hitPairs : LegPairs (L ⊕ M) :=
  ⟨Sum.elim (hitPartner φ) fun e =>
    if h : ∃ l, φ l = Sum.inl e then Sum.inl (φ.invOfMemRange ⟨_, h⟩) else Sum.inr e, by
    rintro (l | e)
    · rcases hl : φ l with e | x
      · have hex : ∃ l', φ l' = Sum.inl e := ⟨l, hl⟩
        simp only [Sum.elim_inl, hitPartner_of_inl φ hl, Sum.elim_inr, dif_pos hex]
        congr 1
        refine φ.injective ?_
        rw [Function.Embedding.left_inv_of_invOfMemRange, hl]
      · by_cases h : ∃ l', φ l' = Sum.inr (x.1, !x.2)
        · obtain ⟨l', hl'⟩ := h
          rw [Sum.elim_inl, hitPartner_of_opposite φ hl hl', Sum.elim_inl,
            hitPartner_of_opposite φ hl' (by simpa using hl)]
        · have hf := hitPartner_of_free φ hl fun l' hl' => h ⟨l', hl'⟩
          simp only [Sum.elim_inl, hf]
    · by_cases h : ∃ l, φ l = Sum.inl e
      · simp only [Sum.elim_inr, dif_pos h, Sum.elim_inl]
        exact hitPartner_of_inl φ
          (Function.Embedding.left_inv_of_invOfMemRange φ ⟨_, h⟩)
      · simp only [Sum.elim_inr, dif_neg h]⟩

omit [DecidableEq L] in
/-- The pairing of hits sends a first leg to its hit partner. -/
theorem hitPairs_inl (l : L) : (hitPairs φ).1 (Sum.inl l) = hitPartner φ l :=
  rfl

/-- A pairing without a pair inside `M`. -/
def CrossValid (m : LegPairs (L ⊕ M)) : Prop :=
  ∀ e e', m.1 (Sum.inr e) = Sum.inr e' → e' = e

omit [DecidableEq L] in
/-- The pairing of hits pairs no two legs of the second graph. -/
theorem crossValid_hitPairs : CrossValid (hitPairs φ) := fun e e' h => by
  change dite _ _ _ = _ at h
  split_ifs at h
  exact (Sum.inr_injective h).symm

variable (m : LegPairs (L ⊕ M))

/-- The representatives in `L` of the pairs inside `L` and the free legs of `L`. -/
def IsItem (l : L) : Prop :=
  ∃ l', m.1 (Sum.inl l) = Sum.inl l' ∧ Fintype.equivFin L l ≤ Fintype.equivFin L l'

/-- The pairs inside `L` and the free legs of `L`. -/
abbrev Items : Type := {l : L // IsItem m l}

omit [DecidableEq L] [DecidableEq M] in
/-- Of two paired first legs at least one is an item. -/
theorem isItem_or {l l' : L} (h : m.1 (Sum.inl l) = Sum.inl l') : IsItem m l ∨ IsItem m l' := by
  rcases le_total (Fintype.equivFin L l) (Fintype.equivFin L l') with hle | hle
  · exact Or.inl ⟨l', h, hle⟩
  · exact Or.inr ⟨l, by rw [← h, m.2], hle⟩

omit [DecidableEq L] [DecidableEq M] in
/-- Two paired first legs are both items only if equal. -/
theorem eq_of_isItem_of_isItem {l l' : L} (h : m.1 (Sum.inl l) = Sum.inl l') (hl : IsItem m l)
    (hl' : IsItem m l') : l = l' := by
  obtain ⟨a, ha, hle⟩ := hl
  obtain ⟨b, hb, hle'⟩ := hl'
  rw [h] at ha
  obtain rfl := Sum.inl_injective ha
  rw [← h, m.2] at hb
  obtain rfl := Sum.inl_injective hb
  exact (Fintype.equivFin L).injective (le_antisymm hle hle')

open Classical in
/-- The end to which a leg is attached for struts `ι` and ends `o` of the items. -/
def attachEnd (ι : Items m ↪ J) (o : Items m → Bool) (l : L) : M ⊕ J × Bool :=
  if h : IsItem m l then Sum.inr (ι ⟨l, h⟩, o ⟨l, h⟩)
  else match hl : m.1 (Sum.inl l) with
    | Sum.inr e => Sum.inl e
    | Sum.inl l' => Sum.inr (ι ⟨l', (isItem_or m hl).resolve_left h⟩,
        !o ⟨l', (isItem_or m hl).resolve_left h⟩)

variable (ι : Items m ↪ J) (o : Items m → Bool)

omit [DecidableEq L] [DecidableEq M] [DecidableEq J] in
/-- An item goes to its chosen end of its strut. -/
theorem attachEnd_item {l : L} (h : IsItem m l) :
    attachEnd m ι o l = Sum.inr (ι ⟨l, h⟩, o ⟨l, h⟩) :=
  dif_pos h

omit [DecidableEq L] [DecidableEq M] [DecidableEq J] in
/-- A leg paired with a second leg is no item. -/
theorem not_isItem_of_inr {l : L} {e : M} (h : m.1 (Sum.inl l) = Sum.inr e) : ¬ IsItem m l := by
  rintro ⟨a, ha, -⟩
  rw [h] at ha
  exact Sum.inr_ne_inl ha

omit [DecidableEq L] [DecidableEq M] [DecidableEq J] in
/-- A leg paired with a second leg is attached to it. -/
theorem attachEnd_cross {l : L} {e : M} (h : m.1 (Sum.inl l) = Sum.inr e) :
    attachEnd m ι o l = Sum.inl e := by
  rw [attachEnd, dif_neg (not_isItem_of_inr m h)]
  split
  · rename_i e' he'
    rw [h] at he'
    rw [Sum.inr_injective he']
  · rename_i l' hl'
    rw [h] at hl'
    exact absurd hl' Sum.inr_ne_inl

omit [DecidableEq L] [DecidableEq M] [DecidableEq J] in
/-- The partner of an item goes to the other end of its strut. -/
theorem attachEnd_partner {l : L} (h : ¬ IsItem m l) (x : Items m)
    (hx : m.1 (Sum.inl l) = Sum.inl x.1) :
    attachEnd m ι o l = Sum.inr (ι x, !o x) := by
  rw [attachEnd, dif_neg h]
  split
  · rename_i e' he'
    rw [hx] at he'
    exact absurd he' Sum.inl_ne_inr
  · rename_i l' hl'
    rw [hx] at hl'
    obtain rfl := Sum.inl_injective hl'
    rfl

omit [DecidableEq L] [DecidableEq M] [DecidableEq J] in
/-- Every leg is an item, the partner of an item, or paired with a second leg, and is attached
accordingly. -/
theorem attachEnd_cases (l : L) :
    (∃ x : Items m, x.1 = l ∧ attachEnd m ι o l = Sum.inr (ι x, o x)) ∨
      (∃ x : Items m, x.1 ≠ l ∧ m.1 (Sum.inl l) = Sum.inl x.1 ∧
        attachEnd m ι o l = Sum.inr (ι x, !o x)) ∨
      ∃ e, m.1 (Sum.inl l) = Sum.inr e ∧ attachEnd m ι o l = Sum.inl e := by
  by_cases h : IsItem m l
  · exact Or.inl ⟨⟨l, h⟩, rfl, attachEnd_item m ι o h⟩
  rcases hl : m.1 (Sum.inl l) with l' | e
  · refine Or.inr (Or.inl ⟨⟨l', (isItem_or m hl).resolve_left h⟩, ?_, rfl,
      attachEnd_partner m ι o h ⟨l', (isItem_or m hl).resolve_left h⟩ hl⟩)
    intro e
    exact h (e ▸ (isItem_or m hl).resolve_left h)
  · exact Or.inr (Or.inr ⟨e, rfl, attachEnd_cross m ι o hl⟩)

omit [DecidableEq L] [DecidableEq M] [DecidableEq J] in
/-- The ends of an attachment are distinct. -/
theorem attachEnd_injective : Function.Injective (attachEnd m ι o) := by
  intro a b hab
  rcases attachEnd_cases m ι o a with ⟨x, hx, ha⟩ | ⟨x, hx, hxa, ha⟩ | ⟨e, he, ha⟩ <;>
    rcases attachEnd_cases m ι o b with ⟨y, hy, hb⟩ | ⟨y, hy, hyb, hb⟩ | ⟨f, hf, hb⟩ <;>
    rw [ha, hb] at hab <;> simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at hab
  · rw [← hx, ← hy, ι.injective hab.1]
  · obtain rfl := ι.injective hab.1
    simp at hab
  · obtain rfl := ι.injective hab.1
    simp at hab
  · obtain rfl := ι.injective hab.1
    exact Sum.inl_injective (Function.LeftInverse.injective m.2 (hxa.trans hyb.symm))
  · subst hab
    exact Sum.inl_injective (Function.LeftInverse.injective m.2 (he.trans hf.symm))

/-- The attachment given by struts and ends for the items. -/
def attach : L ↪ M ⊕ J × Bool :=
  ⟨attachEnd m ι o, attachEnd_injective m ι o⟩

omit [DecidableEq L] [DecidableEq M] [DecidableEq J] in
/-- An attachment has the ends defined. -/
theorem attach_apply (l : L) : attach m ι o l = attachEnd m ι o l :=
  rfl

/-- The hit pairing of an attachment is the given one. -/
theorem hitPairs_attach (hm : CrossValid m) : hitPairs (attach m ι o) = m := by
  refine Subtype.ext (funext ?_)
  rintro (l | e)
  · rw [hitPairs_inl]
    rcases attachEnd_cases m ι o l with ⟨x, hx, hl⟩ | ⟨x, hne, hx, hl⟩ | ⟨e, he, hl⟩
    · obtain ⟨l', hl', -⟩ := x.2
      rw [← hx] at hl ⊢
      rw [hl']
      by_cases heq : l' = x.1
      · subst heq
        refine hitPartner_of_free _ hl fun a ha => ?_
        rcases attachEnd_cases m ι o a with ⟨y, -, ha'⟩ | ⟨y, hya, hy, ha'⟩ | ⟨f, -, ha'⟩ <;>
          rw [attach_apply, ha'] at ha <;>
          simp only [Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at ha
        · obtain rfl := ι.injective ha.1
          simp at ha
        · obtain rfl := ι.injective ha.1
          refine hya ?_
          exact Sum.inl_injective (hl'.symm.trans (by rw [← hy, m.2]))
      · refine hitPartner_of_opposite _ hl ?_
        rw [attach_apply]
        refine attachEnd_partner m ι o (fun h => heq (eq_of_isItem_of_isItem m hl' x.2 h).symm)
          x ?_
        rw [← hl', m.2]
    · rw [hx]
      refine hitPartner_of_opposite _ hl ?_
      rw [attach_apply, attachEnd_item m ι o x.2, Bool.not_not]
    · rw [he]
      exact hitPartner_of_inl _ hl
  · change dite _ _ _ = _
    split_ifs with h
    · obtain ⟨l, hl⟩ := h
      rw [attach_apply] at hl
      rcases attachEnd_cases m ι o l with ⟨x, -, hl'⟩ | ⟨x, -, -, hl'⟩ | ⟨f, hf, hl'⟩ <;>
        rw [hl'] at hl <;> simp only [Sum.inl.injEq, reduceCtorEq] at hl
      subst hl
      rw [← hf, m.2]
      congr 1
      refine (attach m ι o).injective ?_
      rw [Function.Embedding.left_inv_of_invOfMemRange, attach_apply, hl']
    · rcases he : m.1 (Sum.inr e) with l | e'
      · refine absurd ⟨l, attachEnd_cross m ι o ?_⟩ h
        rw [← he, m.2]
      · rw [hm e e' he]

omit [DecidableEq L] [DecidableEq M] [DecidableEq J] in
/-- An attachment determines the struts and orientations of its items. -/
theorem attach_injective : Function.Injective fun x : (Items m ↪ J) × (Items m → Bool) =>
    attach m x.1 x.2 := by
  intro x y h
  have h' : ∀ i : Items m, x.1 i = y.1 i ∧ x.2 i = y.2 i := fun i => by
    have := congrArg (fun φ : L ↪ M ⊕ J × Bool => φ i.1) h
    simp only [attach_apply, attachEnd_item m _ _ i.2, Sum.inr.injEq, Prod.mk.injEq] at this
    exact this
  exact Prod.ext (DFunLike.ext _ _ fun i => (h' i).1) (funext fun i => (h' i).2)

omit [DecidableEq L] in
/-- Every injection into legs and strut ends is an attachment. -/
theorem exists_attach (φ : L ↪ M ⊕ J × Bool) :
    ∃ (ι : Items (hitPairs φ) ↪ J) (o : Items (hitPairs φ) → Bool),
      attach (hitPairs φ) ι o = φ := by
  have hend : ∀ x : Items (hitPairs φ), ∃ y, φ x.1 = Sum.inr y := fun x => by
    obtain ⟨l', hl', -⟩ := x.2
    rcases hφ : φ x.1 with e | y
    · rw [hitPairs_inl, hitPartner_of_inl φ hφ] at hl'
      exact absurd hl' Sum.inr_ne_inl
    · exact ⟨y, rfl⟩
  choose f hf using hend
  have hinj : Function.Injective fun x => (f x).1 := by
    intro a b hab
    by_cases hb : (f a).2 = (f b).2
    · refine Subtype.ext (φ.injective ?_)
      rw [hf a, hf b, Prod.ext (hab : (f a).1 = (f b).1) hb]
    · have h1 : (hitPairs φ).1 (Sum.inl a.1) = Sum.inl b.1 := by
        rw [hitPairs_inl]
        refine hitPartner_of_opposite φ (hf a) ?_
        rw [hf b]
        exact congrArg Sum.inr (Prod.ext hab.symm (Bool.eq_not.mpr (Ne.symm hb)))
      exact Subtype.ext (eq_of_isItem_of_isItem _ h1 a.2 b.2)
  refine ⟨⟨fun x => (f x).1, hinj⟩, fun x => (f x).2, DFunLike.ext _ _ fun l => ?_⟩
  rw [attach_apply]
  rcases attachEnd_cases (hitPairs φ) ⟨fun x => (f x).1, hinj⟩ (fun x => (f x).2) l with
    ⟨x, hx, hl⟩ | ⟨x, -, hx, hl⟩ | ⟨e, he, hl⟩
  · rw [hl, ← hx, hf x]
    rfl
  · rw [hl]
    rcases hφ : φ l with e | y
    · rw [hitPairs_inl, hitPartner_of_inl φ hφ] at hx
      exact absurd hx Sum.inr_ne_inl
    · by_cases h : ∃ l', φ l' = Sum.inr (y.1, !y.2)
      · obtain ⟨l', hl'⟩ := h
        rw [hitPairs_inl, hitPartner_of_opposite φ hφ hl'] at hx
        obtain rfl := Sum.inl_injective hx
        rw [hf x] at hl'
        have e := Sum.inr_injective hl'
        exact congrArg Sum.inr (by simp [e])
      · rw [hitPairs_inl, hitPartner_of_free φ hφ fun l' hl' => h ⟨l', hl'⟩] at hx
        obtain rfl := Sum.inl_injective hx
        rw [attachEnd_item _ _ _ x.2] at hl
        simp at hl
        exact absurd (congrArg Prod.snd hl) (by simp)
  · rw [hl]
    rcases hφ : φ l with e' | y
    · rw [hitPairs_inl, hitPartner_of_inl φ hφ] at he
      rw [Sum.inr_injective he]
    · rw [hitPairs_inl] at he
      by_cases h : ∃ l', φ l' = Sum.inr (y.1, !y.2)
      · obtain ⟨l', hl'⟩ := h
        rw [hitPartner_of_opposite φ hφ hl'] at he
        exact absurd he Sum.inl_ne_inr
      · rw [hitPartner_of_free φ hφ fun l' hl' => h ⟨l', hl'⟩] at he
        exact absurd he Sum.inl_ne_inr

variable [Fintype M] [Fintype J]

open Classical in
/-- **The attachments with one pairing.** -/
theorem sum_filter_hitPairs {A : Type*} [AddCommMonoid A] [Fintype (Items m)] (hm : CrossValid m)
    (f : (L ↪ M ⊕ J × Bool) → A) :
    ∑ φ ∈ Finset.univ.filter (fun φ : L ↪ M ⊕ J × Bool => hitPairs φ = m), f φ =
      ∑ x : (Items m ↪ J) × (Items m → Bool), f (attach m x.1 x.2) := by
  symm
  refine Finset.sum_bij (fun x _ => attach m x.1 x.2) (fun x _ => ?_)
    (fun x _ y _ h => attach_injective m h) (fun φ hφ => ?_) fun x _ => rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hitPairs_attach m x.1 x.2 hm⟩
  · obtain rfl := (Finset.mem_filter.mp hφ).2
    obtain ⟨ι, o, h⟩ := exists_attach φ
    exact ⟨(ι, o), Finset.mem_univ _, h⟩

omit [DecidableEq M] [DecidableEq J] [Fintype M] in
open Classical in
/-- The number of choices of struts and ends for the items. -/
theorem card_attach [Fintype (Items m)] :
    Fintype.card ((Items m ↪ J) × (Items m → Bool)) =
      (Fintype.card J).descFactorial (Fintype.card (Items m)) *
        2 ^ Fintype.card (Items m) := by
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_bool]

end GaussianParts

end Jacobi

end
