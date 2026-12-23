import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Artin automorphisms of a free group

For two generators `x_a`, `x_b` of a free group, the Artin endomorphism `FreeGroup.artinHom a b`
maps `x_a` to `x_a x_b x_a⁻¹` and `x_b` to `x_a`, and fixes the other generators. For `a ≠ b` it
is an automorphism (`FreeGroup.artinEquiv`); the automorphisms of disjoint pairs commute and the
automorphisms of the pairs `a`, `b` and `b`, `c` satisfy the braid relation, so that they define
Artin's action of the braid groups on free groups.

The main result is Larue's lemma `FreeGroup.getLast?_toWord_artinHom`: the Artin automorphism of
`a`, `b` maps the set of the elements whose reduced word ends with `x_a⁻¹` into itself.

## The last letter of a reduced word under an endomorphism

The first part of the file is the tool behind Larue's lemma. An endomorphism `φ` of a free group
acts on words by substitution: every letter is replaced by the reduced word of its image. If the
reduced word of `g` ends with the letter `y` and the reduced word of `φ y` ends with the letter
`z`, then the reduced word of `φ g` ends with `z` unless this final `z` is cancelled against an
occurrence of `z⁻¹` that comes from an earlier letter of `g`, everything in between being trivial
(`FreeGroup.exists_cancel_of_getLast?_toWord_map_ne`).

* `FreeGroup.exists_cancel_of_getLast?_reduce_ne`: a final letter that does not survive reduction
  is cancelled by an earlier occurrence of its inverse.
* `FreeGroup.exists_cancel_of_getLast?_toWord_map_ne`: the same for the image of a reduced word
  under an endomorphism.
* `FreeGroup.avoiding`: the subgroup of the elements whose reduced word does not involve a given
  generator.
* `FreeGroup.getLast?_toWord_map_of_fixed`: an injective endomorphism that fixes the generator
  `a` and maps the other generators into `avoiding a` preserves the property that a reduced word
  ends with `a` (or with `a⁻¹`).
-/

/-- If the concatenation of the lists `f c`, for `c` in `l`, contains an entry `x`, then `x` is
an entry of `f c` for some entry `c` of `l`, and the parts before and after `x` split
accordingly. -/
theorem List.exists_of_flatMap_eq_append_cons {α β : Type*} {f : α → List β} {l : List α}
    {A B : List β} {x : β} (h : l.flatMap f = A ++ x :: B) :
    ∃ l₁ c l₂ p q, l = l₁ ++ c :: l₂ ∧ f c = p ++ x :: q ∧ A = l₁.flatMap f ++ p ∧
      B = q ++ l₂.flatMap f := by
  induction l generalizing A with
  | nil => simp at h
  | cons c l ih =>
    rw [List.flatMap_cons, List.append_eq_append_iff] at h
    rcases h with ⟨a', rfl, h⟩ | ⟨c', hc, h⟩
    · obtain ⟨l₁, d, l₂, p, q, rfl, hd, rfl, rfl⟩ := ih h
      exact ⟨c :: l₁, d, l₂, p, q, rfl, hd, by simp, rfl⟩
    · cases c' with
      | nil =>
        rw [List.nil_append] at h
        rw [List.append_nil] at hc
        obtain ⟨l₁, d, l₂, p, q, rfl, hd, h1, rfl⟩ := ih (A := []) h.symm
        refine ⟨c :: l₁, d, l₂, p, q, rfl, hd, ?_, rfl⟩
        rw [List.flatMap_cons, List.append_assoc, ← h1, List.append_nil, hc]
      | cons y c'' =>
        rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], c, l, A, c'', rfl, hc, rfl, rfl⟩

namespace FreeGroup

variable {α : Type*}

/-- The one-letter word of a negative letter represents the inverse of the generator. -/
theorem mk_singleton_false (c : α) : (mk [(c, false)] : FreeGroup α) = (of c)⁻¹ :=
  rfl

/-- The one-letter word of a positive letter represents the generator. -/
theorem mk_singleton_true (c : α) : (mk [(c, true)] : FreeGroup α) = of c :=
  rfl

/-- A word in which a letter is followed by its inverse is not reduced. -/
theorem not_isReduced_append_cons_not_cons (L₁ L₂ : List (α × Bool)) (a : α) (b : Bool) :
    ¬ IsReduced (L₁ ++ (a, !b) :: (a, b) :: L₂) := by
  intro h
  have h2 : IsReduced [(a, !b), (a, b)] := h.infix ⟨L₁, L₂, by simp⟩
  rw [isReduced_cons_cons] at h2
  simp at h2

/-- A homomorphism between free groups acts on words by substitution: replacing every letter of
a word by the reduced word of its image gives a word for the image. -/
theorem mk_flatMap_toWord {β : Type*} [DecidableEq β] (φ : FreeGroup α →* FreeGroup β)
    (w : List (α × Bool)) :
    mk (w.flatMap fun c => toWord (φ (mk [c]))) = φ (mk w) := by
  induction w with
  | nil => simp [← one_eq_mk]
  | cons c w ih =>
    rw [List.flatMap_cons, ← mul_mk, ih, mk_toWord, ← _root_.map_mul, mul_mk]
    rfl

variable [DecidableEq α]

/-- A reduced word that represents the identity is empty. -/
theorem IsReduced.eq_nil_of_mk_eq_one {L : List (α × Bool)} (hL : IsReduced L) (h : mk L = 1) :
    L = [] := by
  have h1 := reduce.sound (h.trans one_eq_mk)
  rwa [hL.reduce_eq, reduce_nil] at h1

/-- A reduced word is the reduced word of the element that it represents. -/
theorem IsReduced.eq_toWord_of_mk_eq {L : List (α × Bool)} (hL : IsReduced L) {g : FreeGroup α}
    (h : mk L = g) : L = toWord g := by
  rw [← h, toWord_mk, hL.reduce_eq]

/-- If the reduced form of the word `L ++ [a]` does not end with the letter `a`, then this final
letter is cancelled by an earlier occurrence of its inverse, and the word in between represents
the identity. -/
theorem exists_cancel_of_getLast?_reduce_ne {L : List (α × Bool)} {a : α × Bool}
    (h : (reduce (L ++ [a])).getLast? ≠ some a) :
    ∃ L₁ L₂, L = L₁ ++ (a.1, !a.2) :: L₂ ∧ mk L₂ = 1 := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    by_cases h' : (reduce (L ++ [a])).getLast? = some a
    · rw [List.cons_append, reduce.cons] at h
      cases hr : reduce (L ++ [a]) with
      | nil => simp [hr] at h'
      | cons c t =>
        rw [hr] at h h'
        by_cases hbc : b.1 = c.1 ∧ b.2 = !c.2
        · simp only [hbc, and_self, if_true] at h
          cases t with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at h'
            subst h'
            refine ⟨[], L, ?_, ?_⟩
            · obtain ⟨b1, b2⟩ := b
              simp only [List.nil_append, List.cons.injEq, and_true]
              simp only at hbc
              rw [hbc.1, hbc.2]
            · have h1 : mk (L ++ [c]) = mk [c] := by
                rw [← reduce.self, hr]
              have h2 : mk L * mk [c] = mk [c] := by
                rw [mul_mk]
                exact h1
              exact mul_eq_right.mp h2
          | cons d t =>
            rw [List.getLast?_cons_cons] at h'
            exact absurd h' h
        · simp only [hbc, if_false] at h
          rw [List.getLast?_cons_cons] at h
          exact absurd h' h
    · obtain ⟨L₁, L₂, rfl, h2⟩ := ih h'
      exact ⟨b :: L₁, L₂, rfl, h2⟩

/-- Let `φ` be an endomorphism of a free group, let `g` be an element whose reduced word is
`w ++ [y]`, and let `u ++ [z]` be the reduced word of the image of the letter `y`. If the reduced
word of `φ g` does not end with `z`, then this final `z` is cancelled by an occurrence of its
inverse in the image of an earlier letter `c` of `g`: the word `w` splits as `w₁ ++ c :: w₂`,
the reduced word of the image of `c` as `p ++ z⁻¹ :: q`, and `q * φ w₂ * u = 1`. -/
theorem exists_cancel_of_getLast?_toWord_map_ne (φ : FreeGroup α →* FreeGroup α)
    {g : FreeGroup α} {w u : List (α × Bool)} {y z : α × Bool} (hg : toWord g = w ++ [y])
    (hy : toWord (φ (mk [y])) = u ++ [z]) (h : (toWord (φ g)).getLast? ≠ some z) :
    ∃ w₁ c w₂ p q, w = w₁ ++ c :: w₂ ∧ toWord (φ (mk [c])) = p ++ (z.1, !z.2) :: q ∧
      mk q * φ (mk w₂) * mk u = 1 := by
  have hu : IsReduced (u ++ [z]) := hy ▸ isReduced_toWord
  have h1 : φ g = mk ((w.flatMap fun c => toWord (φ (mk [c]))) ++ u ++ [z]) := by
    rw [← mk_toWord (x := g), hg, ← mk_flatMap_toWord, List.flatMap_append,
      List.flatMap_singleton, hy, List.append_assoc]
  rw [h1, toWord_mk] at h
  obtain ⟨L₁, L₂, h2, h3⟩ := exists_cancel_of_getLast?_reduce_ne h
  have key : ∀ a', u = a' ++ (z.1, !z.2) :: L₂ → False := by
    rintro a' rfl
    have h4 : IsReduced L₂ := hu.infix ⟨a' ++ [(z.1, !z.2)], [z], by simp⟩
    obtain rfl := h4.eq_nil_of_mk_eq_one h3
    rw [List.append_assoc] at hu
    exact not_isReduced_append_cons_not_cons a' [] z.1 z.2 hu
  rw [List.append_eq_append_iff] at h2
  rcases h2 with ⟨a', -, h2⟩ | ⟨c', h2, h4⟩
  · exact (key a' h2).elim
  · cases c' with
    | nil => exact (key [] h4.symm).elim
    | cons d c'' =>
      rw [List.cons_append, List.cons.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      obtain ⟨w₁, c, w₂, p, q, rfl, hc, -, rfl⟩ := List.exists_of_flatMap_eq_append_cons h2
      refine ⟨w₁, c, w₂, p, q, rfl, hc, ?_⟩
      rw [← mk_flatMap_toWord, mul_mk, mul_mk]
      exact h3

/-- The subgroup of the elements of a free group whose reduced word does not involve the
generator `a`. -/
def avoiding (a : α) : Subgroup (FreeGroup α) where
  carrier := {h | ∀ l ∈ toWord h, l.1 ≠ a}
  one_mem' := by simp
  mul_mem' := fun {x y} hx hy l hl => by
    rcases List.mem_append.1 ((toWord_mul_sublist x y).subset hl) with h | h
    exacts [hx l h, hy l h]
  inv_mem' := fun {x} hx l hl => by
    rw [toWord_inv, invRev, List.mem_reverse, List.mem_map] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    exact hx l' hl'

/-- An element lies in `avoiding a` when no letter of its reduced word is `a` or `a⁻¹`. -/
theorem mem_avoiding {a : α} {h : FreeGroup α} : h ∈ avoiding a ↔ ∀ l ∈ toWord h, l.1 ≠ a :=
  Iff.rfl

/-- A generator other than `a` lies in `avoiding a`. -/
theorem of_mem_avoiding {a c : α} (h : c ≠ a) : of c ∈ avoiding a := by
  simp [mem_avoiding, h]

/-- The generator `a` does not lie in `avoiding a`. -/
theorem of_notMem_avoiding (a : α) : of a ∉ avoiding a := by
  simp [mem_avoiding]

/-- If a homomorphism maps the generator of a letter into `avoiding a`, then it maps the letter
itself, positive or negative, into `avoiding a`. -/
theorem map_mk_singleton_mem_avoiding {a : α} {φ : FreeGroup α →* FreeGroup α} {c : α × Bool}
    (h : φ (of c.1) ∈ avoiding a) : φ (mk [c]) ∈ avoiding a := by
  obtain ⟨c, _ | _⟩ := c
  · rw [mk_singleton_false, _root_.map_inv]
    exact inv_mem h
  · exact h

/-- An injective endomorphism of a free group that fixes the generator `a` and maps every other
generator into the subgroup of the elements not involving `a` preserves the last letter of the
reduced words that end with `a` or with `a⁻¹`. -/
theorem getLast?_toWord_map_of_fixed {φ : FreeGroup α →* FreeGroup α}
    (hφ : Function.Injective φ) {a : α} (ha : φ (of a) = of a)
    (hne : ∀ c, c ≠ a → φ (of c) ∈ avoiding a) {g : FreeGroup α} {e : Bool}
    (hg : (toWord g).getLast? = some (a, e)) : (toWord (φ g)).getLast? = some (a, e) := by
  by_contra h
  obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.1 hg
  have hfix : ∀ e', φ (mk [(a, e')]) = mk [(a, e')] := by
    rintro (_ | _)
    · rw [mk_singleton_false, _root_.map_inv, ha]
    · exact ha
  have hy : toWord (φ (mk [(a, e)])) = [] ++ [(a, e)] := by
    rw [hfix, toWord_mk]
    rfl
  obtain ⟨w₁, c, w₂, p, q, rfl, hc, h1⟩ := exists_cancel_of_getLast?_toWord_map_ne φ hw hy h
  have hred : IsReduced (w₁ ++ c :: w₂ ++ [(a, e)]) := hw ▸ isReduced_toWord
  by_cases hca : c.1 = a
  · obtain ⟨c, e'⟩ := c
    obtain rfl : c = a := hca
    rw [hfix, toWord_mk] at hc
    have hc' : [(c, e')] = p ++ (c, !e) :: q := hc
    simp only [List.cons_eq_append_iff, List.cons.injEq, Prod.mk.injEq, true_and,
      List.nil_eq, List.append_eq_nil_iff, reduceCtorEq, and_false, exists_false, or_false] at hc'
    obtain ⟨rfl, rfl, rfl⟩ := hc'
    have h2 : φ (mk w₂) = 1 := by simpa [← one_eq_mk] using h1
    have h3 : mk w₂ = 1 := hφ (h2.trans (_root_.map_one φ).symm)
    have h4 : IsReduced w₂ := hred.infix ⟨w₁ ++ [(c, !e)], [(c, e)], by simp⟩
    obtain rfl := h4.eq_nil_of_mk_eq_one h3
    rw [List.append_assoc] at hred
    exact not_isReduced_append_cons_not_cons w₁ [] c e hred
  · have h2 := map_mk_singleton_mem_avoiding (c := c) (hne c.1 hca)
    rw [mem_avoiding, hc] at h2
    exact h2 (a, !e) (by simp) rfl

end FreeGroup

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

section Defs

variable (a b : α)

/-- The images of the generators under the Artin endomorphism attached to `a` and `b`:
`x_a ↦ x_a x_b x_a⁻¹`, `x_b ↦ x_a`, and the other generators are fixed. -/
def artinFun (c : α) : FreeGroup α :=
  if c = a then of a * of b * (of a)⁻¹ else if c = b then of a else of c

/-- The images of the generators under the inverse of the Artin endomorphism attached to `a`
and `b`: `x_a ↦ x_b`, `x_b ↦ x_b⁻¹ x_a x_b`, and the other generators are fixed. -/
def artinInvFun (c : α) : FreeGroup α :=
  if c = a then of b else if c = b then (of b)⁻¹ * of a * of b else of c

/-- The Artin endomorphism `x_a ↦ x_a x_b x_a⁻¹`, `x_b ↦ x_a` of a free group. -/
def artinHom : FreeGroup α →* FreeGroup α :=
  lift (artinFun a b)

/-- The endomorphism `x_a ↦ x_b`, `x_b ↦ x_b⁻¹ x_a x_b` of a free group, which is inverse to the
Artin endomorphism when `a ≠ b`. -/
def artinInvHom : FreeGroup α →* FreeGroup α :=
  lift (artinInvFun a b)

end Defs

variable {a b : α}

/-- The Artin endomorphism of `a`, `b` maps `x_a` to `x_a x_b x_a⁻¹`. -/
@[simp]
theorem artinHom_of_left : artinHom a b (of a) = of a * of b * (of a)⁻¹ := by
  simp [artinHom, artinFun]

/-- The Artin endomorphism of `a`, `b` maps `x_b` to `x_a`. -/
@[simp]
theorem artinHom_of_right (hab : a ≠ b) : artinHom a b (of b) = of a := by
  simp [artinHom, artinFun, hab.symm]

/-- The Artin endomorphism of `a`, `b` fixes the generators other than `x_a` and `x_b`. -/
@[simp]
theorem artinHom_of_ne {c : α} (hca : c ≠ a) (hcb : c ≠ b) : artinHom a b (of c) = of c := by
  simp [artinHom, artinFun, hca, hcb]

/-- The inverse Artin endomorphism of `a`, `b` maps `x_a` to `x_b`. -/
@[simp]
theorem artinInvHom_of_left : artinInvHom a b (of a) = of b := by
  simp [artinInvHom, artinInvFun]

/-- The inverse Artin endomorphism of `a`, `b` maps `x_b` to `x_b⁻¹ x_a x_b`. -/
@[simp]
theorem artinInvHom_of_right (hab : a ≠ b) :
    artinInvHom a b (of b) = (of b)⁻¹ * of a * of b := by
  simp [artinInvHom, artinInvFun, hab.symm]

/-- The inverse Artin endomorphism of `a`, `b` fixes the generators other than `x_a`, `x_b`. -/
@[simp]
theorem artinInvHom_of_ne {c : α} (hca : c ≠ a) (hcb : c ≠ b) :
    artinInvHom a b (of c) = of c := by
  simp [artinInvHom, artinInvFun, hca, hcb]

/-- For `a ≠ b` the endomorphism `artinInvHom a b` is a left inverse of `artinHom a b`. -/
theorem artinInvHom_comp_artinHom (hab : a ≠ b) :
    (artinInvHom a b).comp (artinHom a b) = MonoidHom.id _ := by
  refine ext_hom _ _ fun c => ?_
  by_cases hca : c = a
  · subst hca
    simp [hab, mul_assoc]
  · by_cases hcb : c = b
    · subst hcb
      simp [hab]
    · simp [hca, hcb]

/-- For `a ≠ b` the endomorphism `artinInvHom a b` is a right inverse of `artinHom a b`. -/
theorem artinHom_comp_artinInvHom (hab : a ≠ b) :
    (artinHom a b).comp (artinInvHom a b) = MonoidHom.id _ := by
  refine ext_hom _ _ fun c => ?_
  by_cases hca : c = a
  · subst hca
    simp [hab]
  · by_cases hcb : c = b
    · subst hcb
      simp [hab, mul_assoc]
    · simp [hca, hcb]

/-- For `a ≠ b` the Artin endomorphism of `a`, `b` is injective. -/
theorem artinHom_injective (hab : a ≠ b) : Function.Injective (artinHom a b) :=
  Function.LeftInverse.injective (g := artinInvHom a b)
    fun g => DFunLike.congr_fun (artinInvHom_comp_artinHom hab) g

/-- For `a ≠ b` the inverse Artin endomorphism of `a`, `b` is injective. -/
theorem artinInvHom_injective (hab : a ≠ b) : Function.Injective (artinInvHom a b) :=
  Function.LeftInverse.injective (g := artinHom a b)
    fun g => DFunLike.congr_fun (artinHom_comp_artinInvHom hab) g

/-- The Artin automorphism `x_a ↦ x_a x_b x_a⁻¹`, `x_b ↦ x_a` of a free group, for two distinct
generators. -/
def artinEquiv (a b : α) (hab : a ≠ b) : FreeGroup α ≃* FreeGroup α :=
  MonoidHom.toMulEquiv (artinHom a b) (artinInvHom a b) (artinInvHom_comp_artinHom hab)
    (artinHom_comp_artinInvHom hab)

/-- The Artin automorphism is the Artin endomorphism. -/
@[simp]
theorem artinEquiv_apply (hab : a ≠ b) (g : FreeGroup α) :
    artinEquiv a b hab g = artinHom a b g :=
  rfl

/-- The inverse of the Artin automorphism is the inverse Artin endomorphism. -/
@[simp]
theorem artinEquiv_symm_apply (hab : a ≠ b) (g : FreeGroup α) :
    (artinEquiv a b hab).symm g = artinInvHom a b g :=
  rfl

/-- Artin endomorphisms attached to disjoint pairs of generators commute. -/
theorem artinHom_comm {c d : α} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    (artinHom a b).comp (artinHom c d) = (artinHom c d).comp (artinHom a b) := by
  have hba := hab.symm
  have hdc := hcd.symm
  have hca := hac.symm
  have hda := had.symm
  have hcb := hbc.symm
  have hdb := hbd.symm
  refine ext_hom _ _ fun x => ?_
  by_cases hxa : x = a
  · subst hxa
    simp [*]
  by_cases hxb : x = b
  · subst hxb
    simp [*]
  by_cases hxc : x = c
  · subst hxc
    simp [*]
  by_cases hxd : x = d
  · subst hxd
    simp [*]
  simp [*]

/-- The braid relation between the Artin endomorphisms attached to `a`, `b` and to `b`, `c`. -/
theorem artinHom_braid {c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (artinHom a b).comp ((artinHom b c).comp (artinHom a b)) =
      (artinHom b c).comp ((artinHom a b).comp (artinHom b c)) := by
  have hba := hab.symm
  have hcb := hbc.symm
  have hca := hac.symm
  refine ext_hom _ _ fun x => ?_
  by_cases hxa : x = a
  · subst hxa
    simp [*, mul_assoc]
  by_cases hxb : x = b
  · subst hxb
    simp [*, mul_assoc]
  by_cases hxc : x = c
  · subst hxc
    simp [*]
  simp [*]

/-- The Artin endomorphism of `a`, `b` maps the generators other than `x_a`, `x_b` and a third
generator `x_i` into the subgroup of the elements that do not involve `x_i`. -/
theorem artinHom_of_mem_avoiding {i c : α} (hia : i ≠ a) (hib : i ≠ b) (hc : c ≠ i) :
    artinHom a b (of c) ∈ avoiding i := by
  have hai := of_mem_avoiding hia.symm
  have hbi := of_mem_avoiding hib.symm
  by_cases hca : c = a
  · subst hca
    rw [artinHom_of_left]
    exact mul_mem (mul_mem hai hbi) (inv_mem hai)
  · by_cases hcb : c = b
    · subst hcb
      simp only [artinHom, lift_apply_of, artinFun, if_neg hca, if_true]
      exact hai
    · rw [artinHom_of_ne hca hcb]
      exact of_mem_avoiding hc

/-- The inverse Artin endomorphism of `a`, `b` maps the generators other than `x_a`, `x_b` and a
third generator `x_i` into the subgroup of the elements that do not involve `x_i`. -/
theorem artinInvHom_of_mem_avoiding {i c : α} (hia : i ≠ a) (hib : i ≠ b) (hc : c ≠ i) :
    artinInvHom a b (of c) ∈ avoiding i := by
  have hai := of_mem_avoiding hia.symm
  have hbi := of_mem_avoiding hib.symm
  by_cases hca : c = a
  · subst hca
    rw [artinInvHom_of_left]
    exact hbi
  · by_cases hcb : c = b
    · subst hcb
      simp only [artinInvHom, lift_apply_of, artinInvFun, if_neg hca, if_true]
      exact mul_mem (mul_mem (inv_mem hbi) hai) hbi
    · rw [artinInvHom_of_ne hca hcb]
      exact of_mem_avoiding hc

/-- The Artin automorphism of `a`, `b` preserves the last letter of the reduced words that end
with a third generator `x_i` or its inverse. -/
theorem getLast?_toWord_artinHom_of_ne {i : α} (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b)
    {g : FreeGroup α} {e : Bool} (hg : (toWord g).getLast? = some (i, e)) :
    (toWord (artinHom a b g)).getLast? = some (i, e) :=
  getLast?_toWord_map_of_fixed (artinHom_injective hab) (artinHom_of_ne hia hib)
    (fun _ hc => artinHom_of_mem_avoiding hia hib hc) hg

/-- The inverse of the Artin automorphism of `a`, `b` preserves the last letter of the reduced
words that end with a third generator `x_i` or its inverse. -/
theorem getLast?_toWord_artinInvHom_of_ne {i : α} (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b)
    {g : FreeGroup α} {e : Bool} (hg : (toWord g).getLast? = some (i, e)) :
    (toWord (artinInvHom a b g)).getLast? = some (i, e) :=
  getLast?_toWord_map_of_fixed (artinInvHom_injective hab) (artinInvHom_of_ne hia hib)
    (fun _ hc => artinInvHom_of_mem_avoiding hia hib hc) hg

/-- The reduced word of `x_a x_b x_a⁻¹`, the image of `x_a` under the Artin automorphism. -/
theorem toWord_artinHom_of_left (hab : a ≠ b) :
    toWord (artinHom a b (of a)) = [(a, true), (b, true), (a, false)] := by
  rw [artinHom_of_left]
  simp [toWord_mul, toWord_inv, invRev, reduce.cons, hab, hab.symm]

/-- In a group, `x * y * z = 1` gives `y = x⁻¹ * z⁻¹`. -/
theorem eq_inv_mul_inv_of_mul_mul_eq_one {G : Type*} [Group G] {x y z : G}
    (h : x * y * z = 1) : y = x⁻¹ * z⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact h)

/-- **Larue's lemma.** The Artin automorphism `x_a ↦ x_a x_b x_a⁻¹`, `x_b ↦ x_a` maps the set of
the elements whose reduced word ends with `x_a⁻¹` into itself. -/
theorem getLast?_toWord_artinHom (hab : a ≠ b) {g : FreeGroup α}
    (hg : (toWord g).getLast? = some (a, false)) :
    (toWord (artinHom a b g)).getLast? = some (a, false) := by
  by_contra h
  obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.1 hg
  have hy : toWord (artinHom a b (mk [(a, false)])) =
      [(a, true), (b, false)] ++ [(a, false)] := by
    rw [mk_singleton_false, _root_.map_inv, artinHom_of_left]
    simp [toWord_mul, toWord_inv, invRev, reduce.cons, hab, hab.symm]
  obtain ⟨w₁, c, w₂, p, q, rfl, hc, h1⟩ := exists_cancel_of_getLast?_toWord_map_ne _ hw hy h
  replace hc : toWord (artinHom a b (mk [c])) = p ++ (a, true) :: q := hc
  have hred : IsReduced (w₁ ++ c :: w₂ ++ [(a, false)]) := hw ▸ isReduced_toWord
  have hw₂ : IsReduced w₂ := hred.infix ⟨w₁ ++ [c], [(a, false)], by simp⟩
  have h2 := eq_inv_mul_inv_of_mul_mul_eq_one h1
  have hu : (mk [(a, true), (b, false)] : FreeGroup α)⁻¹ = of b * (of a)⁻¹ := rfl
  rw [hu] at h2
  obtain ⟨k, e⟩ := c
  by_cases hka : k = a
  · subst hka
    cases e
    · rw [mk_singleton_false, _root_.map_inv, artinHom_of_left] at hc
      have hc' : [(k, true), (b, false), (k, false)] = p ++ (k, true) :: q := by
        rw [← hc]
        simp [toWord_mul, toWord_inv, invRev, reduce.cons, hab, hab.symm]
      simp only [List.cons_eq_append_iff, List.cons.injEq, Prod.mk.injEq, true_and, hab,
        false_and, and_false, exists_false, or_false, reduceCtorEq,
        List.nil_eq, List.append_eq_nil_iff] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      have hq : (mk [(b, false), (k, false)] : FreeGroup α)⁻¹ = of k * of b := rfl
      rw [hq] at h2
      have h3 : mk w₂ = of k * of k := by
        apply artinHom_injective hab
        rw [h2]
        simp [mul_assoc]
      have h4 := hw₂.eq_toWord_of_mk_eq h3
      rw [toWord_mul, toWord_of] at h4
      subst h4
      exact not_isReduced_append_cons_not_cons w₁ [(k, true), (k, false)] k true
        (by simpa [reduce.cons] using hred)
    · rw [mk_singleton_true, toWord_artinHom_of_left hab] at hc
      simp only [List.cons_eq_append_iff, List.cons.injEq, Prod.mk.injEq, true_and, hab,
        false_and, and_false, exists_false, or_false, reduceCtorEq,
        List.nil_eq, List.append_eq_nil_iff] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hq : (mk [(b, true), (k, false)] : FreeGroup α)⁻¹ = of k * (of b)⁻¹ := rfl
      rw [hq] at h2
      have h3 : mk w₂ = 1 := by
        apply artinHom_injective hab
        rw [h2]
        simp [mul_assoc]
      obtain rfl := hw₂.eq_nil_of_mk_eq_one h3
      exact not_isReduced_append_cons_not_cons w₁ [] k false (by simpa using hred)
  · by_cases hkb : k = b
    · subst hkb
      cases e
      · rw [mk_singleton_false, _root_.map_inv, artinHom_of_right hab] at hc
        simp [toWord_inv, invRev, List.cons_eq_append_iff] at hc
      · rw [mk_singleton_true, artinHom_of_right hab, toWord_of] at hc
        simp only [List.cons_eq_append_iff, List.cons.injEq, true_and,
          and_false, exists_false, or_false, reduceCtorEq,
          List.nil_eq, List.append_eq_nil_iff] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have hq : (mk [] : FreeGroup α)⁻¹ = 1 := rfl
        rw [hq] at h2
        have h3 : mk w₂ = (of k)⁻¹ * of a := by
          apply artinHom_injective hab
          rw [h2]
          simp [hab, mul_assoc]
        have h4 := hw₂.eq_toWord_of_mk_eq h3
        rw [toWord_mul, toWord_inv, toWord_of, toWord_of] at h4
        subst h4
        exact not_isReduced_append_cons_not_cons w₁ [(a, true), (a, false)] k false
          (by simpa [invRev, reduce.cons, hka] using hred)
    · cases e
      · rw [mk_singleton_false, _root_.map_inv, artinHom_of_ne hka hkb] at hc
        simp [toWord_inv, invRev, List.cons_eq_append_iff] at hc
      · rw [mk_singleton_true, artinHom_of_ne hka hkb, toWord_of] at hc
        simp only [List.cons_eq_append_iff, List.cons.injEq, Prod.mk.injEq, and_true,
          List.nil_eq, List.append_eq_nil_iff, reduceCtorEq, and_false, exists_false,
          or_false] at hc
        exact hka hc.2.1.symm

end FreeGroup
