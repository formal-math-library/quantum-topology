import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Lemmas.Links3.Coxeter.Parabolic

/-!
# The braid relations on the cosets of a parabolic subgroup

A simple reflection `s` moves the shortest element `w` of a coset of `W_T` to the shortest element
of another coset, or it fixes the coset, and then `s w = w t` for one `t ∈ T`. Let a family of
permutations of the pairs (shortest element, element of a group) follow this rule, multiplying by a
value `f t` in the second case. If `f` satisfies the braid relations of `T`, the permutations
satisfy the braid relations.

* `Published3.Coxeter.eq_of_inv_mul_mem`: a coset has one shortest element.
* `Published3.Coxeter.prod_map_braidWord_eq`: the braid relations.
-/

namespace Published3.Coxeter

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {T : Set B}

/-- Two elements without right descents in `T` that lie in the same coset of `W_T` are equal. -/
theorem eq_of_inv_mul_mem {v w : W} (hv : ∀ t ∈ T, ¬cs.IsRightDescent v t)
    (hw : ∀ t ∈ T, ¬cs.IsRightDescent w t) (h : v⁻¹ * w ∈ cs.parabolicSubgroup T) : v = w := by
  have h1 := length_mul_of_mem_parabolicSubgroup cs hv h
  have h2 := length_mul_of_mem_parabolicSubgroup cs hw (inv_mem h)
  rw [mul_inv_cancel_left] at h1
  rw [mul_inv_rev, inv_inv, mul_inv_cancel_left, ← cs.length_inv (w⁻¹ * v), mul_inv_rev,
    inv_inv] at h2
  exact inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 (by omega))

variable {G : Type*} [Group G] {f : T → G}
  {p : B → Equiv.Perm ({w : W | ∀ t ∈ T, ¬cs.IsRightDescent w t} × G)}

/-- The value of a word on a pair: the word and the representative determine a word in `T`, whose
right inversions are, up to conjugation, right inversions of the given word. -/
theorem exists_labels (h1 : ∀ (s : B) (w w' : {w : W | ∀ t ∈ T, ¬cs.IsRightDescent w t}) (a : G),
      cs.simple s * w.1 = w'.1 → p s (w, a) = (w', a))
    (h2 : ∀ (s : B) (w : {w : W | ∀ t ∈ T, ¬cs.IsRightDescent w t}) (t : T) (a : G),
      cs.simple s * w.1 = w.1 * cs.simple t → p s (w, a) = (w, f t * a))
    (w : {w : W | ∀ t ∈ T, ¬cs.IsRightDescent w t}) (a : G) (ω : List B) :
    ∃ (L : List T) (w' : {w : W | ∀ t ∈ T, ¬cs.IsRightDescent w t}),
      (ω.map p).prod (w, a) = (w', (L.map f).prod * a) ∧
        cs.wordProd ω * w.1 = w'.1 * cs.wordProd (L.map Subtype.val) ∧
          ((cs.rightInvSeq (L.map Subtype.val)).map fun r => w.1 * r * w.1⁻¹).Sublist
            (cs.rightInvSeq ω) := by
  induction ω with
  | nil => exact ⟨[], w, by simp, by simp, by simp⟩
  | cons s ω ih =>
    obtain ⟨L, w', hp, hw, hr⟩ := ih
    by_cases hd : ∃ t ∈ T, cs.IsRightDescent (cs.simple s * w'.1) t
    · obtain ⟨t, ht, hd⟩ := hd
      have he := simple_mul_eq_mul_simple_of_isRightDescent cs w'.2 ht hd
      refine ⟨⟨t, ht⟩ :: L, w', ?_, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hp, h2 s w' ⟨t, ht⟩ _ he,
          List.map_cons, List.prod_cons, mul_assoc]
      · rw [wordProd_cons, mul_assoc, hw, ← mul_assoc, he, List.map_cons, wordProd_cons, mul_assoc]
      · rw [List.map_cons, rightInvSeq, rightInvSeq, List.map_cons]
        have h3 : w.1 * ((cs.wordProd (L.map Subtype.val))⁻¹ * cs.simple t *
            cs.wordProd (L.map Subtype.val)) * w.1⁻¹ =
              (cs.wordProd ω)⁻¹ * cs.simple s * cs.wordProd ω := by
          have h4 : cs.wordProd (L.map Subtype.val) * w.1⁻¹ = w'.1⁻¹ * cs.wordProd ω := by
            rw [mul_inv_eq_iff_eq_mul, mul_assoc, hw, inv_mul_cancel_left]
          have h5 : w.1 * (cs.wordProd (L.map Subtype.val))⁻¹ = (cs.wordProd ω)⁻¹ * w'.1 := by
            rw [← inv_inj, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, h4]
          calc _ = w.1 * (cs.wordProd (L.map Subtype.val))⁻¹ * cs.simple t *
                (cs.wordProd (L.map Subtype.val) * w.1⁻¹) := by group
            _ = (cs.wordProd ω)⁻¹ * (w'.1 * cs.simple t) * w'.1⁻¹ * cs.wordProd ω := by
              rw [h4, h5]
              group
            _ = _ := by
              rw [← he]
              group
        rw [h3]
        exact hr.cons_cons _
    · push Not at hd
      refine ⟨L, ⟨cs.simple s * w'.1, hd⟩, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hp]
        exact h1 _ _ _ _ rfl
      · rw [wordProd_cons, mul_assoc, hw, ← mul_assoc]
      · rw [rightInvSeq]
        exact hr.cons _

/-- A family of permutations of the pairs that follows the rule satisfies the braid relations. -/
theorem prod_map_braidWord_eq
    (hf : ∀ i j : T, ((braidWord (M.restrict T) i j).map f).prod =
      ((braidWord (M.restrict T) j i).map f).prod)
    (h1 : ∀ (s : B) (w w' : {w : W | ∀ t ∈ T, ¬cs.IsRightDescent w t}) (a : G),
      cs.simple s * w.1 = w'.1 → p s (w, a) = (w', a))
    (h2 : ∀ (s : B) (w : {w : W | ∀ t ∈ T, ¬cs.IsRightDescent w t}) (t : T) (a : G),
      cs.simple s * w.1 = w.1 * cs.simple t → p s (w, a) = (w, f t * a))
    (i j : B) : ((braidWord M i j).map p).prod = ((braidWord M j i).map p).prod := by
  classical
  refine Equiv.ext fun ⟨w, a⟩ => ?_
  obtain ⟨L, u, hp, hw, hr⟩ := exists_labels cs h1 h2 w a (braidWord M i j)
  obtain ⟨L', u', hp', hw', hr'⟩ := exists_labels cs h1 h2 w a (braidWord M j i)
  have hred : ∀ {i j : B} {L : List T},
      ((cs.rightInvSeq (L.map Subtype.val)).map fun r => w.1 * r * w.1⁻¹).Sublist
        (cs.rightInvSeq (braidWord M i j)) → cs.IsReduced (L.map Subtype.val) :=
    fun {i j L} hr => isReduced_of_nodup_rightInvSeq cs <| List.Nodup.of_map _ <|
      hr.nodup (isReduced_alternatingWord cs (.inr le_rfl)).nodup_rightInvSeq
  have hT : ∀ L : List T, ∀ x ∈ L.map Subtype.val, x ∈ T := fun L x hx => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    exact t.2
  have hu : u = u' := Subtype.ext <| eq_of_inv_mul_mem cs u.2 u'.2 <| by
    have h3 : u.1⁻¹ * u'.1 = cs.wordProd (L.map Subtype.val) *
        (cs.wordProd (L'.map Subtype.val))⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hw, cs.wordProd_braidWord_eq, hw',
        mul_inv_cancel_right]
    rw [h3]
    exact mul_mem (wordProd_mem_parabolicSubgroup cs (hT L))
      (inv_mem (wordProd_mem_parabolicSubgroup cs (hT L')))
  subst hu
  have he : cs.wordProd (L.map Subtype.val) = cs.wordProd (L'.map Subtype.val) :=
    mul_left_cancel (a := u.1) (by rw [← hw, ← hw', cs.wordProd_braidWord_eq])
  set F : B → G := fun b => if h : b ∈ T then f ⟨b, h⟩ else 1 with hF
  have hFf : ∀ L : List T, ((L.map Subtype.val).map F).prod = (L.map f).prod := fun L => by
    rw [List.map_map]
    congr 2
    funext t
    simp [hF]
  have key := prod_map_eq_of_isReduced cs (T := T) (f := F) (fun i hi j hj => by
    have h3 := hf ⟨i, hi⟩ ⟨j, hj⟩
    simp only [braidWord, CoxeterMatrix.prod_map_alternatingWord] at h3 ⊢
    simp only [hF, dif_pos hi, dif_pos hj]
    exact h3) (hred hr) (hred hr') (hT L) (hT L') he
  rw [hp, hp', ← hFf, ← hFf, key]

end Published3.Coxeter
