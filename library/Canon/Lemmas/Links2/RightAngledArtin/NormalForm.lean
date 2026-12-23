/-
The elements of a right-angled Artin group correspond to the reduced words up to exchanges.
-/
import Canon.GroupTheory.RightAngledArtinGroup
import Canon.Published2.RightAngledArtin.Words
import Mathlib.Algebra.Group.Commute.Basic

/-!
# The normal form theorem for right-angled Artin groups

Every element of the right-angled Artin group of a graph is the value of a reduced word, and any
two reduced words with the same value are shuffles of each other.  As for free groups, the proof
lets the group act on the set of normal forms: a letter is written in front of a reduced word, or
cancels an inverse letter that can be brought to the front.
-/

namespace Published2.RightAngledArtin

variable {V : Type*} {G : SimpleGraph V}

/-- The inverse of a letter. -/
def flip (a : V × Bool) : V × Bool := (a.1, !a.2)

theorem flip_flip (a : V × Bool) : flip (flip a) = a := by simp [flip]

theorem shuffle_of_exchange {w w' : List (V × Bool)} (h : Exchange G w w') : shuffle G w w' :=
  Relation.EqvGen.rel _ _ h

theorem Exchange.symm {w w' : List (V × Bool)} (h : Exchange G w w') : Exchange G w' w := by
  obtain ⟨p, q, h⟩ := h
  exact ⟨p, q, h.symm⟩

theorem Exchange.cons {w w' : List (V × Bool)} (c : V × Bool) (h : Exchange G w w') :
    Exchange G (c :: w) (c :: w') := by
  obtain ⟨p, q, h⟩ := h
  exact ⟨c :: p, q, h⟩

/-- A property of words that every exchange preserves is preserved by shuffles. -/
theorem shuffle_induction {P : List (V × Bool) → List (V × Bool) → Prop}
    (hx : ∀ w w', Exchange G w w' → P w w') (hr : ∀ w, P w w)
    (hs : ∀ w w', P w w' → P w' w) (ht : ∀ u v w, P u v → P v w → P u w)
    {w w' : List (V × Bool)} (h : shuffle G w w') : P w w' := by
  have h' : Relation.EqvGen (Exchange G) w w' := h
  clear h
  induction h' with
  | rel _ _ h => exact hx _ _ h
  | refl w => exact hr w
  | symm _ _ _ ih => exact hs _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact ht _ _ _ ih1 ih2

theorem shuffle_cons {w w' : List (V × Bool)} (c : V × Bool) (h : shuffle G w w') :
    shuffle G (c :: w) (c :: w') :=
  shuffle_induction (P := fun w w' => shuffle G (c :: w) (c :: w'))
    (fun _ _ h => shuffle_of_exchange (h.cons c)) (fun _ => (shuffle G).refl _)
    (fun _ _ h => (shuffle G).symm h) (fun _ _ _ h h' => (shuffle G).trans h h') h

theorem shuffle_swap {a b : V × Bool} (h : G.Adj a.1 b.1) (w : List (V × Bool)) :
    shuffle G (a :: b :: w) (b :: a :: w) :=
  shuffle_of_exchange ⟨[], w, h⟩

open scoped Classical in
/-- The word without its first letter `a`, if exchanges can bring that letter to the front. -/
noncomputable def strip (G : SimpleGraph V) (a : V × Bool) :
    List (V × Bool) → Option (List (V × Bool))
  | [] => none
  | b :: w => if b = a then some w else if G.Adj a.1 b.1 then (strip G a w).map (b :: ·) else none

theorem strip_self (a : V × Bool) (w : List (V × Bool)) : strip G a (a :: w) = some w := by
  simp [strip]

theorem strip_cons_of_adj {a b : V × Bool} (h : G.Adj a.1 b.1) (w : List (V × Bool)) :
    strip G a (b :: w) = (strip G a w).map (b :: ·) := by
  have : b ≠ a := by rintro rfl; exact G.loopless.irrefl _ h
  simp [strip, this, h]

theorem shuffle_of_strip {a : V × Bool} {w w' : List (V × Bool)} (h : strip G a w = some w') :
    shuffle G w (a :: w') := by
  induction w generalizing w' with
  | nil => simp [strip] at h
  | cons b w ih =>
    by_cases hb : b = a
    · subst hb
      rw [strip_self] at h
      rw [Option.some.inj h]
    · by_cases hab : G.Adj a.1 b.1
      · rw [strip_cons_of_adj hab] at h
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (shuffle G).trans (shuffle_cons b (ih hu)) (shuffle_swap hab.symm u)
      · simp [strip, hb, hab] at h

/-- Two optional words are both absent, or both present and shuffles of each other. -/
def Agree (G : SimpleGraph V) (x y : Option (List (V × Bool))) : Prop :=
  Option.Rel (shuffle G) x y

theorem Agree.map_cons {x y : Option (List (V × Bool))} (h : Agree G x y) (c : V × Bool) :
    Agree G (x.map (c :: ·)) (y.map (c :: ·)) := by
  cases h with
  | none => exact .none
  | some h => exact .some (shuffle_cons c h)

theorem agree_refl (x : Option (List (V × Bool))) : Agree G x x := by
  cases x with
  | none => exact .none
  | some x => exact .some ((shuffle G).refl x)

theorem agree_strip_exchange (a : V × Bool) {w w' : List (V × Bool)} (h : Exchange G w w') :
    Agree G (strip G a w) (strip G a w') := by
  obtain ⟨p, q, hbc⟩ := h
  rename_i b c
  induction p with
  | nil =>
    rw [List.nil_append, List.nil_append]
    have hcb : c ≠ b := by rintro rfl; exact G.loopless.irrefl _ hbc
    by_cases hb : b = a
    · subst hb
      rw [strip_self, strip_cons_of_adj hbc, strip_self]
      exact .some ((shuffle G).refl _)
    · by_cases hc : c = a
      · subst hc
        rw [strip_self, strip_cons_of_adj hbc.symm, strip_self]
        exact .some ((shuffle G).refl _)
      · by_cases hab : G.Adj a.1 b.1 <;> by_cases hac : G.Adj a.1 c.1
        · rw [strip_cons_of_adj hab, strip_cons_of_adj hac, strip_cons_of_adj hac,
            strip_cons_of_adj hab]
          cases strip G a q with
          | none => exact .none
          | some u => exact .some (shuffle_swap hbc u)
        · simp only [strip, hb, hc, hab, hac, if_true, if_false, Option.map_none]
          exact .none
        · simp only [strip, hb, hc, hab, hac, if_true, if_false, Option.map_none]
          exact .none
        · simp only [strip, hb, hc, hab, hac, if_false]
          exact .none
  | cons d p ih =>
    rw [List.cons_append, List.cons_append]
    by_cases hd : d = a
    · subst hd
      rw [strip_self, strip_self]
      exact .some (shuffle_of_exchange ⟨p, q, hbc⟩)
    · by_cases had : G.Adj a.1 d.1
      · rw [strip_cons_of_adj had, strip_cons_of_adj had]
        exact ih.map_cons d
      · simp only [strip, hd, had, if_false]
        exact .none

theorem agree_strip (a : V × Bool) {w w' : List (V × Bool)} (h : shuffle G w w') :
    Agree G (strip G a w) (strip G a w') := by
  refine shuffle_induction (P := fun w w' => Agree G (strip G a w) (strip G a w'))
    (fun _ _ h => agree_strip_exchange a h) (fun _ => agree_refl _) ?_ ?_ h
  · intro w w' h
    revert h
    generalize strip G a w = x
    generalize strip G a w' = y
    rintro (h | _)
    · exact .some ((shuffle G).symm h)
    · exact .none
  · intro u v w h h'
    revert h h'
    generalize strip G a u = x
    generalize strip G a v = y
    generalize strip G a w = z
    rintro (h | _) h'
    · cases h' with
      | some h' => exact .some ((shuffle G).trans h h')
    · exact h'

theorem strip_eq_none_iff (a : V × Bool) {w w' : List (V × Bool)} (h : shuffle G w w') :
    strip G a w = none ↔ strip G a w' = none := by
  have := agree_strip a h
  revert this
  generalize strip G a w = x
  generalize strip G a w' = y
  rintro (_ | _) <;> simp

/-- Every letter of the word is such that no inverse letter further back can be brought next to
it. -/
def Good (G : SimpleGraph V) : List (V × Bool) → Prop
  | [] => True
  | a :: w => strip G (flip a) w = none ∧ Good G w

theorem Good.exchange {w w' : List (V × Bool)} (h : Exchange G w w') (hw : Good G w) :
    Good G w' := by
  obtain ⟨p, q, hbc⟩ := h
  rename_i b c
  induction p with
  | nil =>
    obtain ⟨h1, h2, h3⟩ := hw
    have hbc' : G.Adj (flip b).1 c.1 := hbc
    have hcb' : G.Adj (flip c).1 b.1 := hbc.symm
    rw [strip_cons_of_adj hbc', Option.map_eq_none_iff] at h1
    refine ⟨?_, h1, h3⟩
    rw [strip_cons_of_adj hcb', h2, Option.map_none]
  | cons d p ih =>
    exact ⟨(strip_eq_none_iff _ (shuffle_of_exchange ⟨p, q, hbc⟩)).mp hw.1, ih hw.2⟩

theorem good_iff_of_shuffle {w w' : List (V × Bool)} (h : shuffle G w w') : Good G w ↔ Good G w' :=
  shuffle_induction (P := fun w w' => Good G w ↔ Good G w')
    (fun _ _ h => ⟨Good.exchange h, Good.exchange h.symm⟩) (fun _ => Iff.rfl)
    (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h') h

theorem Good.isReduced_freeGroup {w : List (V × Bool)} (h : Good G w) : FreeGroup.IsReduced w := by
  refine FreeGroup.IsReduced.of_forall_not_step fun w' h' => ?_
  obtain ⟨⟩ := h'
  rename_i p q x b
  induction p with
  | nil =>
    have h1 := h.1
    rw [show flip (x, b) = (x, !b) from rfl, strip_self] at h1
    exact Option.some_ne_none _ h1
  | cons c p ih => exact ih h.2

theorem isReduced_iff_good {w : List (V × Bool)} : IsReduced G w ↔ Good G w := by
  refine ⟨fun h => ?_, fun h w' h' => ((good_iff_of_shuffle h').mp h).isReduced_freeGroup⟩
  induction w with
  | nil => trivial
  | cons a w ih =>
    refine ⟨?_, ih fun w' h' => ?_⟩
    · by_contra hne
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
      have := h _ (shuffle_cons a (shuffle_of_strip hu))
      rw [FreeGroup.isReduced_cons_cons] at this
      simpa [flip] using this.1 rfl
    · exact List.IsChain.tail (h _ (shuffle_cons a h'))

/-- The word that a letter makes of a word: it cancels an inverse letter that can be brought to the
front, and is written in front of the word if there is none. -/
noncomputable def push (G : SimpleGraph V) (a : V × Bool) (w : List (V × Bool)) :
    List (V × Bool) := (strip G (flip a) w).getD (a :: w)

theorem push_of_none {a : V × Bool} {w : List (V × Bool)} (h : strip G (flip a) w = none) :
    push G a w = a :: w := by rw [push, h, Option.getD_none]

theorem push_of_some {a : V × Bool} {w u : List (V × Bool)} (h : strip G (flip a) w = some u) :
    push G a w = u := by rw [push, h, Option.getD_some]

theorem push_good {a : V × Bool} {w : List (V × Bool)} (h : Good G w) : Good G (push G a w) := by
  cases hs : strip G (flip a) w with
  | none => rw [push_of_none hs]; exact ⟨hs, h⟩
  | some u => rw [push_of_some hs]; exact ((good_iff_of_shuffle (shuffle_of_strip hs)).mp h).2

theorem push_shuffle (a : V × Bool) {w w' : List (V × Bool)} (h : shuffle G w w') :
    shuffle G (push G a w) (push G a w') := by
  have := agree_strip (flip a) h
  cases hs : strip G (flip a) w with
  | none =>
    rw [push_of_none hs, push_of_none ((strip_eq_none_iff _ h).mp hs)]
    exact shuffle_cons a h
  | some u =>
    rw [hs] at this
    revert this
    cases hs' : strip G (flip a) w' with
    | none => rintro (_ | _)
    | some u' =>
      rintro (h' | _)
      rw [push_of_some hs, push_of_some hs']
      exact h'

theorem push_flip_push {a : V × Bool} {w : List (V × Bool)} (h : Good G w) :
    shuffle G (push G (flip a) (push G a w)) w := by
  cases hs : strip G (flip a) w with
  | none =>
    rw [push_of_none hs, push_of_some (u := w) (by rw [flip_flip, strip_self])]
  | some u =>
    have hu := shuffle_of_strip hs
    rw [push_of_some hs, push_of_none ((good_iff_of_shuffle hu).mp h).1]
    exact (shuffle G).symm hu

theorem push_push_of_adj {a b : V × Bool} (hab : G.Adj a.1 b.1) (w : List (V × Bool)) :
    shuffle G (push G a (push G b w)) (push G b (push G a w)) := by
  have hab' : G.Adj (flip a).1 b.1 := hab
  have hba' : G.Adj (flip b).1 a.1 := hab.symm
  have hfab : G.Adj (flip a).1 (flip b).1 := hab
  cases ha : strip G (flip a) w with
  | none =>
    cases hb : strip G (flip b) w with
    | none =>
      rw [push_of_none ha, push_of_none hb,
        push_of_none (by rw [strip_cons_of_adj hab', ha, Option.map_none]),
        push_of_none (by rw [strip_cons_of_adj hba', hb, Option.map_none])]
      exact shuffle_swap hab w
    | some u =>
      have hu := (strip_eq_none_iff (flip a) (shuffle_of_strip hb)).mp ha
      rw [strip_cons_of_adj hfab, Option.map_eq_none_iff] at hu
      rw [push_of_none ha, push_of_some hb, push_of_none hu,
        push_of_some (u := a :: u) (by rw [strip_cons_of_adj hba', hb, Option.map_some])]
  | some t =>
    have ht := shuffle_of_strip ha
    cases hb : strip G (flip b) w with
    | none =>
      have hu := (strip_eq_none_iff (flip b) ht).mp hb
      rw [strip_cons_of_adj hfab.symm, Option.map_eq_none_iff] at hu
      rw [push_of_none hb, push_of_some ha, push_of_none hu,
        push_of_some (u := b :: t) (by rw [strip_cons_of_adj hab', ha, Option.map_some])]
    | some u =>
      rw [push_of_some ha, push_of_some hb]
      have h1 := agree_strip (flip b) ht
      rw [hb, strip_cons_of_adj hfab.symm] at h1
      cases hs : strip G (flip b) t with
      | none => rw [hs] at h1; cases h1
      | some s =>
        rw [hs] at h1
        have h2 : shuffle G u (flip a :: s) := by cases h1 with | some h => exact h
        have h3 := push_shuffle a h2
        rw [push_of_some (strip_self (flip a) s)] at h3
        rw [push_of_some hs]
        exact h3

/-- The element of the right-angled Artin group that a word stands for. -/
def value (G : SimpleGraph V) (w : List (V × Bool)) : G.RightAngledArtinGroup :=
  FreeGroup.lift G.artinGenerator (FreeGroup.mk w)

theorem value_nil : value G [] = 1 := by simp [value]

theorem value_append (w w' : List (V × Bool)) : value G (w ++ w') = value G w * value G w' := by
  rw [value, value, value, ← map_mul, FreeGroup.mul_mk]

theorem value_cons (a : V × Bool) (w : List (V × Bool)) :
    value G (a :: w) = value G [a] * value G w := value_append [a] w

theorem value_flip (a : V × Bool) : value G [flip a] = (value G [a])⁻¹ := by
  obtain ⟨v, _ | _⟩ := a <;> simp [value, flip]

theorem commute_of_adj {u v : V} (h : G.Adj u v) :
    Commute (G.artinGenerator u) (G.artinGenerator v) := by
  have e := PresentedGroup.one_of_mem (rels := G.edgeCommutators)
    (show FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ ∈
      G.edgeCommutators from ⟨u, v, h, rfl⟩)
  simp only [map_mul, map_inv] at e
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)

theorem value_exchange {w w' : List (V × Bool)} (h : Exchange G w w') :
    value G w = value G w' := by
  obtain ⟨p, q, hab⟩ := h
  rename_i a b
  have hc : Commute (value G [a]) (value G [b]) := by
    have h := commute_of_adj hab
    obtain ⟨u, _ | _⟩ := a <;> obtain ⟨v, _ | _⟩ := b <;>
      simp only [value, FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_singleton, cond]
    exacts [h.inv_inv, h.inv_left, h.inv_right, h]
  rw [value_append, value_append, value_cons a (b :: q), value_cons b q, value_cons b (a :: q),
    value_cons a q, ← mul_assoc (value G [a]), hc.eq, mul_assoc]

theorem value_shuffle {w w' : List (V × Bool)} (h : shuffle G w w') : value G w = value G w' :=
  shuffle_induction (P := fun w w' => value G w = value G w') (fun _ _ h => value_exchange h)
    (fun _ => rfl) (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h') h

theorem value_push (a : V × Bool) (w : List (V × Bool)) :
    value G (push G a w) = value G [a] * value G w := by
  cases hs : strip G (flip a) w with
  | none => rw [push_of_none hs, value_cons]
  | some u =>
    rw [push_of_some hs, value_shuffle (shuffle_of_strip hs), value_cons (flip a) u, value_flip,
      mul_inv_cancel_left]

/-- The shuffle classes of reduced words, on which the group acts. -/
def Class (G : SimpleGraph V) : Type _ :=
  Quotient ((shuffle G).comap (Subtype.val : {w : List (V × Bool) // IsReduced G w} → _))

/-- The class of a reduced word. -/
def toClass (w : List (V × Bool)) (h : IsReduced G w) : Class G :=
  Quotient.mk ((shuffle G).comap Subtype.val) ⟨w, h⟩

/-- A letter acts on the classes. -/
noncomputable def act (G : SimpleGraph V) (a : V × Bool) : Class G → Class G :=
  Quotient.map' (fun w => ⟨push G a w.1, isReduced_iff_good.mpr
    (push_good (isReduced_iff_good.mp w.2))⟩) fun _ _ h => push_shuffle a h

theorem act_flip_act (a : V × Bool) (x : Class G) : act G (flip a) (act G a x) = x := by
  obtain ⟨w, hw⟩ := x
  exact Quotient.sound (push_flip_push (isReduced_iff_good.mp hw))

/-- A generator acts on the classes by a permutation. -/
noncomputable def actPerm (G : SimpleGraph V) (v : V) : Equiv.Perm (Class G) where
  toFun := act G (v, true)
  invFun := act G (v, false)
  left_inv := act_flip_act (v, true)
  right_inv := act_flip_act (v, false)

/-- The action of the right-angled Artin group on the classes. -/
noncomputable def action (G : SimpleGraph V) :
    G.RightAngledArtinGroup →* Equiv.Perm (Class G) :=
  PresentedGroup.toGroup (f := actPerm G) (rels := G.edgeCommutators) <| by
    rintro r ⟨u, v, huv, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    refine Equiv.ext fun x => ?_
    obtain ⟨w, hw⟩ := x
    exact Quotient.sound (push_push_of_adj (a := (u, true)) (b := (v, true)) huv w)

theorem action_value (a : V × Bool) (x : Class G) : action G (value G [a]) x = act G a x := by
  have h : ∀ v, action G (G.artinGenerator v) = actPerm G v := fun v => PresentedGroup.toGroup.of _
  obtain ⟨v, _ | _⟩ := a
  · simp only [value, FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_singleton, cond,
      map_inv, h]
    rfl
  · simp only [value, FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_singleton, cond, h]
    rfl

theorem isReduced_nil : IsReduced G [] := isReduced_iff_good.mpr trivial

theorem action_value_nil {w : List (V × Bool)} (h : IsReduced G w) :
    action G (value G w) (toClass [] isReduced_nil) = toClass w h := by
  induction w with
  | nil => simp [value_nil]
  | cons a w ih =>
    have hg := isReduced_iff_good.mp h
    rw [value_cons, map_mul, Equiv.Perm.mul_apply, ih (isReduced_iff_good.mpr hg.2), action_value]
    exact Quotient.sound (by
      show shuffle G (push G a w) (a :: w)
      rw [push_of_none hg.1])

/-- Two reduced words have the same value exactly when they are shuffles of each other. -/
theorem value_eq_iff {w w' : List (V × Bool)} (h : IsReduced G w) (h' : IsReduced G w') :
    value G w = value G w' ↔ shuffle G w w' := by
  refine ⟨fun e => Quotient.exact (s := (shuffle G).comap Subtype.val) (a := ⟨w, h⟩) (b := ⟨w', h'⟩)
    ?_, value_shuffle⟩
  exact (action_value_nil h).symm.trans ((congrArg
    (fun g => action G g (toClass [] isReduced_nil)) e).trans (action_value_nil h'))

theorem value_surjective : Function.Surjective (value G) := by
  intro g
  obtain ⟨f, rfl⟩ := PresentedGroup.mk_surjective G.edgeCommutators g
  obtain ⟨w, rfl⟩ := Quot.exists_rep f
  exact ⟨w, DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift G.artinGenerator)
    (PresentedGroup.mk G.edgeCommutators) fun v => FreeGroup.lift_apply_of) (FreeGroup.mk w)⟩

/-- Shuffles keep the letters and their number. -/
theorem perm_of_shuffle {w w' : List (V × Bool)} (h : shuffle G w w') : w.Perm w' := by
  refine shuffle_induction (P := List.Perm) ?_ List.Perm.refl (fun _ _ h => h.symm)
    (fun _ _ _ h h' => h.trans h') h
  rintro _ _ ⟨p, q, -⟩
  exact (List.Perm.swap _ _ q).append_left p

/-- Elementary reductions make a reduced word of every word. -/
theorem exists_reduction (w : List (V × Bool)) :
    ∃ w', IsReduced G w' ∧ Relation.ReflTransGen (Reduction G) w w' := by
  have hs : ∀ {u v : List (V × Bool)}, shuffle G u v → Relation.ReflTransGen (Reduction G) u v := by
    intro u v h
    have : Std.Symm (Exchange G) := ⟨fun _ _ h => h.symm⟩
    have h' : Relation.EqvGen (Exchange G) u v := h
    rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at h'
    exact Relation.ReflTransGen.mono (fun _ _ h => .inl h) _ _ h'
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases h : IsReduced G w
    · exact ⟨w, h, .refl⟩
    · simp only [IsReduced, not_forall] at h
      obtain ⟨u, hu, hr⟩ := h
      obtain ⟨v, hv⟩ : ∃ v, FreeGroup.Red.Step u v := by
        by_contra hne
        exact hr (.of_forall_not_step fun v hv => hne ⟨v, hv⟩)
      obtain ⟨w', h1, h2⟩ := ih v.length (by
        have := hv.length
        have := (perm_of_shuffle hu).length_eq
        omega) v rfl
      exact ⟨w', h1, ((hs hu).tail (.inr hv)).trans h2⟩

/-- An elementary reduction does not change the value and makes no word longer. -/
theorem value_reduction {w w' : List (V × Bool)} (h : Reduction G w w') :
    value G w = value G w' ∧ w'.length ≤ w.length := by
  obtain h | h := h
  · exact ⟨value_exchange h, (perm_of_shuffle (shuffle_of_exchange h)).length_eq.ge⟩
  · refine ⟨congrArg (FreeGroup.lift G.artinGenerator) (Quot.sound h), ?_⟩
    have := h.length
    omega

theorem value_reductions {w w' : List (V × Bool)}
    (h : Relation.ReflTransGen (Reduction G) w w') :
    value G w = value G w' ∧ w'.length ≤ w.length := by
  induction h with
  | refl => exact ⟨rfl, le_rfl⟩
  | tail _ h ih => exact ⟨ih.1.trans (value_reduction h).1, (value_reduction h).2.trans ih.2⟩

/-- Two words have the same value exactly when elementary reductions connect them. -/
theorem value_eq_iff_eqvGen {w w' : List (V × Bool)} :
    value G w = value G w' ↔ Relation.EqvGen (Reduction G) w w' := by
  constructor
  · intro h
    obtain ⟨u, hu, hwu⟩ := exists_reduction (G := G) w
    obtain ⟨u', hu', hwu'⟩ := exists_reduction (G := G) w'
    have key : shuffle G u u' := (value_eq_iff hu hu').mp
      ((value_reductions hwu).1.symm.trans (h.trans (value_reductions hwu').1))
    exact .trans _ _ _ (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hwu)
      (.trans _ _ _ (Relation.EqvGen.mono (fun _ _ h => .inl h) _ _ key)
        (.symm _ _ (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hwu')))
  · intro h
    induction h with
    | rel _ _ h => exact (value_reduction h).1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The reduced words are the shortest words for their values. -/
theorem isReduced_iff_length_le {w : List (V × Bool)} :
    IsReduced G w ↔ ∀ w' : List (V × Bool), value G w' = value G w → w.length ≤ w'.length := by
  constructor
  · intro h w' hw
    obtain ⟨u, hu, hwu⟩ := exists_reduction (G := G) w'
    have key := (value_eq_iff h hu).mp (hw.symm.trans (value_reductions hwu).1)
    exact (perm_of_shuffle key).length_eq.le.trans (value_reductions hwu).2
  · intro h u hu
    refine .of_forall_not_step fun v hv => ?_
    have h1 := h v ((value_reduction (.inr hv)).1.symm.trans (value_shuffle hu).symm)
    have h2 := hv.length
    have h3 := (perm_of_shuffle hu).length_eq
    omega

theorem isReduced_of_shuffle {w w' : List (V × Bool)} (h : shuffle G w w') (hw : IsReduced G w) :
    IsReduced G w' := fun _ h' => hw _ ((shuffle G).trans h h')

/-- The normal form theorem: for every element of the right-angled Artin group, the reduced words
with this value make up one normal form, and every normal form arises in this way. -/
theorem exists_normalForm_equiv (G : SimpleGraph V) :
    ∃ e : NormalForm G ≃ G.RightAngledArtinGroup,
      ∀ N w, w ∈ N.words ↔ IsReduced G w ∧ value G w = e N := by
  have key : ∀ N : NormalForm G, ∀ w, w ∈ N.words ↔
      IsReduced G w ∧ value G w = value G N.exists_isReduced.choose := by
    intro N w
    obtain ⟨h, e⟩ := N.exists_isReduced.choose_spec
    generalize N.exists_isReduced.choose = u at h e
    rw [e, Set.mem_ofPred_eq]
    exact ⟨fun hs => ⟨isReduced_of_shuffle hs h, (value_shuffle hs).symm⟩,
      fun hw => (value_eq_iff h hw.1).mp hw.2.symm⟩
  refine ⟨Equiv.ofBijective (fun N => value G N.exists_isReduced.choose) ⟨fun N N' h => ?_,
    fun g => ?_⟩, key⟩
  · refine NormalForm.ext (Set.ext fun w => ?_)
    rw [key, key]
    exact and_congr_right fun _ => by rw [show value G _ = value G _ from h]
  · obtain ⟨w, rfl⟩ := value_surjective g
    obtain ⟨u, hu, hwu⟩ := exists_reduction (G := G) w
    refine ⟨⟨{w' | shuffle G u w'}, u, hu, rfl⟩, ?_⟩
    rw [(value_reductions hwu).1]
    exact ((key ⟨{w' | shuffle G u w'}, u, hu, rfl⟩ u).mp ((shuffle G).refl u)).2.symm

open scoped Classical in
/-- The subword of the letters at two vertices. -/
noncomputable def restrict (u v : V) (w : List (V × Bool)) : List (V × Bool) :=
  w.filter fun a => a.1 = u ∨ a.1 = v

theorem restrict_cons_pos {u v : V} {a : V × Bool} (h : a.1 = u ∨ a.1 = v)
    (w : List (V × Bool)) : restrict u v (a :: w) = a :: restrict u v w := by
  simp [restrict, h]

theorem restrict_cons_neg {u v : V} {a : V × Bool} (h : ¬ (a.1 = u ∨ a.1 = v))
    (w : List (V × Bool)) : restrict u v (a :: w) = restrict u v w := by
  simp [restrict, h]

theorem restrict_of_shuffle {u v : V} (huv : ¬ G.Adj u v) {w w' : List (V × Bool)}
    (h : shuffle G w w') : restrict u v w = restrict u v w' := by
  refine shuffle_induction (P := fun w w' => restrict u v w = restrict u v w') ?_ (fun _ => rfl)
    (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h') h
  rintro _ _ ⟨p, q, hab⟩
  rename_i a b
  have key : restrict u v (a :: b :: q) = restrict u v (b :: a :: q) := by
    by_cases ha : a.1 = u ∨ a.1 = v
    · have hb : ¬ (b.1 = u ∨ b.1 = v) := by
        rintro (hb | hb) <;> rcases ha with ha | ha <;> rw [ha, hb] at hab
        exacts [G.loopless.irrefl _ hab, huv hab.symm, huv hab, G.loopless.irrefl _ hab]
      rw [restrict_cons_pos ha, restrict_cons_neg hb, restrict_cons_neg hb, restrict_cons_pos ha]
    · by_cases hb : b.1 = u ∨ b.1 = v
      · rw [restrict_cons_neg ha, restrict_cons_pos hb, restrict_cons_pos hb, restrict_cons_neg ha]
      · rw [restrict_cons_neg ha, restrict_cons_neg hb, restrict_cons_neg hb, restrict_cons_neg ha]
  simp only [restrict, List.filter_append] at key ⊢
  rw [key]

theorem exists_strip {a : V × Bool} {w : List (V × Bool)}
    (h : ∀ v, ¬ G.Adj a.1 v → (restrict a.1 v w).head? = some a) : ∃ u, strip G a w = some u := by
  induction w with
  | nil => simpa [restrict] using h a.1 (G.loopless.irrefl _)
  | cons b w ih =>
    by_cases hab : G.Adj a.1 b.1
    · obtain ⟨u, hu⟩ := ih fun v hv => by
        rw [← h v hv, restrict_cons_neg]
        rintro (hb | hb)
        · rw [hb] at hab
          exact G.loopless.irrefl _ hab
        · exact hv (hb ▸ hab)
      exact ⟨b :: u, by rw [strip_cons_of_adj hab, hu, Option.map_some]⟩
    · have hb := h b.1 hab
      rw [restrict_cons_pos (.inr rfl), List.head?_cons, Option.some.injEq] at hb
      exact ⟨w, by rw [hb, strip_self]⟩

/-- Two words are shuffles of each other exactly when, for any two vertices that are not adjacent,
equal ones included, the letters at these two vertices stand in the same order in both. -/
theorem shuffle_iff_restrict {w w' : List (V × Bool)} :
    shuffle G w w' ↔ ∀ u v, ¬ G.Adj u v → restrict u v w = restrict u v w' := by
  refine ⟨fun h u v huv => restrict_of_shuffle huv h, fun h => ?_⟩
  induction w generalizing w' with
  | nil =>
    obtain _ | ⟨b, w'⟩ := w'
    · exact (shuffle G).refl _
    · have := h b.1 b.1 (G.loopless.irrefl _)
      rw [restrict_cons_pos (.inl rfl)] at this
      cases this
  | cons a w ih =>
    obtain ⟨u, hu⟩ := exists_strip (a := a) (w := w') fun v hv => by
      rw [← h a.1 v hv, restrict_cons_pos (.inl rfl), List.head?_cons]
    have hs := shuffle_of_strip hu
    refine (shuffle G).trans (shuffle_cons a (ih fun x y hxy => ?_)) ((shuffle G).symm hs)
    have := (h x y hxy).trans (restrict_of_shuffle hxy hs)
    by_cases ha : a.1 = x ∨ a.1 = y
    · rwa [restrict_cons_pos ha, restrict_cons_pos ha, List.cons.injEq, and_iff_right rfl] at this
    · rwa [restrict_cons_neg ha, restrict_cons_neg ha] at this

end Published2.RightAngledArtin
