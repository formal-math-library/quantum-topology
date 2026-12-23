/-
Artin's normal form for lists of conjugates of letters in a free group.
-/
import Canon.Lemmas.Braid.HurwitzReach
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-!
# Lists of conjugates of letters with a positive product

A finite list of conjugates of letters and inverse letters of a free group whose product is a
positive word is carried by Hurwitz moves to the letters of that word followed by cancelling
pairs.  The proof shortens the total length of the entries, as in Artin's solution of the word
problem of the braid group.

## Main results

* `FreeGroup.exists_hurwitzReach_of_prod_eq`: the normal form.

## See more

* E. Artin, *Theory of braids*, Ann. of Math. 48 (1947).
-/

namespace FreeGroup

variable {α : Type*}

/-- The element is a conjugate of a letter or of an inverse letter. -/
def IsConjLetter (c : FreeGroup α) : Prop :=
  ∃ w z, c = w * mk [z] * w⁻¹

/-- Conjugates of conjugates of letters are conjugates of letters. -/
theorem IsConjLetter.conj {c : FreeGroup α} (h : IsConjLetter c) (g : FreeGroup α) :
    IsConjLetter (g * c * g⁻¹) := by
  obtain ⟨w, z, rfl⟩ := h
  exact ⟨g * w, z, by simp [mul_assoc]⟩

/-- A letter is a conjugate of a letter. -/
theorem isConjLetter_of (a : α) : IsConjLetter (of a) := ⟨1, (a, true), by simp [of]⟩

/-- The inverse of a conjugate of a letter is one. -/
theorem IsConjLetter.inv {c : FreeGroup α} (h : IsConjLetter c) : IsConjLetter c⁻¹ := by
  obtain ⟨w, z, rfl⟩ := h
  exact ⟨w, (z.1, !z.2), by simp [mul_assoc, inv_mk, invRev]⟩

variable [DecidableEq α]

/-- A conjugate of a letter has a reduced word symmetric about its middle letter. -/
theorem IsConjLetter.exists_toWord_eq {c : FreeGroup α} (h : IsConjLetter c) :
    ∃ w z, c.toWord = w ++ z :: invRev w := by
  obtain ⟨u, z, rfl⟩ := h
  suffices hs : ∀ w : List (α × Bool), IsReduced w →
      ∃ v z', (mk w * mk [z] * (mk w)⁻¹).toWord = v ++ z' :: invRev v by
    obtain ⟨v, z', hv⟩ := hs u.toWord isReduced_toWord
    exact ⟨v, z', by rwa [mk_toWord] at hv⟩
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ => ⟨[], z, by simp [← one_eq_mk, invRev]⟩
  | append_singleton w e ih =>
    intro hw
    have hw' : IsReduced w := hw.infix ⟨[], [e], rfl⟩
    by_cases hez : e.1 = z.1
    · obtain ⟨v, z', hv⟩ := ih hw'
      refine ⟨v, z', ?_⟩
      rw [← hv, ← mul_mk]
      congr 1
      obtain ⟨a, s⟩ := e
      obtain ⟨b, t⟩ := z
      obtain rfl : a = b := hez
      have key : mk [(a, s)] * mk [(a, t)] * (mk [(a, s)])⁻¹ = mk [(a, t)] := by
        have : ∀ s : Bool, mk [(a, s)] = of a ∨ mk [(a, s)] = (of a)⁻¹ := by
          rintro (_ | _)
          · exact Or.inr (by simp [of, inv_mk, invRev])
          · exact Or.inl rfl
        rcases this s with h1 | h1 <;> rcases this t with h2 | h2 <;> simp [h1, h2]
      calc mk w * mk [(a, s)] * mk [(a, t)] * (mk w * mk [(a, s)])⁻¹
          = mk w * (mk [(a, s)] * mk [(a, t)] * (mk [(a, s)])⁻¹) * (mk w)⁻¹ := by group
        _ = _ := by rw [key]
    · refine ⟨w ++ [e], z, ?_⟩
      rw [inv_mk, mul_mk, mul_mk, toWord_mk, List.append_assoc (w ++ [e]), List.singleton_append]
      apply IsReduced.reduce_eq
      rw [IsReduced, List.isChain_append]
      refine ⟨hw, ?_, ?_⟩
      · have hr : IsReduced (invRev (w ++ [e])) :=
          isReduced_iff_reduce_eq.2 (by rw [reduce_invRev, hw.reduce_eq])
        rw [invRev_append, show invRev [e] = [(e.1, !e.2)] from rfl] at hr ⊢
        exact List.isChain_cons_cons.2 ⟨fun h => absurd h.symm hez, hr⟩
      · intro x hx y hy
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
        subst hx hy
        exact fun h => absurd h hez

/-- Two words share a prefix after which they differ. -/
theorem exists_common_prefix : ∀ w v : List (α × Bool), ∃ p w' v',
    w = p ++ w' ∧ v = p ++ v' ∧ ∀ e ∈ w'.head?, ∀ f ∈ v'.head?, e ≠ f
  | [], v => ⟨[], [], v, rfl, rfl, by simp⟩
  | e :: w, [] => ⟨[], e :: w, [], rfl, rfl, by simp⟩
  | e :: w, f :: v => by
    by_cases h : e = f
    · obtain ⟨p, w', v', rfl, rfl, h3⟩ := exists_common_prefix w v
      exact ⟨e :: p, w', v', rfl, by simp [h], h3⟩
    · exact ⟨[], e :: w, f :: v, rfl, rfl, by simpa using h⟩

/-- The neighbours do not cancel and no Hurwitz move at them shortens an entry. -/
def NoShorterMove (a b : FreeGroup α) : Prop :=
  a * b ≠ 1 ∧ norm b ≤ norm (a * b * a⁻¹) ∧ norm a ≤ norm (b⁻¹ * a * b)

/-- In a list that no move shortens, the middle letters of the entries survive in the product. -/
theorem exists_toWord_prod_eq : ∀ (c : FreeGroup α) (l : List (FreeGroup α)),
    (∀ x ∈ c :: l, IsConjLetter x) → (c :: l).IsChain NoShorterMove →
    ∃ w z T, c.toWord = w ++ z :: invRev w ∧ (c :: l).prod.toWord = w ++ z :: T ∧
      l.length ≤ T.length ∧
      (T.length = l.length → w = [] ∧ c :: l = (z :: T).map fun e => mk [e])
  | c, [], hc, _ => by
    obtain ⟨w, z, hw⟩ := (hc c (by simp)).exists_toWord_eq
    refine ⟨w, z, invRev w, hw, by simp [hw], by simp, fun h => ?_⟩
    obtain rfl : w = [] := by simpa [invRev_length] using h
    refine ⟨rfl, ?_⟩
    rw [← mk_toWord (x := c), hw]
    rfl
  | c, d :: l, hc, hch => by
    obtain ⟨hcd, hch'⟩ := List.isChain_cons_cons.1 hch
    obtain ⟨v, y, T, hd, hprod, hlen, heq⟩ :=
      exists_toWord_prod_eq d l (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hch'
    obtain ⟨w, z, hw⟩ := (hc c (by simp)).exists_toWord_eq
    obtain ⟨p, w', v', rfl, rfl, hne⟩ := exists_common_prefix w v
    have hcm : c = mk p * mk w' * mk [z] * (mk w')⁻¹ * (mk p)⁻¹ := by
      rw [← mk_toWord (x := c), hw, inv_mk, inv_mk, invRev_append]
      simp [mul_mk]
    have hdm : d = mk p * mk v' * mk [y] * (mk v')⁻¹ * (mk p)⁻¹ := by
      rw [← mk_toWord (x := d), hd, inv_mk, inv_mk, invRev_append]
      simp [mul_mk]
    have hnc : norm c = 2 * (p.length + w'.length) + 1 := by
      simp only [norm, hw, List.length_append, List.length_cons, invRev_length]
      omega
    have hnd : norm d = 2 * (p.length + v'.length) + 1 := by
      simp only [norm, hd, List.length_append, List.length_cons, invRev_length]
      omega
    obtain ⟨hcd1, hcd2, hcd3⟩ := hcd
    -- the junction between the two middle letters is reduced
    have hred : IsReduced ((p ++ w' ++ z :: invRev w') ++ (v' ++ y :: T)) := by
      rw [IsReduced, List.isChain_append]
      refine ⟨?_, ?_, ?_⟩
      · exact IsReduced.infix (isReduced_toWord (x := c)) ⟨[], invRev p, by simp [hw, invRev_append]⟩
      · exact IsReduced.infix (isReduced_toWord (x := (d :: l).prod)) ⟨p, [], by rw [hprod]; simp⟩
      · intro x hx f hf hfst
        cases w' with
        | nil =>
          simp only [invRev_empty, List.getLast?_append, List.getLast?_singleton,
            Option.some_or, Option.mem_def, Option.some.injEq, List.append_nil] at hx
          subst hx
          cases v' with
          | nil =>
            obtain rfl : y = f := by simpa using hf
            by_contra hyz
            refine hcd1 ?_
            have hy : mk [y] = (mk [z])⁻¹ := by
              obtain ⟨a, s⟩ := y
              obtain ⟨b, t⟩ := z
              obtain rfl : b = a := hfst
              cases s <;> cases t <;> simp_all [inv_mk, invRev]
            rw [hcm, hdm, hy, ← one_eq_mk]
            group
          | cons g v'' =>
            obtain rfl : g = f := by simpa using hf
            by_contra hgz
            have hg : mk [g] = (mk [z])⁻¹ := by
              obtain ⟨a, s⟩ := g
              obtain ⟨b, t⟩ := z
              obtain rfl : b = a := hfst
              cases s <;> cases t <;> simp_all [inv_mk, invRev]
            have e1 : c * d * c⁻¹ = mk (p ++ v'' ++ y :: invRev (p ++ v'')) := by
              rw [hcm, hdm, ← List.singleton_append (l := v''), ← mul_mk (L₁ := [g]), hg,
                ← one_eq_mk, show y :: invRev (p ++ v'') = [y] ++ invRev (p ++ v'') from rfl,
                ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk, ← mul_mk]
              group
            have e2 := (e1 ▸ hcd2).trans norm_mk_le
            simp only [hnd, List.length_append, List.length_cons, invRev_length] at e2
            omega
        | cons e w'' =>
          simp only [invRev_cons, List.getLast?_append, List.getLast?_cons, Option.mem_def,
            show invRev [e] = [(e.1, !e.2)] from rfl] at hx
          simp at hx
          subst hx
          cases v' with
          | nil =>
            obtain rfl : y = f := by simpa using hf
            by_contra hye
            have hy : mk [e] = mk [y] := by
              obtain ⟨a, s⟩ := e
              obtain ⟨b, t⟩ := y
              obtain rfl : a = b := hfst
              cases s <;> cases t <;> simp_all
            have e1 : d⁻¹ * c * d = mk (p ++ w'' ++ z :: invRev (p ++ w'')) := by
              rw [hcm, hdm, ← List.singleton_append (l := w''), ← mul_mk (L₁ := [e]), hy,
                ← one_eq_mk, show z :: invRev (p ++ w'') = [z] ++ invRev (p ++ w'') from rfl,
                ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk, ← mul_mk]
              group
            have e2 := (e1 ▸ hcd3).trans norm_mk_le
            simp only [hnc, List.length_append, List.length_cons, invRev_length] at e2
            omega
          | cons g v'' =>
            obtain rfl : g = f := by simpa using hf
            have hge := hne e (by simp) g (by simp)
            obtain ⟨a, s⟩ := e
            obtain ⟨b, t⟩ := g
            obtain rfl : a = b := hfst
            cases s <;> cases t <;> simp_all
    have hword : (c :: d :: l).prod.toWord = (p ++ w') ++ z :: (invRev w' ++ (v' ++ y :: T)) := by
      rw [List.prod_cons, toWord_mul, hw, hprod]
      have : mk (p ++ w' ++ z :: invRev (p ++ w') ++ (p ++ v' ++ y :: T)) =
          mk ((p ++ w' ++ z :: invRev w') ++ (v' ++ y :: T)) := by
        simp only [invRev_append, ← List.cons_append, ← mul_mk, ← inv_mk]
        group
      rw [reduce.sound this, hred.reduce_eq]
      simp [List.append_assoc]
    refine ⟨p ++ w', z, _, hw, hword, ?_, fun h => ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · simp only [List.length_append, List.length_cons, invRev_length] at h
      obtain rfl : w' = [] := List.length_eq_zero_iff.1 (by omega)
      obtain rfl : v' = [] := List.length_eq_zero_iff.1 (by omega)
      obtain ⟨hp, hmap⟩ := heq (by omega)
      obtain rfl : p = [] := by simpa using hp
      refine ⟨rfl, ?_⟩
      have hcz : c = mk [z] := by rw [← mk_toWord (x := c), hw]; rfl
      simp [hcz, ← hmap]

/-- The product of positive letters is their word. -/
theorem toWord_prod_map_of (xs : List α) :
    (xs.map of).prod.toWord = xs.map fun a => (a, true) := by
  have h : (xs.map of).prod = mk (xs.map fun a => (a, true)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons, List.prod_cons, ih, of, mul_mk]; rfl
  rw [h, toWord_mk, IsReduced.reduce_eq]
  rw [IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b l₁ l₂ hl _
  have ha : a ∈ xs.map fun a => (a, true) := by simp [hl]
  have hb : b ∈ xs.map fun a => (a, true) := by simp [hl]
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
  rfl

omit [DecidableEq α] in
/-- A positive word is no longer than a list of conjugates of letters with that product. -/
theorem length_le_of_prod_eq {L : List (FreeGroup α)} (hL : ∀ c ∈ L, IsConjLetter c)
    {xs : List α} (h : L.prod = (xs.map of).prod) : xs.length ≤ L.length := by
  let φ : FreeGroup α →* Multiplicative ℤ := lift fun _ => Multiplicative.ofAdd 1
  have key : ∀ M : List (FreeGroup α), (∀ c ∈ M, IsConjLetter c) →
      (φ M.prod).toAdd ≤ M.length := by
    intro M hM
    induction M with
    | nil => simp
    | cons c M ih =>
      obtain ⟨⟨u, ⟨a, s⟩, rfl⟩, hM'⟩ := List.forall_mem_cons.1 hM
      have hs : (φ (u * mk [(a, s)] * u⁻¹)).toAdd ≤ 1 := by
        cases s <;> simp [φ, lift_mk]
      have := ih hM'
      rw [List.prod_cons, φ.map_mul, toAdd_mul, List.length_cons]
      push_cast
      omega
  have h1 := key L hL
  have h2 : ∀ ys : List α, (φ (ys.map of).prod).toAdd = ys.length := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih => simp [φ, ← ih, add_comm]
  rw [h, h2] at h1
  exact_mod_cast h1

/-- Artin's normal form: a list of conjugates of letters with a positive product reaches the
letters of the product followed by cancelling pairs. -/
theorem exists_hurwitzReach_of_prod_eq (L : List (FreeGroup α)) (hL : ∀ c ∈ L, IsConjLetter c)
    (xs : List α) (h : L.prod = (xs.map of).prod) :
    ∃ Y : List (FreeGroup α), (∀ y ∈ Y, IsConjLetter y) ∧
      Braid.HurwitzReach L (xs.map of ++ Y.flatMap fun y => [y, y⁻¹]) := by
  induction hn : (L.map norm).sum using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    subst hn
    by_cases hch : L.IsChain NoShorterMove
    · refine ⟨[], by simp, ?_⟩
      suffices L = xs.map of by simpa [this] using Braid.HurwitzReach.refl _
      have hm := length_le_of_prod_eq hL h
      cases L with
      | nil => simpa using hm
      | cons c l =>
        obtain ⟨w, z, T, -, hT, hlen, heq⟩ := exists_toWord_prod_eq c l hL hch
        rw [h, toWord_prod_map_of] at hT
        have hl := congrArg List.length hT
        simp only [List.length_map, List.length_append, List.length_cons] at hl hm
        obtain ⟨rfl, hmap⟩ := heq (by omega)
        rw [hmap, ← List.nil_append (z :: T), ← hT, List.map_map]
        rfl
    · rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hch
      simp only [not_forall, exists_prop] at hch
      obtain ⟨a, b, P, R, rfl, hab⟩ := hch
      have conj' : ∀ g x : FreeGroup α, IsConjLetter x → IsConjLetter (g * x * g⁻¹) :=
        fun g x hx => hx.conj g
      have ha : 0 < norm a := by
        obtain ⟨w, z, hw⟩ := (hL a (by simp)).exists_toWord_eq
        simp [norm, hw]
      rcases not_and_or.1 hab with h1 | h1
      · obtain rfl : b = a⁻¹ := eq_inv_of_mul_eq_one_right (not_not.1 h1)
        obtain ⟨Y, hY, hr⟩ := ih _ (by simp; omega) (P ++ R)
          (fun c hc => hL c (by simp_all; tauto)) (by simpa using h) rfl
        refine ⟨Y ++ [a], by simpa [or_imp, forall_and] using ⟨hY, hL a (by simp)⟩, ?_⟩
        refine (Braid.HurwitzReach.pair_to_end P a R).trans ?_
        simpa [List.append_assoc] using hr.append_right [a, a⁻¹]
      · obtain ⟨M, hM, hlt⟩ : ∃ M, Braid.HurwitzReach (P ++ a :: b :: R) M ∧
            (M.map norm).sum < ((P ++ a :: b :: R).map norm).sum := by
          rcases not_and_or.1 h1 with h2 | h2
          · refine ⟨P ++ (a * b * a⁻¹) :: a :: R, Braid.HurwitzReach.append_left
              (Braid.HurwitzReach.single (L := a :: b :: R) (i := 0) true (by simp)) P, ?_⟩
            simp
            omega
          · refine ⟨P ++ b :: (b⁻¹ * a * b) :: R, Braid.HurwitzReach.append_left
              (Braid.HurwitzReach.single (L := a :: b :: R) (i := 0) false (by simp)) P, ?_⟩
            simp
            omega
        obtain ⟨Y, hY, hr⟩ := ih _ hlt M (hM.forall_mem conj' hL) (hM.prod_eq.trans h) rfl
        exact ⟨Y, hY, hM.trans hr⟩

end FreeGroup
