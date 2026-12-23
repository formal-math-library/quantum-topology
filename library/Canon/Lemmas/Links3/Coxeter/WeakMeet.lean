/-
Two elements of a Coxeter group have a greatest common prefix.
-/
import Canon.Lemmas.Links3.Coxeter.Matsumoto
import Canon.Published3.Coxeter.WeakOrder

/-!
# Meets in the weak order

* `Published3.Coxeter.exists_meet`: two elements of a Coxeter group have a greatest lower bound in
  the weak order.
-/

namespace Published3.Coxeter

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem simple_le_iff {i : B} {w : W} :
    (weakOrder cs).le (cs.simple i) w ↔ cs.IsLeftDescent w i := by
  change _ + _ = _ ↔ _
  rw [cs.isLeftDescent_iff, cs.inv_simple, cs.length_simple, add_comm]

variable {cs}

/-- A left descent of a prefix is a left descent of the element. -/
theorem isLeftDescent_of_le {i : B} {v w : W} (h : (weakOrder cs).le v w)
    (hv : cs.IsLeftDescent v i) : cs.IsLeftDescent w i :=
  (simple_le_iff cs).1 ((weakOrder cs).le_trans _ _ _ ((simple_le_iff cs).2 hv) h)

/-- A common left descent can be cancelled. -/
theorem simple_mul_le_simple_mul_iff {i : B} {v w : W} (hv : cs.IsLeftDescent v i)
    (hw : cs.IsLeftDescent w i) :
    (weakOrder cs).le (cs.simple i * v) (cs.simple i * w) ↔ (weakOrder cs).le v w := by
  have hv' := cs.isLeftDescent_iff.1 hv
  have hw' := cs.isLeftDescent_iff.1 hw
  change _ + _ = _ ↔ _ + _ = _
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  omega

/-- The first letter of a reduced word is a left descent. -/
theorem isLeftDescent_of_isReduced_cons {i : B} {ω : List B} (h : cs.IsReduced (i :: ω)) :
    cs.IsLeftDescent (cs.wordProd (i :: ω)) i := by
  have h1 : cs.length (cs.wordProd ω) = ω.length := (h.drop 1).eq
  rw [cs.isLeftDescent_iff, h.eq, wordProd_cons, cs.simple_mul_simple_cancel_left, h1,
    List.length_cons]

/-- Two left descents of an element have a common prefix with both as left descents. -/
theorem exists_dihedral {i j : B} {w : W} (hi : cs.IsLeftDescent w i)
    (hj : cs.IsLeftDescent w j) : ∃ u, cs.IsLeftDescent u i ∧ cs.IsLeftDescent u j ∧
      ∀ w, cs.IsLeftDescent w i → cs.IsLeftDescent w j → (weakOrder cs).le u w := by
  have key : ∀ w, cs.IsLeftDescent w i → cs.IsLeftDescent w j → M i j ≠ 0 ∧
      cs.IsReduced (braidWord M i j) ∧ (weakOrder cs).le (cs.wordProd (braidWord M i j)) w := by
    intro w hi hj
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    obtain ⟨h0, ω', -, hr, he⟩ := exists_braidWord_append cs hω (T := Set.univ)
      (fun x _ => Set.mem_univ x) hi hj
    have h1 : cs.IsReduced (braidWord M i j) := by
      have h := hr.take (braidWord M i j).length
      rwa [List.take_left] at h
    have h2 : cs.IsReduced ω' := by
      have h := hr.drop (braidWord M i j).length
      rwa [List.drop_left] at h
    refine ⟨h0, h1, ?_⟩
    change _ + _ = _
    rw [← he, hr.eq, wordProd_append, inv_mul_cancel_left, h1.eq, h2.eq, List.length_append]
  obtain ⟨h0, hr, -⟩ := key w hi hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hd {a b : B} (hab : M a b = k + 1) (h : cs.IsReduced (braidWord M a b)) :
      cs.IsLeftDescent (cs.wordProd (braidWord M a b)) (if Even k then b else a) := by
    rw [braidWord, hab, alternatingWord_succ'] at h ⊢
    exact isLeftDescent_of_isReduced_cons h
  have hr' : cs.IsReduced (braidWord M j i) := by
    rw [CoxeterSystem.IsReduced, ← cs.wordProd_braidWord_eq, hr.eq, braidWord, braidWord,
      length_alternatingWord, length_alternatingWord, M.symmetric i j]
  have h1 := hd hk hr
  have h2 := hd ((M.symmetric j i).trans hk) hr'
  rw [← cs.wordProd_braidWord_eq] at h2
  refine ⟨cs.wordProd (braidWord M i j), ?_, ?_, fun w hi hj => (key w hi hj).2.2⟩
  · split_ifs at h1 h2 with he
    · exact h2
    · exact h1
  · split_ifs at h1 h2 with he
    · exact h1
    · exact h2

variable (cs)

/-- Two common prefixes of two elements are prefixes of a third one. -/
theorem exists_common_prefix (n : ℕ) {y z a b : W} (hn : cs.length y ≤ n)
    (hay : (weakOrder cs).le a y) (haz : (weakOrder cs).le a z) (hby : (weakOrder cs).le b y)
    (hbz : (weakOrder cs).le b z) : ∃ d, (weakOrder cs).le d y ∧ (weakOrder cs).le d z ∧
      (weakOrder cs).le a d ∧ (weakOrder cs).le b d := by
  let := weakOrder cs
  induction n generalizing y z a b with
  | zero =>
    have hle (v : W) (h : v ≤ y) : v = 1 := by
      have h' : cs.length v + _ = _ := h
      exact cs.length_eq_zero_iff.1 (by omega)
    rw [hle a hay, hle b hby] at *
    exact ⟨1, hay, haz, le_refl _, le_refl _⟩
  | succ n ih =>
    have same {i : B} {a b : W} (hay : a ≤ y) (haz : a ≤ z) (hby : b ≤ y) (hbz : b ≤ z)
        (ha : cs.IsLeftDescent a i) (hb : cs.IsLeftDescent b i) :
        ∃ d, d ≤ y ∧ d ≤ z ∧ a ≤ d ∧ b ≤ d := by
      have hy := isLeftDescent_of_le hay ha
      have hz := isLeftDescent_of_le haz ha
      obtain ⟨d, h1, h2, h3, h4⟩ := ih (y := cs.simple i * y) (z := cs.simple i * z)
        (by have := cs.isLeftDescent_iff.1 hy; omega)
        ((simple_mul_le_simple_mul_iff ha hy).2 hay) ((simple_mul_le_simple_mul_iff ha hz).2 haz)
        ((simple_mul_le_simple_mul_iff hb hy).2 hby) ((simple_mul_le_simple_mul_iff hb hz).2 hbz)
      have hd : cs.IsLeftDescent (cs.simple i * d) i := by
        rw [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
        exact fun h => cs.isLeftDescent_iff_not_isLeftDescent_mul.1 hy (isLeftDescent_of_le h1 h)
      refine ⟨cs.simple i * d, (simple_mul_le_simple_mul_iff hd hy).1 ?_,
        (simple_mul_le_simple_mul_iff hd hz).1 ?_, (simple_mul_le_simple_mul_iff ha hd).1 ?_,
        (simple_mul_le_simple_mul_iff hb hd).1 ?_⟩ <;>
      rwa [cs.simple_mul_simple_cancel_left]
    by_cases ha : a = 1
    · subst ha
      exact ⟨b, hby, hbz, (by change _ + _ = _; simp), le_refl b⟩
    by_cases hb : b = 1
    · subst hb
      exact ⟨a, hay, haz, le_refl a, (by change _ + _ = _; simp)⟩
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one ha
    obtain ⟨j, hj⟩ := cs.exists_leftDescent_of_ne_one hb
    obtain ⟨u, hui, huj, hu⟩ := exists_dihedral (isLeftDescent_of_le hay hi)
      (isLeftDescent_of_le hby hj)
    have huy := hu y (isLeftDescent_of_le hay hi) (isLeftDescent_of_le hby hj)
    have huz := hu z (isLeftDescent_of_le haz hi) (isLeftDescent_of_le hbz hj)
    obtain ⟨d, h1, h2, h3, h4⟩ := same hay haz huy huz hi hui
    obtain ⟨e, h5, h6, h7, h8⟩ := same h1 h2 hby hbz (isLeftDescent_of_le h4 huj) hj
    exact ⟨e, h5, h6, h3.trans h7, h8⟩

/-- Two elements of a Coxeter group have a greatest lower bound in the weak order. -/
theorem exists_meet (v w : W) : ∃ m, (weakOrder cs).le m v ∧ (weakOrder cs).le m w ∧
    ∀ u, (weakOrder cs).le u v → (weakOrder cs).le u w → (weakOrder cs).le u m := by
  let := weakOrder cs
  classical
  let P : ℕ → Prop := fun k => ∃ u, u ≤ v ∧ u ≤ w ∧ cs.length u = k
  have hle {u : W} (h : u ≤ v) : cs.length u ≤ cs.length v := by
    have h' : cs.length u + _ = _ := h
    omega
  have h0 : P 0 := ⟨1, (by change _ + _ = _; simp), (by change _ + _ = _; simp), cs.length_one⟩
  obtain ⟨m, hmv, hmw, hm⟩ := Nat.findGreatest_spec (Nat.zero_le (cs.length v)) h0
  refine ⟨m, hmv, hmw, fun u huv huw => ?_⟩
  obtain ⟨d, hdv, hdw, hmd, hud⟩ := exists_common_prefix cs _ le_rfl hmv hmw huv huw
  have h1 : cs.length d ≤ cs.length m := hm ▸ Nat.le_findGreatest (hle hdv) ⟨d, hdv, hdw, rfl⟩
  have h2 : cs.length m + cs.length (m⁻¹ * d) = cs.length d := hmd
  have h3 : m = d := inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 (by omega))
  rwa [h3]

end Published3.Coxeter
