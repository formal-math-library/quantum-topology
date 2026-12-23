/-
The colourings of a web that is seen in a closed web are its own.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.SquarePairs
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WordWebs

/-!
# What is seen of a colouring

The levels of a pair of heights that colours a web on all bricks are a colouring of its word of
rows. In a closed web in which the word is seen in a large square, a colouring is known if these
levels and all heights at the border of the square and outside are.

* `FoamCat.Sl2.AllWebs.Colours.isPath`: **the levels of a colouring.**
* `FoamCat.Sl2.AllWebs.eq_of_pairs_eq`: **a colouring is known from its levels.**
-/

open PresentedBicategory GlFoam.Brick

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {W : ℤ × ℤ → ℤ} {a : ℤ} {u : List Row} {b b' : Fin 2 → ℤ × ℤ → ℤ}

/-- **The levels of a colouring** of a web are a colouring of its rows. -/
theorem Colours.isPath (hb : Colours W b) (hu : HasRows W a u)
    (h₀ : ∃ n, ∀ i < n, ∀ p, b p (i, a + u.length) = 0) :
    IsPath fits rowStep (some fun i => W (i, a + u.length)) u (pairs b a (u.length + 1)) := by
  induction u generalizing a with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, add_zero] at h₀ ⊢
    refine ⟨⟨_, rfl⟩, fun p i => b p (i, a), rfl, ?_, fun p i => ?_, h₀⟩
    · simp only [hb.1]
    · simpa only [hb.1] using hb.2 p (i, a) (i - 1, a) (by simp [IsNearBrick])
  | cons r u ih =>
    have e : a + ((r :: u).length : ℤ) = a + 1 + u.length := by
      rw [List.length_cons]
      push_cast
      ring
    rw [e] at h₀ ⊢
    obtain ⟨h₁, c, h₂, h₃⟩ := ih hu.2 h₀
    exact ⟨⟨_, _, _, rfl, ⟨fun i => by simp only [hb.1, hu.1], hb.isNext a⟩, h₁⟩, c, h₂, h₃⟩

/-- Equal levels. -/
theorem eq_of_pairs_eq_pairs {n k : ℕ} (h : pairs b a n = pairs b' a n) (hk : k < n) (x : Fin 2)
    (i : ℤ) : b x (i, a + k) = b' x (i, a + k) := by
  induction n generalizing a k with
  | zero => simp at hk
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    cases k with
    | zero => simpa using congrFun (congrFun h₁ x) i
    | succ k =>
      have := ih h₂ (Nat.lt_of_succ_lt_succ hk)
      rwa [add_assoc, add_comm 1, ← Nat.cast_succ] at this

/-- Where two levels of a web are equal, so are those of a colouring. -/
theorem Colours.apply_eq (hb : Colours W b) {i j : ℤ} (h : W (i, j) = W (i, j + 1)) (x : Fin 2) :
    b x (i, j) = b x (i, j + 1) := by
  have := hb.2 x (i, j) (i, j + 1) (by simp [IsNearBrick])
  rw [h, sub_self, Follows, Int.sign_zero, or_self] at this
  omega

/-- **A colouring is known from its levels** in a large square and from its heights at the border
and outside. -/
theorem eq_of_pairs_eq {h : Level} {v : List Row} {n : ℕ} {H : ℤ × ℤ →₀ ℤ}
    (hH : ∀ p ∈ box n, H p = height h v p) (hn : ∀ p, height h v (nearest n p) = height h v p)
    {a a' : HeightFamily H 2} (hout : ∀ x, ∀ p : ℤ × ℤ, n ≤ |p.1| ∨ n ≤ |p.2| → a.1 x p = a'.1 x p)
    (hab : pairs (squarePair n a.1) 0 (v.length + 1) =
      pairs (squarePair n a'.1) 0 (v.length + 1)) : a = a' := by
  have hc := colours_squarePair hH hn a
  have hc' := colours_squarePair hH hn a'
  have hup : ∀ x i, ∀ k : ℕ, squarePair n a.1 x (i, -k) = squarePair n a'.1 x (i, -k) :=
    fun x i k => by
      induction k with
      | zero => simpa using eq_of_pairs_eq_pairs hab (Nat.succ_pos _) x i
      | succ k ih =>
        have e : height h v (i, -(k + 1 : ℕ)) = height h v (i, -(k + 1 : ℕ) + 1) := by
          rw [height_of_nonpos _ _ _ (by omega), height_of_nonpos _ _ _ (by omega)]
        rw [hc.apply_eq e, hc'.apply_eq e]
        simpa using ih
  have hdown : ∀ x i, ∀ k : ℕ, squarePair n a.1 x (i, k) = squarePair n a'.1 x (i, k) :=
    fun x i k => by
      induction k with
      | zero => simpa using hup x i 0
      | succ k ih =>
        rcases lt_or_ge k v.length with hk | hk
        · simpa using eq_of_pairs_eq_pairs hab (Nat.succ_lt_succ hk) x i
        · have e : height h v (i, k) = height h v (i, k + 1) := by
            rw [height_of_length_le _ _ (by omega), height_of_length_le _ _ (by omega)]
          rw [Nat.cast_succ, ← hc.apply_eq e, ← hc'.apply_eq e, ih]
  refine Subtype.ext (funext fun x => Finsupp.ext fun ⟨i, j⟩ => ?_)
  by_cases hp : (i, j) ∈ box n
  · have : squarePair n a.1 x (i, j) = squarePair n a'.1 x (i, j) := by
      obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg j
      exacts [hdown x i k, hup x i k]
    rwa [squarePair, squarePair, nearest_of_mem_box hp] at this
  · rw [mem_box] at hp
    exact hout x _ (by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; omega)

end FoamCat.Sl2.AllWebs
