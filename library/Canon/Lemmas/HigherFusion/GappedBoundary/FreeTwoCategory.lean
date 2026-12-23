/-
The 2-morphisms of the walking monad with two modules and of the walking adjunction, by generators
and relations.
-/
import Canon.HigherFusion.GappedBoundary.BarShape
import Canon.Lemmas.HigherFusion.GappedBoundary.WordDerivation

/-!
# The cells are those of free 2-categories

The 2-morphisms of the walking monad with a left and a right module, and those of the walking
adjunction, are given as monotone maps of letters.  They are the composites of the units and
products of the monad and of the actions on the modules, or of the units and counits of the
adjunction, put at any place of a word, and two composites are equal exactly when the laws of
monads and modules, or the triangle identities, and the exchange of steps at different places lead
from one to the other.  So the two 2-categories are free.

## Main results

* `HigherFusion.MonadModulesCell.exists_equiv_moduleDerivations`
* `HigherFusion.FreeAdjunctionCell.exists_equiv_adjunctionDerivations`
-/

open HigherFusion.WordDerivation

namespace HigherFusion

/-- In a string of two objects only the first one lies before another one. -/
theorem eq_of_lt {i j : Fin 2} (h : i < j) : i = 0 ∧ j = 1 := by
  revert i j
  decide

/-- The lengths of the words of a 2-morphism from `n` letters to `m` letters, when the identity of
the object `i` has `c i` letters. -/
def wordLen (n m : ℕ) (c : Fin 2 → ℕ) (r i j : Fin 2) : ℕ :=
  if i < j then if r = 0 then n else m else c i

/-- The maps of letters of a 2-morphism made by steps. -/
def wordMap (l : List (ℕ × Bool)) (r s i j : Fin 2) (x : ℕ) : ℕ :=
  if i < j ∧ r < s then carry l x else x

section

variable {p q r' : Prop} {n m : ℕ} {c : Fin 2 → ℕ} {l : List (ℕ × Bool)} {r s t i j : Fin 2} {x : ℕ}

theorem wordMap_lt (hl : IsDerivation p q r' m n l) (h : r ≤ s) (hx : x < wordLen n m c r i j) :
    wordMap l r s i j x < wordLen n m c s i j := by
  have := @IsDerivation.carry_lt _ _ _ _ _ _ hl x
  fin_cases r <;> fin_cases s <;> simp_all [wordMap, wordLen]
  grind

theorem wordMap_mono (hl : IsDerivation p q r' m n l) {y : ℕ} (hx : x ≤ y) :
    wordMap l r s i j x ≤ wordMap l r s i j y := by
  have := hl.carry_mono hx
  unfold wordMap
  split_ifs <;> assumption

theorem wordMap_trans (h : r ≤ s) (h' : s ≤ t) :
    wordMap l r t i j x = wordMap l s t i j (wordMap l r s i j x) := by
  unfold wordMap
  fin_cases r <;> fin_cases s <;> fin_cases t <;>
    first | exact absurd h (by decide) | exact absurd h' (by decide) | simp

end

/-! ### The walking monad with two modules -/

namespace MonadModulesCell

/-- The 2-morphism made by a derivation from the 1-morphism `v`. -/
def ofDerivation (v : MonadModulesCell 1 0) {m : ℕ} {l : List (ℕ × Bool)}
    (hl : IsDerivation (v.obj 0 = 0) (v.obj 1 = 2) (v.obj 0 = 0 ∧ v.obj 1 = 2) m
      (v.len 0 0 1 (by decide)) l) : MonadModulesCell 1 1 where
  obj := v.obj
  obj_monotone := v.obj_monotone
  len r i j _ := wordLen (v.len 0 0 1 (by decide)) m 0 r i j
  map r s hrs i j hij := ⟨fun x => ⟨wordMap l r s i j x, wordMap_lt hl hrs x.isLt⟩,
    fun _ _ h => wordMap_mono hl h⟩
  len_add r i j k h h' := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [wordLen]
  map_refl r i j h x := Fin.ext (by simp [wordMap])
  map_trans r s t h h' i j hij x := Fin.ext (wordMap_trans h h')
  map_fst r s h i j k hij hjk x y e := by
    show wordMap l r s i j x = wordMap l r s i k y
    have hx : (x : ℕ) < wordLen _ m 0 r i j := x.isLt
    rw [← e]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [wordMap, wordLen]
  map_snd r s h i j k hij hjk x y e := by
    show wordMap l r s i k y = wordLen _ m 0 s i j + wordMap l r s j k x
    have hx : (x : ℕ) < wordLen _ m 0 r j k := x.isLt
    rw [e]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [wordMap, wordLen]
  first_pos r i j h hi hj := by
    have h₁ := v.first_pos 0 0 1 (by decide)
    have h₂ := hl.carry_lt (x := 0)
    fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all [wordLen]
    omega
  map_first r s h i j hij x hi hj hx := by
    have := hl.carry_zero
    fin_cases i <;> fin_cases j <;> simp_all [wordMap]
  last_pos r i j h hi hj := by
    have h₁ := v.last_pos 0 0 1 (by decide)
    have h₂ := hl.carry_lt (x := 0)
    fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all [wordLen]
    omega
  map_last r s h i j hij x hi hj hx := by
    show wordMap l r s i j x + 1 = wordLen _ m 0 s i j
    have hx' : (x : ℕ) + 1 = wordLen _ m 0 r i j := hx
    have := @IsDerivation.carry_last _ _ _ _ _ _ hl
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> simp_all [wordMap, wordLen]
  two_le r i j h hi hj := by
    have h₁ := v.two_le 0 0 1 (by decide)
    have h₂ := hl.two_le
    fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all [wordLen]
  len_idle r i j h hi hj := by
    have h₁ := v.len_idle 0 0 1 (by decide)
    have h₂ := hl.eq_zero
    have h₃ : ∀ a b : Fin 3, a ≠ 1 → a = b → a = 0 ∨ b = 2 := by decide
    fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all [wordLen]

/-- A 2-morphism between words is determined by its map of letters. -/
theorem ext_of_map {w w' : MonadModulesCell 1 1} (ho : w.obj = w'.obj)
    (hl : ∀ r, w.len r 0 1 (by decide) = w'.len r 0 1 (by decide))
    (hm : ∀ (x : Fin (w.len 0 0 1 (by decide))) (y : Fin (w'.len 0 0 1 (by decide))), (x : ℕ) = y →
      (w.map 0 1 (by decide) 0 1 (by decide) x : ℕ) = w'.map 0 1 (by decide) 0 1 (by decide) y) :
    w = w' := by
  refine ext_of_val ho ?_ fun r s h i j h' x y e => ?_
  · funext r i j h
    fin_cases i <;> fin_cases j
    · exact (w.len_self r 0).trans (w'.len_self r 0).symm
    · exact hl r
    · exact absurd h (by decide)
    · exact (w.len_self r 1).trans (w'.len_self r 1).symm
  · obtain rfl | hij := h'.eq_or_lt
    · have := x.isLt
      have := w.len_self r i
      omega
    obtain ⟨rfl, rfl⟩ := eq_of_lt hij
    obtain rfl | hrs := h.eq_or_lt
    · rw [w.map_refl, w'.map_refl, e]
    obtain ⟨rfl, rfl⟩ := eq_of_lt hrs
    exact hm x y e

/-- The map of letters of a 2-morphism, as a map of numbers. -/
def letterMap (w : MonadModulesCell 1 1) (x : ℕ) : ℕ :=
  if h : x < w.len 0 0 1 (by decide) then w.map 0 1 (by decide) 0 1 (by decide) ⟨x, h⟩ else 0

/-- Every 2-morphism is made by a derivation. -/
theorem exists_derivation (w : MonadModulesCell 1 1) :
    ∃ l, IsDerivation (w.obj 0 = 0) (w.obj 1 = 2) (w.obj 0 = 0 ∧ w.obj 1 = 2)
        (w.len 1 0 1 (by decide)) (w.len 0 0 1 (by decide)) l ∧
      ∀ x < w.len 0 0 1 (by decide), carry l x = w.letterMap x := by
  refine WordDerivation.exists_derivation (fun x y hxy hy => ?_) (fun x hx => ?_) (fun h₀ hm => ?_)
    (fun h₁ hm => ?_) fun h => ⟨h.2, w.two_le 1 0 1 _ h.1 h.2⟩
  · rw [letterMap, letterMap, dif_pos hy, dif_pos (hxy.trans_lt hy)]
    exact (w.map 0 1 (by decide) 0 1 (by decide)).monotone hxy
  · rw [letterMap, dif_pos hx]
    exact Fin.isLt _
  · have h₁ : w.obj 1 ≠ 0 := fun h => by
      have := w.len_idle 1 0 1 (by decide) (by rw [h₀]; decide) (h₀.trans h.symm)
      omega
    have hn := w.first_pos 0 0 1 (by decide) h₀ h₁
    exact ⟨0, hn, (dif_pos hn).trans (w.map_first 0 1 _ 0 1 _ ⟨0, hn⟩ h₀ h₁ rfl)⟩
  · have h₀ : w.obj 0 ≠ 2 := fun h => by
      have := w.len_idle 1 0 1 (by decide) (by rw [h]; decide) (h.trans h₁.symm)
      omega
    have hn := w.last_pos 0 0 1 (by decide) h₀ h₁
    refine ⟨w.len 0 0 1 (by decide) - 1, by omega, ?_⟩
    rw [letterMap, dif_pos (by omega)]
    exact w.map_last 0 1 _ 0 1 _ ⟨_, by omega⟩ h₀ h₁ (by simp only; omega)

/-- **The cells of `HigherFusion.MonadModulesCell` are those of the free 2-category on a monad with
a left and a right module.**  The 2-morphisms from a word `v` to a word of `m` letters are the
composites of units, products and actions put between the letters, modulo the laws of monads and
modules and the exchange of steps at different places.

A new letter is a unit and never lies outside the letters of the modules; two neighbouring letters
are multiplied by the product or act on one another, and the letters of the two modules, which
cannot be multiplied, stay apart. -/
theorem exists_equiv_moduleDerivations (v : MonadModulesCell 1 0) (m : ℕ) :
    ∃ e : Quot (fun l l' : {l // IsDerivation (v.obj 0 = 0) (v.obj 1 = 2)
          (v.obj 0 = 0 ∧ v.obj 1 = 2) m (v.len 0 0 1 (by decide)) l} => Law l.1 l'.1) ≃
        {w : MonadModulesCell 1 1 // w.obj = v.obj ∧
          w.len 0 0 1 (by decide) = v.len 0 0 1 (by decide) ∧ w.len 1 0 1 (by decide) = m},
      ∀ l (x : Fin _), ((e (.mk _ l)).1.map 0 1 (by decide) 0 1 (by decide) x : ℕ) =
        carry l.1 x := by
  refine ⟨.ofBijective (Quot.lift (fun l => ⟨ofDerivation v l.2, rfl, rfl, rfl⟩) ?_) ⟨?_, ?_⟩,
    fun l (x : Fin (v.len 0 0 1 (by decide))) => rfl⟩
  · rintro l l' (h : Law _ _)
    refine Subtype.ext (ext_of_map rfl (fun r => rfl) fun x y e => ?_)
    show carry l.1 x = carry l'.1 y
    rw [h.carry_eq, e]
  · rintro ⟨l⟩ ⟨l'⟩ h
    refine mk_eq_of_carry_eq (fun h => h.2) l l' fun x hx => ?_
    have h := congrArg (fun w => w.1.letterMap x) h
    exact (dif_pos hx).symm.trans (h.trans (dif_pos hx))
  · rintro ⟨w, ho, h₁, rfl⟩
    obtain ⟨l, hl, h⟩ := w.exists_derivation
    refine ⟨.mk _ ⟨l, by rwa [← ho, ← h₁]⟩, Subtype.ext (ext_of_map ho.symm ?_ fun x y e => ?_)⟩
    · intro r
      fin_cases r
      · exact h₁.symm
      · rfl
    · exact (congrArg (carry l) e).trans ((h y y.isLt).trans (dif_pos y.isLt))

end MonadModulesCell

/-! ### The walking adjunction -/

namespace FreeAdjunctionCell

/-- The 2-morphism made by a derivation from the 1-morphism `v`. -/
def ofDerivation (v : FreeAdjunctionCell 1 0) {m : ℕ} {l : List (ℕ × Bool)}
    (hl : IsDerivation (v.obj 0 = 2) (v.obj 1 = 2) False m (v.len 0 0 1 (by decide)) l) :
    FreeAdjunctionCell 1 1 where
  obj := v.obj
  obj_ne_zero := v.obj_ne_zero
  len r i j _ := wordLen (v.len 0 0 1 (by decide)) m (fun i => if v.obj i = 2 then 1 else 0) r i j
  map r s hrs i j hij := ⟨fun x => ⟨wordMap l r s i j x, wordMap_lt hl hrs x.isLt⟩,
    fun _ _ h => wordMap_mono hl h⟩
  len_self r i := by simp [wordLen]
  len_add r i j k h h' := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [wordLen, Nat.add_comm]
  map_refl r i j h x := Fin.ext (by simp [wordMap])
  map_trans r s t h h' i j hij x := Fin.ext (wordMap_trans h h')
  map_fst r s h i j k hij hjk x y e := by
    show wordMap l r s i j x = wordMap l r s i k y
    have hx : (x : ℕ) < wordLen _ m (fun i => if v.obj i = 2 then 1 else 0) r i j := x.isLt
    have h₀ := hl.carry_zero
    rw [← e]
    generalize (x : ℕ) = a at hx
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [wordMap, wordLen]
    split_ifs at hx with h₂
    · obtain rfl : a = 0 := by omega
      exact fun _ => (h₀ h₂).symm
    · omega
  map_snd r s h i j k hij hjk x y e := by
    show wordMap l r s i k y + _ =
      wordLen _ m (fun i => if v.obj i = 2 then 1 else 0) s i j + wordMap l r s j k x
    have hx : (x : ℕ) < wordLen _ m (fun i => if v.obj i = 2 then 1 else 0) r j k := x.isLt
    have e : (y : ℕ) + _ = wordLen _ m (fun i => if v.obj i = 2 then 1 else 0) r i j + x := e
    have h₁ := @IsDerivation.carry_last _ _ _ _ _ _ hl
    generalize (x : ℕ) = a at hx e
    generalize (y : ℕ) = b at e
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [wordMap, wordLen]
    · obtain rfl : b = a := by omega
      exact Nat.add_comm _ _
    · split_ifs at hx with h₂
      · obtain rfl : a = 0 := by omega
        fin_cases r <;> fin_cases s <;> simp_all
      · omega
  first_pos r i j h hi := by
    have h₁ := v.first_pos 0 0 1 (by decide)
    have h₂ := hl.carry_lt (x := 0)
    fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all [wordLen]
    omega
  map_first r s h i j hij x hi hx := by
    have := hl.carry_zero
    fin_cases i <;> fin_cases j <;> simp_all [wordMap]
  last_pos r i j h hj := by
    have h₁ := v.last_pos 0 0 1 (by decide)
    have h₂ := hl.carry_lt (x := 0)
    fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all [wordLen]
    omega
  map_last r s h i j hij x hj hx := by
    show wordMap l r s i j x + 1 =
      wordLen _ m (fun i => if v.obj i = 2 then 1 else 0) s i j
    have hx' : (x : ℕ) + 1 = wordLen _ m (fun i => if v.obj i = 2 then 1 else 0) r i j := hx
    have := @IsDerivation.carry_last _ _ _ _ _ _ hl
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> simp_all [wordMap, wordLen]

/-- A 2-morphism between words is determined by its map of letters. -/
theorem ext_of_map {w w' : FreeAdjunctionCell 1 1} (ho : w.obj = w'.obj)
    (hl : ∀ r, w.len r 0 1 (by decide) = w'.len r 0 1 (by decide))
    (hm : ∀ (x : Fin (w.len 0 0 1 (by decide))) (y : Fin (w'.len 0 0 1 (by decide))), (x : ℕ) = y →
      (w.map 0 1 (by decide) 0 1 (by decide) x : ℕ) = w'.map 0 1 (by decide) 0 1 (by decide) y) :
    w = w' := by
  refine ext_of_val ho ?_ fun r s h i j h' x y e => ?_
  · funext r i j h
    fin_cases i <;> fin_cases j
    · exact (w.len_self r 0).trans (ho ▸ (w'.len_self r 0).symm)
    · exact hl r
    · exact absurd h (by decide)
    · exact (w.len_self r 1).trans (ho ▸ (w'.len_self r 1).symm)
  · obtain rfl | hij := h'.eq_or_lt
    · have := x.isLt
      have := w.len_self r i
      have := (w.map r s h i i h' x).isLt
      have := w.len_self s i
      have := (w'.map r s h i i h' y).isLt
      have := w'.len_self s i
      split_ifs at * <;> omega
    obtain ⟨rfl, rfl⟩ := eq_of_lt hij
    obtain rfl | hrs := h.eq_or_lt
    · rw [w.map_refl, w'.map_refl, e]
    obtain ⟨rfl, rfl⟩ := eq_of_lt hrs
    exact hm x y e

/-- The map of letters of a 2-morphism, as a map of numbers. -/
def letterMap (w : FreeAdjunctionCell 1 1) (x : ℕ) : ℕ :=
  if h : x < w.len 0 0 1 (by decide) then w.map 0 1 (by decide) 0 1 (by decide) ⟨x, h⟩ else 0

/-- Every 2-morphism is made by a derivation. -/
theorem exists_derivation (w : FreeAdjunctionCell 1 1) :
    ∃ l, IsDerivation (w.obj 0 = 2) (w.obj 1 = 2) False (w.len 1 0 1 (by decide))
        (w.len 0 0 1 (by decide)) l ∧ ∀ x < w.len 0 0 1 (by decide), carry l x = w.letterMap x := by
  refine WordDerivation.exists_derivation (fun x y hxy hy => ?_) (fun x hx => ?_) (fun h₀ _ => ?_)
    (fun h₁ _ => ?_) False.elim
  · rw [letterMap, letterMap, dif_pos hy, dif_pos (hxy.trans_lt hy)]
    exact (w.map 0 1 (by decide) 0 1 (by decide)).monotone hxy
  · rw [letterMap, dif_pos hx]
    exact Fin.isLt _
  · have hn := w.first_pos 0 0 1 (by decide) h₀
    exact ⟨0, hn, (dif_pos hn).trans (w.map_first 0 1 _ 0 1 _ ⟨0, hn⟩ h₀ rfl)⟩
  · have hn := w.last_pos 0 0 1 (by decide) h₁
    refine ⟨w.len 0 0 1 (by decide) - 1, by omega, ?_⟩
    rw [letterMap, dif_pos (by omega)]
    exact w.map_last 0 1 _ 0 1 _ ⟨_, by omega⟩ h₁ (by simp only; omega)

/-- **The cells of `HigherFusion.FreeAdjunctionCell` are those of the free adjunction.**  The
2-morphisms from a word `v` to a word of `m` letters are the composites of units and counits put
between the letters, modulo the triangle identities and the exchange of steps at different places.

A new letter is a unit, and the counit makes one letter out of two neighbouring ones: it stands at
the object `2` between them.  So the first two laws are the triangle identities, and the third one
exchanges two counits. -/
theorem exists_equiv_adjunctionDerivations (v : FreeAdjunctionCell 1 0) (m : ℕ) :
    ∃ e : Quot (fun l l' : {l // IsDerivation (v.obj 0 = 2) (v.obj 1 = 2) False m
          (v.len 0 0 1 (by decide)) l} => Law l.1 l'.1) ≃
        {w : FreeAdjunctionCell 1 1 // w.obj = v.obj ∧
          w.len 0 0 1 (by decide) = v.len 0 0 1 (by decide) ∧ w.len 1 0 1 (by decide) = m},
      ∀ l (x : Fin _), ((e (.mk _ l)).1.map 0 1 (by decide) 0 1 (by decide) x : ℕ) =
        carry l.1 x := by
  refine ⟨.ofBijective (Quot.lift (fun l => ⟨ofDerivation v l.2, rfl, rfl, rfl⟩) ?_) ⟨?_, ?_⟩,
    fun l (x : Fin (v.len 0 0 1 (by decide))) => rfl⟩
  · rintro l l' (h : Law _ _)
    refine Subtype.ext (ext_of_map rfl (fun r => rfl) fun x y e => ?_)
    show carry l.1 x = carry l'.1 y
    rw [h.carry_eq, e]
  · rintro ⟨l⟩ ⟨l'⟩ h
    refine mk_eq_of_carry_eq False.elim l l' fun x hx => ?_
    have h := congrArg (fun w => w.1.letterMap x) h
    exact (dif_pos hx).symm.trans (h.trans (dif_pos hx))
  · rintro ⟨w, ho, h₁, rfl⟩
    obtain ⟨l, hl, h⟩ := w.exists_derivation
    refine ⟨.mk _ ⟨l, by rwa [← ho, ← h₁]⟩, Subtype.ext (ext_of_map ho.symm ?_ fun x y e => ?_)⟩
    · intro r
      fin_cases r
      · exact h₁.symm
      · rfl
    · exact (congrArg (carry l) e).trans ((h y y.isLt).trans (dif_pos y.isLt))

end FreeAdjunctionCell

end HigherFusion
