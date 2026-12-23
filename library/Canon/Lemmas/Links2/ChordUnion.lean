/-
The disjoint union of chord diagrams, on Gauss codes.
-/
import Canon.Lemmas.ChordDiagram.Relabel

/-!
# Disjoint unions of Gauss codes

A chord diagram on `a` circles and one on `b` circles lie side by side on `a + b` circles.  On Gauss
codes the words are listed one after the other, with the names of the chords made different.  The
resulting diagram does not depend on the codes, and a four-term combination in one of the two
diagrams gives a four-term combination of the unions.
-/

noncomputable section

namespace Published2.ChordUnion

open ChordDiagram Finsupp

variable {a b : ℕ}

/-- The Gauss code of a disjoint union: the words of `u`, whose letters get even names, followed by
the words of `v`, whose letters get odd names. -/
def words (u : Fin a → List ℕ) (v : Fin b → List ℕ) : Fin (a + b) → List ℕ :=
  Fin.append (fun c => (u c).map fun x => 2 * x) fun c => (v c).map fun x => 2 * x + 1

/-- The words of the first code. -/
@[simp]
theorem words_castAdd (u : Fin a → List ℕ) (v : Fin b → List ℕ) (c : Fin a) :
    words u v (Fin.castAdd b c) = (u c).map fun x => 2 * x :=
  Fin.append_left _ _ c

/-- The words of the second code. -/
@[simp]
theorem words_natAdd (u : Fin a → List ℕ) (v : Fin b → List ℕ) (c : Fin b) :
    words u v (Fin.natAdd a c) = (v c).map fun x => 2 * x + 1 :=
  Fin.append_right _ _ c

/-- How often a letter occurs in a disjoint union. -/
theorem count_flat_words (u : Fin a → List ℕ) (v : Fin b → List ℕ) (x : ℕ) :
    (flat (words u v)).count x =
      (∑ c, ((u c).map fun x => 2 * x).count x) + ∑ c, ((v c).map fun x => 2 * x + 1).count x := by
  rw [count_flat, Fin.sum_univ_add]
  simp only [words_castAdd, words_natAdd]

/-- An even letter occurs in a disjoint union as often as its half in the first code. -/
theorem count_flat_words_even (u : Fin a → List ℕ) (v : Fin b → List ℕ) (x : ℕ) :
    (flat (words u v)).count (2 * x) = (flat u).count x := by
  rw [count_flat_words, count_flat]
  have h : ∀ c, ((v c).map fun x => 2 * x + 1).count (2 * x) = 0 := fun c => by
    rw [List.count_eq_zero, List.mem_map]
    rintro ⟨y, -, hy⟩
    omega
  simp only [h, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun c _ => List.count_map_of_injective _ _ injective_two_mul x

/-- An odd letter occurs in a disjoint union as often as in the second code. -/
theorem count_flat_words_odd (u : Fin a → List ℕ) (v : Fin b → List ℕ) (x : ℕ) :
    (flat (words u v)).count (2 * x + 1) = (flat v).count x := by
  rw [count_flat_words, count_flat]
  have h : ∀ c, ((u c).map fun x => 2 * x).count (2 * x + 1) = 0 := fun c => by
    rw [List.count_eq_zero, List.mem_map]
    rintro ⟨y, -, hy⟩
    omega
  simp only [h, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun c _ => List.count_map_of_injective _ _ injective_two_mul_add_one x

/-- The disjoint union of two Gauss codes is a Gauss code. -/
theorem isCode_words {u : Fin a → List ℕ} {v : Fin b → List ℕ} (hu : IsCode u) (hv : IsCode v) :
    IsCode (words u v) := by
  rw [isCode_iff_count] at hu hv ⊢
  intro x
  obtain ⟨y, rfl | rfl⟩ := x.even_or_odd'
  · rw [count_flat_words_even]
    exact hu y
  · rw [count_flat_words_odd]
    exact hv y

/-- The letters of a disjoint union. -/
theorem mem_flat_words {u : Fin a → List ℕ} {v : Fin b → List ℕ} {x : ℕ}
    (h : x ∈ flat (words u v)) : (∃ y ∈ flat u, x = 2 * y) ∨ ∃ y ∈ flat v, x = 2 * y + 1 := by
  obtain ⟨y, rfl | rfl⟩ := x.even_or_odd'
  · rw [← List.count_pos_iff, count_flat_words_even, List.count_pos_iff] at h
    exact Or.inl ⟨y, h, rfl⟩
  · rw [← List.count_pos_iff, count_flat_words_odd, List.count_pos_iff] at h
    exact Or.inr ⟨y, h, rfl⟩

/-- Two Gauss codes of the same diagrams have disjoint unions with the same diagram. -/
theorem mk_words_congr {u u' : Fin a → List ℕ} {v v' : Fin b → List ℕ} (hu : IsCode u)
    (hu' : IsCode u') (hv : IsCode v) (hv' : IsCode v')
    (h₁ : OnCircles.mk u' hu' = OnCircles.mk u hu) (h₂ : OnCircles.mk v' hv' = OnCircles.mk v hv) :
    OnCircles.mk (words u' v') (isCode_words hu' hv') =
      OnCircles.mk (words u v) (isCode_words hu hv) := by
  obtain ⟨r, f, hf, hr⟩ := (OnCircles.mk_eq_mk_iff hu hu').1 h₁
  obtain ⟨s, g, hg, hs⟩ := (OnCircles.mk_eq_mk_iff hv hv').1 h₂
  refine (OnCircles.mk_eq_mk_iff _ _).2 ⟨Fin.append r s,
    fun x => if x % 2 = 0 then 2 * f (x / 2) else 2 * g (x / 2) + 1, fun x hx y hy hxy => ?_,
    fun c => ?_⟩
  · dsimp only at hxy
    have e₀ : ∀ z, (2 * z) % 2 = 0 := fun z => by omega
    have e₁ : ∀ z, ¬ (2 * z + 1) % 2 = 0 := fun z => by omega
    have d₀ : ∀ z, 2 * z / 2 = z := fun z => by omega
    have d₁ : ∀ z, (2 * z + 1) / 2 = z := fun z => by omega
    obtain ⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩ := mem_flat_words hx <;>
      obtain ⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩ := mem_flat_words hy
    · rw [if_pos (e₀ _), if_pos (e₀ _), d₀, d₀] at hxy
      rw [hf x' hx' y' hy' (by omega)]
    · rw [if_pos (e₀ _), if_neg (e₁ _), d₀, d₁] at hxy
      omega
    · rw [if_neg (e₁ _), if_pos (e₀ _), d₀, d₁] at hxy
      omega
    · rw [if_neg (e₁ _), if_neg (e₁ _), d₁, d₁] at hxy
      rw [hg x' hx' y' hy' (by omega)]
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · rw [words_castAdd, words_castAdd, Fin.append_left, hr c, List.map_map, ← List.map_rotate,
        List.map_map]
      refine List.map_congr_left fun x _ => ?_
      have h0 : 2 * x % 2 = 0 := by omega
      have h1 : 2 * x / 2 = x := by omega
      simp only [Function.comp_apply, h0, h1, if_true]
    · rw [words_natAdd, words_natAdd, Fin.append_right, hs c, List.map_map, ← List.map_rotate,
        List.map_map]
      refine List.map_congr_left fun x _ => ?_
      have h0 : ¬ (2 * x + 1) % 2 = 0 := by omega
      have h1 : (2 * x + 1) / 2 = x := by omega
      simp only [Function.comp_apply, h0, h1, if_false]

/-- The number of chords of a disjoint union is the sum of the numbers of chords. -/
theorem order_mk_words {u : Fin a → List ℕ} {v : Fin b → List ℕ} (hu : IsCode u) (hv : IsCode v) :
    (OnCircles.mk (words u v) (isCode_words hu hv)).order =
      (OnCircles.mk u hu).order + (OnCircles.mk v hv).order := by
  have h1 := hu.length_flat
  have h2 := hv.length_flat
  rw [length_flat] at h1 h2
  rw [OnCircles.order_mk, OnCircles.order_mk, OnCircles.order_mk, Fin.sum_univ_add]
  simp only [words_castAdd, words_natAdd, List.length_map]
  omega

/-- Putting a letter into the first code puts its even name into the union. -/
theorem words_insertAt_left (u : Fin a → List ℕ) (v : Fin b → List ℕ) (c : Fin a) (i x : ℕ) :
    words (insertAt u c i x) v = insertAt (words u v) (Fin.castAdd b c) i (2 * x) := by
  funext d
  unfold insertAt
  refine Fin.addCases (fun d => ?_) (fun d => ?_) d
  · by_cases hd : d = c
    · subst hd
      rw [words_castAdd, Function.update_self, Function.update_self, words_castAdd,
        List.map_insertIdx]
    · rw [words_castAdd, Function.update_of_ne hd,
        Function.update_of_ne (fun h => hd (Fin.castAdd_injective a b h)), words_castAdd]
  · have h : Fin.natAdd a d ≠ Fin.castAdd b c := fun h => by
      have := congrArg Fin.val h
      have := c.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at *
      omega
    rw [words_natAdd, Function.update_of_ne h, words_natAdd]

/-- Putting a letter into the second code puts its odd name into the union. -/
theorem words_insertAt_right (u : Fin a → List ℕ) (v : Fin b → List ℕ) (c : Fin b) (i x : ℕ) :
    words u (insertAt v c i x) = insertAt (words u v) (Fin.natAdd a c) i (2 * x + 1) := by
  funext d
  unfold insertAt
  refine Fin.addCases (fun d => ?_) (fun d => ?_) d
  · have h : Fin.castAdd b d ≠ Fin.natAdd a c := fun h => by
      have := congrArg Fin.val h
      have := d.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at *
      omega
    rw [words_castAdd, Function.update_of_ne h, words_castAdd]
  · by_cases hd : d = c
    · subst hd
      rw [words_natAdd, Function.update_self, Function.update_self, words_natAdd,
        List.map_insertIdx]
    · rw [words_natAdd, Function.update_of_ne hd,
        Function.update_of_ne (fun h => hd (Fin.natAdd_injective b a h)), words_natAdd]

end Published2.ChordUnion

end
