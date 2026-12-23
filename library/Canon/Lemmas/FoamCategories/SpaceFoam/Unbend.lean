/-
Pictures of seams closed below.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Discs
import Canon.Lemmas.FoamCategories.SpaceFoam.LevelColours

/-!
# Pictures of seams closed below

The lower strands of a picture are bent upwards to its left side.  The picture is known when the
bent picture is known, and the colourings of both correspond.

## Main definitions

* `FoamCat.SpaceFoam.bend`: the bent picture.

## Main results

* `FoamCat.SpaceFoam.Equivalent.of_bend`: bent pictures are equivalent only if the pictures are.
* `FoamCat.SpaceFoam.isLevelColouring_of_bend`, `FoamCat.SpaceFoam.IsLevelColouring.exists_bend`:
  the colourings.
-/

namespace FoamCat.SpaceFoam

variable {ι K : Type*} {O : Finset ℕ} {x y : List ℕ} {D D' : List Layer}
  {E E' : List (Layer × ι × ℕ)} {i : ι}

/-- The picture `E` that starts from the word `x` is closed below by nested minima, whose left
halves are on its left; the minima get the name `i`. -/
def bend (i : ι) (x : List ℕ) (E : List (Layer × ι × ℕ)) : List (Layer × ι × ℕ) :=
  (cups x.reverse).map (fun l => (l, i, 0)) ++
    E.map fun l => ((x.reverse ++ l.1.1, l.1.2.1, l.1.2.2), l.2)

theorem map_fst_bend : (bend i x E).map Prod.fst =
    cups x.reverse ++ beside x.reverse (E.map Prod.fst) [] := by
  simp [bend, beside, Function.comp_def]

/-- Strands that are bent down and up again are straight. -/
theorem equivalent_cups_caps (c : List ℕ) : Equivalent O c.reverse c.reverse
    (beside c.reverse (cups c) [] ++ beside [] (caps c) c.reverse) [] := by
  induction c generalizing O with
  | nil => exact .refl _
  | cons k c ih =>
    have h₀ := isPath_cups c
    have h₁ := (((Equivalent.interchange (O := openAt O [k]) (x := [k, k]) (y := [])
      (D := [([], .cap k, [])]) (by simp [Node.dom, Node.cod]) h₀).symm.beside [k] c.reverse).within
        (x := c.reverse ++ [k]) (y := c.reverse ++ [k]) [(c.reverse ++ [k], .cup k, [])]
          (beside [] (caps c) (c.reverse ++ [k])) (by simp [Node.dom, Node.cod])
            (by simpa using (isPath_caps c).beside [] (c.reverse ++ [k])))
    have hT : IsPath (c.reverse ++ [k]) (beside c.reverse (cups c) [k] ++
        beside [] (caps c) (c.reverse ++ [k])) (c.reverse ++ [k]) :=
      .append (y := c.reverse ++ (c ++ (c.reverse ++ [k]))) (by simpa using h₀.beside c.reverse [k])
        (by simpa using (isPath_caps c).beside [] (c.reverse ++ [k]))
    have h₂ := Equivalent.of_move_between (O := O) (.zigzagRight c.reverse [] k) [] _
      (by simpa [Node.dom, Node.cod] using hT) hT
    have h₃ := (ih (O := openAt O [k])).beside [k] []
    simp only [beside_cons, List.append_nil, List.nil_append, beside_nil_right, beside_append,
      beside_beside, List.append_assoc, List.cons_append, beside_nil_nil, List.append_eq,
      List.reverse_cons, cups, caps] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃)

/-- **Bent pictures are equivalent only if the pictures are.** -/
theorem Equivalent.of_bend (hD : IsPath x D y) (hD' : IsPath x D' y)
    (h : Equivalent O [] (x.reverse ++ y) (cups x.reverse ++ SpaceFoam.beside x.reverse D [])
      (cups x.reverse ++ SpaceFoam.beside x.reverse D' [])) : Equivalent O x y D D' := by
  have hx := isPath_caps x.reverse
  have key : ∀ {D}, IsPath x D y → Equivalent O x y (SpaceFoam.beside x (cups x.reverse ++
      SpaceFoam.beside x.reverse D []) [] ++ SpaceFoam.beside [] (caps x.reverse) y) D := by
    intro D hD
    have h₁ := (Equivalent.interchange (O := O) hx hD).symm.append_left
      (by simpa using (isPath_cups x.reverse).beside x [])
    have h₂ := (equivalent_cups_caps (O := O) x.reverse).append_right (by simpa using hD)
    simp only [List.nil_append, List.reverse_reverse, beside_nil_nil, List.append_assoc,
      beside_append, beside_beside, List.append_nil] at h₁ h₂ ⊢
    exact h₁.trans h₂
  refine (key hD).symm.trans (.trans ?_ (key hD'))
  have h₁ := (h.beside [] x).append_right (by simpa using hx.beside [] y)
  rwa [List.append_nil, List.append_nil] at h₁

/-! ### Colourings -/

theorem length_cups (c : List ℕ) : (cups c).length = c.length := by
  induction c with
  | nil => rfl
  | cons k c ih => simp [cups, beside, ih]

theorem length_bend : (bend i x E).length = x.length + E.length := by
  simp [bend, length_cups]

theorem getElem_bend_of_lt {k : ℕ} (hk : k < x.length) :
    (bend i x E)[k]'(by rw [length_bend]; omega) =
      ((cups x.reverse)[k]'(by simpa [length_cups] using hk), i, 0) := by
  simp [bend, List.getElem_append_left, length_cups, hk]

theorem getElem_bend_add {k : ℕ} (hk : k < E.length) :
    (bend i x E)[x.length + k]'(by rw [length_bend]; omega) =
      ((x.reverse ++ E[k].1.1, E[k].1.2.1, E[k].1.2.2), E[k].2) := by
  simp [bend, List.getElem_append_right, length_cups]

/-- A colouring of the bent picture gives one of the picture; the strands on the left keep their
colours. -/
theorem isLevelColouring_of_bend {d e : ι → ℕ → K} {Φ : ℕ → ℕ → Prop → K}
    (h : IsLevelColouring (bend i x E) d e Φ) :
    IsLevelColouring E d e (fun k t => Φ (x.length + k) (x.length + t)) ∧
      ∀ k ≤ E.length, (∀ t < x.length, Φ (x.length + k) t True = Φ x.length t True) ∧
        ∀ t ≤ x.length, Φ (x.length + k) t False = Φ x.length t False := by
  have hl : ∀ {k}, k < E.length → x.length + k < (bend i x E).length := fun hk => by
    rw [length_bend]
    omega
  have h₁ := fun k hk => h.gap (x.length + k) (hl hk)
  have h₂ := fun k hk => h.strand (x.length + k) (hl hk)
  have h₃ := fun k hk => h.right (x.length + k) (hl hk)
  have h₄ := fun k hk => h.node (x.length + k) (hl hk)
  simp +contextual only [getElem_bend_add, List.length_append, List.length_reverse] at h₁ h₂ h₃ h₄
  refine ⟨⟨fun k hk t ht => h₁ k hk _ (by omega), fun k hk t ht => h₂ k hk _ (by omega),
    fun k hk t ht s => ?_, fun k hk => ?_⟩, fun k hk => ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
  · simpa only [Nat.add_assoc] using h₃ k hk (x.length + t) (by omega) s
  · simpa only [Nat.add_assoc] using h₄ k hk
  · induction k with
    | zero => rfl
    | succ k ih => exact (h₂ k hk t (by omega)).trans (ih (by omega))
  · induction k with
    | zero => rfl
    | succ k ih => exact (h₁ k hk t (by omega)).trans (ih (by omega))

/-- A colouring of a bent picture and a colouring of another picture which agree at the bottom give
a colouring of the other bent picture. -/
theorem IsLevelColouring.exists_bend {d e : ι → ℕ → K} {Φ Φ' : ℕ → ℕ → Prop → K}
    (h : IsLevelColouring (bend i x E) d e Φ) (h' : IsLevelColouring E' d e Φ')
    (h₀ : Φ' 0 = fun t => Φ x.length (x.length + t)) : ∃ Ψ, IsLevelColouring (bend i x E') d e Ψ ∧
      (∀ k ≤ x.length, Ψ k = Φ k) ∧ ∀ k ≤ E'.length,
        (∀ t, Ψ (x.length + k) (x.length + t) = Φ' k t) ∧
        (∀ t < x.length, Ψ (x.length + k) t True = Φ x.length t True) ∧
        ∀ t ≤ x.length, Ψ (x.length + k) t False = Φ x.length t False := by
  let Ψ : ℕ → ℕ → Prop → K := fun k t => if k ≤ x.length then Φ k t else
    if t < x.length then Φ x.length t else Φ' (k - x.length) (t - x.length)
  have h₁ : ∀ k ≤ x.length, Ψ k = Φ k := fun k hk => funext fun t => if_pos hk
  have h₂ : ∀ k t, Ψ (x.length + k) (x.length + t) = Φ' k t := fun k t => by
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · rw [h₀]
      exact if_pos le_rfl
    · have hk' : ¬x.length + k ≤ x.length := by omega
      simp [Ψ, hk']
  have h₃ : ∀ k, ∀ t < x.length, Ψ (x.length + k) t = Φ x.length t := fun k t ht => by
    obtain rfl | hk := Nat.eq_zero_or_pos k
    · exact if_pos le_rfl
    · have hk' : ¬x.length + k ≤ x.length := by omega
      simp [Ψ, hk', ht]
  have h₄ : ∀ k ≤ E'.length, Φ' k 0 False = Φ x.length x.length False := fun k hk => by
    induction k with
    | zero => rw [h₀]; rfl
    | succ k ih => exact (h'.gap k hk 0 (Nat.zero_le _)).trans (ih (by omega))
  have h₅ : ∀ {k}, k < (bend i x E').length → k < x.length ∨ ∃ j < E'.length, k = x.length + j :=
    fun {k} hk => by
      rw [length_bend] at hk
      rcases lt_or_ge k x.length with h | h
      exacts [.inl h, .inr ⟨k - x.length, by omega, by omega⟩]
  have h₆ : ∀ {k}, k < x.length → k < (bend i x E).length := fun hk => by
    rw [length_bend]
    omega
  refine ⟨Ψ, ⟨fun k hk t ht => ?_, fun k hk t ht => ?_, fun k hk t ht s => ?_, fun k hk => ?_⟩, h₁,
    fun k hk => ⟨h₂ k, fun t ht => by rw [h₃ k t ht], fun t ht => ?_⟩⟩
  · rcases h₅ hk with hk' | ⟨j, hj, rfl⟩
    · rw [h₁ _ hk', h₁ _ hk'.le]
      refine h.gap k (h₆ hk') t ?_
      rwa [getElem_bend_of_lt hk'] at ht ⊢
    · rw [getElem_bend_add hj, List.length_append, List.length_reverse] at ht
      rcases lt_or_ge t x.length with h | h
      · rw [Nat.add_assoc, h₃ _ t h, h₃ _ t h]
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_assoc, h₂, h₂]
        exact h'.gap j hj t (by omega)
  · rcases h₅ hk with hk' | ⟨j, hj, rfl⟩
    · rw [h₁ _ hk', h₁ _ hk'.le]
      refine h.strand k (h₆ hk') t ?_
      rwa [getElem_bend_of_lt hk'] at ht ⊢
    · rw [getElem_bend_add hj, List.length_append, List.length_reverse] at ht
      rcases lt_or_ge t x.length with h | h
      · rw [Nat.add_assoc, h₃ _ t h, h₃ _ t h]
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_assoc, h₂, h₂]
        exact h'.strand j hj t (by omega)
  · rcases h₅ hk with hk' | ⟨j, hj, rfl⟩
    · have h₇ := h.right k (h₆ hk') t
      rw [getElem_bend_of_lt hk'] at ht h₇ ⊢
      rw [h₁ _ hk', h₁ _ hk'.le]
      exact h₇ ht s
    · rw [getElem_bend_add hj] at ht ⊢
      rw [List.length_append, List.length_reverse] at ht
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show x.length ≤ t by omega)
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, h₂, h₂]
      exact h'.right j hj t (by omega) s
  · rcases h₅ hk with hk' | ⟨j, hj, rfl⟩
    · have h₇ := h.node k (h₆ hk')
      rw [getElem_bend_of_lt hk'] at h₇ ⊢
      rwa [h₁ _ hk', h₁ _ hk'.le]
    · rw [getElem_bend_add hj]
      have h₇ := h'.node j hj
      simpa only [List.length_append, List.length_reverse, Nat.add_assoc, h₂] using h₇
  · obtain rfl | ht := ht.eq_or_lt
    · exact congrFun (h₂ k 0) False |>.trans (h₄ k hk)
    · rw [h₃ k t ht]

end FoamCat.SpaceFoam
