/-
The picture of seams drawn from its list of slices.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Blocks
import Canon.Lemmas.FoamCategories.SpaceFoam.Carried
import Canon.Lemmas.FoamCategories.SpaceFoam.Scan

/-!
# The picture of seams drawn from its list of slices

When the discs of the list of slices of a picture are filled with the crossings and dots of the
picture, the picture is drawn from the list, up to moves.

## Main definitions

* `FoamCat.SpaceFoam.IsFilled`: the discs are filled with the crossings and dots.

## Main results

* `FoamCat.SpaceFoam.exists_shows_slices`: the picture is drawn.
-/

open ShadedPlanar FurtherNotions.PlanarIsotopy

noncomputable section

namespace FoamCat.SpaceFoam

attribute [local simp] Node.dom Node.cod

variable {ι : Type} {P : ι → List Layer × List ℕ} {O : Finset ℕ} {x y : List ℕ} {D : List Layer}
  {E : List (Layer × ι × ℕ)} {i : ι}

/-- The discs of a layer are filled with its crossing or dot. -/
def IsFilled (P : ι → List Layer × List ℕ) : Layer × ι × ℕ → Prop
  | ((_, .cross k l, _), i, r) => k ≠ l ∧ P i = if Even r then crossing k l else crossing l k
  | ((_, .dot b a j, _), i, _) => P i = ([([], .dot b a j, [])], [])
  | _ => True

/-- The slices of a disc that is turned once more. -/
theorem sh_turned_succ (p r : ℕ) (i : ι) :
    sh p (turned (r + 1) i) = .min p :: (sh (p + 1) (turned r i) ++ [.max p]) := by
  rw [sh_turned, sh_turned, mins_succ', Nat.add_comm r, maxes_add, maxes_one]
  simp [Nat.add_comm, Nat.add_left_comm]

/-- A crossing in a turned disc is drawn as a crossing. -/
theorem exists_draws_turned {a b : ℕ} (h : a ≠ b) (hi : P i = crossing a b) (r : ℕ)
    (u v : List ℕ) : ∃ D, Draws P (u ++ v) (sh u.length (turned r i)) D
        (u ++ ((if Even r then crossing a b else crossing b a).2 ++ v)) ∧
      Equivalent O (u ++ v) (u ++ ((if Even r then crossing a b else crossing b a).2 ++ v)) D
        (beside u (if Even r then crossing a b else crossing b a).1 v) := by
  induction r generalizing u v with
  | zero =>
    refine ⟨beside u (crossing a b).1 v, ?_, .refl _⟩
    rw [sh_turned]
    exact draws_disc.2 ⟨u, v, [], rfl, rfl, by simp [hi], rfl, by simp [hi]⟩
  | succ r ih =>
    obtain ⟨c, d, hcd, h₁, h₂⟩ : ∃ c d, c ≠ d ∧
        (if Even r then crossing a b else crossing b a) = crossing c d ∧
        (if Even (r + 1) then crossing a b else crossing b a) = crossing d c := by
      by_cases hr : Even r
      · exact ⟨a, b, h, if_pos hr, if_neg (by simpa [Nat.even_add_one] using hr)⟩
      · exact ⟨b, a, h.symm, if_neg hr, if_pos (by simpa [Nat.even_add_one] using hr)⟩
    obtain ⟨D, h₃, h₄⟩ := ih (u ++ [c]) (c :: v)
    rw [h₁] at h₃ h₄
    rw [h₂, sh_turned_succ]
    refine ⟨(u, .cup c, v) :: (D ++ [(u, .cap c, d :: c :: d :: c :: v)]), draws_min.2
      ⟨u, c, v, _, rfl, rfl, rfl, draws_append.2 ⟨_, D, _, rfl, by simpa using h₃, draws_max.2
        ⟨u, c, d :: c :: d :: c :: v, [], rfl, by simp [crossing], rfl, rfl, by simp [crossing]⟩⟩⟩,
      ?_⟩
    have h₅ := h₄.within (x := u ++ v) (y := u ++ (d :: c :: d :: c :: v)) [(u, .cup c, v)]
      [(u, .cap c, d :: c :: d :: c :: v)] (by simp) (by simp [crossing])
    have h₆ := equivalent_crossing_left (O := O) hcd u v
    simp only [crossing, beside_cons, beside_nil_right, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append] at h₅ ⊢
    exact h₅.trans h₆

/-- A crossing in a disc that is joined to two strands below it. -/
theorem equivalent_cross (u v : List ℕ) (k l : ℕ) :
    Equivalent O (u ++ (k :: l :: v)) (u ++ (l :: k :: v))
      [(u ++ [k], .cup k, l :: v), (u ++ [k, k, k], .cup l, l :: v),
        (u ++ [k, k], .cross k l, l :: l :: v), (u, .cap k, l :: k :: l :: l :: v),
        (u ++ [l, k], .cap l, v)]
      [(u, .cross k l, v)] := by
  have h₁ := (Equivalent.of_move_between (O := O) (x := u ++ (k :: l :: v))
    (y := u ++ (l :: k :: v)) (.exchange u [] (l :: l :: v) (.cap k) (.cross k l))
    [(u ++ [k], .cup k, l :: v), (u ++ [k, k, k], .cup l, l :: v)] [(u ++ [l, k], .cap l, v)]
    (by simp) (by simp)).symm
  have h₂ := (Equivalent.of_move_between (O := O) (x := u ++ (k :: l :: v))
    (y := u ++ (l :: k :: v)) (.exchange u [k] (l :: v) (.cap k) (.cup l))
    [(u ++ [k], .cup k, l :: v)] [(u, .cross k l, l :: l :: v), (u ++ [l, k], .cap l, v)]
    (by simp) (by simp)).symm
  have h₃ := Equivalent.of_move_between (O := O) (x := u ++ (k :: l :: v))
    (y := u ++ (l :: k :: v)) (.zigzagRight u (l :: v) k) []
    [(u ++ [k], .cup l, l :: v), (u, .cross k l, l :: l :: v), (u ++ [l, k], .cap l, v)]
    (by simp) (by simp)
  have h₄ := Equivalent.of_move_between (O := O) (x := u ++ (k :: l :: v))
    (y := u ++ (l :: k :: v)) (.exchange u [] v (.cross k l) (.cap l))
    [(u ++ [k], .cup l, l :: v)] [] (by simp) (by simp)
  have h₅ := Equivalent.of_move_between (O := O) (x := u ++ (k :: l :: v))
    (y := u ++ (l :: k :: v)) (.zigzagLeft (u ++ [k]) v l) [] [(u, .cross k l, v)]
    (by simp) (by simp)
  simp only [Node.dom, Node.cod, List.nil_append, List.cons_append, List.append_assoc,
    List.append_nil] at h₁ h₂ h₃ h₄ h₅
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

/-- A layer is drawn from its slices. -/
theorem exists_draws_block {l : Layer × ι × ℕ} (hl : IsFilled P l) :
    ∃ D, Draws P (l.1.1 ++ l.1.2.1.dom ++ l.1.2.2) (block l) D (l.1.1 ++ l.1.2.1.cod ++ l.1.2.2) ∧
      Equivalent O (l.1.1 ++ l.1.2.1.dom ++ l.1.2.2) (l.1.1 ++ l.1.2.1.cod ++ l.1.2.2) D [l.1] := by
  obtain ⟨⟨u, g, v⟩, i, r⟩ := l
  cases g with
  | cup k =>
    exact ⟨_, draws_min.2 ⟨u, k, v, [], rfl, by simp, rfl, rfl, by simp⟩, .refl _⟩
  | cap k =>
    exact ⟨_, draws_max.2 ⟨u, k, v, [], rfl, by simp, rfl, rfl, by simp⟩, .refl _⟩
  | dot b a j =>
    refine ⟨_, draws_disc.2 ⟨u, v, [], rfl, by simp, rfl, rfl, ?_⟩, ?_⟩
    · simp [show P i = _ from hl]
    · simpa [show P i = _ from hl] using .refl _
  | cross k l =>
    obtain ⟨hkl, hP⟩ := hl
    obtain ⟨a, b, hab, h₁, h₂⟩ : ∃ a b, a ≠ b ∧ P i = crossing a b ∧
        (if Even r then crossing a b else crossing b a) = crossing k l := by
      by_cases hr : Even r
      · exact ⟨k, l, hkl, by rw [hP, if_pos hr], if_pos hr⟩
      · exact ⟨l, k, hkl.symm, by rw [hP, if_neg hr], if_neg hr⟩
    obtain ⟨D, h₃, h₄⟩ := exists_draws_turned (O := O) hab h₁ r (u ++ [k]) (l :: v)
    rw [h₂] at h₃ h₄
    refine ⟨D ++ [(u, .cap k, l :: k :: l :: l :: v), (u ++ [l, k], .cap l, v)], ?_, ?_⟩
    · refine draws_append.2 ⟨_, D, _, rfl, by simpa using h₃, draws_max.2
        ⟨u, k, l :: k :: l :: l :: v, _, rfl, by simp [crossing], rfl, draws_max.2
          ⟨u ++ [l, k], l, v, [], by simp, by simp, rfl, rfl, by simp⟩⟩⟩
    · have h₅ := h₄.within (x := u ++ (k :: l :: v)) (y := u ++ (l :: k :: v)) []
        [(u, .cap k, l :: k :: l :: l :: v), (u ++ [l, k], .cap l, v)] (by simp)
        (by simp [crossing])
      have h₆ := h₅.trans (by simpa [crossing] using equivalent_cross (O := O) u v k l)
      simpa using h₆

/-- Pictures that are drawn slice by slice are put above each other. -/
theorem exists_shows_append {w w' : List (Slice ι)} {ρ ρ' : ℕ → List ℕ} {B B' : ℕ → List Layer}
    (h : ∀ k (hk : k < w.length), Shows P w[k] (ρ k) (B k) (ρ (k + 1)))
    (h' : ∀ k (hk : k < w'.length), Shows P w'[k] (ρ' k) (B' k) (ρ' (k + 1)))
    (h₀ : ρ w.length = ρ' 0) : ∃ (ρ₁ : ℕ → List ℕ) (B₁ : ℕ → List Layer),
      (∀ k (hk : k < (w ++ w').length), Shows P (w ++ w')[k] (ρ₁ k) (B₁ k) (ρ₁ (k + 1))) ∧
      (∀ k ≤ w.length, ρ₁ k = ρ k) ∧ (∀ k, ρ₁ (w.length + k) = ρ' k) ∧
      (List.range (w ++ w').length).flatMap B₁ =
        (List.range w.length).flatMap B ++ (List.range w'.length).flatMap B' := by
  obtain ⟨ρ₁, h₁, h₂⟩ : ∃ ρ₁ : ℕ → List ℕ, (∀ k ≤ w.length, ρ₁ k = ρ k) ∧
      ∀ k, ρ₁ (w.length + k) = ρ' k := by
    refine ⟨fun k => if k ≤ w.length then ρ k else ρ' (k - w.length), fun k hk => if_pos hk,
      fun k => ?_⟩
    cases k with
    | zero => simpa using h₀
    | succ k => simp
  obtain ⟨B₁, h₃, h₄⟩ : ∃ B₁ : ℕ → List Layer, (∀ k < w.length, B₁ k = B k) ∧
      ∀ k, B₁ (w.length + k) = B' k :=
    ⟨fun k => if k < w.length then B k else B' (k - w.length), fun k hk => if_pos hk, by simp⟩
  refine ⟨ρ₁, B₁, fun k hk => ?_, h₁, h₂, ?_⟩
  · rcases Nat.lt_or_ge k w.length with hk' | hk'
    · rw [List.getElem_append_left hk', h₁ k hk'.le, h₁ (k + 1) hk', h₃ k hk']
      exact h k hk'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk'
      have hk'' : k < w'.length := by simpa using hk
      rw [List.getElem_append_right hk', h₂, Nat.add_assoc, h₂, h₄]
      simpa using h' k hk''
  · rw [List.length_append, List.range_add, List.flatMap_append, List.flatMap_map]
    simp only [h₄]
    rw [List.flatMap_congr fun k hk => h₃ k (List.mem_range.1 hk)]

/-- **The picture of seams is drawn from its slices**, up to moves. -/
theorem exists_shows_slices (hE : ∀ l ∈ E, IsFilled P l) (h : IsPath x (E.map Prod.fst) y) :
    ∃ (ρ : ℕ → List ℕ) (B : ℕ → List Layer),
      (∀ k (hk : k < (slices E).length), Shows P (slices E)[k] (ρ k) (B k) (ρ (k + 1))) ∧
      (∀ k ≤ E.length, ρ (start E k) = level x (E.map Prod.fst) k) ∧
      Equivalent O x y ((List.range (slices E).length).flatMap B) (E.map Prod.fst) := by
  induction E generalizing x with
  | nil =>
    refine ⟨fun _ => x, fun _ => [], fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => ?_,
      .refl _⟩
    obtain rfl : k = 0 := by simpa using hk
    rfl
  | cons l E ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨D, h₁, h₂⟩ := exists_draws_block (O := O) (hE l (by simp))
    obtain ⟨ρ, B, h₃, h₄, h₅, rfl⟩ := draws_iff_exists.1 h₁
    obtain ⟨ρ', B', h₆, h₇, h₈⟩ := ih (fun l hl => hE l (by simp [hl])) h
    obtain ⟨ρ₁, B₁, h₉, h₁₀, h₁₁, h₁₂⟩ := exists_shows_append h₃ h₆ (h₅.trans (h₇ 0 (by simp)).symm)
    refine ⟨ρ₁, B₁, h₉, fun k hk => ?_, ?_⟩
    · cases k with
      | zero => exact (h₁₀ 0 (Nat.zero_le _)).trans h₄
      | succ k =>
        rw [List.map_cons, level_cons, ← h₇ k (by simpa using hk), ← h₁₁]
        exact congrArg ρ₁ (by simp [start, slices])
    · change Equivalent O _ _ ((List.range (block l ++ slices E).length).flatMap B₁) _
      rw [h₁₂]
      exact h₂.append h₈ (h₂.isPath_iff.2 (by simp)) (h₈.isPath_iff.2 h)

end FoamCat.SpaceFoam
