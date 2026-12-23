/-
Pictures whose levels have corresponding colourings.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Decorated
import Canon.Lemmas.FoamCategories.SpaceFoam.Filled
import Canon.Lemmas.FoamCategories.SpaceFoam.Unbend

/-!
# Pictures whose levels have corresponding colourings

Two pictures of seams with the same lower and upper strands are equivalent when the colourings of
the levels of one are carried to those of the other.

## Main results

* `FoamCat.SpaceFoam.LevelCarries.equivalent`: the pictures are equivalent.
-/

open ShadedPlanar FurtherNotions.PlanarIsotopy

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {X : ι → Colour} {P : ι → List Layer × List ℕ} {O : Finset ℕ}
  {x y : List ℕ} {D D' : List Layer} {E E' : List (Layer × ι × ℕ)} {Q : ℕ × ℕ → ℕ × ℕ → Prop}
  {i : ι} {k : ℕ}

/-! ### Levels -/

theorem level_append_of_le (hk : k ≤ D.length) : level x (D ++ D') k = level x D k := by
  cases k with
  | zero => rfl
  | succ k => rw [level, level, List.getElem?_append_left hk]

theorem level_append_add (h : IsPath x D y) (k : ℕ) :
    level x (D ++ D') (D.length + k) = level y D' k := by
  induction D generalizing x with
  | nil =>
    obtain rfl : x = y := h
    simp
  | cons l D ih =>
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, level_cons, ih h.2]

theorem level_beside (u v : List ℕ) (hk : k ≤ D.length) :
    level (u ++ (x ++ v)) (beside u D v) k = u ++ (level x D k ++ v) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [level, level, beside, List.getElem?_map, List.getElem?_eq_getElem hk]
    simp

/-- A picture leads from level to level. -/
theorem IsPath.take (h : IsPath x D y) (hk : k ≤ D.length) : IsPath x (D.take k) (level x D k) := by
  rw [← List.take_append_drop k D] at h
  obtain ⟨z, h₁, -⟩ := isPath_append.1 h
  have h₂ := level_append_add (D' := D.drop k) h₁ 0
  rw [List.take_append_drop, List.length_take, min_eq_left hk] at h₂
  exact h₂ ▸ h₁

/-- The strands between the slices of two layers are those of the level. -/
theorem isPlace_start_iff (hE : ∀ l ∈ E, IsNamed X l) (h : IsPath [] (E.map Prod.fst) y)
    (hk : k ≤ E.length) {t : ℕ} : IsPlace X (slices E) (start E k, t) ↔
      t < (level [] (E.map Prod.fst) k).length := by
  have h₁ : slices E = slices (E.take k) ++ slices (E.drop k) := by
    simp only [slices, ← List.flatMap_append, List.take_append_drop]
  have h₂ : (slices E).take (start E k) = slices (E.take k) := by
    rw [h₁, start, List.take_left']
    rfl
  have h₃ : Runs X 0 (slices (E.take k)) (level [] (E.map Prod.fst) k).length :=
    runs_slices (x := []) (fun l hl => hE l (List.mem_of_mem_take hl)) (by
      rw [List.map_take]
      exact h.take (by simpa using hk))
  rw [IsPlace, h₂]
  refine ⟨fun ⟨_, a, h₄, h₅⟩ => h₄.eq h₃ ▸ h₅, fun h₄ => ⟨?_, _, h₃, h₄⟩⟩
  rw [h₁, List.length_append]
  exact Nat.le_add_right _ _

/-! ### Bent pictures -/

/-- The lower levels of a bent picture are those of its minima. -/
theorem level_bend_of_le (hk : k ≤ x.length) :
    level [] ((bend i x E).map Prod.fst) k = level [] (cups x.reverse) k := by
  rw [map_fst_bend, level_append_of_le (by simpa [length_cups] using hk)]

/-- The upper levels of a bent picture. -/
theorem level_bend_add (hk : k ≤ E.length) :
    level [] ((bend i x E).map Prod.fst) (x.length + k) =
      x.reverse ++ level x (E.map Prod.fst) k := by
  have h₁ := level_append_add (D' := beside x.reverse (E.map Prod.fst) []) (isPath_cups x.reverse) k
  rw [length_cups, List.length_reverse, List.reverse_reverse] at h₁
  have h₂ := level_beside (x := x) x.reverse [] (D := E.map Prod.fst) (by simpa using hk)
  rw [List.append_nil, List.append_nil] at h₂
  rw [map_fst_bend, h₁, h₂]

theorem isPath_bend (h : IsPath x (E.map Prod.fst) y) :
    IsPath [] ((bend i x E).map Prod.fst) (x.reverse ++ y) := by
  rw [map_fst_bend]
  exact .append (by simpa using isPath_cups x.reverse) (by simpa using h.beside x.reverse [])

/-- Two strands of bent pictures correspond: they lie below both pictures, or they are the same
strand on the left, or they correspond in the pictures. -/
def bendRel (a : ℕ) (Q : ℕ × ℕ → ℕ × ℕ → Prop) (p p' : ℕ × ℕ) : Prop :=
  (p = p' ∧ p.1 ≤ a) ∨ (a ≤ p.1 ∧ a ≤ p'.1 ∧ p.2 = p'.2 ∧ p.2 < a) ∨
    ∃ q q', Q q q' ∧ p = (a + q.1, a + q.2) ∧ p' = (a + q'.1, a + q'.2)

theorem bendRel_flip {a : ℕ} {p p' : ℕ × ℕ} (h : bendRel a Q p p') :
    bendRel a (_root_.flip Q) p' p := by
  obtain ⟨rfl, h⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨q, q', h, rfl, rfl⟩ := h
  · exact .inl ⟨rfl, h⟩
  · exact .inr (.inl ⟨h₂, h₁, h₃.symm, h₃ ▸ h₄⟩)
  · exact .inr (.inr ⟨q', q, h, rfl, rfl⟩)

/-- Two places of the slices of bent pictures correspond when they are on corresponding strands. -/
def bentRel (X : ι → Colour) (i : ι) (x : List ℕ) (E E' : List (Layer × ι × ℕ))
    (Q : ℕ × ℕ → ℕ × ℕ → Prop) (q q' : ℕ × ℕ) : Prop :=
  ∃ p p' : ℕ × ℕ, p.1 ≤ x.length + E.length ∧ p'.1 ≤ x.length + E'.length ∧
    IsSame X (slices (bend i x E)) q (start (bend i x E) p.1, p.2) ∧
    IsSame X (slices (bend i x E')) q' (start (bend i x E') p'.1, p'.2) ∧ bendRel x.length Q p p'

theorem flip_bentRel : _root_.flip (bentRel X i x E E' Q) = bentRel X i x E' E (_root_.flip Q) := by
  funext q' q
  refine propext ⟨?_, ?_⟩ <;>
  · rintro ⟨p, p', h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨p', p, h₂, h₁, h₄, h₃, bendRel_flip h₅⟩

theorem exists_eq_cup {c : List ℕ} {l : Layer} (h : l ∈ cups c) : ∃ u k v, l = (u, .cup k, v) := by
  induction c generalizing l with
  | nil => cases h
  | cons k c ih =>
    obtain rfl | h := List.mem_cons.1 h
    · exact ⟨[], k, [], rfl⟩
    · obtain ⟨l', h', rfl⟩ := List.mem_map.1 h
      obtain ⟨u, m, v, rfl⟩ := ih h'
      exact ⟨_, m, _, rfl⟩

theorem isNamed_bend (hE : ∀ l ∈ E, IsNamed X l) : ∀ l ∈ bend i x E, IsNamed X l := by
  intro l h
  obtain h | h := List.mem_append.1 h
  · obtain ⟨l, h', rfl⟩ := List.mem_map.1 h
    obtain ⟨u, k, v, rfl⟩ := exists_eq_cup h'
    trivial
  · obtain ⟨⟨⟨u, g, v⟩, j, r⟩, h', rfl⟩ := List.mem_map.1 h
    have := hE _ h'
    cases g <;> exact this

theorem isFilled_bend (hE : ∀ l ∈ E, IsFilled P l) : ∀ l ∈ bend i x E, IsFilled P l := by
  intro l h
  obtain h | h := List.mem_append.1 h
  · obtain ⟨l, h', rfl⟩ := List.mem_map.1 h
    obtain ⟨u, k, v, rfl⟩ := exists_eq_cup h'
    trivial
  · obtain ⟨⟨⟨u, g, v⟩, j, r⟩, h', rfl⟩ := List.mem_map.1 h
    have := hE _ h'
    cases g <;> exact this

theorem discs_slices_bend : discs (slices (bend i x E)) = E.filterMap discOf := by
  rw [discs_slices, bend, List.filterMap_append, List.filterMap_map, List.filterMap_map]
  have h₁ : (cups x.reverse).filterMap (discOf ∘ fun l => (l, i, 0)) = [] :=
    List.filterMap_eq_nil_iff.2 fun l hl => by
      obtain ⟨u, k, v, rfl⟩ := exists_eq_cup hl
      rfl
  rw [h₁, List.nil_append]
  refine List.filterMap_congr fun l _ => ?_
  obtain ⟨⟨u, g, v⟩, j, r⟩ := l
  cases g <;> rfl

/-! ### Colourings -/

/-- **The colourings of the slices of bent pictures correspond.** -/
theorem LevelCarries.carries (h : LevelCarries x E E' Q) (hE : ∀ l ∈ E, IsNamed X l)
    (hE' : ∀ l ∈ E', IsNamed X l) (hD : IsPath x (E.map Prod.fst) y)
    (hD' : IsPath x (E'.map Prod.fst) y) :
    Carries X (slices (bend i x E)) (slices (bend i x E')) (bentRel X i x E E' Q) := by
  have hw := runs_slices (isNamed_bend (i := i) (x := x) hE) (isPath_bend hD)
  refine ⟨fun q' hq' => ?_, fun {K d e F} hF => ?_⟩
  · obtain ⟨k', hk', t', ht', hs'⟩ := exists_level (isNamed_bend hE') (isPath_bend hD') hq'
    rw [length_bend] at hk'
    rw [isPlace_start_iff (isNamed_bend hE') (isPath_bend hD') (by rwa [length_bend])] at ht'
    -- a strand of the first picture that corresponds
    obtain ⟨p, hp, hp', hQ⟩ : ∃ p : ℕ × ℕ, p.1 ≤ x.length + E.length ∧
        p.2 < (level [] ((bend i x E).map Prod.fst) p.1).length ∧
        bendRel x.length Q p (k', t') := by
      rcases Nat.le_total k' x.length with hk | hk
      · refine ⟨(k', t'), by simp; omega, ?_, .inl ⟨rfl, hk⟩⟩
        rwa [level_bend_of_le hk] at ht' ⊢
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [level_bend_add (by omega)] at ht'
        rcases Nat.lt_or_ge t' x.length with ht | ht
        · refine ⟨(x.length, t'), by simp, ?_, .inr (.inl ⟨le_rfl, hk, rfl, ht⟩)⟩
          have h₁ := level_bend_add (i := i) (x := x) (E := E) (Nat.zero_le _)
          rw [Nat.add_zero] at h₁
          rw [h₁]
          simp
          omega
        · obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le ht
          obtain ⟨j, hj, s, hs, hjs⟩ := h.exists_place j' (by omega) s' (by simpa using ht')
          refine ⟨(x.length + j, x.length + s), by simp; omega, ?_,
            .inr (.inr ⟨_, _, hjs, rfl, rfl⟩)⟩
          rw [level_bend_add hj]
          simpa using hs
    refine ⟨(start (bend i x E) p.1, p.2), ?_, p, (k', t'), hp, hk', .refl _,
      fun _ _ _ _ hF => hs' hF, hQ⟩
    exact (isPlace_start_iff (isNamed_bend hE) (isPath_bend hD) (by rwa [length_bend])).2 hp'
  · have h₁ := isLevelColouring (isNamed_bend hE) hF
    obtain ⟨h₂, h₃⟩ := isLevelColouring_of_bend h₁
    obtain ⟨Φ', h₄, h₅, h₆, h₇⟩ := h.exists_colouring h₂
    obtain ⟨Ψ, h₈, h₉, h₁₀⟩ := h₁.exists_bend h₄ h₅
    obtain ⟨F', hF', h₁₁⟩ := h₈.exists_isFullColouring (isNamed_bend hE')
    have h₁₂ : ∀ k ≤ E.length, ∀ k' ≤ E'.length, ∀ t < x.length, ∀ s,
        Ψ (x.length + k') t s = F (start (bend i x E) (x.length + k)) t s := by
      intro k hk k' hk' t ht s
      by_cases hs : s
      · rw [eq_true hs, (h₁₀ k' hk').2.1 t ht, (h₃ k hk).1 t ht]
      · rw [eq_false hs, (h₁₀ k' hk').2.2 t ht.le, (h₃ k hk).2 t ht.le]
    refine ⟨F', hF', ?_, ?_⟩
    · have h₁₃ : ∀ E : List (Layer × ι × ℕ), start E E.length = (slices E).length := fun E => by
        rw [start, List.take_length]
      rw [← h₁₃, ← h₁₃, h₁₁ _ le_rfl, length_bend, length_bend]
      funext t
      rcases Nat.lt_or_ge t x.length with ht | ht
      · exact funext fun s => h₁₂ _ le_rfl _ le_rfl t ht s
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ht
        rw [(h₁₀ _ le_rfl).1, h₆]
    · rintro q q' ⟨⟨k, t⟩, ⟨k', t'⟩, hk, hk', hq, hq', hQ⟩
      rw [hq hF, hq' hF', view, view, h₁₁ _ (by rwa [length_bend])]
      obtain ⟨h, hk⟩ | ⟨hk₁, hk₁', ht, ht'⟩ | ⟨⟨j, s⟩, ⟨j', s'⟩, h, h₁₃, h₁₄⟩ := hQ
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        rw [h₉ _ hk]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk₁
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk₁'
        obtain rfl : t = t' := ht
        simp only at hk hk' ht' ⊢
        have h₁₃ := h₃ k (by omega)
        have h₁₄ := h₁₀ k' (by omega)
        rw [h₁₃.1 t ht', h₁₃.2 t ht'.le, h₁₃.2 (t + 1) ht', h₁₄.2.1 t ht', h₁₄.2.2 t ht'.le,
          h₁₄.2.2 (t + 1) ht']
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₁₃
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₁₄
        simp only at hk hk' ⊢
        have h₁₅ := (h₁₀ j' (by omega)).1
        rw [h₁₅, Nat.add_assoc, h₁₅, Nat.add_assoc]
        exact h₇ _ _ h

/-- The colour of a place is that of its strand in a level. -/
theorem getD_eq_of_isSame {w : List (Slice ι)} {ρ : ℕ → List ℕ} {B : ℕ → List Layer} (hP : Fits X P)
    (hB : ∀ k (hk : k < w.length), Shows P w[k] (ρ k) (B k) (ρ (k + 1))) {q q' : ℕ × ℕ}
    (h : IsSame X w q q') : (ρ q.1).getD q.2 0 = (ρ q'.1).getD q'.2 0 := by
  classical
  have h₁ : IsFullColouring X w (fun _ _ => 0) (fun i m => (P i).2.getD m 0)
      fun k t s => if s then (ρ k).getD t 0 else 0 := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · cases w[k] <;> simp [GapRule]
    · simpa using (hB k hk).strandRule hP
  simpa [view] using congrArg Prod.fst (h h₁)

/-- **Pictures whose levels have corresponding colourings are equivalent.** -/
theorem LevelCarries.equivalent (i : ι) (hP : Fits X P) (hO : ∀ i, IsTurnable O (P i))
    (hE : ∀ l ∈ E, IsNamed X l ∧ IsFilled P l) (hE' : ∀ l ∈ E', IsNamed X l ∧ IsFilled P l)
    (hD : IsPath x (E.map Prod.fst) y) (hD' : IsPath x (E'.map Prod.fst) y)
    (hn : (E.filterMap discOf).Nodup) (hn' : (E'.filterMap discOf).Nodup)
    (hi : ∀ i, i ∈ E.filterMap discOf ↔ i ∈ E'.filterMap discOf) (h : LevelCarries x E E' Q)
    (h' : LevelCarries x E' E (_root_.flip Q))
    (hQ : ∀ q q', Q q q' → (level x (E'.map Prod.fst) q'.1).getD q'.2 0 =
      (level x (E.map Prod.fst) q.1).getD q.2 0) :
    Equivalent O x y (E.map Prod.fst) (E'.map Prod.fst) := by
  obtain ⟨ρ, B, h₁, h₂, h₃⟩ := exists_shows_slices (O := O)
    (isFilled_bend (i := i) (x := x) fun l hl => (hE l hl).2) (isPath_bend hD)
  obtain ⟨ρ', B', h₁', h₂', h₃'⟩ := exists_shows_slices (O := O)
    (isFilled_bend (i := i) (x := x) fun l hl => (hE' l hl).2) (isPath_bend hD')
  have top : ∀ {E : List (Layer × ι × ℕ)} {ρ : ℕ → List ℕ} (_ : IsPath x (E.map Prod.fst) y)
      (_ : ∀ k ≤ (bend i x E).length, ρ (start (bend i x E) k) =
        level [] ((bend i x E).map Prod.fst) k),
      ρ (slices (bend i x E)).length = x.reverse ++ y := by
    intro E ρ hD h₂
    have h₄ := h₂ _ le_rfl
    have h₅ := (isPath_bend (i := i) hD).take le_rfl
    rw [List.take_length, List.length_map] at h₅
    rw [start, List.take_length] at h₄
    exact h₄.trans (h₅.right_unique (isPath_bend hD))
  have h₄ := equivalent_of_carries hP hO h₁ h₁' (h₂ 0 (Nat.zero_le _)) (h₂' 0 (Nat.zero_le _))
    (top hD h₂) (top hD' h₂') (by rwa [discs_slices_bend]) (by rwa [discs_slices_bend])
    (by simpa only [discs_slices_bend] using hi)
    (h.carries (fun l hl => (hE l hl).1) (fun l hl => (hE' l hl).1) hD hD')
    (flip_bentRel ▸ h'.carries (fun l hl => (hE' l hl).1) (fun l hl => (hE l hl).1) hD' hD)
    (fun q q' ⟨⟨k, t⟩, ⟨k', t'⟩, hk, hk', hq, hq', hp⟩ => by
      rw [getD_eq_of_isSame hP h₁ hq, getD_eq_of_isSame hP h₁' hq', h₂ _ (by rwa [length_bend]),
        h₂' _ (by rwa [length_bend])]
      obtain ⟨h, hk⟩ | ⟨hk₁, hk₁', ht, ht'⟩ | ⟨⟨j, s⟩, ⟨j', s'⟩, h, h₅, h₆⟩ := hp
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        rw [level_bend_of_le hk, level_bend_of_le hk]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk₁
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk₁'
        obtain rfl : t = t' := ht
        simp only at hk hk' ht' ⊢
        rw [level_bend_add (by omega), level_bend_add (by omega),
          List.getD_append _ _ _ _ (by simpa using ht'),
          List.getD_append _ _ _ _ (by simpa using ht')]
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₅
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₆
        simp only at hk hk' ⊢
        rw [level_bend_add (by omega), level_bend_add (by omega),
          List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
        simpa using hQ _ _ h)
  have h₅ := h₃.symm.trans (h₄.trans h₃')
  rw [map_fst_bend, map_fst_bend] at h₅
  exact .of_bend hD hD' h₅

end FoamCat.SpaceFoam
