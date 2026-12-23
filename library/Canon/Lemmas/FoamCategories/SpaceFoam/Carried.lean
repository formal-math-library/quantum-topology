/-
Pictures of seams with corresponding colourings.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Discs
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Loops

/-!
# Pictures of seams with corresponding colourings

Two lists of slices are isotopic when the colourings of one are carried to those of the other,
strand by strand.  If pictures of seams are drawn from them such that corresponding strands have the
same colours, then the pictures are equivalent: the picture that is carried along by the isotopy has
the same colours as the second one.

## Main definitions

* `FoamCat.SpaceFoam.Shows`: the part of a picture that is drawn for a slice.

## Main results

* `FoamCat.SpaceFoam.equivalent_of_carries`: the pictures are equivalent.
-/

open ShadedPlanar FurtherNotions.PlanarIsotopy

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι L : Type} {X : ι → Colour} {P : ι → List Layer × List ℕ} {O : Finset ℕ}
  {x y z : List ℕ} {A A' D D' : List Layer} {w w' : List (Slice ι)} {g : Slice ι}
  {ρ ρ' : ℕ → List ℕ} {B B' : ℕ → List Layer}

/-- The picture `A` from the word `x` to the word `y` is drawn for the slice `g`. -/
def Shows (P : ι → List Layer × List ℕ) (g : Slice ι) (x : List ℕ) (A : List Layer)
    (y : List ℕ) : Prop :=
  ∃ u k v, u.length = g.pos ∧ x = u ++ ((figure P k g).1 ++ v) ∧
    A = beside u (figure P k g).2.1 v ∧ y = u ++ ((figure P k g).2.2 ++ v)

/-- A picture is drawn slice by slice. -/
theorem draws_iff_exists : Draws P x w D z ↔ ∃ (ρ : ℕ → List ℕ) (B : ℕ → List Layer),
    (∀ k (hk : k < w.length), Shows P w[k] (ρ k) (B k) (ρ (k + 1))) ∧ ρ 0 = x ∧ ρ w.length = z ∧
      D = (List.range w.length).flatMap B := by
  induction w generalizing x D with
  | nil =>
    exact ⟨fun h => ⟨fun _ => x, fun _ => [], fun k hk => absurd hk (Nat.not_lt_zero k), rfl, h.2,
      h.1⟩, fun ⟨ρ, B, _, h, h', h''⟩ => ⟨h'', h.symm.trans h'⟩⟩
  | cons g w ih =>
    constructor
    · rintro ⟨u, k, v, D', h₁, h₂, rfl, h₃⟩
      obtain ⟨ρ, B, h₄, h₅, h₆, rfl⟩ := ih.1 h₃
      refine ⟨fun | 0 => x | k + 1 => ρ k, fun | 0 => beside u (figure P k g).2.1 v | k + 1 => B k,
        fun j hj => ?_, rfl, h₆, ?_⟩
      · cases j with
        | zero => exact ⟨u, k, v, h₁, h₂, rfl, h₅⟩
        | succ j => exact h₄ j (by simpa using hj)
      · simp [List.range_succ_eq_map, List.flatMap_map]
    · rintro ⟨ρ, B, h₁, rfl, h₂, rfl⟩
      obtain ⟨u, k, v, h₃, h₄, h₅, h₆⟩ := h₁ 0 (by simp)
      refine ⟨u, k, v, (List.range w.length).flatMap fun k => B (k + 1), h₃, h₄, ?_, ih.2
        ⟨fun k => ρ (k + 1), fun k => B (k + 1), fun k hk => h₁ (k + 1) (by simpa using hk), h₆,
          h₂, rfl⟩⟩
      rw [List.getElem_cons_zero] at h₅
      rw [← h₅]
      simp [List.range_succ_eq_map, List.flatMap_map]

/-- The picture drawn for a slice is known from the words below and above it. -/
theorem Shows.unique (h : Shows P g x A y) (h' : Shows P g x A' y) : A = A' := by
  obtain ⟨u, k, v, h₁, h₂, rfl, h₃⟩ := h
  obtain ⟨u', k', v', h₁', h₂', rfl, h₃'⟩ := h'
  obtain ⟨rfl, h₂⟩ := List.append_inj (h₂.symm.trans h₂') (h₁.trans h₁'.symm)
  have h₃ := List.append_cancel_left (h₃.symm.trans h₃')
  cases g with
  | min p =>
    obtain ⟨rfl, -, rfl⟩ : k = k' ∧ k = k' ∧ v = v' := by simpa [figure] using h₃
    rfl
  | max p =>
    obtain ⟨rfl, -, rfl⟩ : k = k' ∧ k = k' ∧ v = v' := by simpa [figure] using h₂
    rfl
  | disc p i =>
    obtain rfl : v = v' := by simpa [figure] using h₂
    rfl

/-- The colours of the strands next to a slice. -/
theorem Shows.strandRule (hP : Fits X P) (h : Shows P g x A y) :
    StrandRule X (fun i m => (P i).2.getD m 0) g (fun t => x.getD t 0) fun t => y.getD t 0 := by
  obtain ⟨u, k, v, h₁, rfl, rfl, rfl⟩ := h
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [← h₁] at ht
    simp only
    rw [List.getD_append _ _ _ _ ht, List.getD_append _ _ _ _ ht]
  · rw [← h₁] at ht
    simp only
    rw [← length_figure_snd (k := k) hP, ← length_figure_fst (P := P) (k := k),
      List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    omega
  · cases g with
    | min p =>
      obtain rfl : u.length = p := h₁
      simp [figure]
    | max p =>
      obtain rfl : u.length = p := h₁
      simp [figure]
    | disc p i =>
      obtain rfl : u.length = p := h₁
      intro m hm
      simp only
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
        List.getD_append _ _ _ _ (by simpa [figure, (hP i).2] using hm)]
      rfl

/-! ### Marks on closed seams -/

/-- The pictures in the discs, and minima of the colours `C a` in the marks `a`. -/
def markPicture (P : ι → List Layer × List ℕ) (C : L → ℕ) : ι ⊕ L → List Layer × List ℕ :=
  Sum.elim P fun a => ([([], .cup (C a), [])], [C a, C a])

theorem fits_markPicture (hP : Fits X P) (C : L → ℕ) : Fits (markColour X) (markPicture P C) := by
  rintro (i | a)
  · exact hP i
  · exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- A picture is drawn for a marked slice when it is drawn for the slice without the mark and its
seam has the right colour at the mark. -/
theorem shows_markSlice_iff {o : L} {U : ℕ → ℕ → L} {C : L → ℕ} {k : ℕ} :
    Shows (markPicture P C) (markSlice o U k g) x A y ↔ Shows P g x A y ∧
      ∀ p, g = .min p → IsLowest o U k p → y.getD p 0 = C (U (k + 1) p) := by
  cases g with
  | min p =>
    by_cases hp : IsLowest o U k p
    · rw [markSlice_min_pos hp]
      constructor
      · rintro ⟨u, c, v, h₁, rfl, rfl, rfl⟩
        refine ⟨⟨u, C (U (k + 1) p), v, h₁, rfl, rfl, rfl⟩, fun q hq _ => ?_⟩
        obtain rfl := Slice.min_inj.1 hq
        obtain rfl : u.length = p := h₁
        simp [figure, markPicture]
      · rintro ⟨⟨u, c, v, h₁, rfl, rfl, rfl⟩, h₂⟩
        have h₃ := h₂ p rfl hp
        obtain rfl : u.length = p := h₁
        obtain rfl : c = C (U (k + 1) u.length) := by simpa [figure] using h₃
        exact ⟨u, 0, v, rfl, rfl, rfl, rfl⟩
    · rw [markSlice_min_neg hp]
      exact ⟨fun h => ⟨h, fun q hq hl => absurd (Slice.min_inj.1 hq ▸ hl) hp⟩, fun h => h.1⟩
  | max p => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
  | disc p i => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩

/-! ### The invariance -/

/-- The numbers of strands between the slices. -/
theorem runs_take_of_shows (hP : Fits X P)
    (h : ∀ k (hk : k < w.length), Shows P w[k] (ρ k) (B k) (ρ (k + 1))) {k : ℕ}
    (hk : k ≤ w.length) : Runs X (ρ 0).length (w.take k) (ρ k).length := by
  refine Draws.runs hP (draws_iff_exists.2 ⟨ρ, B, fun j hj => ?_, rfl, ?_, rfl⟩)
  · rw [List.getElem_take]
    exact h j _
  · rw [List.length_take, min_eq_left hk]

/-- **Pictures with corresponding colourings are equivalent**, when corresponding strands have the
same colours. -/
theorem equivalent_of_carries {R : ℕ × ℕ → ℕ × ℕ → Prop} (hP : Fits X P)
    (hO : ∀ i, IsTurnable O (P i))
    (hB : ∀ k (hk : k < w.length), Shows P w[k] (ρ k) (B k) (ρ (k + 1)))
    (hB' : ∀ k (hk : k < w'.length), Shows P w'[k] (ρ' k) (B' k) (ρ' (k + 1)))
    (h₀ : ρ 0 = []) (h₀' : ρ' 0 = []) (hz : ρ w.length = z) (hz' : ρ' w'.length = z)
    (hd : (discs w).Nodup) (hd' : (discs w').Nodup) (hi : ∀ i, i ∈ discs w ↔ i ∈ discs w')
    (h : Carries X w w' R) (h' : Carries X w' w (flip R))
    (hR : ∀ x x', R x x' → (ρ' x'.1).getD x'.2 0 = (ρ x.1).getD x.2 0) :
    Equivalent O [] z ((List.range w.length).flatMap B) ((List.range w'.length).flatMap B') := by
  classical
  have hw : Runs X 0 w z.length := by
    have h₁ := runs_take_of_shows hP hB le_rfl
    rwa [List.take_length, h₀, hz] at h₁
  have hw' : Runs X 0 w' z.length := by
    have h₁ := runs_take_of_shows hP hB' le_rfl
    rwa [List.take_length, h₀', hz'] at h₁
  obtain ⟨L, o, U, U', hU, hU', hUR, hiso⟩ := exists_isoIn_mark hw hw' hd hd' hi h h'
  have hc : IsStrandColouring X w (fun i m => (P i).2.getD m 0) fun k t => (ρ k).getD t 0 :=
    fun k hk => (hB k hk).strandRule hP
  have hc' : IsStrandColouring X w' (fun i m => (P i).2.getD m 0) fun k t => (ρ' k).getD t 0 :=
    fun k hk => (hB' k hk).strandRule hP
  -- the colours of closed seams
  obtain ⟨C, hC⟩ : ∃ C : L → ℕ, ∀ x, IsPlace X w x → U x.1 x.2 ≠ o →
      (ρ x.1).getD x.2 0 = C (U x.1 x.2) := by
    refine ⟨fun a => if h : ∃ x, IsPlace X w x ∧ U x.1 x.2 = a then
      (ρ h.choose.1).getD h.choose.2 0 else 0, fun x hx ho => ?_⟩
    have h₁ : ∃ y, IsPlace X w y ∧ U y.1 y.2 = U x.1 x.2 := ⟨x, hx, rfl⟩
    simp only [dif_pos h₁]
    exact (hU.eq_of_eq hc h₁.choose_spec.1 hx h₁.choose_spec.2 ho).symm
  have hC' : ∀ x', IsPlace X w' x' → U' x'.1 x'.2 ≠ o →
      (ρ' x'.1).getD x'.2 0 = C (U' x'.1 x'.2) := by
    intro x' hx' ho
    obtain ⟨x, hx, hxx⟩ := h.exists_place x' hx'
    rw [hR x x' hxx, hUR x x' hxx]
    exact hC x hx (hUR x x' hxx ▸ ho)
  obtain ⟨D₁, hD₁, hs⟩ := Draws.exists_of_isoIn (x := []) (y := z) (fits_markPicture hP C)
    (fun i => IsTurnable.isRound (by cases i; exacts [hO _, isTurnable_cup _])
      (fits_markPicture hP C i).2) hiso
    (draws_iff_exists.2 ⟨ρ, B, fun k hk => by
      rw [getElem_mark]
      rw [length_mark] at hk
      exact shows_markSlice_iff.2 ⟨hB k hk, fun p hp hlow =>
        hC (k + 1, p) (isPlace_of_min hw hk hp) hlow.1⟩, h₀, by rwa [length_mark], rfl⟩)
  obtain ⟨ρ₁, B₁, h₁, h₂, h₃, rfl⟩ := draws_iff_exists.1 hD₁
  rw [length_mark] at h₃
  rw [length_mark, length_mark] at hs
  have h₄ : ∀ k (hk : k < w'.length), Shows P w'[k] (ρ₁ k) (B₁ k) (ρ₁ (k + 1)) ∧
      ∀ p, w'[k] = .min p → IsLowest o U' k p → (ρ₁ (k + 1)).getD p 0 = C (U' (k + 1) p) := by
    intro k hk
    have h₅ := h₁ k (by rwa [length_mark])
    rw [getElem_mark] at h₅
    exact shows_markSlice_iff.1 h₅
  have hc₁ : IsStrandColouring X w' (fun i m => (P i).2.getD m 0) fun k t => (ρ₁ k).getD t 0 :=
    fun k hk => (h₄ k hk).1.strandRule hP
  -- the two pictures have the same colours
  have hside : ∀ x, IsPlace X w' x → (ρ₁ x.1).getD x.2 0 = (ρ' x.1).getD x.2 0 := by
    intro x hx
    by_cases ho : U' x.1 x.2 = o
    · refine not_not.1 (hU'.not_of_eq (fun k t => (ρ₁ k).getD t 0 ≠ (ρ' k).getD t 0)
        ⟨fun k hk => ?_, fun t => not_not.2 ?_⟩ x hx ho)
      · have h₅ := hc₁.map₂ (fun a b => a ≠ b) hc' k hk
        simpa using h₅
      · rw [h₃, hz']
    · obtain ⟨k, hk, p, hp, hlow, h₅⟩ := hU'.exists_isLowest hw' ho hx.1 rfl
      have hp' := isPlace_of_min hw' hk hp
      rw [hC' x hx ho, ← h₅, ← (h₄ k hk).2 p hp hlow]
      exact hU'.eq_of_eq hc₁ hx hp' h₅.symm (h₅ ▸ ho)
  have hrow : ∀ k ≤ w'.length, ρ₁ k = ρ' k := by
    intro k hk
    have h₅ := runs_take_of_shows hP (fun k hk => (h₄ k hk).1) hk
    have h₆ := runs_take_of_shows hP hB' hk
    rw [h₂] at h₅
    rw [h₀'] at h₆
    refine List.ext_getElem (h₅.eq h₆) fun t ht ht' => ?_
    have h₇ := hside (k, t) ⟨hk, _, h₅, ht⟩
    rwa [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht'] at h₇
  convert hs using 1
  refine List.flatMap_congr fun k hk => ?_
  have hk' : k < w'.length := List.mem_range.1 hk
  have h₅ := (h₄ k hk').1
  rw [hrow k hk'.le, hrow (k + 1) hk'] at h₅
  exact (hB' k hk').unique h₅

end FoamCat.SpaceFoam
