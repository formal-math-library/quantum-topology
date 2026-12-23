/-
Reading the braid word of a grid diagram off its link drawn on a cylinder.
-/
import Canon.Lemmas.Grid.CylinderRows
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.Braid.ConfLoop.Jump
import Canon.Lemmas.Braid.AngularStrands
import Canon.Lemmas.Knot.Reparam

/-!
# Reading the braid word of a grid diagram

A grid link drawn on a cylinder, with strictly increasing angle functions that stay in the
windows of the columns along the vertical segments, winds around the axis of the cylinder: its
strands form a loop of configurations (`Braid.IsConfLoop`).  This file reads the braid word of
the diagram off this loop.  The loop is first tilted, the radius `r` of a strand at the height
`z` being replaced by `R - z + (r - r₀) / 8`: between the columns the strands run along the rows
and are then ordered radially by their rows, the lowest row outermost.  In the column `i` the
strand in the row of the `X` jumps to the row of the `O`, outside the cylinder, and passes the
strands of the rows in between; the tilted loop reads the letters of the column.

## Main results

* `Grid.Diagram.IsStrandSystem.exists_readsOn_column`: the letters read in a column.
* `Grid.Diagram.IsStrandSystem.exists_readsOn_braidWord_rank`: the word read over a full turn
  is `Grid.Diagram.braidWord`, and the slot of a strand at the angle `0` is the position of its
  row.
* `Grid.Diagram.exists_isClosedBraidFrom_isotopic_of_windows`: a grid link drawn on a cylinder
  with windows is isotopic to a closed braid of the braid word of the diagram, and the slots of
  its components are read off the rows.
-/

open scoped Manifold ContDiff
open Real

namespace Grid

namespace Diagram

variable {n l : ℕ}

namespace IsStrandSystem

variable {G : Diagram n} {start : Fin l → Fin n} {κ w r₀ : ℝ} {W : Fin l → ℤ → ℤ}
  {Θ : Fin l → ℝ → ℝ} {d : Fin l → ℕ} {par r z : (Σ k : Fin l, Fin (d k)) → ℝ → ℝ}

/-- At an angle `θ` at which every strand is inside the cylinder, at the height that it has at
an angle `θ₀` near `κ c`, the tilted radii `R - z + (r - r₀) / 8` are in the reverse order of the
heights. -/
theorem tilt_lt_iff_of_height_eq (h : G.IsStrandSystem start κ w r₀ W Θ d par r z) (R : ℝ)
    {c : ℕ} (hc : c ≤ n) {θ₀ : ℝ} (hθ₀ : |θ₀ - κ * c| ≤ κ / 2 - w) {θ : ℝ}
    (hz : ∀ a, z a θ = z a θ₀) (hr : ∀ a, r a θ < r₀) (a b : Σ k : Fin l, Fin (d k)) :
    R - z b θ + 1 / 8 * (r b θ - r₀) < R - z a θ + 1 / 8 * (r a θ - r₀) ↔ z a θ₀ < z b θ₀ := by
  obtain ⟨row, hinj, -, hrow⟩ := h.exists_row hc hθ₀
  have ha := (h.radius_mem a θ).1
  have hb := (h.radius_mem b θ).1
  have hra := hr a
  have hrb := hr b
  rw [hz a, hz b, (hrow a).1, (hrow b).1]
  constructor
  · intro hlt
    by_contra hcon
    by_cases hab : a = b
    · subst hab
      exact lt_irrefl _ hlt
    · have h1 : (row b : ℕ) < (row a : ℕ) := by
        have h2 : (row b : ℕ) ≤ (row a : ℕ) := by
          have : ((row b : ℕ) : ℝ) ≤ (row a : ℕ) := by linarith
          exact_mod_cast this
        have h3 : (row a : ℕ) ≠ (row b : ℕ) := fun h4 => hab (hinj (Fin.ext h4))
        omega
      have h5 : ((row b : ℕ) : ℝ) + 1 ≤ (row a : ℕ) := by exact_mod_cast h1
      linarith
  · intro hlt
    have h1 : (row a : ℕ) < (row b : ℕ) := by
      have : ((row a : ℕ) : ℝ) < (row b : ℕ) := by linarith
      exact_mod_cast this
    have h5 : ((row a : ℕ) : ℝ) + 1 ≤ (row b : ℕ) := by exact_mod_cast h1
    linarith

/-- The row of the `X` of the column `i` is met just before that column. -/
private theorem X_mem_rowsBefore (G : Diagram n) (i : Fin n) : G.X i ∈ G.rowsBefore i := by
  have hne : G.O.symm (G.X i) ≠ i := by
    intro h
    apply G.O_ne_X i
    rw [← h, Equiv.apply_symm_apply]
    rw [h]
  have hne' : ((G.O.symm (G.X i) : Fin n) : ℕ) ≠ (i : ℕ) := fun h => hne (Fin.ext h)
  rw [rowsBefore, Finset.mem_filter, Equiv.symm_apply_apply]
  refine ⟨Finset.mem_univ _, ?_⟩
  omega

/-- The row of the `O` of the column `i` is not met just before that column. -/
private theorem O_notMem_rowsBefore (G : Diagram n) (i : Fin n) : G.O i ∉ G.rowsBefore i := by
  rw [rowsBefore, Finset.mem_filter, Equiv.symm_apply_apply]
  rintro ⟨-, h⟩
  omega

/-- The number of strands whose row has a given property is the number of rows of `S` with
that property, if the strands are in bijection with the rows of `S`. -/
private theorem ncard_row {A : Type*} {row : A → Fin n} (hinj : Function.Injective row)
    {S : Finset (Fin n)} (hmem : ∀ ρ, ρ ∈ S ↔ ∃ a, row a = ρ) (P : Fin n → Prop)
    [DecidablePred P] : Set.ncard {a : A | P (row a)} = (S.filter P).card := by
  have himg : row '' {a : A | P (row a)} = ↑(S.filter P) := by
    ext ρ
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, hmem]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, ha⟩
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, ha, rfl⟩
  rw [← Set.ncard_image_of_injective _ hinj, himg, Set.ncard_coe_finset]

/-- The slot of a strand is the number of strands in lower slots. -/
private theorem slot_eq_ncard {A : Type*} {N : ℕ} (E : A ≃ Fin N) (a₀ : A) :
    (E a₀ : ℕ) = Set.ncard {b : A | E b < E a₀} := by
  have himg : E '' {b : A | E b < E a₀} = Set.Iio (E a₀) := by
    ext j
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro hj
      exact ⟨E.symm j, by simpa using hj, by simp⟩
  rw [← Set.ncard_image_of_injective _ E.injective, himg, Set.ncard_eq_toFinset_card',
    Set.toFinset_Iio, Fin.card_Iio]

/-- **Reading a column.**  Between the angles `κ i` and `κ (i + 1)` the tilted loop reads the
letters of the column `i`, if the slots `E` number the strands from the outermost at the angle
`κ i`. -/
theorem exists_readsOn_column (h : G.IsStrandSystem start κ w r₀ W Θ d par r z) (R : ℝ)
    (i : Fin n) {N : ℕ} (E : (Σ k : Fin l, Fin (d k)) ≃ Fin N)
    (hE : ∀ a b, E a < E b → R - z b (κ * ((i : ℕ) : ℝ)) + 1 / 8 * (r b (κ * ((i : ℕ) : ℝ)) - r₀) <
      R - z a (κ * ((i : ℕ) : ℝ)) + 1 / 8 * (r a (κ * ((i : ℕ) : ℝ)) - r₀)) :
    ∃ u : List (Fin (N - 1) × Bool), u.map (fun l => ((l.1 : ℕ), l.2)) = G.columnLetters i ∧
      Braid.ReadsOn (fun a θ => R - z a θ + 1 / 8 * (r a θ - r₀)) z u E
        (κ * ((i : ℕ) : ℝ)) (κ * (((i : ℕ) + 1 : ℕ) : ℝ)) := by
  set α := κ * ((i : ℕ) : ℝ) with hα
  set β := κ * (((i : ℕ) + 1 : ℕ) : ℝ) with hβ
  have hαβ : α < β := by
    rw [hα, hβ]
    push_cast
    linarith [h.pos]
  have hθ0 : |α - κ * ((i : ℕ) : ℝ)| ≤ κ / 2 - w := by
    rw [sub_self, abs_zero]
    linarith [h.width_lt]
  obtain ⟨row, hinj, hmem, hrow⟩ := h.exists_row i.isLt.le hθ0
  -- the moving strand
  obtain ⟨a₀, ha₀⟩ := (hmem _).1 (X_mem_rowsBefore G i)
  have hz₀ : z a₀ α = ((G.X i : ℕ) : ℝ) + 1 / 2 := by rw [(hrow a₀).1, ha₀]
  obtain ⟨hend, hmonoU, hmonoD, hout⟩ := h.moves_of_eq i a₀ hz₀
  -- the resting strands
  have hrest : ∀ b, b ≠ a₀ → ∀ θ ∈ Set.Icc α β, z b θ = z b α ∧ r b θ < r₀ := by
    intro b hb θ hθ
    refine h.rests_of_ne i b ?_ hθ
    rw [(hrow b).1]
    intro hcon
    apply hb
    apply hinj
    rw [ha₀]
    apply Fin.ext
    have : ((row b : ℕ) : ℝ) = (G.X i : ℕ) := by linarith
    exact_mod_cast this
  have hrowX : ∀ b, b ≠ a₀ → (row b : ℕ) ≠ (G.X i : ℕ) := by
    intro b hb hcon
    apply hb
    apply hinj
    rw [ha₀]
    exact Fin.ext hcon
  have hrowO : ∀ b, (row b : ℕ) ≠ (G.O i : ℕ) := fun b hb =>
    O_notMem_rowsBefore G i ((hmem _).2 ⟨b, Fin.ext hb⟩)
  have hlt_iff : ∀ a b, z a α < z b α ↔ (row a : ℕ) < (row b : ℕ) := by
    intro a b
    rw [(hrow a).1, (hrow b).1]
    constructor
    · intro hlt
      have : ((row a : ℕ) : ℝ) < (row b : ℕ) := by linarith
      exact_mod_cast this
    · intro hlt
      have : ((row a : ℕ) : ℝ) < (row b : ℕ) := by exact_mod_cast hlt
      linarith
  have hstep : ∀ a b, z a α < z b α → z a α + 1 ≤ z b α := by
    intro a b hlt
    have h1 : ((row a : ℕ) : ℝ) + 1 ≤ (row b : ℕ) := by exact_mod_cast (hlt_iff a b).1 hlt
    rw [(hrow a).1, (hrow b).1]
    linarith
  -- the hypotheses of the jump lemmas
  have hr'c : ∀ a, Continuous fun θ => R - z a θ + 1 / 8 * (r a θ - r₀) := fun a =>
    (continuous_const.sub (h.continuous_z a)).add
      (continuous_const.mul ((h.continuous_r a).sub continuous_const))
  have hsep : ∀ a b, a ≠ b → 1 ≤ |z a α - z b α| := by
    intro a b hab
    have hne : (row a : ℕ) ≠ (row b : ℕ) := fun h4 => hab (hinj (Fin.ext h4))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hstep a b ((hlt_iff a b).2 hlt)
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have := hstep b a ((hlt_iff b a).2 hlt)
      exact le_trans (by linarith) (le_abs_self _)
  have he : ∀ a b, E a < E b ↔ z a α < z b α := by
    intro a b
    constructor
    · intro hab
      exact (h.tilt_lt_iff_of_height_eq R i.isLt.le hθ0 (fun _ => rfl) (fun a => (hrow a).2)
        a b).1 (hE a b hab)
    · intro hab
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with heq | hlt
      · have := E.injective heq
        subst this
        exact lt_irrefl _ hab
      · have := (h.tilt_lt_iff_of_height_eq R i.isLt.le hθ0 (fun _ => rfl)
          (fun a => (hrow a).2) b a).1 (hE b a hlt)
        linarith
  have hend' : ∀ b, b ≠ a₀ → 1 ≤ |z a₀ β - z b α| := by
    intro b _
    rw [hend, (hrow b).1]
    rcases Nat.lt_or_gt_of_ne (hrowO b) with hlt | hlt
    · have h1 : ((row b : ℕ) : ℝ) + 1 ≤ (G.O i : ℕ) := by exact_mod_cast hlt
      exact le_trans (by linarith) (le_abs_self _)
    · have h1 : ((G.O i : ℕ) : ℝ) + 1 ≤ (row b : ℕ) := by exact_mod_cast hlt
      exact le_trans (by linarith) (neg_le_abs _)
  have hzrest : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z b θ = z b α := fun θ hθ b hb =>
    (hrest b hb θ hθ).1
  have hrest' : ∀ θ ∈ Set.Icc α β, ∀ b b', b ≠ a₀ → b' ≠ a₀ → z b α < z b' α →
      R - z b' θ + 1 / 8 * (r b' θ - r₀) < R - z b θ + 1 / 8 * (r b θ - r₀) := by
    intro θ hθ b b' hb hb' hlt
    rw [(hrest b hb θ hθ).1, (hrest b' hb' θ hθ).1]
    have h1 := (h.radius_mem b θ).1
    have h2 := (hrest b' hb' θ hθ).2
    have h3 := hstep b b' hlt
    linarith
  have hlow : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z a₀ θ ≤ z b α →
      R - z b θ + 1 / 8 * (r b θ - r₀) < R - z a₀ θ + 1 / 8 * (r a₀ θ - r₀) := by
    intro θ hθ b hb hle
    rw [(hrest b hb θ hθ).1]
    have hrb := (hrest b hb θ hθ).2
    have hra := (h.radius_mem a₀ θ).1
    by_cases hc : z a₀ θ ≤ z b α - 1 / 2
    · linarith
    · have hc' : z b α - 1 / 2 < z a₀ θ := not_le.1 hc
      rw [(hrow b).1] at hle hc'
      have h1 : z a₀ θ ≠ ((G.X i : ℕ) : ℝ) + 1 / 2 := by
        intro heq
        rw [heq] at hle hc'
        apply hrowX b hb
        have h2 : ((G.X i : ℕ) : ℝ) ≤ (row b : ℕ) := by linarith
        have h3 : ((row b : ℕ) : ℝ) < (G.X i : ℕ) + 1 := by linarith
        have h2' : (G.X i : ℕ) ≤ (row b : ℕ) := by exact_mod_cast h2
        have h3' : (row b : ℕ) < (G.X i : ℕ) + 1 := by exact_mod_cast h3
        omega
      have h2 : z a₀ θ ≠ ((G.O i : ℕ) : ℝ) + 1 / 2 := by
        intro heq
        rw [heq] at hle hc'
        apply hrowO b
        have h2 : ((G.O i : ℕ) : ℝ) ≤ (row b : ℕ) := by linarith
        have h3 : ((row b : ℕ) : ℝ) < (G.O i : ℕ) + 1 := by linarith
        have h2' : (G.O i : ℕ) ≤ (row b : ℕ) := by exact_mod_cast h2
        have h3' : (row b : ℕ) < (G.O i : ℕ) + 1 := by exact_mod_cast h3
        omega
      have := hout θ hθ h1 h2
      have hzb := (hrow b).1
      linarith
  have hhigh : ∀ θ ∈ Set.Icc α β, ∀ b, b ≠ a₀ → z b α + 1 / 2 ≤ z a₀ θ →
      R - z a₀ θ + 1 / 8 * (r a₀ θ - r₀) < R - z b θ + 1 / 8 * (r b θ - r₀) := by
    intro θ hθ b hb hle
    rw [(hrest b hb θ hθ).1]
    have h1 := (h.radius_mem b θ).1
    have h2 := (h.radius_mem a₀ θ).2
    linarith
  -- the slot of the moving strand
  have hslot : (E a₀ : ℕ) = ((G.rowsBefore i).filter fun j => j < G.X i).card := by
    rw [slot_eq_ncard E a₀, ← ncard_row hinj hmem fun j => j < G.X i]
    congr 1
    ext b
    simp only [Set.mem_ofPred_eq]
    rw [he, hlt_iff, ha₀]
    rfl
  rcases lt_or_gt_of_ne (G.O_ne_X i) with hOX | hXO
  · obtain ⟨u, hu, hread⟩ := Braid.exists_readsOn_of_jump_down a₀ (fun a => z a α) hαβ hr'c
      (h.continuous_z a₀) (hmonoD hOX) rfl hsep he hend' hzrest hrest' hlow hhigh
    refine ⟨u, ?_, hread⟩
    have hcard : Set.ncard {b | z a₀ β < z b α ∧ z b α < z a₀ α} =
        ((G.rowsBefore i).filter fun j => G.O i < j ∧ j < G.X i).card := by
      rw [← ncard_row hinj hmem fun j => G.O i < j ∧ j < G.X i]
      congr 1
      ext b
      simp only [Set.mem_ofPred_eq]
      rw [hlt_iff, ha₀, hend, (hrow b).1]
      constructor
      · rintro ⟨h1, h2⟩
        have : ((G.O i : ℕ) : ℝ) < (row b : ℕ) := by linarith
        exact ⟨by exact_mod_cast this, h2⟩
      · rintro ⟨h1, h2⟩
        have : ((G.O i : ℕ) : ℝ) < (row b : ℕ) := by exact_mod_cast h1
        exact ⟨by linarith, h2⟩
    rw [hu, columnLetters, if_neg (not_lt.2 hOX.le), hcard, hslot]
  · obtain ⟨u, hu, hread⟩ := Braid.exists_readsOn_of_jump_up a₀ (fun a => z a α) hαβ hr'c
      (h.continuous_z a₀) (hmonoU hXO) rfl hsep he hend' hzrest hrest' hlow hhigh
    refine ⟨u, ?_, hread⟩
    have hcard : Set.ncard {b | z a₀ α < z b α ∧ z b α < z a₀ β} =
        ((G.rowsBefore i).filter fun j => G.X i < j ∧ j < G.O i).card := by
      rw [← ncard_row hinj hmem fun j => G.X i < j ∧ j < G.O i]
      congr 1
      ext b
      simp only [Set.mem_ofPred_eq]
      rw [hlt_iff, ha₀, hend, (hrow b).1]
      constructor
      · rintro ⟨h1, h2⟩
        have : ((row b : ℕ) : ℝ) < (G.O i : ℕ) := by linarith
        exact ⟨h1, by exact_mod_cast this⟩
      · rintro ⟨h1, h2⟩
        have : ((row b : ℕ) : ℝ) < (G.O i : ℕ) := by exact_mod_cast h2
        exact ⟨h1, by linarith⟩
    rw [hu, columnLetters, if_pos hXO, hcard, hslot]

/-- A word on `M` generators is recovered from its letters, read as pairs of a natural number
and a sign, by keeping the letters whose number is smaller than `M`. -/
private theorem filterMap_map_val {M : ℕ} (u : List (Fin M × Bool)) :
    (u.map fun l => ((l.1 : ℕ), l.2)).filterMap
      (fun l => if h : l.1 < M then some ((⟨l.1, h⟩ : Fin M), l.2) else none) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons, List.filterMap_cons_some (b := a) (by simp), ih]

/-- **Reading the braid word, with the rows.**  Over a full turn the tilted loop of the strands
of a grid link on a cylinder reads the braid word of the diagram: the strands, numbered from the
outermost at the angle `0`, read the letters of the columns one after the other, and rest after
the last column.  At the angle `0` the strands run along the rows met before the first column,
one strand along each row; the `O` of the row of a strand lies in a column of its component,
and the slot of the strand is the number of these rows below its row. -/
theorem exists_readsOn_braidWord_rank (h : G.IsStrandSystem start κ w r₀ W Θ d par r z)
    (R : ℝ) :
    ∃ (ι : (Σ k : Fin l, Fin (d k)) ≃ Fin G.braidStrands)
      (row : (Σ k : Fin l, Fin (d k)) → Fin n),
      Braid.ReadsOn (fun a θ => R - z a θ + 1 / 8 * (r a θ - r₀)) z G.braidWord ι 0 (2 * π) ∧
      (∀ ρ, ρ ∈ G.rowsBefore 0 ↔ ∃ a, row a = ρ) ∧
      (∀ a, ∃ q : ℤ, row a = G.O ((G.next ^ q) (start a.1))) ∧
      ∀ a, (ι a : ℕ) = G.rankBefore 0 (row a) := by
  have hzone : ∀ c : ℕ, |κ * (c : ℝ) - κ * c| ≤ κ / 2 - w := fun c => by
    rw [sub_self, abs_zero]
    linarith [h.width_lt]
  -- the number of strands
  obtain ⟨row₀, hinj₀, hmem₀, hrow₀, hq₀⟩ := h.exists_row_next (Nat.zero_le n) (hzone 0)
  have hcard : Fintype.card (Σ k : Fin l, Fin (d k)) = G.braidStrands := by
    have e : (Σ k : Fin l, Fin (d k)) ≃ {ρ // ρ ∈ G.rowsBefore 0} :=
      Equiv.ofBijective (fun a => ⟨row₀ a, (hmem₀ _).2 ⟨a, rfl⟩⟩)
        ⟨fun a b hab => hinj₀ (congrArg Subtype.val hab), fun ⟨ρ, hρ⟩ => by
          obtain ⟨a, ha⟩ := (hmem₀ ρ).1 hρ
          exact ⟨a, Subtype.ext ha⟩⟩
    rw [Fintype.card_congr e, Fintype.card_coe]
    rfl
  -- the slots at the angles `κ c`
  have hslots : ∀ c : ℕ, ∃ E : (Σ k : Fin l, Fin (d k)) ≃ Fin G.braidStrands, c ≤ n →
      ∀ a b, E a < E b → R - z b (κ * (c : ℝ)) + 1 / 8 * (r b (κ * (c : ℝ)) - r₀) <
        R - z a (κ * (c : ℝ)) + 1 / 8 * (r a (κ * (c : ℝ)) - r₀) := by
    intro c
    by_cases hc : c ≤ n
    · obtain ⟨row, hinj, -, hrow⟩ := h.exists_row hc (hzone c)
      have hf : Function.Injective fun a => R - z a (κ * (c : ℝ)) +
          1 / 8 * (r a (κ * (c : ℝ)) - r₀) := by
        intro a b hab
        have hab' : R - z a (κ * (c : ℝ)) + 1 / 8 * (r a (κ * (c : ℝ)) - r₀) =
            R - z b (κ * (c : ℝ)) + 1 / 8 * (r b (κ * (c : ℝ)) - r₀) := hab
        have h1 := h.tilt_lt_iff_of_height_eq R hc (hzone c) (fun _ => rfl)
          (fun a => (hrow a).2) a b
        have h2 := h.tilt_lt_iff_of_height_eq R hc (hzone c) (fun _ => rfl)
          (fun a => (hrow a).2) b a
        have h3 : ¬z a (κ * (c : ℝ)) < z b (κ * (c : ℝ)) := fun hlt => by
          have := h1.2 hlt
          linarith
        have h4 : ¬z b (κ * (c : ℝ)) < z a (κ * (c : ℝ)) := fun hlt => by
          have := h2.2 hlt
          linarith
        have h5 : z a (κ * (c : ℝ)) = z b (κ * (c : ℝ)) := le_antisymm (not_lt.1 h4) (not_lt.1 h3)
        rw [(hrow a).1, (hrow b).1] at h5
        apply hinj
        apply Fin.ext
        have : ((row a : ℕ) : ℝ) = (row b : ℕ) := by linarith
        exact_mod_cast this
      obtain ⟨E, hE⟩ := Braid.exists_slots_of_injective (Fintype.equivFinOfCardEq hcard) hf
      exact ⟨E, fun _ => hE⟩
    · exact ⟨Fintype.equivFinOfCardEq hcard, fun hc' => absurd hc' hc⟩
  choose E hE using hslots
  -- the slots at the angle `0` are the positions of the rows
  have hrank : ∀ a, (E 0 a : ℕ) = G.rankBefore 0 (row₀ a) := by
    have hlt : ∀ a b, E 0 a < E 0 b → row₀ a < row₀ b := by
      intro a b hab
      have h1 := (h.tilt_lt_iff_of_height_eq R (Nat.zero_le n) (hzone 0) (fun _ => rfl)
        (fun a => (hrow₀ a).2) a b).1 (hE 0 (Nat.zero_le n) a b hab)
      rw [(hrow₀ a).1, (hrow₀ b).1] at h1
      have h2 : ((row₀ a : ℕ) : ℝ) < (row₀ b : ℕ) := by linarith
      exact Fin.lt_def.2 (by exact_mod_cast h2)
    intro a
    rw [slot_eq_ncard (E 0) a, rankBefore, ← ncard_row hinj₀ hmem₀ fun ρ => ρ < row₀ a]
    congr 1
    ext b
    refine ⟨hlt b a, fun hba => ?_⟩
    have hba' : row₀ b < row₀ a := hba
    rcases lt_trichotomy (E 0 b) (E 0 a) with h1 | h1 | h1
    · exact h1
    · rw [(E 0).injective h1] at hba'
      exact absurd hba' (lt_irrefl _)
    · exact absurd (hlt a b h1) (not_lt.2 hba'.le)
  -- the letters read in the columns
  have hcol : ∀ i : ℕ, ∃ u : List (Fin (G.braidStrands - 1) × Bool), ∀ hi : i < n,
      u.map (fun l => ((l.1 : ℕ), l.2)) = G.columnLetters ⟨i, hi⟩ ∧
      Braid.ReadsOn (fun a θ => R - z a θ + 1 / 8 * (r a θ - r₀)) z u (E i) (κ * (i : ℝ))
        (κ * ((i + 1 : ℕ) : ℝ)) ∧ Braid.slotsAfter u (E i) = E (i + 1) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨u, hu, hread⟩ := h.exists_readsOn_column R ⟨i, hi⟩ (E i) (hE i hi.le)
      exact ⟨u, fun _ => ⟨hu, hread, Braid.slots_eq_of_order
        (f := fun a => R - z a (κ * ((i + 1 : ℕ) : ℝ)) + 1 / 8 * (r a (κ * ((i + 1 : ℕ) : ℝ)) - r₀))
        hread.idle_end (hE (i + 1) hi)⟩⟩
    · exact ⟨[], fun hi' => absurd hi' hi⟩
  choose u hu using hcol
  -- the columns one after the other
  have hchain : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      Braid.ReadsOn (fun a θ => R - z a θ + 1 / 8 * (r a θ - r₀)) z ((List.range m).flatMap u)
        (E 0) 0 (κ * (m : ℝ)) ∧ Braid.slotsAfter ((List.range m).flatMap u) (E 0) = E m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro h1
      obtain ⟨-, hread, hs⟩ := hu 0 h1
      simp only [Nat.cast_zero, mul_zero, zero_add] at hread hs
      rw [List.range_one, List.flatMap_singleton]
      exact ⟨hread, hs⟩
    | succ m hm ih =>
      intro hmn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      obtain ⟨-, hread, hs⟩ := hu m (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ⟨ih1.append (by rw [ih2]; exact hread), ?_⟩
      rw [Braid.slotsAfter_append, ih2, hs]
  -- the word read is the braid word
  have hword : G.braidWord = (List.range n).flatMap u := by
    have h1 : ((List.range n).flatMap u).map (fun l => ((l.1 : ℕ), l.2)) = G.braidLetters := by
      rw [List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map, braidLetters]
      exact List.flatMap_congr fun i _ => (hu i i.isLt).1
    rw [braidWord, ← h1]
    exact filterMap_map_val _
  by_cases hn : 1 ≤ n
  · obtain ⟨hread, hs⟩ := hchain n hn le_rfl
    refine ⟨E 0, row₀, ?_, hmem₀, hq₀, hrank⟩
    rw [hword]
    refine hread.extend_right h.mul_le ?_
    rw [hs]
    intro θ hθ a b hab
    have h1 := h.tilt_lt_iff_of_height_eq R le_rfl (hzone n)
      (fun a => (h.rests_tail a hθ).1) (fun a => (h.rests_tail a hθ).2) a b
    have h2 := h.tilt_lt_iff_of_height_eq R le_rfl (hzone n) (fun _ => rfl)
      (fun a => (h.rests_tail a ⟨le_rfl, h.mul_le⟩).2) a b
    exact h1.2 (h2.1 (hE n le_rfl a b hab))
  · have hn0 : n = 0 := by omega
    subst hn0
    have hemp : IsEmpty (Σ k : Fin l, Fin (d k)) := ⟨fun a => (start a.1).elim0⟩
    refine ⟨E 0, row₀, ?_, hmem₀, hq₀, hrank⟩
    rw [hword]
    exact ⟨by positivity, fun θ _ a => hemp.elim a⟩

end IsStrandSystem

/-- A smooth function with positive derivative that advances by `d > 0` full turns in a period
can be reparametrised, by a lift of an orientation-preserving diffeomorphism of the circle, to
the function `t ↦ d * t`. -/
private theorem exists_reparam_eq_mul {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) (hΘ' : ∀ s, 0 < deriv Θ s)
    {d : ℕ} (hd : 0 < d) (hper : ∀ s, Θ (s + 2 * π) = Θ s + 2 * π * d) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, ψ (t + 2 * π) = ψ t + 2 * π) ∧
      ∀ t, Θ (ψ t) = d * t := by
  have hmono : StrictMono Θ := strictMono_of_deriv_pos hΘ'
  have hΘd : ∀ t, HasDerivAt Θ (deriv Θ t) t := fun t =>
    (hΘ.differentiable (by simp) t).hasDerivAt
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : (0 : ℝ) < 2 * π * d := by positivity
  have hnat : ∀ (m : ℕ) (s : ℝ), Θ (s + m * (2 * π)) = Θ s + m * (2 * π * d) := by
    intro m s
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show s + ((m + 1 : ℕ) : ℝ) * (2 * π) = s + m * (2 * π) + 2 * π by push_cast; ring,
        hper, ih]
      push_cast
      ring
  have hnat' : ∀ (m : ℕ) (s : ℝ), Θ (s - m * (2 * π)) = Θ s - m * (2 * π * d) := by
    intro m s
    have := hnat m (s - m * (2 * π))
    rw [sub_add_cancel] at this
    linarith
  have hsurj : Function.Surjective Θ := by
    refine hΘ.continuous.surjective ?_ ?_
    · refine Filter.tendsto_atTop_atTop.2 fun b => ?_
      obtain ⟨m, hm⟩ := exists_nat_gt ((b - Θ 0) / (2 * π * d))
      refine ⟨0 + m * (2 * π), fun a ha => ?_⟩
      have h1 := hnat m 0
      have h2 := (div_lt_iff₀ hc).1 hm
      have h3 := hmono.monotone ha
      linarith
    · refine Filter.tendsto_atBot_atBot.2 fun b => ?_
      obtain ⟨m, hm⟩ := exists_nat_gt ((Θ 0 - b) / (2 * π * d))
      refine ⟨0 - m * (2 * π), fun a ha => ?_⟩
      have h1 := hnat' m 0
      have h2 := (div_lt_iff₀ hc).1 hm
      have h3 := hmono.monotone ha
      linarith
  set e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective Θ hsurj).toHomeomorph with he
  have hesymm : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) :=
    e.contDiff_symm_deriv (f' := deriv Θ) (fun t => (hΘ' t).ne') hΘd hΘ
  have hψs : ContDiff ℝ ∞ fun t : ℝ => e.symm (d * t) :=
    hesymm.comp (contDiff_const.mul contDiff_id)
  have hΘψ : ∀ t : ℝ, Θ (e.symm (d * t)) = d * t := fun t => e.apply_symm_apply (d * t)
  refine ⟨fun t => e.symm (d * t), hψs, fun t => ?_, fun t => ?_, hΘψ⟩
  · have h1 : HasDerivAt (fun t : ℝ => e.symm (d * t)) (deriv (fun t : ℝ => e.symm (d * t)) t) t :=
      (hψs.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => Θ (e.symm (d * t)))
        (deriv Θ (e.symm (d * t)) * deriv (fun t : ℝ => e.symm (d * t)) t) t :=
      (hΘd (e.symm (d * t))).comp t h1
    have h3 : HasDerivAt (fun t : ℝ => Θ (e.symm (d * t))) (d : ℝ) t := by
      have : (fun t : ℝ => Θ (e.symm (d * t))) = fun t => (d : ℝ) * t := funext hΘψ
      rw [this]
      simpa using (hasDerivAt_id t).const_mul (d : ℝ)
    have h4 := h2.unique h3
    have h5 := hΘ' (e.symm (d * t))
    by_contra hcon
    have : deriv Θ (e.symm (d * t)) * deriv (fun t : ℝ => e.symm (d * t)) t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h5.le (not_lt.1 hcon)
    linarith
  · apply hmono.injective
    show Θ (e.symm (d * (t + 2 * π))) = Θ (e.symm (d * t) + 2 * π)
    rw [hΘψ, hper, hΘψ]
    ring

open Braid Braid.AngularStrands Braid.ClosedBraid in
/-- **(B) Reading, with the slots.**  A link drawn on the cylinder along the standard curves of
a grid diagram, with strictly increasing angles that stay in the window of the column along
every vertical segment, is isotopic to a closed braid of the braid word of the diagram.  Every
component is parametrised by its angle; its strands then form a loop of configurations, which
is tilted so that the heights of the rows become radii and read the braid word.  The strand in
a row `j` met before the first column sits in the slot `rankBefore 0 j`, and this slot lies on
the cycle of the slot `f c` in which the component `c` starts, where `c` is the component of
the diagram that has the `O` of the row `j` in one of its columns. -/
theorem exists_isClosedBraidFrom_isotopic_of_windows (G : Diagram n) {l : ℕ}
    (start : Fin l → Fin n)
    (hstart : Function.Bijective (G.comp ∘ start)) {κ w r₀ : ℝ} (hκ : 0 < κ)
    (hκn : κ * n ≤ 2 * π) (hw : 0 < w) (hwκ : 2 * w < κ) (hr₀ : 1 < r₀)
    (Θ : Fin l → ℝ → ℝ) (W : Fin l → ℤ → ℤ)
    (hW : ∀ k q, W k (q + 1) = W k q +
      if (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k) then 1 else 0)
    (hΘ : ∀ k, ContDiff ℝ ∞ (Θ k)) (hΘ' : ∀ k s, 0 < deriv (Θ k) s)
    (hΘper : ∀ k s, Θ k (s + 2 * π) = Θ k s + 2 * π *
      (W k (Function.minimalPeriod G.next (start k)) - W k 0))
    (hwin : ∀ k (q : ℤ), ∀ s ∈ Set.Icc (2 * q * (π / Function.minimalPeriod G.next (start k)))
        ((2 * q + 1) * (π / Function.minimalPeriod G.next (start k))),
      |Θ k s - (κ * ((((G.next ^ q) (start k) : ℕ) : ℝ) + 1 / 2) + 2 * π * W k q)| < w)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l)
    (hL : ∀ k s, L k s = G.cylCurve r₀ (start k) (Θ k) s) :
    ∃ (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l)
      (f : Fin l → Fin G.braidStrands),
      Braid.IsClosedBraidFrom G.braidWord f C ∧ L.IsotopicB C ∧
      ∀ (j : Fin n) (hj : j ∈ G.rowsBefore 0), ∃ (c : Fin l) (q : ℕ),
        j = G.O ((G.next ^ q) (start c)) ∧
        (Braid.strandPerm G.braidWord).SameCycle (f c)
          ⟨G.rankBefore 0 j, G.rankBefore_lt (Nat.zero_le n) hj⟩ := by
  have hmono : ∀ k, StrictMono (Θ k) := fun k => strictMono_of_deriv_pos (hΘ' k)
  -- the number of turns of a component
  have hDpos : ∀ k, 0 < W k (Function.minimalPeriod G.next (start k)) - W k 0 := by
    intro k
    have h1 := hΘper k 0
    have h2 : Θ k 0 < Θ k (0 + 2 * π) := hmono k (by linarith [pi_pos])
    have h3 : (0 : ℝ) < 2 * π *
        ((W k (Function.minimalPeriod G.next (start k)) : ℝ) - W k 0) := by linarith
    have h4 : (0 : ℝ) < (W k (Function.minimalPeriod G.next (start k)) : ℝ) - W k 0 :=
      (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * π)).1 h3
    exact_mod_cast h4
  set d : Fin l → ℕ := fun k => (W k (Function.minimalPeriod G.next (start k)) - W k 0).toNat
    with hddef
  have hdZ : ∀ k, (d k : ℤ) = W k (Function.minimalPeriod G.next (start k)) - W k 0 :=
    fun k => Int.toNat_of_nonneg (hDpos k).le
  have hd : ∀ k, 0 < d k := fun k => by
    have := hDpos k
    rw [← hdZ] at this
    exact_mod_cast this
  have hdR : ∀ k, (d k : ℝ) = (W k (Function.minimalPeriod G.next (start k)) : ℝ) - W k 0 :=
    fun k => by exact_mod_cast hdZ k
  -- the parametrisation by the angle
  have key := fun k => exists_reparam_eq_mul (hΘ k) (hΘ' k) (hd k)
    (fun s => by rw [hΘper k s, hdR k])
  choose ψ hψs hψd hψper hΘψ using key
  set ρ : Fin l → ℝ → ℝ := fun k t => r₀ + G.gridCurve (start k) (ψ k t) 2 with hρdef
  set ζ : Fin l → ℝ → ℝ := fun k t => G.gridCurve (start k) (ψ k t) 1 with hζdef
  have hρ : ∀ k, ContDiff ℝ ∞ (ρ k) := fun k =>
    contDiff_const.add ((contDiff_gridCurve_apply G (start k) 2).comp (hψs k))
  have hζ : ∀ k, ContDiff ℝ ∞ (ζ k) := fun k =>
    (contDiff_gridCurve_apply G (start k) 1).comp (hψs k)
  have hρp : ∀ k, Function.Periodic (ρ k) (2 * π) := fun k t => by
    show r₀ + G.gridCurve (start k) (ψ k (t + 2 * π)) 2 = r₀ + G.gridCurve (start k) (ψ k t) 2
    rw [hψper, periodic_gridCurve G (start k)]
  have hζp : ∀ k, Function.Periodic (ζ k) (2 * π) := fun k t => by
    show G.gridCurve (start k) (ψ k (t + 2 * π)) 1 = G.gridCurve (start k) (ψ k t) 1
    rw [hψper, periodic_gridCurve G (start k)]
  have hpos : ∀ k t, 0 < ρ k t := fun k t => radius_pos G hr₀ (start k) (ψ k t)
  set L' := L.reparam ψ hψs hψd hψper with hL'def
  have hL' : ∀ k t, L' k t = cyl (ρ k t, ζ k t) (d k * t) := by
    intro k t
    rw [hL'def, Knot.Link.reparam_apply, hL, cylCurve, hΘψ]
  have hform : ∀ k t, (L' k t) 0 = ρ k t * cos (d k * t) ∧
      (L' k t) 1 = ρ k t * sin (d k * t) ∧ (L' k t) 2 = ζ k t := by
    intro k t
    rw [hL']
    exact ⟨rfl, rfl, rfl⟩
  have hc := isConfLoop_spread d ρ ζ L' hd hρ hζ hρp hζp hpos hform
  -- the strand system
  have hsys : G.IsStrandSystem start κ w r₀ W Θ d
      (fun a θ => ψ a.1 ((θ + 2 * π * a.2.val) / d a.1)) (spread d ρ) (spread d ζ) := by
    refine ⟨hκ, hκn, hw, hwκ, hstart, fun k => ⟨hκ, hκn, hw, hwκ, hW k, hmono k, hwin k⟩, hd,
      hdZ, fun a θ => ?_, fun a => ?_, fun a => ?_, fun a θ => rfl, fun a θ => rfl⟩
    · have hD : (d a.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd a.1).ne'
      rw [hΘψ, mul_div_cancel₀ _ hD]
      push_cast
      ring
    · have hD : (0 : ℝ) < d a.1 := by exact_mod_cast hd a.1
      intro θ θ' hθ
      apply (strictMono_of_deriv_pos (hψd a.1)).monotone
      apply div_le_div_of_nonneg_right _ hD.le
      linarith
    · exact (hψs a.1).continuous.comp ((continuous_id.add continuous_const).div_const _)
  -- the word read by the tilted loop
  obtain ⟨ι, row, hread, hmem, hq, hrank⟩ := hsys.exists_readsOn_braidWord_rank ((n : ℝ) + 2)
  have hh : ConfHomotopic (blockRotate d) (spread d ρ) (spread d ζ)
      (fun a θ => (n : ℝ) + 2 - spread d ζ a θ + 1 / 8 * (spread d ρ a θ - r₀)) (spread d ζ) :=
    ConfHomotopic.shear hc ((n : ℝ) + 2) (1 / 8) r₀ (by norm_num) fun a θ => by
      have h1 := hsys.height_lt a θ
      have h2 := (hsys.radius_mem a θ).1
      linarith
  obtain ⟨C, hC, hiso⟩ := ReadsOn.exists_isClosedBraidFrom_isotopic hh hread (f := anchor d hd)
    (L := L') (fun a => ⟨a.1, (sameCycle_anchor_iff d hd a.1 a).mpr rfl,
      fun c hc => (sameCycle_anchor_iff d hd c a).mp hc⟩) (fun c t => by
      rw [minimalPeriod_anchor, spread_anchor, spread_anchor]
      exact hL' c t)
  have hperm := ReadsOn.trans_trans_eq_strandPerm hh hread
  refine ⟨C, fun c => ι (anchor d hd c), hC,
    (Knot.Link.isotopic_reparam L ψ hψs hψd hψper).trans hiso, fun j hj => ?_⟩
  -- the strand in the row `j`, its component, and its slot
  obtain ⟨a, rfl⟩ := (hmem j).1 hj
  obtain ⟨q, hq'⟩ := hq a
  obtain ⟨q', hq''⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := G.next)
    (x := start a.1) (y := (G.next ^ q) (start a.1)) ⟨q, rfl⟩
  refine ⟨a.1, q', by rw [hq'', ← hq'], ?_⟩
  have hslot : (⟨G.rankBefore 0 (row a), G.rankBefore_lt (Nat.zero_le n) hj⟩ :
      Fin G.braidStrands) = ι a := Fin.ext (hrank a).symm
  rw [hslot, ← hperm]
  refine (sameCycle_conj_iff ι _ _ _).2 ?_
  rw [Equiv.symm_apply_apply]
  exact (sameCycle_anchor_iff d hd a.1 a).mpr rfl

end Diagram

end Grid
