/-
The strands of a grid link drawn on a cylinder with windows, as functions of the angle.
-/
import Canon.Lemmas.Grid.CylinderStrands

/-!
# The strands of a grid link on a cylinder

A grid link drawn on a cylinder with strictly increasing angle functions meets every half-plane
bounded by the axis in finitely many points, its strands.  The strand `(k, j)` is the point of
the component `k` on its turn `j`: at the angle `θ` it has the parameter `par (k, j) θ`, at which
the angle function of the component takes the value `θ + 2π j`.  This file follows the strands
through the columns of the diagram:

* `Grid.Diagram.IsStrandSystem`: the hypotheses on the strands.
* `Grid.Diagram.IsStrandSystem.exists_row_next`, `Grid.Diagram.IsStrandSystem.exists_row`: at
  an angle near `κ c` the strands run along the rows of `rowsBefore c`, one strand along each
  row, inside the cylinder; the `O` of the row of a strand lies in a column of its component.
* `Grid.Diagram.IsStrandSystem.rests_of_ne`: between the angles `κ i` and `κ (i + 1)` the strands
  that are not in the row of the `X` of the column `i` stay in their rows.
* `Grid.Diagram.IsStrandSystem.moves_of_eq`: the strand in the row of the `X` of the column `i`
  moves monotonically to the row of the `O`, outside the cylinder while it is between rows.
* `Grid.Diagram.IsStrandSystem.rests_tail`: after the last column all strands stay in their rows
  until the angle `2π`.
-/

open Real

namespace Grid

namespace Diagram

variable {n l : ℕ}

/-- The hypotheses on the strands of a grid link drawn on a cylinder of radius `r₀`.  The
component `k` of the link follows the standard curve of the column `start k` with an angle
function `Θ k` that satisfies `Grid.Diagram.IsWindowed`, and makes `d k > 0` turns in a period.
The strand `a = (k, j)`, `j < d k`, is at the angle `θ` the point of parameter `par a θ` of the
component `k`, where the angle function takes the value `θ + 2π j`; the parameter is a
continuous monotone function of the angle, and `r a θ`, `z a θ` are the radius and the height of
the strand. -/
structure IsStrandSystem (G : Diagram n) (start : Fin l → Fin n) (κ w r₀ : ℝ)
    (W : Fin l → ℤ → ℤ) (Θ : Fin l → ℝ → ℝ) (d : Fin l → ℕ)
    (par r z : (Σ k : Fin l, Fin (d k)) → ℝ → ℝ) : Prop where
  /-- The angle between two consecutive columns is positive. -/
  pos : 0 < κ
  /-- The columns fit in one turn. -/
  mul_le : κ * n ≤ 2 * π
  /-- The windows have positive width. -/
  width_pos : 0 < w
  /-- The windows of consecutive columns are disjoint. -/
  width_lt : 2 * w < κ
  /-- There is one starting column on every component. -/
  bijective : Function.Bijective (G.comp ∘ start)
  /-- The angle functions of the components stay in the windows. -/
  windowed : ∀ k, G.IsWindowed κ w (start k) (W k) (Θ k)
  /-- Every component makes at least one turn in a period. -/
  turns_pos : ∀ k, 0 < d k
  /-- The number of turns of a component in a period. -/
  turns_eq : ∀ k, (d k : ℤ) = W k (Function.minimalPeriod G.next (start k)) - W k 0
  /-- The parameter of a strand at the angle `θ` is a point of its component at that angle. -/
  angle : ∀ a θ, Θ a.1 (par a θ) = θ + 2 * π * (((a.2 : ℕ) : ℤ) : ℝ)
  /-- The parameter of a strand increases with the angle. -/
  monotone : ∀ a, Monotone (par a)
  /-- The parameter of a strand is a continuous function of the angle. -/
  continuous : ∀ a, Continuous (par a)
  /-- The radius of a strand. -/
  radius : ∀ a θ, r a θ = r₀ + G.gridCurve (start a.1) (par a θ) 2
  /-- The height of a strand. -/
  height : ∀ a θ, z a θ = G.gridCurve (start a.1) (par a θ) 1

namespace IsStrandSystem

variable {G : Diagram n} {start : Fin l → Fin n} {κ w r₀ : ℝ} {W : Fin l → ℤ → ℤ}
  {Θ : Fin l → ℝ → ℝ} {d : Fin l → ℕ} {par r z : (Σ k : Fin l, Fin (d k)) → ℝ → ℝ}

/-- The radius of a strand is a continuous function of the angle. -/
theorem continuous_r (h : G.IsStrandSystem start κ w r₀ W Θ d par r z)
    (a : Σ k : Fin l, Fin (d k)) : Continuous (r a) := by
  have : r a = fun θ => r₀ + G.gridCurve (start a.1) (par a θ) 2 := funext (h.radius a)
  rw [this]
  exact continuous_const.add ((contDiff_gridCurve_apply G _ 2).continuous.comp (h.continuous a))

/-- The height of a strand is a continuous function of the angle. -/
theorem continuous_z (h : G.IsStrandSystem start κ w r₀ W Θ d par r z)
    (a : Σ k : Fin l, Fin (d k)) : Continuous (z a) := by
  have : z a = fun θ => G.gridCurve (start a.1) (par a θ) 1 := funext (h.height a)
  rw [this]
  exact (contDiff_gridCurve_apply G _ 1).continuous.comp (h.continuous a)

/-- The radius of a strand differs from the radius of the cylinder by at most `1`. -/
theorem radius_mem (h : G.IsStrandSystem start κ w r₀ W Θ d par r z)
    (a : Σ k : Fin l, Fin (d k)) (θ : ℝ) : r₀ - 1 ≤ r a θ ∧ r a θ ≤ r₀ + 1 := by
  have := abs_le.1 (abs_gridCurve_apply_two_le G (start a.1) (par a θ))
  rw [h.radius]
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The height of a strand is smaller than the grid number. -/
theorem height_lt (h : G.IsStrandSystem start κ w r₀ W Θ d par r z)
    (a : Σ k : Fin l, Fin (d k)) (θ : ℝ) : z a θ < n := by
  rw [h.height]
  exact gridCurve_apply_one_lt G _ _

/-- At an angle within `κ / 2 - w` of `κ c`, every strand is between two consecutive windows of
its component. -/
theorem exists_windowAngle_le (h : G.IsStrandSystem start κ w r₀ W Θ d par r z) {c : ℕ}
    (hc : c ≤ n) {θ : ℝ} (hθ : |θ - κ * c| ≤ κ / 2 - w) (a : Σ k : Fin l, Fin (d k)) :
    ∃ q : ℤ, G.windowAngle κ (start a.1) (W a.1) q + w ≤ θ + 2 * π * (((a.2 : ℕ) : ℤ) : ℝ) ∧
      θ + 2 * π * (((a.2 : ℕ) : ℤ) : ℝ) ≤ G.windowAngle κ (start a.1) (W a.1) (q + 1) - w :=
  (h.windowed a.1).exists_horizontal_of_abs_sub_le hc hθ (h.angle a θ)

/-- A strand between the `q`-th window of its component and the next one is in the row of the
`O` of the `q`-th column of the component, inside the cylinder. -/
theorem height_eq_of_windowAngle_le (h : G.IsStrandSystem start κ w r₀ W Θ d par r z)
    {a : Σ k : Fin l, Fin (d k)} {q : ℤ} {θ : ℝ}
    (h1 : G.windowAngle κ (start a.1) (W a.1) q + w ≤ θ + 2 * π * (((a.2 : ℕ) : ℤ) : ℝ))
    (h2 : θ + 2 * π * (((a.2 : ℕ) : ℤ) : ℝ) ≤ G.windowAngle κ (start a.1) (W a.1) (q + 1) - w) :
    z a θ = (G.O ((G.next ^ q) (start a.1)) : ℕ) + 1 / 2 ∧ r a θ < r₀ := by
  have hs := (h.windowed a.1).mem_horizontal (s := par a θ) (by rw [h.angle]; exact h1)
    (by rw [h.angle]; exact h2)
  rw [h.height, h.radius]
  exact ⟨gridCurve_apply_one G _ q ⟨hs.1.le, hs.2.le⟩,
    by linarith [gridCurve_apply_two_neg G _ q hs]⟩

/-- **The strands near the angle `κ c`, with their components.**  At an angle within
`κ / 2 - w` of `κ c` the strands run along the rows of `rowsBefore c`, inside the cylinder:
there is a bijection `row` from the strands to these rows such that the strand `a` is at the
height of the row `row a`, and the `O` of this row lies in a column of the component of the
strand. -/
theorem exists_row_next (h : G.IsStrandSystem start κ w r₀ W Θ d par r z) {c : ℕ} (hc : c ≤ n)
    {θ : ℝ} (hθ : |θ - κ * c| ≤ κ / 2 - w) :
    ∃ row : (Σ k : Fin l, Fin (d k)) → Fin n, Function.Injective row ∧
      (∀ ρ, ρ ∈ G.rowsBefore c ↔ ∃ a, row a = ρ) ∧
      (∀ a, z a θ = ((row a : ℕ) : ℝ) + 1 / 2 ∧ r a θ < r₀) ∧
      ∀ a, ∃ q : ℤ, row a = G.O ((G.next ^ q) (start a.1)) := by
  choose q hq1 hq2 using fun a => h.exists_windowAngle_le hc hθ a
  have hturns : ∀ k q, W k (q + 1) = W k q +
      if (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k) then 1 else 0 :=
    fun k => (h.windowed k).turns
  refine ⟨fun a => G.O ((G.next ^ q a) (start a.1)), ?_, fun ρ => ⟨fun hρ => ?_, ?_⟩,
    fun a => h.height_eq_of_windowAngle_le (hq1 a) (hq2 a), fun a => ⟨q a, rfl⟩⟩
  · rintro ⟨k, j⟩ ⟨k', j'⟩ haa'
    obtain ⟨rfl, hj⟩ := eq_of_windowAngle_le G h.bijective.injective h.pos h.mul_le h.width_pos
      hturns hc hθ (hq1 ⟨k, j⟩) (hq2 ⟨k, j⟩) (hq1 ⟨k', j'⟩) (hq2 ⟨k', j'⟩) haa'
      (Int.natCast_nonneg _) (by rw [← h.turns_eq]; exact_mod_cast j.isLt)
      (Int.natCast_nonneg _) (by rw [← h.turns_eq]; exact_mod_cast j'.isLt)
    have : j = j' := Fin.ext (by exact_mod_cast hj)
    rw [this]
  · obtain ⟨k, q', j, hrow, hj0, hjD, h1, h2⟩ := exists_windowAngle_le_of_mem_rowsBefore G
      h.bijective.surjective h.pos h.mul_le hturns
      (fun k => by rw [← h.turns_eq]; exact_mod_cast h.turns_pos k) hc hθ hρ
    have hjd : j.toNat < d k := by
      have := h.turns_eq k
      omega
    have hcast : (((j.toNat : ℕ) : ℤ) : ℝ) = (j : ℝ) := by
      rw [Int.toNat_of_nonneg hj0]
    refine ⟨⟨k, ⟨j.toNat, hjd⟩⟩, ?_⟩
    have e1 := (h.height_eq_of_windowAngle_le (hq1 ⟨k, ⟨j.toNat, hjd⟩⟩)
      (hq2 ⟨k, ⟨j.toNat, hjd⟩⟩)).1
    have e2 := (h.height_eq_of_windowAngle_le (a := ⟨k, ⟨j.toNat, hjd⟩⟩) (q := q') (θ := θ)
      (by rw [hcast]; exact h1) (by rw [hcast]; exact h2)).1
    rw [e1] at e2
    have e3 : (G.O ((G.next ^ q ⟨k, ⟨j.toNat, hjd⟩⟩) (start k)) : ℕ) =
        (G.O ((G.next ^ q') (start k)) : ℕ) := by
      have : (((G.O ((G.next ^ q ⟨k, ⟨j.toNat, hjd⟩⟩) (start k)) : ℕ) : ℝ)) =
          ((G.O ((G.next ^ q') (start k)) : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    rw [← hrow]
    exact Fin.ext e3
  · rintro ⟨a, rfl⟩
    exact (mem_rowsBefore_of_windowAngle_le G h.pos h.mul_le h.width_pos (start a.1)
      (hturns a.1) hc hθ (hq1 a) (hq2 a)).1

/-- **The strands near the angle `κ c`.**  At an angle within `κ / 2 - w` of `κ c` the strands
run along the rows of `rowsBefore c`, inside the cylinder: there is a bijection `row` from the
strands to these rows such that the strand `a` is at the height of the row `row a`. -/
theorem exists_row (h : G.IsStrandSystem start κ w r₀ W Θ d par r z) {c : ℕ} (hc : c ≤ n)
    {θ : ℝ} (hθ : |θ - κ * c| ≤ κ / 2 - w) :
    ∃ row : (Σ k : Fin l, Fin (d k)) → Fin n, Function.Injective row ∧
      (∀ ρ, ρ ∈ G.rowsBefore c ↔ ∃ a, row a = ρ) ∧
      ∀ a, z a θ = ((row a : ℕ) : ℝ) + 1 / 2 ∧ r a θ < r₀ := by
  obtain ⟨row, h1, h2, h3, -⟩ := h.exists_row_next hc hθ
  exact ⟨row, h1, h2, h3⟩

/-- **The resting strands of a column.**  Between the angles `κ i` and `κ (i + 1)` a strand that
is not in the row of the `X` of the column `i` at the angle `κ i` stays in its row, inside the
cylinder. -/
theorem rests_of_ne (h : G.IsStrandSystem start κ w r₀ W Θ d par r z) (i : Fin n)
    (a : Σ k : Fin l, Fin (d k))
    (ha : z a (κ * ((i : ℕ) : ℝ)) ≠ ((G.X i : ℕ) : ℝ) + 1 / 2) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (κ * ((i : ℕ) : ℝ)) (κ * (((i : ℕ) + 1 : ℕ) : ℝ))) :
    z a θ = z a (κ * ((i : ℕ) : ℝ)) ∧ r a θ < r₀ := by
  have hθ0 : |κ * ((i : ℕ) : ℝ) - κ * ((i : ℕ) : ℝ)| ≤ κ / 2 - w := by
    rw [sub_self, abs_zero]
    linarith [h.width_lt]
  obtain ⟨q, h1, h2⟩ := h.exists_windowAngle_le i.isLt.le hθ0 a
  have e0 := (h.height_eq_of_windowAngle_le h1 h2).1
  have hne : (((G.next ^ (q + 1)) (start a.1) : Fin n) : ℕ) ≠ i := by
    intro hcol
    apply ha
    rw [e0, ← Fin.ext hcol, X_zpow G (q + 1), add_sub_cancel_right]
  have h2' := add_le_windowAngle_succ G h.pos h.mul_le h.width_pos h.width_lt (start a.1)
    (W a.1) i.isLt hne (j := ((a.2 : ℕ) : ℤ)) (by linarith)
  have e1 := h.height_eq_of_windowAngle_le (a := a) (q := q) (θ := θ) (by linarith [hθ.1])
    (by linarith [hθ.2])
  exact ⟨by rw [e1.1, e0], e1.2⟩

/-- **The moving strand of a column.**  The strand that is in the row of the `X` of the column
`i` at the angle `κ i` is in the row of the `O` of that column at the angle `κ (i + 1)`; in
between its height is a monotone function of the angle, and wherever it is in neither of the
two rows it is outside the cylinder. -/
theorem moves_of_eq (h : G.IsStrandSystem start κ w r₀ W Θ d par r z) (i : Fin n)
    (a : Σ k : Fin l, Fin (d k))
    (ha : z a (κ * ((i : ℕ) : ℝ)) = ((G.X i : ℕ) : ℝ) + 1 / 2) :
    z a (κ * (((i : ℕ) + 1 : ℕ) : ℝ)) = ((G.O i : ℕ) : ℝ) + 1 / 2 ∧
      (G.X i < G.O i →
        MonotoneOn (z a) (Set.Icc (κ * ((i : ℕ) : ℝ)) (κ * (((i : ℕ) + 1 : ℕ) : ℝ)))) ∧
      (G.O i < G.X i →
        AntitoneOn (z a) (Set.Icc (κ * ((i : ℕ) : ℝ)) (κ * (((i : ℕ) + 1 : ℕ) : ℝ)))) ∧
      ∀ θ ∈ Set.Icc (κ * ((i : ℕ) : ℝ)) (κ * (((i : ℕ) + 1 : ℕ) : ℝ)),
        z a θ ≠ ((G.X i : ℕ) : ℝ) + 1 / 2 → z a θ ≠ ((G.O i : ℕ) : ℝ) + 1 / 2 → r₀ < r a θ := by
  have hθ0 : |κ * ((i : ℕ) : ℝ) - κ * ((i : ℕ) : ℝ)| ≤ κ / 2 - w := by
    rw [sub_self, abs_zero]
    linarith [h.width_lt]
  have hκ := h.pos
  have hwκ := h.width_lt
  obtain ⟨q, h1, h2⟩ := h.exists_windowAngle_le i.isLt.le hθ0 a
  have e0 := (h.height_eq_of_windowAngle_le h1 h2).1
  have hO : G.O ((G.next ^ q) (start a.1)) = G.X i := by
    apply Fin.ext
    have : (((G.O ((G.next ^ q) (start a.1)) : ℕ)) : ℝ) = ((G.X i : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hcol : (G.next ^ (q + 1)) (start a.1) = i := by
    apply G.X.injective
    rw [X_zpow G (q + 1), add_sub_cancel_right, hO]
  have hϑ := windowAngle_add_one_eq G h.pos h.mul_le h.width_pos (start a.1)
    (h.windowed a.1).turns i.isLt.le hθ0 h1 h2 (congrArg Fin.val hcol)
  have he := partLength_pos G (start a.1)
  set e := π / (Function.minimalPeriod G.next (start a.1) : ℝ) with hedef
  have key : ∀ θ ∈ Set.Icc (κ * ((i : ℕ) : ℝ)) (κ * (((i : ℕ) + 1 : ℕ) : ℝ)),
      par a θ ∈ Set.Ioo ((2 * ((q + 1 : ℤ) : ℝ) - 1) * e) ((2 * ((q + 1 : ℤ) : ℝ) + 2) * e) := by
    intro θ hθ
    refine (h.windowed a.1).mem_Ioo_of_abs_sub_le (q := q + 1) ?_
    rw [h.angle, hϑ, abs_le]
    obtain ⟨hθ1, hθ2⟩ := hθ
    push_cast at hθ2
    constructor <;> linarith
  have formula : ∀ θ ∈ Set.Icc (κ * ((i : ℕ) : ℝ)) (κ * (((i : ℕ) + 1 : ℕ) : ℝ)),
      z a θ = 1 / 2 + ((G.X i : ℕ) : ℝ) + (((G.O i : ℕ) : ℝ) - (G.X i : ℕ)) *
        smoothTransition (par a θ / e - 2 * ((q + 1 : ℤ) : ℝ)) := by
    intro θ hθ
    have := gridCurve_apply_one_of_mem_Icc G (start a.1) (q + 1)
      ⟨(key θ hθ).1.le, (key θ hθ).2.le⟩
    rw [hcol] at this
    rw [h.height]
    exact this
  have hi1 : κ * ((i : ℕ) : ℝ) ≤ κ * (((i : ℕ) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  refine ⟨?_, fun hXO => ?_, fun hOX => ?_, fun θ hθ hX hO' => ?_⟩
  · have hg := (windowAngle_add_one G h.pos h.mul_le (start a.1) (h.windowed a.1).turns
      (q + 1)).1
    have e1 := (h.height_eq_of_windowAngle_le (a := a) (q := q + 1)
      (θ := κ * (((i : ℕ) + 1 : ℕ) : ℝ)) (by rw [hϑ]; push_cast; linarith)
      (by rw [hϑ] at hg; push_cast at hg ⊢; linarith)).1
    rw [e1, hcol]
  · intro θ₁ hθ₁ θ₂ hθ₂ h12
    rw [formula θ₁ hθ₁, formula θ₂ hθ₂]
    have h3 := smoothTransition.monotone (sub_le_sub_right
      (div_le_div_of_nonneg_right (h.monotone a h12) he.le) (2 * ((q + 1 : ℤ) : ℝ)))
    have h4 : (0 : ℝ) ≤ ((G.O i : ℕ) : ℝ) - (G.X i : ℕ) := by
      have : (G.X i : ℕ) < (G.O i : ℕ) := hXO
      have : ((G.X i : ℕ) : ℝ) < (G.O i : ℕ) := by exact_mod_cast this
      linarith
    have := mul_le_mul_of_nonneg_left h3 h4
    linarith
  · intro θ₁ hθ₁ θ₂ hθ₂ h12
    rw [formula θ₁ hθ₁, formula θ₂ hθ₂]
    have h3 := smoothTransition.monotone (sub_le_sub_right
      (div_le_div_of_nonneg_right (h.monotone a h12) he.le) (2 * ((q + 1 : ℤ) : ℝ)))
    have h4 : ((G.O i : ℕ) : ℝ) - (G.X i : ℕ) ≤ 0 := by
      have : (G.O i : ℕ) < (G.X i : ℕ) := hOX
      have : ((G.O i : ℕ) : ℝ) < (G.X i : ℕ) := by exact_mod_cast this
      linarith
    have := mul_le_mul_of_nonpos_left h3 h4
    linarith
  · rw [h.radius]
    have := gridCurve_apply_two_pos_of_ne G (start a.1) (q + 1) (key θ hθ)
      (by rw [hcol, ← h.height]; exact hX) (by rw [hcol, ← h.height]; exact hO')
    linarith

/-- **After the last column.**  Between the angles `κ n` and `2π` every strand stays in its row,
inside the cylinder. -/
theorem rests_tail (h : G.IsStrandSystem start κ w r₀ W Θ d par r z)
    (a : Σ k : Fin l, Fin (d k)) {θ : ℝ} (hθ : θ ∈ Set.Icc (κ * (n : ℝ)) (2 * π)) :
    z a θ = z a (κ * (n : ℝ)) ∧ r a θ < r₀ := by
  have hθ0 : |κ * (n : ℝ) - κ * (n : ℝ)| ≤ κ / 2 - w := by
    rw [sub_self, abs_zero]
    linarith [h.width_lt]
  obtain ⟨q, h1, h2⟩ := h.exists_windowAngle_le le_rfl hθ0 a
  have e0 := (h.height_eq_of_windowAngle_le h1 h2).1
  have h2' := add_le_windowAngle_two_pi G h.pos h.mul_le h.width_pos h.width_lt (start a.1)
    (W a.1) (q := q + 1) (j := ((a.2 : ℕ) : ℤ)) (by linarith)
  have e1 := h.height_eq_of_windowAngle_le (a := a) (q := q) (θ := θ) (by linarith [hθ.1])
    (by linarith [hθ.2])
  exact ⟨by rw [e1.1, e0], e1.2⟩

end IsStrandSystem

end Diagram

end Grid
