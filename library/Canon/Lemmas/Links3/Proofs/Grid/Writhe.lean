/-
The writhe of a grid diagram is the official writhe of the diagrams that picture it.
-/
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.CrossingsCard

/-!
# The writhe of a grid diagram

`LowDimensionalTopology.GridTilt.writhe` counts the crossings of a grid diagram with signs read off the
decorations.  It is the official writhe, `Diagram.PD.writhe`, of the code of every plane diagram
that pictures the grid diagram.

## Main results

* `Published3.Links.gridWrithe_eq_of_branches`: the two agree for every plane diagram of a link
  that has the crossings of the grid diagram, the vertical branches being the upper ones.
* `Published3.Links.gridWrithe_eq_writhe`: they agree for the pictures of knots.
-/

open Real Diagram LowDimensionalTopology LowDimensionalTopology.GridPicture Grid.RoundStair

namespace Published3.Links

variable {n : ℕ} {G : Grid.Diagram n}

/-- **The writhe of a link.**  Let the crossings of a plane diagram be those of the grid diagram
`G`, each of a vertical upper branch, directed from the `X` to the `O` of its column, and a
horizontal lower branch, directed from the `O` to the `X` of its row.  Then the writhe of `G` is
the official writhe of every code of the diagram. -/
theorem gridWrithe_eq_of_branches {k : ℕ} {D : PlaneDiagram k} {P : PD} {o : P.Orientation}
    (hP : P.Presents o D)
    (hcross : ∀ p ∈ D.crossings, ∃ x ∈ GridTilt.crossings G,
      p = !₂[1 / 2 + (x.1 : ℝ), 1 / 2 + (G.O x.2 : ℝ)])
    (hbranch : ∀ x ∈ GridTilt.crossings G, ∃ i j s t,
      D i s = !₂[1 / 2 + (x.1 : ℝ), 1 / 2 + (G.O x.2 : ℝ)] ∧ D j t = D i s ∧
        D.IsOver i s ∧ ¬ D.IsOver j t ∧
        deriv (D i) s 0 = 0 ∧ 0 < ((G.O x.1 : ℝ) - (G.X x.1 : ℝ)) * deriv (D i) s 1 ∧
        deriv (D j) t 1 = 0 ∧ 0 < ((G.next x.2 : ℝ) - (x.2 : ℝ)) * deriv (D j) t 0) :
    GridTilt.writhe G = P.writhe o := by
  set point : Fin n × Fin n → EuclideanSpace ℝ (Fin 2) := fun x =>
    !₂[1 / 2 + (x.1 : ℝ), 1 / 2 + (G.O x.2 : ℝ)] with hpoint
  have hinj : Function.Injective point := fun x y e => by
    have e₀ : point x 0 = point y 0 := by rw [e]
    have e₁ : point x 1 = point y 1 := by rw [e]
    simp only [point, Matrix.cons_val_zero, Matrix.cons_val_one, add_right_inj, Nat.cast_inj]
      at e₀ e₁
    exact Prod.ext (Fin.ext e₀) (G.O.injective (Fin.ext e₁))
  have hset : D.crossings = point '' (GridTilt.crossings G : Set (Fin n × Fin n)) := by
    refine Set.Subset.antisymm (fun p hp => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := hcross p hp
      exact ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, j, s, t, hs, ht, ho, hu, -⟩ := hbranch x hx
      exact (congrArg (· ∈ D.crossings) hs).mp
        (D.mem_crossings ht.symm (D.not_sameParam_of_over ho hu))
  rw [hP.writhe_eq, PlaneDiagram.writhe, hset, finsum_mem_image hinj.injOn,
    finsum_mem_coe_finset, GridTilt.writhe]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨i, j, s, t, hs, ht, ho, hu, hv₀, hv₁, hw₁, hw₀⟩ := hbranch x hx
  rw [show point x = D i s from hs.symm,
    D.localWrithe_of_over ht.symm (D.not_sameParam_of_over ho hu) ho, planeDet, hv₀, hw₁,
    zero_mul, zero_sub, GridTilt.endSign]
  have hcol : G.O x.1 < G.X x.1 ↔ deriv (D i) s 1 < 0 := by
    have e : G.O x.1 < G.X x.1 ↔ (G.O x.1 : ℝ) - (G.X x.1 : ℝ) < 0 := by
      rw [sub_neg, Nat.cast_lt, Fin.lt_def]
    rw [e]
    exact neg_iff_neg_of_mul_pos hv₁
  have hrow : x.2 < G.next x.2 ↔ 0 < deriv (D j) t 0 := by
    have e : x.2 < G.next x.2 ↔ 0 < (G.next x.2 : ℝ) - (x.2 : ℝ) := by
      rw [sub_pos, Nat.cast_lt, Fin.lt_def]
    rw [e]
    exact pos_iff_pos_of_mul_pos hw₀
  simp only [hcol, hrow]
  rcases (right_ne_zero_of_mul hv₁.ne').lt_or_gt with h | h <;>
    rcases (right_ne_zero_of_mul hw₀.ne').lt_or_gt with h' | h'
  · simp [h, h'.not_gt, (mul_pos_of_neg_of_neg h h').not_gt]
  · simp [h, h', mul_neg_of_neg_of_pos h h']
  · simp [h.not_gt, h'.not_gt, mul_neg_of_pos_of_neg h h']
  · simp [h.not_gt, h', (mul_pos h h').le]

/-- The segments of a grid diagram cross in the numbering along the knot when they do in that of
the columns. -/
theorem crosses_grid_iff (i : Fin n) (q p : ℤ) :
    Crosses (gridColumns G i) (gridRows G i) q p ↔
      ((G.next ^ q) i, (G.next ^ p) i) ∈ GridTilt.crossings G := by
  simp only [Crosses, Strictly, gridColumns, gridRows, Grid.Diagram.cornerX,
    Grid.Diagram.cornerY, Grid.Diagram.next_zpow_add_one, Grid.Diagram.X_next,
    add_lt_add_iff_left, Nat.cast_lt, Fin.val_fin_lt, GridTilt.crossings, Finset.mem_filter,
    Finset.mem_univ, true_and, min_lt_iff, lt_max_iff]
  constructor <;> intro h <;> omega

/-- **The writhe of a knot.**  The writhe of a grid diagram of a knot is the official writhe of
every code of a plane diagram that pictures it. -/
theorem gridWrithe_eq_writhe {D : PlaneDiagram 1} (h : IsPictured G D) {P : PD}
    {o : P.Orientation} (hP : P.Presents o D) : GridTilt.writhe G = P.writhe o := by
  obtain ⟨i, hper, hD⟩ := h
  have hpt : ∀ q p : ℤ, !₂[gridColumns G i q, gridRows G i (p + 1)] =
      !₂[1 / 2 + (((G.next ^ q) i : ℕ) : ℝ), 1 / 2 + ((G.O ((G.next ^ p) i) : ℕ) : ℝ)] := by
    intro q p
    simp [gridColumns, gridRows, Grid.Diagram.cornerX, Grid.Diagram.cornerY,
      Grid.Diagram.next_zpow_add_one, Grid.Diagram.X_next]
  refine gridWrithe_eq_of_branches hP (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨q, p, hqp, rfl⟩ := hD.crossings_subset hx
    exact ⟨_, (crosses_grid_iff i q p).1 hqp, hpt q p⟩
  obtain ⟨s, r⟩ := x
  obtain ⟨q, rfl⟩ := exists_zpow_eq hper s
  obtain ⟨p, rfl⟩ := exists_zpow_eq hper r
  have hqp := (crosses_grid_iff i q p).2 hx
  obtain ⟨K, c, hc, hsmall, hl, hcur, hover⟩ := hD.exists_isOver_iff
  obtain ⟨τ, σ, hτσ⟩ := exists_isCrossingAt hl hsmall hc hqp
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hω : π / n ≠ 0 := (div_pos pi_pos hn).ne'
  have hcur' : D 0 = curve n (gridColumns G i) (gridRows G i) c := funext hcur
  obtain ⟨dX, dY, ⟨v, hv, hv'⟩, w, hw, hw'⟩ := hτσ.exists_hasDerivAt hl hsmall hc
  have hx : ∀ x : ℝ, x * (π / n) / (π / n) = x := fun x => mul_div_cancel_right₀ x hω
  have eτ := hasDerivAt_curve (n := n) (s := τ * (π / n)) ((hx τ).symm ▸ dX) ((hx τ).symm ▸ hv)
  have eσ := hasDerivAt_curve (n := n) (s := σ * (π / n)) ((hx σ).symm ▸ hw) ((hx σ).symm ▸ dY)
  have pτ : D 0 (τ * (π / n)) = !₂[gridColumns G i q, gridRows G i (p + 1)] := by
    rw [hcur, curve, hx, hτσ.fst_vertical, hτσ.snd_vertical]
  have pσ : D 0 (σ * (π / n)) = !₂[gridColumns G i q, gridRows G i (p + 1)] := by
    rw [hcur, curve, hx, hτσ.fst_horizontal, hτσ.snd_horizontal]
  obtain ⟨o₁, o₂⟩ := hover q p τ σ hτσ
  rw [gridLevel_two_mul, gridLevel_two_mul_add_one] at o₁ o₂
  refine ⟨0, 0, τ * (π / n), σ * (π / n), pτ.trans (hpt q p), pσ.trans pτ.symm,
    o₁.2 one_pos, fun h => (o₂.1 h).not_gt one_pos, ?_⟩
  rw [hcur', eτ.deriv, eσ.deriv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
    true_and]
  have hω' : 0 < (π / n)⁻¹ := inv_pos.2 (div_pos pi_pos hn)
  simp only [gridColumns, gridRows, Grid.Diagram.cornerX, Grid.Diagram.cornerY,
    Grid.Diagram.next_zpow_add_one, Grid.Diagram.X_next, add_sub_add_left_eq_sub] at hv' hw'
  rw [← mul_assoc, ← mul_assoc]
  exact ⟨mul_pos hv' hω', mul_pos hw' hω'⟩

end Published3.Links
