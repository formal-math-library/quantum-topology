/-
The order of the ends of two pairs of disjoint arcs that join four points in two ways.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingCircle
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingTurn

/-!
# The order of the ends of a saddle

Two disjoint arcs of a disc have the ends of either on one side of the chord of the other.  If
four points are joined by disjoint arcs in two ways, one side tells the order of all four.

## Main results

* `FloerLinks.MovePlacement.IsUnitArcs.chordSide_pos_iff_of_disjoint`: disjoint arcs.
* `FloerLinks.MovePlacement.haveSameOrder_of_exchanged`: the same order for two saddles.
-/

open Set Metric Jordan FoamCat

noncomputable section

namespace FloerLinks.MovePlacement

/-- **The ends of an arc are on one side of the chord of another that it misses.** -/
theorem IsUnitArcs.chordSide_pos_iff_of_disjoint {α : Fin 2 → ℝ → ℂ} (h : IsUnitArcs α ∅)
    {i j : Fin 2} (hji : j ≠ i) :
    0 < chordSide (α i 0) (α i 1) (α j 0) ↔ 0 < chordSide (α i 0) (α i 1) (α j 1) := by
  have hinj : ∀ i, InjOn (α i) (Icc 0 1) := fun i => h.injOn (by simp)
  have hfree : ∀ e x : ℝ, e ∈ Icc (0 : ℝ) 1 → x ∈ Icc (0 : ℝ) 1 → ∀ y ∈ uIoo e x,
      α j y ∉ α i '' Icc 0 1 := fun e x he hx y hy ⟨u, hu, hu'⟩ => by
    rcases h.meet i j u hu y (uIcc_subset_Icc he hx (Ioo_subset_Icc_self hy)) hu'
      (fun e' => hji (congrArg Prod.fst e').symm) with hp | hp <;> exact hp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hoff : ∀ s : ℝ, s = 0 ∨ s = 1 → α j s ∉ ({α i 0, α i 1} : Set ℂ) := by
    intro s hs hm
    rcases hm with hm | hm
    exacts [hji (h.eq_of_end hs h0 hm).1, hji (h.eq_of_end hs h1 hm).1]
  have key : ∀ {J₁ J₂ : Set ℂ}, IsCut (sphere 0 1) J₁ J₂ (α i '' Icc 0 1) (α i 0) (α i 1) →
      α j 0 ∈ J₁ → α j 1 ∈ J₁ := fun {J₁ J₂} hc hJ => by
    refine h.end_mem hc hji (Or.inr rfl) h0 one_ne_zero (hinj j) (hfree 1 0 h1 h0) ?_
    rw [uIoo_comm]
    exact h.end_piece hc hji (Or.inl rfl) h1 zero_ne_one (hinj j) (hfree 0 1 h0 h1) hJ
  have hcut := h.isCut (hinj i)
  have hon : α j 0 ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (h.norm_ends j).1
  rcases (hcut.union_eq.symm ▸ hon : α j 0 ∈ _ ∪ _) with hJ | hJ
  · exact chordSide_pos_iff_pos hcut hJ (hoff 0 (.inl rfl)) (key hcut hJ) (hoff 1 (.inr rfl))
  · exact chordSide_pos_iff_pos hcut.symm hJ (hoff 0 (.inl rfl)) (key hcut.symm hJ)
      (hoff 1 (.inr rfl))

variable {c c' : ℝ × ℝ} {r r' : ℝ} {p p' : Fin 2 × Bool → ℝ × ℝ}
  {γ δ γ' δ' : Fin 2 → ℝ → ℝ × ℝ}

/-- The sides of four points that disjoint arcs join in two ways, from one of them. -/
theorem chordSide_pos_iff_of_exchanged (hγ : IsArcs c r γ ∅) (hδ : IsArcs c r δ ∅)
    (hγe : ∀ i, γ i 0 = p (i, false) ∧ γ i 1 = p (i, true))
    (hδe : ∀ i, δ i 0 = p (i, false) ∧ δ i 1 = p (1 - i, true)) (hi : Function.Injective p)
    (x y : Fin 2 × Bool) (hx : x ≠ (0, false)) (hy : y ≠ (0, false)) (hxy : x ≠ y) :
    0 < chordSide (unitChart c hγ.pos (p (0, false))) (unitChart c hγ.pos (p x))
        (unitChart c hγ.pos (p y)) ↔
      ((x.1 : ℕ) * 2 + x.2.toNat < (y.1 : ℕ) * 2 + y.2.toNat ↔
        0 < chordSide (unitChart c hγ.pos (p (0, false))) (unitChart c hγ.pos (p (0, true)))
          (unitChart c hγ.pos (p (1, false)))) := by
  set z : Fin 2 × Bool → ℂ := fun x => unitChart c hγ.pos (p x) with hz
  have hn : ∀ x, ‖z x‖ = 1 := by
    rintro ⟨i, _ | _⟩
    · simpa [z, hγe] using (hγ.unitArcs.norm_ends i).1
    · simpa [z, hγe] using (hγ.unitArcs.norm_ends i).2
  have ne : ∀ {x y}, x ≠ y → z x ≠ z y := fun h h' =>
    h (hi ((unitChart c hγ.pos).injective h'))
  have hanti : ∀ {x y}, x ≠ (0, false) → y ≠ (0, false) → x ≠ y →
      (0 < chordSide (z (0, false)) (z y) (z x) ↔ ¬ 0 < chordSide (z (0, false)) (z x) (z y)) :=
    fun {x y} hx hy hxy => by
      have h0 := chordSide_ne_zero (hn (0, false)) (hn x) (hn y) (ne hx.symm) (ne hy.symm) (ne hxy)
      rw [chordSide_swap_right (z (0, false)) (z x) (z y)]
      constructor
      · intro h; linarith
      · intro h
        have := lt_of_le_of_ne (not_lt.1 h) h0
        linarith
  have h₁ : 0 < chordSide (z (0, false)) (z (0, true)) (z (1, false)) ↔
      0 < chordSide (z (0, false)) (z (0, true)) (z (1, true)) := by
    simpa [z, hγe] using hγ.unitArcs.chordSide_pos_iff_of_disjoint (show (1 : Fin 2) ≠ 0 by decide)
  have h₂ : 0 < chordSide (z (0, false)) (z (1, true)) (z (1, false)) ↔
      0 < chordSide (z (0, false)) (z (1, true)) (z (0, true)) := by
    simpa [z, hδe] using hδ.unitArcs.chordSide_pos_iff_of_disjoint (show (1 : Fin 2) ≠ 0 by decide)
  have e₁ := hanti (x := ((0 : Fin 2), true)) (y := (1, false)) (by decide) (by decide) (by decide)
  have e₂ := hanti (x := ((0 : Fin 2), true)) (y := (1, true)) (by decide) (by decide) (by decide)
  have e₃ := hanti (x := ((1 : Fin 2), false)) (y := (1, true)) (by decide) (by decide) (by decide)
  have f₁ := h₁.symm
  have f₂ := e₂.trans (not_congr f₁)
  have f₃ := h₂.trans f₂
  have f₄ : 0 < chordSide (z (0, false)) (z (1, false)) (z (1, true)) ↔
      0 < chordSide (z (0, false)) (z (0, true)) (z (1, false)) :=
    not_iff_not.1 (e₃.symm.trans f₃)
  show 0 < chordSide (z (0, false)) (z x) (z y) ↔ (_ ↔ 0 < chordSide (z (0, false)) (z _) (z _))
  obtain ⟨i, _ | _⟩ := x <;> obtain ⟨j, _ | _⟩ := y <;> fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hx
      | exact absurd rfl hy
      | exact absurd rfl hxy
      | simp [f₁, f₂, f₃, f₄, e₁]

/-- **The same order for two saddles.**  Points that disjoint arcs join in two ways have the
order of those of another such figure as soon as one side is the same. -/
theorem haveSameOrder_of_exchanged (hγ : IsArcs c r γ ∅) (hδ : IsArcs c r δ ∅)
    (hγ' : IsArcs c' r' γ' ∅) (hδ' : IsArcs c' r' δ' ∅)
    (hγe : ∀ i, γ i 0 = p (i, false) ∧ γ i 1 = p (i, true))
    (hδe : ∀ i, δ i 0 = p (i, false) ∧ δ i 1 = p (1 - i, true))
    (hγe' : ∀ i, γ' i 0 = p' (i, false) ∧ γ' i 1 = p' (i, true))
    (hδe' : ∀ i, δ' i 0 = p' (i, false) ∧ δ' i 1 = p' (1 - i, true))
    (hi : Function.Injective p) (hi' : Function.Injective p')
    (h : 0 < chordSide (unitChart c hγ.pos (p (0, false))) (unitChart c hγ.pos (p (0, true)))
          (unitChart c hγ.pos (p (1, false))) ↔
        0 < chordSide (unitChart c' hγ'.pos (p' (0, false)))
          (unitChart c' hγ'.pos (p' (0, true))) (unitChart c' hγ'.pos (p' (1, false)))) :
    HaveSameOrder c c' r r' p p' := by
  refine haveSameOrder_of_chordSide hγ.pos hγ'.pos (fun x => ?_) (fun x => ?_) hi hi' (0, false)
    fun x y hx hy hxy => ?_
  · obtain ⟨i, _ | _⟩ := x
    exacts [(hγe i).1 ▸ (hγ.norm_ends i).1, (hγe i).2 ▸ (hγ.norm_ends i).2]
  · obtain ⟨i, _ | _⟩ := x
    exacts [(hγe' i).1 ▸ (hγ'.norm_ends i).1, (hγe' i).2 ▸ (hγ'.norm_ends i).2]
  · rw [chordSide_pos_iff_of_exchanged hγ hδ hγe hδe hi x y hx hy hxy,
      chordSide_pos_iff_of_exchanged hγ' hδ' hγe' hδe' hi' x y hx hy hxy, h]

end FloerLinks.MovePlacement

end
