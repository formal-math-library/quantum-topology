/-
Among finitely many disjoint Jordan curves in the open unit disc of the plane, one bounds an
embedded closed disc that misses the others.
-/
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.DiscNormal

/-!
# An innermost disc of a finite family of disjoint Jordan curves

Let `K 0, …, K n` be pairwise disjoint Jordan curves in the open unit disc of the plane.  A curve
`K i₀` whose closed cell is minimal for inclusion is innermost: a curve of the family that meets
the cell of `K i₀` has its own cell inside `K i₀`
(`Jordan.IsJordanCurve.cell_subset_inside_of_mem`), so it is `K i₀`.  By the Schoenflies theorem
(`Jordan.schoenflies`) the cell of `K i₀` is the image of the closed unit disc under a continuous
injective map that carries the unit circle onto `K i₀`, and this cell lies in the open unit disc,
because the complement of the open unit disc is outside the curve.

## Main statement

* `Jordan.exists_innermost_disc`: an innermost curve of the family and an embedded closed disc
  bounded by it, in the open unit disc and off the other curves.
-/

open Set Metric

namespace Jordan

/-- Among finitely many pairwise disjoint Jordan curves in the open unit disc of the plane there
is one, `K i₀`, that bounds an embedded closed disc missing the others: a map `e`, continuous and
injective on the closed unit disc, that carries the unit circle onto `K i₀` and the closed unit
disc into the open unit disc, off every other curve of the family. -/
theorem exists_innermost_disc {n : ℕ} {K : Fin (n + 1) → Set ℂ} (hK : ∀ i, IsJordanCurve (K i))
    (hd : Pairwise (Function.onFun Disjoint K)) (hball : ∀ i, K i ⊆ ball 0 1) :
    ∃ (i₀ : Fin (n + 1)) (e : ℂ → ℂ), ContinuousOn e (closedBall 0 1) ∧
      InjOn e (closedBall 0 1) ∧ e '' sphere 0 1 = K i₀ ∧ e '' closedBall 0 1 ⊆ ball 0 1 ∧
      ∀ j, j ≠ i₀ → Disjoint (e '' closedBall 0 1) (K j) := by
  -- a curve whose cell is minimal
  obtain ⟨i₀, -, hmin⟩ :=
    (finite_univ (α := Fin (n + 1))).exists_minimalFor (fun i => cell (K i)) univ univ_nonempty
  -- its cell misses the other curves
  have hfree : ∀ j, j ≠ i₀ → Disjoint (cell (K i₀)) (K j) := by
    intro j hj
    rw [disjoint_left]
    intro x hx hxj
    have h1 : cell (K j) ⊆ inside (K i₀) :=
      (hK i₀).cell_subset_inside_of_mem (hK j) (hd hj) hxj hx
    have h2 : cell (K i₀) ⊆ cell (K j) := hmin (mem_univ j) (h1.trans subset_union_left)
    obtain ⟨z, hz⟩ := (hK i₀).nonempty
    exact (disjoint_inside (K i₀)).le_bot ⟨h1 (h2 (subset_cell _ hz)), hz⟩
  -- the cell is an embedded closed disc
  obtain ⟨γ, hγ, hinj, hγr⟩ := hK i₀
  obtain ⟨H, hHc, hHinj, hHimg, hHγ⟩ := schoenflies (γ := fun ζ : Circle => (ζ : ℂ)) (γ' := γ)
    continuous_subtype_val Circle.coe_injective hγ hinj
  have hcell : cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [range_coe_circle, cell, inside_sphere one_pos]
    exact ball_union_sphere
  rw [hcell, hγr] at hHimg
  rw [hcell] at hHc hHinj
  refine ⟨i₀, H, hHc, hHinj, ?_, ?_, fun j hj => hHimg ▸ hfree j hj⟩
  · rw [← hγr, ← range_coe_circle, ← range_comp]
    exact congrArg range (funext hHγ)
  · rw [hHimg]
    rintro x (hx | hx)
    · by_contra hxb
      exact (disjoint_inside_outside (K i₀)).le_bot
        ⟨hx, compl_ball_subset_outside (hK i₀).isCompact (hball i₀) hxb⟩
    · exact hball i₀ hx

end Jordan
