/-
The opposite orientation of a link cobordism.
-/
import Canon.Lemmas.Knot.Cobordism.Reverse

/-!
# The opposite orientation of a link cobordism

A link cobordism `S` from `L₀` to `L₁` is an oriented surface in `ℝ³ × [0, 1]` on which the pair
(velocity of the link, upward vector) is a positive frame at both ends.  The same surface with the
opposite orientation is a link cobordism from the reverse of `L₀` to the reverse of `L₁`.

## Main definitions

* `Knot.LinkCobordism.opposite`: a link cobordism with the opposite orientation.

## Main results

* `Knot.LinkCobordism.wedge_opposite_coframe`: the opposite cobordism has the opposite
  orientation.
* `Knot.LinkCobordism.wedge_bottom_pos`, `Knot.LinkCobordism.wedge_top_pos`: the orientation of a
  link cobordism at its two ends.
* `Knot.LinkCobordism.slice_zero`, `Knot.LinkCobordism.slice_one`: the two ends of the surface.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable {n : ℕ}

/-- The reverse of a link has the same points. -/
theorem carrier_reverse_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Link 𝓘(ℝ, F) F n) : L.reverse.carrier = L.carrier := by
  ext x
  simp only [carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, -t, rfl⟩
  · rintro ⟨i, t, rfl⟩
    refine ⟨i, -t, ?_⟩
    show L i (- -t) = L i t
    rw [neg_neg]

/-- The velocity of the reverse of a link. -/
theorem deriv_reverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Link 𝓘(ℝ, F) F n) (i : Fin n) (s : ℝ) :
    deriv (L.reverse i) s = -deriv (L i) (-s) := by
  have h : L.reverse i = fun t => L i (-t) := rfl
  rw [h, deriv_comp_neg]

end Link

/-- The pair of forms of a collar over a curve with the opposite velocity: the first form
changes its sign. -/
theorem collarCoframe_neg (v : EuclideanSpace ℝ (Fin 3)) :
    collarCoframe (-v) = (-(collarCoframe v).1, (collarCoframe v).2) := by
  rw [collarCoframe_eq, collarCoframe_eq]
  refine Prod.ext (ContinuousLinearMap.ext fun p => ?_) rfl
  simp

/-- The exterior product of a pair of forms changes its sign with the first form. -/
theorem wedge_neg_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (u w : E) : wedge (-ab.1, ab.2) u w = -wedge ab u w := by
  rw [wedge_apply, wedge_apply]
  simp only [neg_apply]
  ring

/-- The exterior product of a pair of forms changes its sign with its first argument. -/
theorem wedge_neg_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ab : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (u w : E) : wedge ab (-u) w = -wedge ab u w := by
  rw [wedge_apply, wedge_apply]
  simp only [map_neg]
  ring

namespace LinkCobordism

variable {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The link cobordism `S` from `L₀` to `L₁` with the opposite orientation, a link cobordism from
the reverse of `L₀` to the reverse of `L₁`: the same surface, with the first form of the pair
that orients it replaced by its negative. -/
def opposite (S : LinkCobordism L₀ L₁) : LinkCobordism L₀.reverse L₁.reverse where
  carrier := S.carrier
  coframe p := (-(S.coframe p).1, (S.coframe p).2)
  exists_chart' := by
    intro p hp
    obtain ⟨V, φ, hφ, q, hq, hqp⟩ := S.exists_chart' p hp
    refine ⟨Prod.swap ⁻¹' V, φ ∘ Prod.swap, hφ.comp_swap fun r hr => ?_, q.swap, ?_, ?_⟩
    · rw [wedge_neg_fst]
      exact neg_neg_of_pos (hφ.wedge_pos hr)
    · show q.swap.swap ∈ V
      rw [Prod.swap_swap]
      exact hq
    · show φ q.swap.swap = p
      rw [Prod.swap_swap, hqp]
  isCompact' := S.isCompact'
  bottom' := by
    obtain ⟨ε, hε, h⟩ := S.bottom'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · rw [L₀.carrier_reverse_eq]
      exact (h t ht).1 x
    · show (-(S.coframe (L₀ i (-s), t)).1, (S.coframe (L₀ i (-s), t)).2) = _
      rw [(h t ht).2 i (-s), L₀.deriv_reverse, collarCoframe_neg]
  top' := by
    obtain ⟨ε, hε, h⟩ := S.top'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · rw [L₁.carrier_reverse_eq]
      exact (h t ht).1 x
    · show (-(S.coframe (L₁ i (-s), t)).1, (S.coframe (L₁ i (-s), t)).2) = _
      rw [(h t ht).2 i (-s), L₁.deriv_reverse, collarCoframe_neg]

/-- The opposite cobordism has the same points. -/
theorem opposite_carrier (S : LinkCobordism L₀ L₁) : S.opposite.carrier = S.carrier := rfl

/-- The opposite cobordism has the same surface. -/
theorem opposite_surface (S : LinkCobordism L₀ L₁) : S.opposite.surface = S.surface := rfl

/-- The pair of forms of the opposite cobordism. -/
theorem opposite_coframe (S : LinkCobordism L₀ L₁) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    S.opposite.coframe p = (-(S.coframe p).1, (S.coframe p).2) := rfl

/-- The opposite cobordism has the opposite orientation: its pair of forms takes the opposite
value on every pair of vectors. -/
theorem wedge_opposite_coframe (S : LinkCobordism L₀ L₁) (p u w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    wedge (S.opposite.coframe p) u w = -wedge (S.coframe p) u w := by
  rw [opposite_coframe, wedge_neg_fst]

/-- At the source of a link cobordism, the pair (velocity of the link, upward vector) is a
positive frame of the surface. -/
theorem wedge_bottom_pos (S : LinkCobordism L₀ L₁) (i : Fin n₀) (s : ℝ) :
    0 < wedge (S.coframe (L₀ i s, 0)) (deriv (L₀ i) s, 0) (0, 1) := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  rw [(h 0 hε).2 i s]
  exact wedge_collarCoframe_pos (L₀.deriv_ne_zero i s)

/-- At the target of a link cobordism, the pair (velocity of the link, upward vector) is a
positive frame of the surface. -/
theorem wedge_top_pos (S : LinkCobordism L₀ L₁) (i : Fin n₁) (s : ℝ) :
    0 < wedge (S.coframe (L₁ i s, 1)) (deriv (L₁ i) s, 0) (0, 1) := by
  obtain ⟨ε, hε, h⟩ := S.top'
  rw [(h 1 (by linarith)).2 i s]
  exact wedge_collarCoframe_pos (L₁.deriv_ne_zero i s)

/-- The slice of a link cobordism at the height `0` is its source. -/
theorem slice_zero (S : LinkCobordism L₀ L₁) : {x | (x, (0 : ℝ)) ∈ S.carrier} = L₀.carrier := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  ext x
  exact (h 0 hε).1 x

/-- The slice of a link cobordism at the height `1` is its target. -/
theorem slice_one (S : LinkCobordism L₀ L₁) : {x | (x, (1 : ℝ)) ∈ S.carrier} = L₁.carrier := by
  obtain ⟨ε, hε, h⟩ := S.top'
  ext x
  exact (h 1 (by linarith)).1 x

/-- A link cobordism between two links is one between any two links equal to them, with the
same points and the same pair of forms. -/
theorem exists_of_eq {K₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (h₀ : K₀ = L₀) (h₁ : K₁ = L₁) (S : LinkCobordism K₀ K₁) :
    ∃ S' : LinkCobordism L₀ L₁, S'.carrier = S.carrier ∧ S'.coframe = S.coframe := by
  subst h₀ h₁
  exact ⟨S, rfl, rfl⟩

end LinkCobordism

end Knot
