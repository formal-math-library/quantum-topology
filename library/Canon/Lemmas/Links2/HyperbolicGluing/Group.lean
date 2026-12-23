/-
The gluing equations of a gluing of ideal tetrahedra.
-/
import Canon.Lemmas.Links2.HyperbolicGluing
import Canon.Published2.HyperbolicGluing.Group

/-!
# The gluing equations

The tetrahedra of a gluing fit together around an edge exactly when the product of their edge
invariants is `1` and the sum of the arguments of these invariants is `2π`.

## Main statements

* `Published2.HyperbolicGluing.isEdgeCycle_iff`: the gluing equations.
-/

namespace Published2.HyperbolicGluing

open Hyperbolic IdealTetrahedron
open EdgeDegree (Corner next)
open scoped MatrixGroups OnePoint

universe u

variable {τ : Type u} (G : HyperbolicGluing τ)

/-- One step of the walk around an edge with ends `ρ 0` and `ρ 1`, from the face opposite `ρ 3`
through the face opposite `ρ 2`. -/
def flagStep (y : τ × Equiv.Perm (Fin 4)) : τ × Equiv.Perm (Fin 4) :=
  ((G.partner (y.1, y.2 2)).1, G.vertexMap (y.1, y.2 2) * y.2 * Equiv.swap 2 3)

/-- The place in the cycle of tetrahedra around an edge that belongs to a flag. -/
def corner (y : τ × Equiv.Perm (Fin 4)) : Corner τ :=
  ⟨(y.1, y.2 3, y.2 2), y.2.injective.ne (by decide)⟩

/-- The steps of flags are the steps of the walk around an edge. -/
theorem corner_flagStep (y : τ × Equiv.Perm (Fin 4)) :
    corner (G.flagStep y) = next G.toTetrahedralGluing (corner y) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · simp [corner, flagStep, next]
  · simp [corner, flagStep, next]

/-- The steps of flags are the steps of the walk around an edge. -/
theorem corner_flagStep_iterate (y : τ × Equiv.Perm (Fin 4)) (n : ℕ) :
    corner (G.flagStep^[n] y) = (next G.toTetrahedralGluing)^[n] (corner y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, corner_flagStep]

/-- A matrix of the isometry `HyperbolicGluing.cycleElement`. -/
noncomputable def cycleMatrix (y : τ × Equiv.Perm (Fin 4)) : ℕ → SL(2, ℂ)
  | 0 => 1
  | n + 1 => cycleMatrix y n * (G.pairing ((G.flagStep^[n] y).1, (G.flagStep^[n] y).2 2))⁻¹

theorem moebius_cycleMatrix (y : τ × Equiv.Perm (Fin 4)) (n : ℕ) :
    moebius (G.cycleMatrix y n) = G.cycleElement (corner y) n := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    rw [cycleMatrix, map_mul, ih, map_inv, cycleElement, ← corner_flagStep_iterate]
    rfl

/-- The vertices of the tetrahedra in the ring around an edge. -/
noncomputable def placed (y : τ × Equiv.Perm (Fin 4)) (n : ℕ) (i : Fin 4) : OnePoint ℂ :=
  moebiusAtInfinity (G.cycleMatrix y n)
    (G.idealVertex (G.flagStep^[n] y).1 ((G.flagStep^[n] y).2 i))

/-- Two consecutive tetrahedra in the ring around an edge have three common vertices. -/
theorem placed_succ (y : τ × Equiv.Perm (Fin 4)) (n : ℕ) {i : Fin 4} (hi : i ≠ 3) :
    G.placed y (n + 1) i = G.placed y n (Equiv.swap 2 3 i) := by
  rw [placed, placed, Function.iterate_succ_apply', cycleMatrix]
  set z := G.flagStep^[n] y
  rw [moebiusAtInfinity, map_mul, mul_smul]
  refine congrArg _ ?_
  rw [map_inv, inv_smul_eq_iff]
  refine (G.pairing_idealVertex (z.1, z.2 2) (z.2 (Equiv.swap 2 3 i)) fun h => hi ?_).symm
  have := z.2.injective h
  rw [Equiv.swap_apply_eq_iff] at this
  simpa using this

theorem placed_injective (y : τ × Equiv.Perm (Fin 4)) (n : ℕ) :
    Function.Injective (G.placed y n) :=
  (MulAction.injective _).comp ((G.idealVertex_injective _).comp (Equiv.injective _))

/-- All tetrahedra of the ring around an edge contain this edge. -/
theorem placed_eq (y : τ × Equiv.Perm (Fin 4)) (n : ℕ) :
    G.placed y n 0 = G.placed y 0 0 ∧ G.placed y n 1 = G.placed y 0 1 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [placed_succ _ _ _ (by decide), placed_succ _ _ _ (by decide)]
    exact ih

/-- The shape parameter of a flag. -/
noncomputable def flagShape (y : τ × Equiv.Perm (Fin 4)) : ℂ :=
  Hyperbolic.shapeParameter (G.idealVertex y.1 ∘ y.2)

theorem flagShape_iterate (y : τ × Equiv.Perm (Fin 4)) (n : ℕ) :
    G.flagShape (G.flagStep^[n] y) = Hyperbolic.shapeParameter (G.placed y n) :=
  (shapeParameter_smul (G.cycleMatrix y n) _).symm

/-- The orientation is kept on the walk around an edge. -/
theorem im_flagShape_flagStep_pos {y : τ × Equiv.Perm (Fin 4)} (h : 0 < (G.flagShape y).im) :
    0 < (G.flagShape (G.flagStep y)).im := by
  have h1 := G.sign_vertexMap_mul (y.1, y.2 2)
  obtain ⟨c, hc, e⟩ := exists_im_shapeParameter_comp_perm y.2 _ (G.idealVertex_injective y.1)
  obtain ⟨d, hd, e'⟩ := exists_im_shapeParameter_comp_perm (G.flagStep y).2 _
    (G.idealVertex_injective (G.flagStep y).1)
  rw [flagShape] at h ⊢
  rw [e] at h
  rw [e', flagStep, map_mul, map_mul, Equiv.Perm.sign_swap (by decide)]
  set I := (Hyperbolic.shapeParameter (G.idealVertex y.1)).im
  set J := (Hyperbolic.shapeParameter (G.idealVertex (G.partner (y.1, y.2 2)).1)).im
  have hsign : ((Equiv.Perm.sign y.2 : ℤ) : ℝ) * ((Equiv.Perm.sign y.2 : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign y.2) with h | h <;> simp [h]
  push_cast at h1 ⊢
  set r : ℝ := ((Equiv.Perm.sign y.2 : ℤ) : ℝ)
  set m : ℝ := ((Equiv.Perm.sign (G.vertexMap (y.1, y.2 2)) : ℤ) : ℝ)
  have hI : 0 < r * I := by
    refine (pos_iff_pos_of_mul_pos ?_).1 hc
    rwa [mul_left_comm, ← mul_assoc]
  have hJ : 0 < -(m * r * J) := by
    refine (pos_iff_pos_of_mul_pos ?_).1 hI
    rw [show r * I * -(m * r * J) = -(m * (I * J)) by linear_combination -(m * I * J) * hsign]
    exact neg_pos.2 h1
  rw [show m * r * -1 * d * J = d * -(m * r * J) by ring]
  exact mul_pos hd hJ

theorem im_flagShape_iterate_pos {y : τ × Equiv.Perm (Fin 4)} (h : 0 < (G.flagShape y).im) (n : ℕ) :
    0 < (G.flagShape (G.flagStep^[n] y)).im := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact G.im_flagShape_flagStep_pos ih

/-- A permutation that fixes `2` and `3` is the identity or exchanges `0` and `1`. -/
theorem perm_eq_or_eq (σ : Equiv.Perm (Fin 4)) (h2 : σ 2 = 2) (h3 : σ 3 = 3) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide +revert

/-- When the walk around an edge returns, its ends are not exchanged. -/
theorem flagStep_iterate_eq {y : τ × Equiv.Perm (Fin 4)} (h : 0 < (G.flagShape y).im) {m : ℕ}
    (hm : (next G.toTetrahedralGluing)^[m] (corner y) = corner y) : G.flagStep^[m] y = y := by
  have hpos := G.im_flagShape_iterate_pos h m
  rw [← corner_flagStep_iterate] at hm
  set z := G.flagStep^[m] y
  obtain ⟨e1, e2, e3⟩ : z.1 = y.1 ∧ z.2 3 = y.2 3 ∧ z.2 2 = y.2 2 := by
    simpa [corner] using hm
  refine Prod.ext e1 ?_
  rcases perm_eq_or_eq (y.2⁻¹ * z.2) (by simp [e3]) (by simp [e2]) with h' | h'
  · exact (inv_mul_eq_one.1 h').symm
  · rw [inv_mul_eq_iff_eq_mul] at h'
    obtain ⟨c, hc, e'⟩ := exists_im_shapeParameter_comp_perm (Equiv.swap 0 1) _
      ((G.idealVertex_injective y.1).comp y.2.injective)
    rw [flagShape, e1, h', Equiv.Perm.coe_mul, ← Function.comp_assoc, e',
      Equiv.Perm.sign_swap (by decide)] at hpos
    rw [flagShape] at h
    push_cast at hpos
    nlinarith [mul_pos hc h]


/-- The product of the shape parameters on a walk around an edge is the factor by which the last
vertex of the ring of tetrahedra is moved, in a coordinate in which the ends of the edge are `∞` and
`0`. -/
theorem prod_flagShape_mul (y : τ × Equiv.Perm (Fin 4)) (n : ℕ) :
    (∏ i ∈ Finset.range n, G.flagShape (G.flagStep^[i] y)) *
        (idealBracket (G.placed y 0 1) (G.placed y 0 2) *
          idealBracket (G.placed y 0 0) (G.placed y n 2)) =
      idealBracket (G.placed y 0 0) (G.placed y 0 2) *
        idealBracket (G.placed y 0 1) (G.placed y n 2) := by
  induction n with
  | zero =>
    rw [Finset.prod_range_zero, one_mul]
    ring
  | succ n ih =>
    have h2 := G.placed_succ y n (show (2 : Fin 4) ≠ 3 by decide)
    rw [Equiv.swap_apply_left] at h2
    obtain ⟨e0, e1⟩ := G.placed_eq y n
    have hinj := G.placed_injective y n
    have hne : ∀ i j : Fin 4, i ≠ j → idealBracket (G.placed y n i) (G.placed y n j) ≠ 0 :=
      fun i j hij h => hij (hinj (idealBracket_eq_zero_iff.1 h))
    have h03 := hne 0 3 (by decide)
    have h12 := hne 1 2 (by decide)
    have h02 := hne 0 2 (by decide)
    rw [← e0, ← e1] at ih ⊢
    rw [Finset.prod_range_succ, flagShape_iterate, Hyperbolic.shapeParameter, h2]
    refine mul_right_cancel₀ (mul_ne_zero h12 h03) ?_
    field_simp
    linear_combination idealBracket (G.placed y n 1) (G.placed y n 3) * ih

/-- The cycle transformation of an edge is the identity exactly when the product of the labels is
`1`. -/
theorem cycleElement_eq_one_iff_prod_flagShape {y : τ × Equiv.Perm (Fin 4)}
    (h : 0 < (G.flagShape y).im) {m : ℕ}
    (hm : (next G.toTetrahedralGluing)^[m] (corner y) = corner y) :
    G.cycleElement (corner y) m = 1 ↔ ∏ i ∈ Finset.range m, G.flagShape (G.flagStep^[i] y) = 1 := by
  have hy := G.flagStep_iterate_eq h hm
  have h0 : ∀ i, G.placed y 0 i = G.idealVertex y.1 (y.2 i) := fun i => by
    rw [placed, cycleMatrix, moebiusAtInfinity, map_one, one_smul]
    rfl
  have hm' : ∀ i, G.placed y m i = moebiusAtInfinity (G.cycleMatrix y m) (G.placed y 0 i) :=
    fun i => by rw [h0, placed, hy]
  have hinj := G.placed_injective y 0
  have hne : ∀ i j : Fin 4, i ≠ j → idealBracket (G.placed y 0 i) (G.placed y 0 j) ≠ 0 :=
    fun i j hij h => hij (hinj (idealBracket_eq_zero_iff.1 h))
  have hprod := G.prod_flagShape_mul y m
  rw [← moebius_cycleMatrix]
  constructor
  · intro h1
    have e : G.placed y m 2 = G.placed y 0 2 := by
      rw [hm', moebiusAtInfinity_eq_of_moebius_eq_one h1]
    rw [e] at hprod
    refine mul_right_cancel₀ (mul_ne_zero (hne 1 2 (by decide)) (hne 0 2 (by decide))) ?_
    rw [hprod, one_mul, mul_comm]
  · intro h1
    rw [h1, one_mul] at hprod
    have e : G.placed y m 2 = G.placed y 0 2 := by
      have := idealBracket_plucker (G.placed y 0 0) (G.placed y 0 1) (G.placed y 0 2)
        (G.placed y m 2)
      refine (idealBracket_eq_zero_iff.1 ((mul_eq_zero.1 ?_).resolve_left
        (hne 0 1 (by decide)))).symm
      linear_combination this - hprod
    rw [← map_one moebius]
    refine moebius_eq_of_eq hinj 3 fun i hi => ?_
    rw [← hm', moebiusAtInfinity, map_one, one_smul]
    fin_cases i
    exacts [(G.placed_eq y m).1, (G.placed_eq y m).2, e, absurd rfl hi]

/-- **The edge equation.** The cycle transformation of an edge is the identity exactly when the
product of the edge invariants of the tetrahedra at this edge is `1`. -/
theorem cycleElement_eq_one_iff (x : Corner τ) {m : ℕ}
    (hm : (next G.toTetrahedralGluing)^[m] x = x) :
    let y (i : ℕ) : τ × Fin 4 × Fin 4 := ((next G.toTetrahedralGluing)^[i] x).1
    G.cycleElement x m = 1 ↔
      ∏ i ∈ Finset.range m, edgeInvariant (G.idealVertex (y i).1) (y i).2.1 (y i).2.2 = 1 := by
  obtain ⟨y, rfl, hy⟩ : ∃ y, corner y = x ∧ 0 < (G.flagShape y).im := by
    obtain ⟨⟨t, a, b⟩, hab⟩ := x
    obtain ⟨ρ, rfl, rfl, hρ⟩ :=
      exists_perm (G.idealVertex_injective t) (G.im_shapeParameter_ne_zero t) hab
    exact ⟨(t, ρ), rfl, hρ⟩
  intro z
  rw [G.cycleElement_eq_one_iff_prod_flagShape hy hm]
  refine Iff.of_eq (congrArg (· = 1) (Finset.prod_congr rfl fun i _ => ?_))
  have e : z i = (corner (G.flagStep^[i] y)).1 := by rw [corner_flagStep_iterate]
  rw [e]
  exact (edgeInvariant_eq (G.idealVertex_injective _) _ (G.im_flagShape_iterate_pos hy i)).symm

/-- **The gluing equations.** The tetrahedra fit together around an edge exactly when the product of
their edge invariants at this edge is `1` and the sum of the arguments is `2π`. -/
theorem isEdgeCycle_iff (x : Corner τ) (m : ℕ) :
    let y (i : ℕ) : τ × Fin 4 × Fin 4 := ((next G.toTetrahedralGluing)^[i] x).1
    G.IsEdgeCycle x m ↔ Function.minimalPeriod (next G.toTetrahedralGluing) x = m ∧
      ∏ i ∈ Finset.range m, edgeInvariant (G.idealVertex (y i).1) (y i).2.1 (y i).2.2 = 1 ∧
      ∑ i ∈ Finset.range m, (edgeInvariant (G.idealVertex (y i).1) (y i).2.1 (y i).2.2).arg =
        2 * Real.pi := by
  refine and_congr_right fun hm => and_congr_left fun _ => G.cycleElement_eq_one_iff x ?_
  rw [← hm]
  exact Function.iterate_minimalPeriod

end Published2.HyperbolicGluing
