/-
Cycles of Lee's complex given by their values at the colourings of the circles.
-/
import Canon.Lemmas.Lee.DartCube
import Canon.Lemmas.Lee.GradingBounds
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Cycles in colour coordinates

A chain of Lee's complex is determined by its values at the colourings of the circles of every
state, and there the differential is the weight matrix of the cube.  These values may be taken in
any field extension of `ℚ`: a functional over `ℚ` carries a cycle over such a field to a rational
one.

* `KhovanovB.LeeCube.sum_colourWeight_mul_wMatrix`: after division by the product of square roots
  of twice the colours, the differential adds up neighbours with signs and those roots.
* `KhovanovB.le_sMax_of_weightedColourCycle`: the bound in these weighted coordinates.
* `KhovanovB.le_sMax_of_colourCycle`: values that are closed for the weight matrix, that have no
  monomial of `q`-grading below `N` and that do not vanish at an alternating colouring show
  `N ≤ s_max`.
-/

namespace KhovanovB

open Diagram Finset

namespace LeeCube

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

omit [Fintype X] in
/-- The chain with given values at the colourings, at a monomial. -/
theorem vecMul_charInv_apply (g : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) (s : Fin n → Bool)
    (ε : Circ s → Bool) :
    Matrix.vecMul g (charInv Circ) ⟨s, ε⟩ =
      ((2 : ℚ) ^ Fintype.card (Circ s))⁻¹ * ∑ κ : Circ s → Bool, chi ε κ * g ⟨s, κ⟩ := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sigma, sum_eq_single s, mul_sum]
  · refine sum_congr rfl fun κ _ => ?_
    simp only [charInv, Matrix.blockDiagonal'_apply_eq, Matrix.of_apply]
    ring
  · intro t _ ht
    refine sum_eq_zero fun κ _ => ?_
    rw [charInv, Matrix.blockDiagonal'_apply_ne _ _ _ ht, mul_zero]
  · simp

omit [Fintype X] in
/-- The chain with given values at the colourings has these values. -/
theorem coord_vecMul_charInv (g : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ)
    (x : Σ s : Fin n → Bool, Circ s → Bool) :
    coord x (Matrix.vecMul g (charInv Circ)) = g x := by
  rw [coord_eq, Matrix.vecMul_vecMul, mul_eq_one_comm.1 charMatrix_mul_charInv, Matrix.vecMul_one]

/-- A chain whose values at the colourings are closed for the weight matrix is a cycle. -/
theorem vecMul_charInv_leeMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      CubeCommutes.MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (g : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ)
    (hg : Matrix.vecMul g (wMatrix circleOf p q) = 0) :
    Matrix.vecMul (Matrix.vecMul g (charInv Circ)) (leeMatrix circleOf p q) = 0 := by
  set f := Matrix.vecMul g (charInv Circ) with hf
  have h1 : Matrix.vecMul (Matrix.vecMul f (leeMatrix circleOf p q)) (charMatrix Circ) = 0 := by
    rw [Matrix.vecMul_vecMul, leeMatrix_mul_charMatrix circleOf p q hsurj hMS,
      ← Matrix.vecMul_vecMul, hf, Matrix.vecMul_vecMul g,
      mul_eq_one_comm.1 charMatrix_mul_charInv, Matrix.vecMul_one, hg]
  have h2 := congrArg (fun v => Matrix.vecMul v (charInv Circ)) h1
  simp only [Matrix.zero_vecMul] at h2
  rw [Matrix.vecMul_vecMul (Matrix.vecMul f (leeMatrix circleOf p q)), charMatrix_mul_charInv,
    Matrix.vecMul_one] at h2
  exact h2

variable {K : Type*} [Field K] [CharZero K] (r : Bool → K)

/-- The product of the weights `r` of the colours of the circles of a colouring. -/
def colourWeight (x : Σ s : Fin n → Bool, Circ s → Bool) : K :=
  ∏ C, r (x.2 C)

variable {r} (hr : ∀ b, r b * r b = 2 * ((sg b : ℚ) : K))

include hr

/-- Along an edge of the cube the weight of a colouring times the weight of the edge is the weight
of the colour at the crossing times the weight of the colouring of the target. -/
theorem colourWeight_mul_wEntry (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      CubeCommutes.MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {c : Fin n} {x y : Σ s : Fin n → Bool, Circ s → Bool} (h1 : x.1 c = false)
    (h2 : y.1 = Function.update x.1 c true) (h3 : col circleOf y = col circleOf x) :
    colourWeight r x * (wEntry circleOf p q c x y : K) =
      r (col circleOf y (p c)) * colourWeight r y := by
  rw [wEntry_eq circleOf p q h1 h2 h3, h3]
  have hM := hMS x.1 y.1 c h1 h2
  have hcol : ∀ z, y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z) := congrFun h3
  unfold colourWeight
  show _ = r (x.2 (circleOf x.1 (p c))) * _
  by_cases hpq : circleOf x.1 (p c) = circleOf x.1 (q c)
  · rw [if_pos hpq, prod_fine (hM.split hpq) (hsurj _) (hsurj _) (fun b => r (y.2 b))
      (fun a => r (x.2 a)) (fun z _ => congrArg r (hcol z).symm),
      ← Finset.mul_prod_erase univ (fun a => r (x.2 a)) (mem_univ (circleOf x.1 (p c))),
      hcol, hcol, hpq]
    push_cast
    rw [show col circleOf x (p c) = x.2 (circleOf x.1 (q c)) from congrArg x.2 hpq, ← hr]
    ring
  · have hR := hM.merge hpq
    rw [if_neg hpq, Rat.cast_one, mul_one, prod_fine hR (hsurj _) (hsurj _)
      (fun a => r (x.2 a)) (fun b => r (y.2 b)) (fun z _ => congrArg r (hcol z)),
      ← Finset.mul_prod_erase univ (fun b => r (y.2 b)) (mem_univ (circleOf y.1 (p c))), hcol,
      show x.2 (circleOf x.1 (q c)) = x.2 (circleOf x.1 (p c)) by
        rw [← hcol, ← hcol, hR.2.1]]
    ring

/-- **The differential is local in weighted colour coordinates.**  The weight matrix applied to
the weighted values `u` sums, over the crossings with the 1-smoothing whose strands have one
colour, the values at the colouring with that crossing changed back. -/
theorem sum_colourWeight_mul_wMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      CubeCommutes.MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (u : (Fin n → Bool) → (X → Bool) → K) (y : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ x : Σ s : Fin n → Bool, Circ s → Bool,
        colourWeight r x * u x.1 (col circleOf x) * (wMatrix circleOf p q x y : K) =
      colourWeight r y * ∑ c : Fin n,
        if y.1 c = true ∧ col circleOf y (p c) = col circleOf y (q c) then
          (CubeCommutes.edgeSign (Function.update y.1 c false) c : K) * r (col circleOf y (p c)) *
            u (Function.update y.1 c false) (col circleOf y)
        else 0 := by
  classical
  simp only [wMatrix, Rat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  by_cases hy : y.1 c = true ∧ col circleOf y (p c) = col circleOf y (q c)
  · rw [if_pos hy]
    have hup : y.1 = Function.update (Function.update y.1 c false) c true := by
      rw [Function.update_idem, ← hy.1, Function.update_eq_self]
    have hM := hMS _ y.1 c (Function.update_self c false y.1) hup
    let x₀ : Σ s : Fin n → Bool, Circ s → Bool := ⟨Function.update y.1 c false, fun a =>
      y.2 (circleOf y.1 (Function.surjInv (hsurj (Function.update y.1 c false)) a))⟩
    have hcol : col circleOf y = col circleOf x₀ := funext fun z =>
      (col_surjInv_of_mergeOrSplit hM.symm (hsurj _) (κ := y.2) hy.2 z).symm
    rw [sum_eq_single x₀]
    · rw [Rat.cast_mul, show colourWeight r x₀ * u x₀.1 (col circleOf x₀) *
          (((CubeCommutes.edgeSign x₀.1 c : ℚ) : K) * (wEntry circleOf p q c x₀ y : K)) =
        ((CubeCommutes.edgeSign x₀.1 c : ℚ) : K) * u x₀.1 (col circleOf x₀) *
          (colourWeight r x₀ * (wEntry circleOf p q c x₀ y : K)) by ring,
        colourWeight_mul_wEntry hr circleOf p q hsurj hMS (Function.update_self c false y.1) hup
          hcol, ← hcol, Rat.cast_intCast]
      ring
    · intro x _ hne
      rw [Rat.cast_mul]
      by_contra h
      have hw : wEntry circleOf p q c x y ≠ 0 := by
        intro h0
        rw [h0, Rat.cast_zero, mul_zero, mul_zero] at h
        exact h rfl
      obtain ⟨h1, h2, h3⟩ := (wEntry_ne_zero_iff _ _ _ _ _ _).1 hw
      refine hne (ext_of_col hsurj ?_ (h3.symm.trans hcol))
      show x.1 = Function.update y.1 c false
      rw [h2, Function.update_idem, ← h1, Function.update_eq_self]
    · simp
  · rw [if_neg hy, mul_zero]
    refine sum_eq_zero fun x _ => ?_
    rw [show wEntry circleOf p q c x y = 0 from ?_]
    · simp
    by_contra hw
    obtain ⟨h1, h2, h3⟩ := (wEntry_ne_zero_iff _ _ _ _ _ _).1 hw
    refine hy ⟨by rw [h2, Function.update_self], ?_⟩
    rw [h3]
    exact col_eq_of_mergeOrSplit (hMS x.1 y.1 c h1 h2) (κ := x.2) (κ' := y.2) (congrFun h3)

end LeeCube

variable {D : PD}

/-- **A bound from a rational cycle in colour coordinates.** -/
theorem le_sMax_of_colourCycle_rat (o : D.Orientation) (h : D.IsPlanar) (hl : D.loops = 0)
    (g : (Σ s : D.State, D.Circle s → Bool) → ℚ)
    (hcycle : Matrix.vecMul g (LeeCube.wMatrix D.dartCircle (fun c => ((c, 0) : D.Dart))
      (fun c => ((c, 2) : D.Dart))) = 0)
    {N : ℤ}
    (hdeg : ∀ s (ε : D.Circle s → Bool), CubeDegree.qDegree (⟨s, ε⟩ : Σ s, D.Circle s → Bool) +
      crossingShift D o < N → ∑ κ : D.Circle s → Bool, LeeCube.chi ε κ * g ⟨s, κ⟩ = 0)
    {x : EnhancedState D} (hx : x.IsAlternating)
    (hne : g (EnhancedState.equivSigma D x) ≠ 0) : N ≤ sMax D o := by
  set f := Matrix.vecMul g (LeeCube.charInv D.Circle) with hf
  have hd : leeDifferential D ((cubeEquiv D).symm f) = 0 := by
    apply (cubeEquiv D).injective
    rw [cubeEquiv_leeDifferential h hl, LinearEquiv.apply_symm_apply, map_zero]
    exact LeeCube.vecMul_charInv_leeMatrix D.dartCircle _ _ (PD.dartCircle_surjective hl)
      (mergeOrSplit_dartCircle h) g hcycle
  refine le_sMax_of_leeCoord_ne_zero o h hd ?_ hx ?_
  · rw [mem_qFiltration_iff_cubeEquiv, LinearEquiv.apply_symm_apply]
    rintro ⟨s, ε⟩ hw
    by_contra hlt
    exact hw ((LeeCube.vecMul_charInv_apply g s ε).trans
      (by rw [hdeg s ε (not_le.1 hlt), mul_zero]))
  · rw [leeCoord_eq_coord_cubeEquiv, LinearEquiv.apply_symm_apply, hf,
      LeeCube.coord_vecMul_charInv]
    exact hne

/-- **A bound from a cycle in colour coordinates over a field extension of `ℚ`.** -/
theorem le_sMax_of_colourCycle {K : Type*} [Field K] [CharZero K] (o : D.Orientation)
    (h : D.IsPlanar) (hl : D.loops = 0) (g : (Σ s : D.State, D.Circle s → Bool) → K)
    (hcycle : ∀ y, ∑ x, g x * (LeeCube.wMatrix D.dartCircle (fun c => ((c, 0) : D.Dart))
      (fun c => ((c, 2) : D.Dart)) x y : K) = 0)
    {N : ℤ}
    (hdeg : ∀ s (ε : D.Circle s → Bool), CubeDegree.qDegree (⟨s, ε⟩ : Σ s, D.Circle s → Bool) +
      crossingShift D o < N →
        ∑ κ : D.Circle s → Bool, (LeeCube.chi ε κ : K) * g ⟨s, κ⟩ = 0)
    {x : EnhancedState D} (hx : x.IsAlternating)
    (hne : g (EnhancedState.equivSigma D x) ≠ 0) : N ≤ sMax D o := by
  obtain ⟨φ, hφ, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℚ K))
    (v := g (EnhancedState.equivSigma D x)) (by simpa using hne)
  have hφ' : ∀ (q : ℚ) (a : K), φ ((q : K) * a) = q * φ a := by
    intro q a
    rw [show (q : K) * a = q • a from (Rat.smul_def q a).symm, map_smul, smul_eq_mul]
  refine le_sMax_of_colourCycle_rat o h hl (fun y => φ (g y)) ?_ (fun s ε hlt => ?_) hx hφ
  · funext y
    have h1 := congrArg φ (hcycle y)
    rw [map_sum, map_zero] at h1
    rw [Pi.zero_apply, ← h1]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_comm (g z), hφ', mul_comm]
  · have h1 := congrArg φ (hdeg s ε hlt)
    rw [map_sum, map_zero] at h1
    simpa only [hφ'] using h1

/-- **A bound from a local cycle in weighted colour coordinates.**  With `r (colour) ^ 2` twice
the sign of the colour, values `u` on the states with coloured darts whose local sums vanish,
which have no monomial of `q`-grading below `N` and do not vanish at an alternating colouring,
show `N ≤ s_max`. -/
theorem le_sMax_of_weightedColourCycle {K : Type*} [Field K] [CharZero K] {r : Bool → K}
    (hr : ∀ b, r b * r b = 2 * ((LeeCube.sg b : ℚ) : K)) (hr0 : ∀ b, r b ≠ 0)
    (o : D.Orientation) (h : D.IsPlanar) (hl : D.loops = 0) (u : D.State → (D.Dart → Bool) → K)
    (hcycle : ∀ y : Σ s : D.State, D.Circle s → Bool, ∑ c : D.Crossing,
      (if y.1 c = true ∧ LeeCube.col D.dartCircle y (c, 0) = LeeCube.col D.dartCircle y (c, 2) then
        (CubeCommutes.edgeSign (Function.update y.1 c false) c : K) *
          r (LeeCube.col D.dartCircle y (c, 0)) *
            u (Function.update y.1 c false) (LeeCube.col D.dartCircle y)
      else 0) = 0)
    {N : ℤ}
    (hdeg : ∀ s (ε : D.Circle s → Bool), CubeDegree.qDegree (⟨s, ε⟩ : Σ s, D.Circle s → Bool) +
      crossingShift D o < N → ∑ κ : D.Circle s → Bool, (LeeCube.chi ε κ : K) *
        (LeeCube.colourWeight r (⟨s, κ⟩ : Σ s, D.Circle s → Bool) *
          u s (LeeCube.col D.dartCircle ⟨s, κ⟩)) = 0)
    {x : EnhancedState D} (hx : x.IsAlternating)
    (hne : u x.state (LeeCube.col D.dartCircle (EnhancedState.equivSigma D x)) ≠ 0) :
    N ≤ sMax D o := by
  refine le_sMax_of_colourCycle o h hl
    (fun y => LeeCube.colourWeight r y * u y.1 (LeeCube.col D.dartCircle y)) (fun y => ?_) hdeg hx
    (mul_ne_zero (prod_ne_zero_iff.2 fun C _ => hr0 _) hne)
  rw [LeeCube.sum_colourWeight_mul_wMatrix hr D.dartCircle _ _ (PD.dartCircle_surjective hl)
    (mergeOrSplit_dartCircle h), hcycle y, mul_zero]

end KhovanovB
