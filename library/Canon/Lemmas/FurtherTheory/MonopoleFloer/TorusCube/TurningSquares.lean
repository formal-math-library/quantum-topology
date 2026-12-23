/-
One border for all equations in which a component of the form changes its sign and the spinor turns.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.KernelSigns
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.CrossingBorders
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Rates
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Squares
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.TurningBorders
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.TurningKernel

/-!
# Squares of edges and turns

One component of the one-form changes its sign at one time, and the spinor turns at another one.
One border frames the equations for all times.

## Main definitions

* `TorusCube.squareBorder`: the common border.
* `TorusCube.IsOutward`: the unknowns that complete borders.

## Main results

* `TorusCube.exists_kernel_square`: the solutions of the equations.
* `TorusCube.isFraming_squareBorder`: the common border frames all of them.
* `TorusCube.relSign_squareBorder`: its orientation is that of the borders of a turn and an edge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter Matrix
open SingularInstanton (Border relSign)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace FurtherTheory.TorusCube

/-- The linearised equation is linear. -/
theorem isLinearMap_cubeOperator {ν : Fin 3 → ℝ} {β : ℝ} {m : ℝ → Fin 3 → ℝ} {p : ℝ → ℍ[ℝ]}
    (hp : ∀ t, ‖p t‖ = 1) :
    IsLinearMap ℝ fun u : slowPaths (FlatTorus 3) 0 => cubeOperator ν β m p u := by
  have h0 := contMDiff_torusFrame (d := 3) 0
  have h1 := torusFrame_ne_zero (d := 3) 0
  have hn := contMDiff_direction isLocalFrameOn_torus (torusFrame 0) h0 h1
  exact isLinearMap_pathOperator h0 h1 (hn := hn) fun t v =>
    haveOperators_cube (m := fun _ => m t) (p := fun _ => p t) (fun _ => hp t) ⊤ v

/-- Diagonal matrices with positive entries. -/
private theorem det_pos_of_diagonal {A : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i j, i ≠ j → A i j = 0)
    (h' : ∀ i, 0 < A i i) : 0 < A.det := by
  rw [show A = diagonal fun i => A i i from Matrix.ext fun i j => by
    by_cases hij : i = j
    · rw [hij, diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hij, h i j hij], det_diagonal]
  exact Finset.prod_pos fun i _ => h' i

variable {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1)
  (hy : ‖y‖ = 1) {m : Fin 3 → ℝ} (hm : ∀ j, m j ^ 2 = 1) (ν : Fin 3 → ℝ) (β : ℝ) (k : Fin 3)
  (a b : ℝ)

/-- The coefficient of the normal equation in a square. -/
theorem exists_hasRatesAt_square (m : Fin 3 → ℝ) : ∃ h, HasRatesAt
    (fun t => flowStable (t + b) ^ 2 - flowUnstable (t + b) ^ 2 +
      ν ⬝ᵥ Function.update m k (crossForm (t + a)) + β) h
      (1 + ν ⬝ᵥ Function.update m k (-1) + β) (-1 + ν ⬝ᵥ Function.update m k 1 + β) := by
  obtain ⟨h, hr⟩ := exists_hasRatesAt_cross ν m β 0 k
  obtain ⟨h', hr'⟩ := exists_hasRatesAt_turn 0 0 0
  refine ⟨fun t => h (t + a) * h' (t + b), ?_⟩
  convert (hr.comp_add a).add (hr'.comp_add b) using 1
  · exact funext fun t => by simp; ring
  · simp; ring
  · simp; ring

/-- The equations for the form in a square. -/
theorem hasRatesAt_form (m : Fin 3 → ℝ) : ∃ h,
    HasRatesAt (fun t => 4 * Function.update m k (crossForm (t + a)) k) h (-4) 4 := by
  obtain ⟨H, hH⟩ : ∃ H, HasRatesAt _ H _ _ := ⟨_, (hasRatesAt_crossForm 0 2).comp_add a⟩
  refine ⟨H, ?_⟩
  convert hH using 1
  · exact funext fun t => by rw [Function.update_self]; ring
  · norm_num
  · norm_num

/-- The equations for the spinor in a square. -/
theorem hasRatesAt_spinor : ∃ h,
    HasRatesAt (fun t => -2 * (flowStable (t + b) ^ 2 - flowUnstable (t + b) ^ 2)) h (-2) 2 := by
  obtain ⟨H, hH⟩ : ∃ H, HasRatesAt _ H _ _ := ⟨_, (hasRatesAt_crossForm 0 1).comp_add b⟩
  refine ⟨H, ?_⟩
  convert hH using 1
  · exact funext fun t => by rw [crossForm]; ring
  · norm_num
  · norm_num

include hm in
/-- The equations for the form are solved. -/
theorem isSolved_form (j : Fin 3) :
    IsSolved (fun t => 4 * Function.update m k (crossForm (t + a)) j) ![] (j = k) := by
  by_cases hj : j = k
  · subst hj
    obtain ⟨h, hr⟩ := hasRatesAt_form j a m
    exact hr.isSolved_initial (by norm_num) (by norm_num) rfl
  · have h1 := (hasRatesAt_crossForm (4 * m j) 0).isSolved (E := j = k) (by
      have := hm j
      nlinarith) hj
    simpa [hj] using h1

include ex ey hx hy hm in
/-- **The kernel of a square**, and two systems of equations that are positive on it. -/
theorem exists_kernel_square {N : ℕ} {χ : Fin N → ℝ → ℝ} {E : Prop}
    (h : IsSolved (fun t => flowStable (t + b) ^ 2 - flowUnstable (t + b) ^ 2 +
      ν ⬝ᵥ Function.update m k (crossForm (t + a)) + β) χ E) :
    ∃ v : Fin 3 → ExtendedPath (FlatTorus 3),
      (∀ i, v i ∈ slowPaths (FlatTorus 3) 0 ∧
        squareOperator ν β (fun _ => m) k (turnTime x y) a b (v i) = 0) ∧
      (∀ i t, ⟪turnSpinor x y (t + b), (v i t).2.2 0⟫ = 0) ∧
      0 < (of fun i j => ![(v j 0).1 0, -⟪y, (v j 0).2.2 0⟫, (v j 0).2.1 0 k] i).det ∧
      ∀ (s t r : ℝ) (n : ℍ[ℝ]), 0 < r →
        n = r • (flowUnstable (s + b) • x - flowStable (s + b) • y) → 0 < (of fun i j =>
          ![⟪n * unitI, (v j s).2.2 0⟫, ⟪n, (v j s).2.2 0⟫, (v j t).2.1 0 k] i).det := by
  have F := (isMovingFrame_turnSpinor ex ey hx hy).comp_add b
  obtain ⟨_, hk⟩ := hasRatesAt_form k a m
  obtain ⟨_, hn⟩ := hasRatesAt_spinor b
  obtain ⟨z, hz, hz'⟩ := F.exists_kernel (isSolved_form hm k a) hk
    (hn.isSolved_initial (by norm_num) (by norm_num) trivial) hn h fun t =>
      mul_pos two_pos (mul_pos (flowUnstable_pos _) (flowStable_pos _))
  refine ⟨fun i => constantPath (z i), fun i => ⟨constantPath_mem (hz i).1,
    (cubeOperator_constantPath (fun t => (F.norm_eq_one t).1) (hz i).1.contDiff).trans
      ((congrArg constantPath (funext fun t => ((hz i).2 t).1)).trans (map_zero _))⟩,
    fun i t => ((hz i).2 t).2, ?_, fun s t r n hr hn => ?_⟩
  · obtain ⟨⟨a1, a2, d, -, c, e1⟩, ⟨b1, b2, c', hc', e2⟩, g1, g2, g3⟩ := hz' 0
    obtain ⟨i1, i2, i3, i4, i5, -⟩ := inner_products ex ey
    refine det_pos_of_diagonal (fun i j hij => ?_) fun i => ?_
    · show ![(z j 0).1, -⟪y, (z j 0).2.2⟫, (z j 0).2.1 k] i = 0
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
      all_goals simp [a2, b1, b2, g1, g3, e1, turnSpinor, add_mul, sub_mul, inner_add_right,
        inner_sub_right, real_inner_smul_right, i4, i5]
    · show 0 < ![(z i 0).1, -⟪y, (z i 0).2.2⟫, (z i 0).2.1 k] i
      fin_cases i
      · exact a1
      · simpa [e2, inner_sub_right, real_inner_smul_right, (real_inner_comm x y).trans i1, hy] using
          mul_pos hc' (flowStable_pos (0 + b))
      · exact g2
  · obtain ⟨⟨-, a2, d, hd, c, e1⟩, ⟨-, -, c', hc', e2⟩, -, -, g3⟩ := hz' s
    obtain ⟨⟨-, a2, -⟩, ⟨-, b2, -⟩, -, g2, -⟩ := hz' t
    obtain ⟨o1, o2⟩ := F.inner_eq_zero s
    have o3 := (F.norm_eq_one s).2
    set q := flowUnstable (s + b) • x - flowStable (s + b) • y
    set p := turnSpinor x y (s + b)
    have o4 : ‖unitI‖ = 1 := norm_imQ_single 0
    have o5 := inner_self_mul_unitI q
    have o6 := (real_inner_comm q (q * unitI)).trans o5
    have o7 : ⟪q, p * unitI⟫ = 0 := (real_inner_comm _ _).trans o2
    have o8 : ⟪q * unitI, p * unitI⟫ = 0 := by
      rw [inner_mul_unitI, mul_assoc, unitI_mul_unitI, mul_neg_one, inner_neg_left, neg_neg]
      exact (real_inner_comm _ _).trans o1
    subst hn
    refine det_pos_of_diagonal (fun i j hij => ?_) fun i => ?_
    · show ![⟪(r • q) * unitI, (z j s).2.2⟫, ⟪r • q, (z j s).2.2⟫, (z j t).2.1 k] i = 0
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
      all_goals simp [a2, b2, g3, e1, e2, inner_add_right, real_inner_smul_right,
        real_inner_smul_left, o5, o6, o7]
    · show 0 < ![⟪(r • q) * unitI, (z i s).2.2⟫, ⟪r • q, (z i s).2.2⟫, (z i t).2.1 k] i
      fin_cases i
      all_goals simp [e1, e2, inner_add_right, real_inner_smul_right, real_inner_smul_left, o3, o4,
        o8]
      exacts [mul_pos hd hr, mul_pos hc' hr, g2]

include ex ey hx hy in
/-- The turning spinor in the coordinates of its ends. -/
theorem inner_turnSpinor_end (t : ℝ) :
    ⟪turnSpinor x y t, x⟫ = flowStable t ∧ ⟪turnSpinor x y t, y⟫ = flowUnstable t := by
  obtain ⟨h1, -⟩ := inner_products ex ey
  have h2 := (real_inner_comm x y).trans h1
  simp [turnSpinor, inner_add_left, real_inner_smul_left, h1, h2, hx, hy]

/-- The unknowns which the squares need. -/
def SquareNeeds (ν m : Fin 3 → ℝ) (β : ℝ) (k : Fin 3) (N : ℕ) : Prop :=
  NeedsUnknowns N (1 + ν ⬝ᵥ Function.update m k (-1) + β)
    (-1 + ν ⬝ᵥ Function.update m k 1 + β)

/-- The path `ψ` points out of the blow-up where it is not tangent to the boundary, along the paths
with the spinors `p`. -/
def IsOutward (p : ℝ → ℍ[ℝ]) (ψ : ExtendedPath (FlatTorus 3)) : Prop :=
  ∃ q, PointsAlong p q ∧ ψ = fun t => (0, (0, fun _ => -q t))

/-- Such paths are slow. -/
theorem IsOutward.mem {p : ℝ → ℍ[ℝ]} {ψ : ExtendedPath (FlatTorus 3)} (h : IsOutward p ψ) :
    ψ ∈ slowPaths (FlatTorus 3) 0 := by
  obtain ⟨q, hq, rfl⟩ := h
  exact constantPath_mem (x := fun t => (0, 0, -q t)) (hq.1.of_le
    (contDiff_const.prodMk (contDiff_const.prodMk hq.1.contDiff.neg)) 1 fun t => by
      simp [Prod.norm_def])

/-- The unknowns of the borders point out of the blow-up. -/
theorem isOutward_smul {χ : ℝ → ℝ} (hχ : IsSlow χ ∧ (∀ t, 0 ≤ χ t) ∧ χ ≠ 0) {p q : ℝ → ℍ[ℝ]}
    (hq : ContDiff ℝ ∞ q) {C : ℝ} (hC : ∀ t, ‖q t‖ ≤ C) (h : ∀ t, 0 < ⟪p t, q t⟫) :
    IsOutward p fun t => (0, (0, fun _ => -χ t • q t)) :=
  ⟨_, pointsAlong_smul hχ hq hC h, by simp only [neg_smul]⟩

include ex ey hx hy hm in
/-- Two unknowns that point out of the blow-up differ by a positive factor. -/
theorem exists_sub_smul_square {N : ℕ} (hN : SquareNeeds ν m β k N)
    {ψ ψ' : Fin N → ExtendedPath (FlatTorus 3)}
    (hψ : ∀ j, IsOutward (fun t => turnSpinor x y (t + b)) (ψ j))
    (hψ' : ∀ j, IsOutward (fun t => turnSpinor x y (t + b)) (ψ' j)) :
    ∃ (u : Fin N → ExtendedPath (FlatTorus 3)) (r : Fin N → ℝ), ∀ j,
      u j ∈ slowPaths (FlatTorus 3) 0 ∧ 0 < r j ∧
      squareOperator ν β (fun _ => m) k (turnTime x y) a b (u j) = ψ j - r j • ψ' j := by
  choose q hq hψ using hψ
  choose q' hq' hψ' using hψ'
  have F := (isMovingFrame_turnSpinor ex ey hx hy).comp_add b
  obtain ⟨_, hr⟩ := exists_hasRatesAt_square ν β k a b m
  obtain ⟨_, hn⟩ := hasRatesAt_spinor b
  choose r hr0 z hz hz' using F.exists_sub_smul (isSolved_form hm k a)
    (hn.isSolved_initial (by norm_num) (by norm_num) trivial) hr hN hq hq'
  refine ⟨fun j => constantPath (z j), r, fun j => ⟨constantPath_mem (hz j), hr0 j,
    (cubeOperator_constantPath (fun t => (F.norm_eq_one t).1) (hz j).contDiff).trans
      ((congrArg constantPath (funext (hz' j))).trans ?_)⟩⟩
  rw [hψ, hψ']
  refine funext fun t => Prod.ext (funext fun _ => ?_) (Prod.ext (funext fun _ => ?_)
    (funext fun _ => ?_))
  · show 0 = 0 - r j • (0 : ℝ)
    simp
  · show 0 = 0 - r j • (0 : Fin 3 → ℝ)
    simp
  · show r j • q' j t - q j t = -q j t - r j • -q' j t
    module

/-- The motion from another time on converges. -/
theorem isConverging_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : EReal → X}
    (hf : IsConverging f) (b : ℝ) : IsConverging fun a => f (a + b) where
  isBddSmooth := hf.isBddSmooth_add b
  tendsto_atBot := hf.tendsto_atBot.comp (tendsto_atBot_add_const_right atBot b tendsto_id)
  tendsto_atTop := hf.tendsto_atTop.comp (tendsto_atTop_add_const_right atTop b tendsto_id)

include ex ey hx hy in
/-- The sum of the ends is on the outer side of all turning spinors. -/
theorem inner_turnSpinor_add_pos (t : ℝ) : 0 < ⟪turnSpinor x y t, x + y⟫ := by
  obtain ⟨e1, e2⟩ := inner_turnSpinor_end ex ey hx hy t
  rw [inner_add_right, e1, e2]
  exact add_pos (flowStable_pos _) (flowUnstable_pos _)

/-- **Framings by values at the origin**: the equations `w` are for the function, the form and the
spinor there at time zero. -/
theorem isFraming_of_values {N K : ℕ} {D : ExtendedPath (FlatTorus 3) → ExtendedPath (FlatTorus 3)}
    (hD : IsLinearMap ℝ fun u : slowPaths (FlatTorus 3) 0 => D u)
    {v : Fin K → ExtendedPath (FlatTorus 3)}
    (hv : ∀ j, v j ∈ slowPaths (FlatTorus 3) 0 ∧ D (v j) = 0)
    {ψ ψ' u : Fin N → ExtendedPath (FlatTorus 3)} {r : Fin N → ℝ}
    (hu : ∀ j, u j ∈ slowPaths (FlatTorus 3) 0 ∧ 0 < r j ∧ D (u j) = ψ j - r j • ψ' j)
    (hψ : ∀ j, ψ j ∈ slowPaths (FlatTorus 3) 0) {Q Q' : ExtendedPath (FlatTorus 3) → Fin K → ℝ}
    {M M' : Matrix (Fin K) (Fin N) ℝ} {w : Fin K → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]}
    (hQ : ∀ u i, Q u i =
      (w i).1 * (u 0).1 0 + (w i).2.1 ⬝ᵥ (u 0).2.1 0 + ⟪(w i).2.2, (u 0).2.2 0⟫)
    (h0 : det (of fun i j => Q' (v j) i) ≠ 0) (h : det (of fun i j => Q (v j) i) ≠ 0)
    (hg : Border.IsFraming ⟨N, K, ψ', Q', M'⟩ D (weightedPaths (FlatTorus 3))
      (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))) :
    Border.IsFraming ⟨N, K, ψ, Q, M⟩ D (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
      (evalForms (FlatTorus 3)) := by
  refine isFraming_of_kernel (U0 := slowPaths (FlatTorus 3) 0) (T0 := slowPaths (FlatTorus 3) 0)
    hD hv hu h0 hψ (fun i => ⟨(0, 0), _, _, _, funext fun u => hQ u i⟩)
    (fun u _ v _ => funext fun i => ?_) (fun c u _ => funext fun i => ?_) h hg
  · rw [Pi.add_apply, hQ, hQ, hQ]
    show (w i).1 * ((u 0).1 0 + (v 0).1 0) + (w i).2.1 ⬝ᵥ ((u 0).2.1 0 + (v 0).2.1 0) +
      ⟪(w i).2.2, (u 0).2.2 0 + (v 0).2.2 0⟫ = _
    rw [dotProduct_add, inner_add_right]
    ring
  · rw [Pi.smul_apply, hQ, hQ]
    show (w i).1 * (c * (u 0).1 0) + (w i).2.1 ⬝ᵥ (c • (u 0).2.1 0) +
      ⟪(w i).2.2, c • (u 0).2.2 0⟫ = c * _
    rw [dotProduct_smul, real_inner_smul_right, smul_eq_mul]
    ring

variable (x y) in
/-- One border for all equations of the square: the unknown spinors point to `x + y`, and the
equations are for the function, for the spinor in the direction of `y` and for the form. -/
def squareBorder {N : ℕ} (χ : Fin N → ℝ → ℝ) :
    Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  ⟨N, 3, fun j t => (0, (0, fun _ => -χ j t • (x + y))),
    fun u => ![(u 0).1 0, -⟪y, (u 0).2.2 0⟫, (u 0).2.1 0 k], 0⟩

include ex ey hx hy hm in
/-- **One border frames all equations of the square.** -/
theorem isFraming_squareBorder {N : ℕ} (hN : SquareNeeds ν m β k N) {χ : Fin N → ℝ → ℝ}
    (hχ : ∀ j, IsSlow (χ j) ∧ (∀ t, 0 ≤ χ j t) ∧ χ j ≠ 0) :
    (squareBorder x y k χ).IsFraming (squareOperator ν β (fun _ => m) k (turnTime x y) a b)
      (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) := by
  have F := (isMovingFrame_turnSpinor ex ey hx hy).comp_add b
  obtain ⟨_, hr⟩ := exists_hasRatesAt_square ν β k a b m
  have h3 := hr.isSolved_unknowns hN hχ
  obtain ⟨_, hn⟩ := hasRatesAt_spinor b
  obtain ⟨v, hv, -, hd, hd'⟩ := exists_kernel_square ex ey hx hy hm ν β k a b h3
  have h2 := hn.isSolved_initial (E := True) (by norm_num) (by norm_num) trivial
  set n := flowUnstable (0 + b) • x - flowStable (0 + b) • y with hn
  set w : Fin 3 → (Fin 3 → ℝ) × ℍ[ℝ] := ![(0, n * unitI), (0, n), (Pi.single k 1, 0)] with hw
  have G := IsMovingFrame.isFraming (isConverging_add (isConverging_turnTime x y) b) F
    (isSolved_form hm k a) h2 h3 (fun j => (hχ j).1) (w := w) fun r => ?_
  · have hp' (t : ℝ) : 0 < ⟪turnSpinor x y (t + b), turnSpinor x y (t + b)⟫ := by
      rw [real_inner_self_eq_norm_sq, (F.norm_eq_one t).1]
      norm_num
    have hψ (j : Fin N) : IsOutward (fun t => turnSpinor x y (t + b))
        ((squareBorder x y k χ).ψ j) :=
      isOutward_smul (hχ j) contDiff_const (fun _ => le_rfl) fun t =>
        inner_turnSpinor_add_pos ex ey hx hy (t + b)
    obtain ⟨u, r, hu⟩ := exists_sub_smul_square ex ey hx hy hm ν β k a b hN
      (ψ' := (cubeBorder χ (fun t : ℝ => turnTime x y (t + b)) w).ψ) hψ
      fun j => isOutward_smul (hχ j) F.contDiff.1 (fun t => (F.norm_eq_one t).1.le) hp'
    refine isFraming_of_values (isLinearMap_cubeOperator fun t => (F.norm_eq_one t).1) hv hu
      (fun j => (hψ j).mem) (w := ![(1, 0, 0), (0, 0, -y), (0, Pi.single k 1, 0)])
      (Q := (squareBorder x y k χ).Q)
      (Q' := (cubeBorder χ (fun t : ℝ => turnTime x y (t + b)) w).Q) (fun u i => ?_) ?_ ?_ G
    · fin_cases i <;> simp [squareBorder, Border.Q]
    · refine ne_of_gt ((hd' 0 0 1 n one_pos (one_smul ℝ n).symm).trans_eq (congrArg det ?_))
      refine Matrix.ext fun i j => ?_
      show ![⟪n * unitI, (v j 0).2.2 0⟫, ⟪n, (v j 0).2.2 0⟫, (v j 0).2.1 0 k] i =
        (w i).1 ⬝ᵥ (v j 0).2.1 0 + ⟪(w i).2, (v j 0).2.2 0⟫
      fin_cases i <;> simp [hw]
    · exact hd.ne'
  · have hn1 : ⟪n, n⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (F.norm_eq_one 0).2, one_pow]
    have hn2 := inner_self_mul_unitI n
    have hn3 := (real_inner_comm n (n * unitI)).trans hn2
    have hn4 : ⟪n * unitI, n * unitI⟫ = 1 := by
      rw [inner_mul_unitI, mul_assoc, unitI_mul_unitI]
      simpa using hn1
    refine ⟨(fun _ => r 2, r 0 • (n * unitI) + r 1 • n), fun a => ?_⟩
    have h4 : (∀ i, (w i).1 ⬝ᵥ a.1 + ⟪(w i).2, a.2⟫ = r i) ↔
        ⟪n * unitI, a.2⟫ = r 0 ∧ ⟪n, a.2⟫ = r 1 ∧ a.1 k = r 2 := by
      simp [hw, Fin.forall_fin_succ]
    have h5 : ⟪n, r 0 • (n * unitI) + r 1 • n⟫ = r 1 ∧
        ⟪n * unitI, r 0 • (n * unitI) + r 1 • n⟫ = r 0 := by
      simp only [inner_add_right, real_inner_smul_right, hn1, hn2, hn3, hn4]
      constructor <;> ring
    rw [h4]
    refine ⟨fun h => ⟨(h.2.1 trivial).2.trans h5.2, (h.2.1 trivial).1.trans h5.1, h.1 k rfl⟩,
      fun h => ⟨fun j hj => hj ▸ h.2.2, fun _ => ⟨h.2.1.trans h5.1.symm, h.1.trans h5.2.symm⟩,
        False.elim⟩⟩

include ex ey hx hy hm in
/-- **The borders of the corners**: the equations for the spinor while it turns and for the form
while it changes its sign have the orientation of the common border. -/
theorem relSign_squareBorder {N : ℕ} (hN : SquareNeeds ν m β k N) {χ : Fin N → ℝ → ℝ}
    (hχ : ∀ j, IsSlow (χ j) ∧ (∀ t, 0 ≤ χ j t) ∧ χ j ≠ 0) {ψ : Fin N → ExtendedPath (FlatTorus 3)}
    (hψ : ∀ j, IsOutward (fun t => turnSpinor x y (t + b)) (ψ j))
    {Q : ExtendedPath (FlatTorus 3) → Fin 3 → ℝ} (hQ : ∀ u, Q u =
      ![⟪(x - y) * unitI, (u (-b)).2.2 0⟫, ⟪x - y, (u (-b)).2.2 0⟫, (u (-a)).2.1 0 k])
    {M : Matrix (Fin 3) (Fin N) ℝ}
    (hB : Border.IsFraming ⟨N, 3, ψ, Q, M⟩ (squareOperator ν β (fun _ => m) k (turnTime x y) a b)
      (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))) :
    relSign (squareOperator ν β (fun _ => m) k (turnTime x y) a b) (weightedPaths (FlatTorus 3))
      (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) ⟨N, 3, ψ, Q, M⟩
        (squareBorder x y k χ) = 1 := by
  have F := (isMovingFrame_turnSpinor ex ey hx hy).comp_add b
  obtain ⟨_, hr⟩ := exists_hasRatesAt_square ν β k a b m
  obtain ⟨v, hv, -, hd, hd'⟩ :=
    exists_kernel_square ex ey hx hy hm ν β k a b (hr.isSolved_unknowns hN hχ)
  obtain ⟨u, r, hu⟩ := exists_sub_smul_square ex ey hx hy hm ν β k a b hN
    (ψ' := (squareBorder x y k χ).ψ) hψ fun j => isOutward_smul (hχ j) contDiff_const
      (fun _ => le_rfl) fun t => inner_turnSpinor_add_pos ex ey hx hy (t + b)
  have h := relSign_mul_sign_det (U0 := slowPaths (FlatTorus 3) 0)
    (T0 := slowPaths (FlatTorus 3) 0) (Q0 := evalForms (FlatTorus 3)) (Q := Q)
    (Q' := (squareBorder x y k χ).Q) (M := M) (M' := 0)
    (isLinearMap_cubeOperator fun t => (F.norm_eq_one t).1) hv hu
  have h1 : 0 < (of fun i j => (squareBorder x y k χ).Q (v j) i).det := hd
  have h2 : 0 < (of fun i j => Q (v j) i).det := by
    simp only [hQ]
    refine hd' (-b) (-a) (flowStable 0)⁻¹ (x - y) (inv_pos.2 (flowStable_pos 0)) ?_
    rw [neg_add_cancel, show flowUnstable 0 = flowStable 0 by simp [flowUnstable, flowStable],
      ← smul_sub, inv_smul_smul₀ (flowStable_pos 0).ne']
  have e {c : ℝ} (hc : 0 < c) : ((SignType.sign c : SignType) : ℤ) = 1 := by
    rw [sign_pos hc]
    rfl
  exact (mul_one _).symm.trans ((congrArg _ (e h1).symm).trans
    ((h h1.ne' hB (isFraming_squareBorder ex ey hx hy hm ν β k a b hN hχ)).trans (e h2)))

end FurtherTheory.TorusCube
