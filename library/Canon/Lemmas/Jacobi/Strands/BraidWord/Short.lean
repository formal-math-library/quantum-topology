/-
Short intervals of parameters after a fixed position.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Far
import Canon.Lemmas.Jacobi.Strands.Segment

/-!
# Short intervals from fixed feet

The slope matrix of a piece depends on the velocity of the feet only in the column of the
parameter, affinely, and the right hand side not at all.  So at given slopes the parameter is
`N / (D₀ + s D₁)` for the velocity `v + s w`, and leaves `(0, s)` as `s` tends to zero.  So the
holonomy over `[0, s]` tends to one, even if lines meet at the start.

## Main results

* `Jacobi.Strands.termTendsto_short`: short intervals after fixed feet have holonomy near one.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Jacobi.Strands

section Column

variable {t m n : ℕ} (p v w : Feet n) (col : Fin m → Fin n) (root : Fin m)
  (D : Diagram (Fin t) (Fin m))

/-- The velocities of the vertices are affine in those of the feet, and depend on them in the
parameter only. -/
theorem velocityVector_add_smul (s : ℝ) (a : HalfEdge (Fin t) (Fin m)) (x : Fin t ⊕ Fin m)
    (k : Fin 3) :
    velocityVector (v + s • w) col root a x k =
      velocityVector v col root a x k +
        s * (velocityVector (v + w) col root a x k - velocityVector v col root a x k) := by
  rcases a with a | l
  · simp [velocityVector]
  · rcases eq_or_ne l root with rfl | hl
    · rcases x with x | x
      · simp [velocityVector]
      · fin_cases k <;> simp [velocityVector]
    · simp [velocityVector, hl]

/-- The slope matrix for the velocity `v + s w`. -/
theorem matrix_system_add_smul (s : ℝ) (u : Coord t m) :
    (system p (v + s • w) col root D).matrix u =
      ((system p v col root D).matrix u).updateCol (Sum.inr root)
        ((fun i => (system p v col root D).matrix u i (Sum.inr root)) +
          s • fun i => (system p (v + w) col root D).matrix u i (Sum.inr root) -
            (system p v col root D).matrix u i (Sum.inr root)) := by
  ext i j
  rcases eq_or_ne j (Sum.inr root) with rfl | hj
  · simp only [Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, SlopeSystem.matrix,
      system, edgeMap, Matrix.of_apply, AffineMap.sub_linear, LinearMap.sub_apply, linear_pointMap,
      velocityVector_add_smul v w col root s]
    ring
  · rw [Matrix.updateCol_ne hj]
    rcases j with j | l
    · simp [SlopeSystem.matrix, system, edgeMap, linear_pointMap, velocityVector]
    · have hl : l ≠ root := fun h => hj (congrArg Sum.inr h)
      simp [SlopeSystem.matrix, system, edgeMap, linear_pointMap, velocityVector, hl]

/-- The right hand side does not see the velocity. -/
theorem target_system_velocity (v' : Feet n) :
    (system p v' col root D).target = (system p v col root D).target := by
  have e : ∀ (x : Fin t ⊕ Fin m) (k : Fin 3),
      pointMap p v' col root x k 0 = pointMap p v col root x k 0 := by
    rintro (a | l) k
    · rfl
    · fin_cases k <;> simp [pointMap, coordinate]
  funext u i
  simp [SlopeSystem.target, system, edgeMap, e]

/-- **The parameter leaves short intervals**, at every slope. -/
theorem eventually_parameter_not_short (u : Coord t m) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ((system p (v + s • w) col root D).matrix u).det ≠ 0 →
      (system p (v + s • w) col root D).solve u (Sum.inr root) ∉ Ioo (0 : ℝ) s := by
  set M := (system p v col root D).matrix u
  set c₁ : HalfEdge (Fin t) (Fin m) → ℝ := fun i =>
    (system p (v + w) col root D).matrix u i (Sum.inr root) - M i (Sum.inr root)
  set D₀ := M.det
  set D₁ := (M.updateCol (Sum.inr root) c₁).det
  set N := (M.updateCol (Sum.inr root) ((system p v col root D).target u)).det
  have hdet : ∀ s : ℝ, ((system p (v + s • w) col root D).matrix u).det = D₀ + s * D₁ := by
    intro s
    rw [matrix_system_add_smul, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      Matrix.updateCol_eq_self]
  have hsolve : ∀ s : ℝ, (system p (v + s • w) col root D).solve u (Sum.inr root) =
      (D₀ + s * D₁)⁻¹ * N := by
    intro s
    rw [SlopeSystem.solve, target_system_velocity p v, Matrix.inv_def, Matrix.smul_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Matrix.cramer_apply, Ring.inverse_eq_inv',
      hdet, smul_eq_mul, matrix_system_add_smul, Matrix.updateCol_idem]
  simp only [hdet, hsolve, mem_Ioo, not_and, not_lt]
  rcases eq_or_ne N 0 with hN | hN
  · simp [hN]
  rcases eq_or_ne D₀ 0 with h0 | h0
  · rcases eq_or_ne D₁ 0 with h1 | h1
    · simp [h0, h1]
    · have hlim : Tendsto (fun s : ℝ => s * s) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul tendsto_id).mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,
        hlim.eventually (eventually_lt_nhds (abs_pos.2 (div_ne_zero hN h1)))] with s hs hss
      intro _ hpos
      rw [h0, zero_add, mul_inv, mul_assoc, ← div_eq_inv_mul N] at hpos ⊢
      have hq : 0 < N / D₁ := (mul_pos_iff_of_pos_left (inv_pos.2 hs)).1 hpos
      rw [abs_of_pos hq] at hss
      rw [le_inv_mul_iff₀ hs]
      exact hss.le
  · have hlim : Tendsto (fun s : ℝ => (D₀ + s * D₁)⁻¹ * N - s) (𝓝[>] 0) (𝓝 (D₀⁻¹ * N)) := by
      have h : ContinuousAt (fun s : ℝ => (D₀ + s * D₁)⁻¹ * N - s) 0 := by fun_prop (disch := simpa)
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have hne : D₀⁻¹ * N ≠ 0 := mul_ne_zero (inv_ne_zero h0) hN
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · filter_upwards [self_mem_nhdsWithin,
        (show Tendsto (fun s : ℝ => (D₀ + s * D₁)⁻¹ * N) (𝓝[>] 0) (𝓝 (D₀⁻¹ * N)) by
          simpa using hlim.add (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).eventually
          (eventually_lt_nhds hneg)] with s _ h
      intro _ hp
      exact absurd hp (not_lt.2 h.le)
    · filter_upwards [hlim.eventually (eventually_gt_nhds hpos)] with s h
      intro _ _
      linarith

end Column

variable {n : ℕ} (p v w : Feet n)

/-- **Short intervals after fixed feet have holonomy near one**, also if lines meet there. -/
theorem termTendsto_short :
    TermTendsto (fun s : ℝ => holonomy p (v + s • w) 0 s) (𝓝[>] 0) 1 := by
  rw [← holonomy_self p v 0]
  refine termTendsto_holonomy fun L => ?_
  cases L with
  | nil => simp only [iterated_nil]; exact tendsto_const_nhds
  | cons P M =>
    rw [iterated_cons_eq_zero _ _ le_rfl]
    set m : Piece n → ℝ → ℝ := fun Q s =>
      ∫ u in {u | pieceParameter p (v + s • w) Q u ∈ Ioo 0 s}, |pieceDensity p (v + s • w) Q u|
    have hm : ∀ Q, Tendsto (m Q) (𝓝[>] 0) (𝓝 0) := by
      intro Q
      have hfam := fun s : ℝ => isDensityFamily_piece p (v + s • w)
      have key : Tendsto (fun s : ℝ =>
          ∫ u, {u | pieceParameter p (v + s • w) Q u ∈ Ioo 0 s}.indicator
            (fun u => |pieceDensity p (v + s • w) Q u|) u) (𝓝[>] 0)
          (𝓝 (∫ _ : Coord Q.t (Q.s + 1), (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun u => ∏ h ∈ Q.graph.edgeTails, hemisphereDensity (u h) (u (Q.graph.pair h)))
          ?_ ?_ (integrable_prod_hemisphereDensity Q.graph.pair_pair
            (Invariance.isEdgeDirection_edgeTails Q.graph)) ?_
        · exact Eventually.of_forall fun s => ((hfam s).integrable Q).abs.1.indicator
            ((hfam s).measurable Q measurableSet_Ioo)
        · refine Eventually.of_forall fun s => ae_of_all _ fun u => ?_
          refine (norm_indicator_le_norm_self _ u).trans ?_
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_slopeIntegrand_le p (v + s • w) Q.col 0 Q.graph u
        · refine ae_of_all _ fun u => tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_parameter_not_short p v w Q.col 0 Q.graph u] with s hs
          refine (indicator_apply_eq_zero.2 fun hu => ?_).symm
          rw [abs_eq_zero]
          exact indicator_of_notMem (fun hA => hs hA.1 hu) _
      rw [integral_zero] at key
      exact key.congr fun s =>
        integral_indicator ((hfam s).measurable Q measurableSet_Ioo)
    have hprod : Tendsto (fun s => ((P :: M).map fun Q => m Q s).prod) (𝓝[>] 0) (𝓝 0) := by
      have h := tendsto_list_prod (a := fun _ => (0 : ℝ)) (P :: M) fun Q _ => hm Q
      simpa using h
    exact squeeze_zero_norm
      (fun s => abs_iterated_le_mass (isDensityFamily_piece p (v + s • w)) _ le_rfl) hprod

end Jacobi.Strands

end
