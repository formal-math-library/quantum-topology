import Canon.Lemmas.FreeFermion.Table

/-!
# Radial deformations of momentum space and the cube

Momenta are measured by their largest coordinate. A pair on the cube spreads to a family on
momentum space which is the constant reference value at the origin outside twice the cube; a
family constant near infinity is drawn into the cube by the scaling `1 / (1 - r)`.

## Main definitions

* `FreeFermion.spread`: from the cube to momentum space.
* `FreeFermion.rush`: the radial scaling, with a parameter.
-/

namespace FreeFermion

open Matrix Filter Topology
open scoped unitInterval

variable {d : ℕ} {α Z : Type*} [TopologicalSpace α] [TopologicalSpace Z]

/-- The coordinates of a point of the cube. -/
abbrev cubeVal (x : Cube d) : Fin d → ℝ := fun i => (x i : ℝ)

/-- The nearest point of the cube. -/
noncomputable def cubeOf (v : Fin d → ℝ) : Cube d :=
  fun i => ⟨max (-1) (min 1 (v i)), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The nearest point depends continuously on the vector. -/
lemma continuous_cubeOf : Continuous (cubeOf (d := d)) :=
  continuous_pi fun i => (continuous_const.max (continuous_const.min (continuous_apply i))).subtype_mk _

/-- The coordinates are continuous. -/
lemma continuous_cubeVal : Continuous (cubeVal (d := d)) := by fun_prop

/-- A point of the cube has norm at most one. -/
lemma norm_cubeVal_le (x : Cube d) : ‖cubeVal x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le.2 (x i).2

/-- A point of the cube is its own nearest point. -/
@[simp] lemma cubeOf_cubeVal (x : Cube d) : cubeOf (cubeVal x) = x :=
  funext fun i => Subtype.ext (by simp [cubeOf, cubeVal, (x i).2.1, (x i).2.2])

/-- A short vector is the coordinates of its nearest point. -/
lemma cubeVal_cubeOf {v : Fin d → ℝ} (h : ‖v‖ ≤ 1) : cubeVal (cubeOf v) = v := by
  funext i
  have := abs_le.1 ((norm_le_pi_norm v i).trans h)
  simp [cubeOf, cubeVal, this.1, this.2]

/-- The nearest point commutes with reversal. -/
lemma cubeOf_neg (v : Fin d → ℝ) : cubeOf (-v) = cubeNeg d (cubeOf v) := by
  funext i
  refine Subtype.ext ?_
  have e : ∀ a : ℝ, max (-1) (min 1 (-a)) = -max (-1) (min 1 a) := fun a => by
    rcases le_total a 1 with h | h <;> rcases le_total (-1) a with h' | h'
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h, max_eq_right h']
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right h, max_eq_left h']
      norm_num
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h,
        max_eq_right (by linarith)]
    · linarith
  simpa [cubeOf, cubeNeg, siAct] using e (v i)

/-- A vector of norm one lies over the boundary. -/
lemma cubeOf_mem_boundary {v : Fin d → ℝ} (h : ‖v‖ = 1) : cubeOf v ∈ cubeBoundary d := by
  by_contra hb
  simp only [cubeBoundary, Set.mem_ofPred_eq, not_exists] at hb
  have hval := cubeVal_cubeOf h.le
  have : ‖v‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun i => by
    rw [← hval, Real.norm_eq_abs]
    exact lt_of_le_of_ne (abs_le.2 (cubeOf v i).2) (hb i)
  linarith

/-- A boundary point has norm one. -/
lemma norm_of_mem_boundary {x : Cube d} (h : x ∈ cubeBoundary d) : ‖cubeVal x‖ = 1 := by
  obtain ⟨i, hi⟩ := h
  exact le_antisymm (norm_cubeVal_le x)
    (hi.symm.le.trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (cubeVal x) i)))

/-- The family on momentum space of a pair on the cube: the first on the cube, the second on the
segments to the origin outside. -/
noncomputable def spread (H H₀ : Cube d → α) (v : Fin d → ℝ) : α :=
  if ‖v‖ ≤ 1 then H (cubeOf v) else H₀ (cubeOf ((max 0 (2 - ‖v‖) / max 1 ‖v‖) • v))

/-- The spread families depend continuously on a parameter. -/
lemma continuous_spread {H H₀ : Z → Cube d → α} (hH : Continuous fun p : Z × Cube d => H p.1 p.2)
    (hH₀ : Continuous fun p : Z × Cube d => H₀ p.1 p.2)
    (heq : ∀ z, Set.EqOn (H z) (H₀ z) (cubeBoundary d)) :
    Continuous fun p : Z × (Fin d → ℝ) => spread (H p.1) (H₀ p.1) p.2 := by
  have hc : Continuous fun p : Z × (Fin d → ℝ) =>
      cubeOf ((max 0 (2 - ‖p.2‖) / max 1 ‖p.2‖) • p.2) := by
    have hk : Continuous fun p : Z × (Fin d → ℝ) => max 0 (2 - ‖p.2‖) / max 1 ‖p.2‖ :=
      Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity
    exact continuous_cubeOf.comp (hk.smul continuous_snd)
  refine Continuous.if_le
    (hH.comp (continuous_fst.prodMk (continuous_cubeOf.comp continuous_snd)))
    (hH₀.comp (continuous_fst.prodMk hc)) (continuous_norm.comp continuous_snd) continuous_const
    fun p hp => ?_
  rw [show (‖p.2‖ : ℝ) = 1 from hp]
  norm_num
  exact heq p.1 (cubeOf_mem_boundary hp)

omit [TopologicalSpace α] in
/-- Outside twice the cube a spread family is the reference at the origin. -/
lemma spread_of_two_le (H H₀ : Cube d → α) {v : Fin d → ℝ} (h : 2 ≤ ‖v‖) :
    spread H H₀ v = H₀ (cubeOf 0) := by
  rw [spread, if_neg (by linarith), max_eq_left (by linarith), zero_div, zero_smul]

omit [TopologicalSpace α] in
/-- On the cube a spread family is the first one. -/
lemma spread_cubeVal (H H₀ : Cube d → α) (x : Cube d) : spread H H₀ (cubeVal x) = H x := by
  rw [spread, if_pos (norm_cubeVal_le x), cubeOf_cubeVal]

/-- The value at the scaled vector, the constant `c` from the radius `1 / s` on. -/
noncomputable def rush (c : α) (H : (Fin d → ℝ) → α) (s : ℝ) (v : Fin d → ℝ) : α :=
  if s * ‖v‖ < 1 then H ((1 - s * ‖v‖)⁻¹ • v) else c

/-- The scaled families depend continuously on a parameter and the scale. -/
lemma continuous_rush {H : Z → (Fin d → ℝ) → α} {c : Z → α}
    (hH : Continuous fun p : Z × (Fin d → ℝ) => H p.1 p.2) (hc : Continuous c) {R : ℝ}
    (hR : ∀ z v, R < ‖v‖ → H z v = c z) :
    Continuous fun p : Z × I × (Fin d → ℝ) => rush (c p.1) (H p.1) p.2.1 p.2.2 := by
  set R' : ℝ := max R 1
  have hR' : 0 < R' := lt_max_of_lt_right one_pos
  rw [continuous_iff_continuousAt]
  intro p
  have hu : Continuous fun p : Z × I × (Fin d → ℝ) => (p.2.1 : ℝ) * ‖p.2.2‖ := by fun_prop
  by_cases hp : (p.2.1 : ℝ) * ‖p.2.2‖ < 1
  · have hv : ContinuousAt (fun p : Z × I × (Fin d → ℝ) =>
        H p.1 ((1 - (p.2.1 : ℝ) * ‖p.2.2‖)⁻¹ • p.2.2)) p := by
      have hw : ContinuousAt (fun p : Z × I × (Fin d → ℝ) =>
          (p.1, (1 - (p.2.1 : ℝ) * ‖p.2.2‖)⁻¹ • p.2.2)) p :=
        continuousAt_fst.prodMk (((continuousAt_const.sub hu.continuousAt).inv₀
          (by simp only [Pi.sub_apply]; linarith)).smul (continuous_snd.comp continuous_snd).continuousAt)
      exact hH.continuousAt.comp hw
    refine hv.congr ?_
    filter_upwards [hu.continuousAt.eventually_lt continuousAt_const hp] with q hq
    exact (if_pos hq).symm
  · have hlt : 1 - 1 / (2 * R') < (p.2.1 : ℝ) * ‖p.2.2‖ := by
      have : 0 < 1 / (2 * R') := by positivity
      linarith [not_lt.1 hp]
    refine (hc.comp continuous_fst).continuousAt.congr ?_
    filter_upwards [continuousAt_const.eventually_lt hu.continuousAt hlt] with q hq
    by_cases hq1 : (q.2.1 : ℝ) * ‖q.2.2‖ < 1
    · rw [rush, if_pos hq1]
      refine (hR _ _ ?_).symm
      have hpos : 0 < 1 - (q.2.1 : ℝ) * ‖q.2.2‖ := by linarith
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_eq_div, lt_div_iff₀ hpos]
      have h1 : R' * (1 - (q.2.1 : ℝ) * ‖q.2.2‖) < 1 / 2 := by
        have := mul_lt_mul_of_pos_left hq hR'
        rw [mul_sub, mul_one] at this ⊢
        rw [show R' * (1 / (2 * R')) = 1 / 2 by field_simp] at this
        linarith
      have h2 : 1 / 2 ≤ (q.2.1 : ℝ) * ‖q.2.2‖ := by
        have : 1 / (2 * R') ≤ 1 / 2 := by
          gcongr; linarith [le_max_right R 1]
        linarith
      calc R * (1 - (q.2.1 : ℝ) * ‖q.2.2‖) ≤ R' * (1 - (q.2.1 : ℝ) * ‖q.2.2‖) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
        _ < 1 / 2 := h1
        _ ≤ _ := h2.trans (mul_le_of_le_one_left (norm_nonneg _) q.2.1.2.2)
    · exact (if_neg hq1).symm

omit [TopologicalSpace α] in
/-- Without scaling nothing changes. -/
@[simp] lemma rush_zero (c : α) (H : (Fin d → ℝ) → α) (v : Fin d → ℝ) : rush c H 0 v = H v := by
  simp [rush]

omit [TopologicalSpace α] in
/-- A scaled family is constant outside the same ball. -/
lemma rush_eq_of_lt {H : (Fin d → ℝ) → α} {c : α} {R : ℝ} (hR : ∀ v, R < ‖v‖ → H v = c)
    (s : I) {v : Fin d → ℝ} (hv : R < ‖v‖) : rush c H s v = c := by
  unfold rush
  split_ifs with h
  · refine hR _ (hv.trans_le ?_)
    have hpos : 0 < 1 - (s : ℝ) * ‖v‖ := by linarith
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_eq_div, le_div_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg s.2.1 (norm_nonneg v)) (norm_nonneg v)]
  · rfl

variable {G : Symm} {n : Type} [Fintype n] [DecidableEq n] {R : Rep G n}

/-- The reversal of momenta. -/
def vecNeg (d : ℕ) : C(Fin d → ℝ, Fin d → ℝ) := ⟨fun v => -v, continuous_neg⟩

/-- A spread pair of Hamiltonians is a Hamiltonian. -/
lemma isHam_spread {H H₀ : Cube d → Matrix n n ℂ} (hH : IsHam R (momAct G (cubeNeg d)) H)
    (hH₀ : IsHam R (momAct G (cubeNeg d)) H₀) (heq : Set.EqOn H H₀ (cubeBoundary d)) :
    IsHam R (momAct G (vecNeg d)) (spread H H₀) where
  continuous := (continuous_spread (Z := Unit) (H := fun _ => H) (H₀ := fun _ => H₀)
    (hH.continuous.comp continuous_snd) (hH₀.continuous.comp continuous_snd)
    fun _ => heq).comp ((continuous_const (y := ())).prodMk continuous_id)
  herm v := by unfold spread; split_ifs; exacts [hH.herm _, hH₀.herm _]
  unit v := by unfold spread; split_ifs; exacts [hH.unit _, hH₀.unit _]
  equiv i v := by
    have key : ∀ w : Fin d → ℝ, momAct G (cubeNeg d) i (cubeOf w) =
        cubeOf (momAct G (vecNeg d) i w) := fun w => by
      cases h : G.anti i <;> simp [momAct, h, vecNeg, cubeOf_neg]
    have hn : ‖momAct G (vecNeg d) i v‖ = ‖v‖ := by
      cases h : G.anti i <;> simp [momAct, h, vecNeg]
    simp only [spread, hn]
    split_ifs with hv
    · rw [← key]; exact hH.equiv i _
    · have hsm : (max 0 (2 - ‖v‖) / max 1 ‖v‖) • momAct G (vecNeg d) i v =
          momAct G (vecNeg d) i ((max 0 (2 - ‖v‖) / max 1 ‖v‖) • v) := by
        cases h : G.anti i <;> simp [momAct, h, vecNeg]
      rw [hsm, ← key]; exact hH₀.equiv i _

/-- A scaled Hamiltonian is a Hamiltonian. -/
lemma isHam_rush {H : (Fin d → ℝ) → Matrix n n ℂ} {c : Matrix n n ℂ}
    (hH : IsHam R (momAct G (vecNeg d)) H) (hc : IsHam R (momAct G (vecNeg d)) fun _ => c) {r : ℝ}
    (hr : ∀ v, r < ‖v‖ → H v = c) (s : I) : IsHam R (momAct G (vecNeg d)) (rush c H s) where
  continuous := (continuous_rush (Z := Unit) (hH.continuous.comp continuous_snd) continuous_const
    fun _ => hr).comp ((continuous_const (y := ())).prodMk
      ((continuous_const (y := s)).prodMk continuous_id))
  herm v := by unfold rush; split_ifs; exacts [hH.herm _, hc.herm v]
  unit v := by unfold rush; split_ifs; exacts [hH.unit _, hc.unit v]
  equiv i v := by
    have hn : ‖momAct G (vecNeg d) i v‖ = ‖v‖ := by
      cases h : G.anti i <;> simp [momAct, h, vecNeg]
    simp only [rush, hn]
    split_ifs
    · have hsm : (1 - (s : ℝ) * ‖v‖)⁻¹ • momAct G (vecNeg d) i v =
          momAct G (vecNeg d) i ((1 - (s : ℝ) * ‖v‖)⁻¹ • v) := by
        cases h : G.anti i <;> simp [momAct, h, vecNeg]
      rw [hsm]; exact hH.equiv i _
    · exact hc.equiv i v

end FreeFermion
