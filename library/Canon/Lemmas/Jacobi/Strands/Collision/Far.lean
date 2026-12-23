/-
Holonomy on lines that move far apart.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Limit
import Canon.Lemmas.Jacobi.Strands.Holonomy

/-!
# Lines that move far apart

On feet `p + L q` the parameter of a configuration grows like `L`, at the rate given by the
configuration on the feet `q`, unless that one has parameter zero.  For a piece with legs on lines
with different `q` this happens only on a null set of slopes, by the strict bound on collapsed
directions.  So lists with such a piece disappear from every bounded interval as `L` grows.

## Main results

* `Jacobi.Strands.ae_farParameter_ne_zero`
* `Jacobi.Strands.tendsto_iterated_far`
-/

open MeasureTheory Set Filter Module
open scoped Topology

noncomputable section

namespace Jacobi.Strands

section Null

variable {t s n : ℕ} {p q v : Feet n} {col : Fin s → Fin n} {root : Fin s}
  {D : Diagram (Fin t) (Fin s)}

/-- The slope matrix does not depend on the fixed part of the feet. -/
theorem matrix_system_eq (u : Coord t s) :
    (system p v col root D).matrix u = (system q v col root D).matrix u := by
  ext i j
  simp [SlopeSystem.matrix, system, linear_edgeMap]

/-- The rate of a configuration on feet that move apart at the rate `q` is the configuration on
the feet `q`. -/
theorem drift_feetRate (u : Coord t s) :
    (system p v col root D).drift (feetRate q col root D) 0 u =
      (system q v col root D).solve u := by
  have hpt : ∀ w i, pointMap q v col root w i (0 : Coord t s) = pointRate q col root w i := by
    rintro (a | l) i
    · simp [pointMap, pointRate, coordinate]
    · fin_cases i <;> simp [pointMap, pointRate, height, coordinate]
  rw [SlopeSystem.drift, SlopeSystem.solve, matrix_system_eq (q := q)]
  congr 1
  funext h
  simp only [SlopeSystem.target, Pi.zero_apply, mul_zero, zero_sub, system, edgeMap,
    AffineMap.coe_sub, Pi.sub_apply, hpt, feetRate, edgeRate, pointRate_two, sub_self]

/-- **A configuration on lines of different rates has parameter zero only for a null set of
slopes.** -/
theorem ae_farParameter_ne_zero (hconn : ∀ a b, D.Linked a b)
    (hq : ∃ l l', q (col l) ≠ q (col l')) :
    ∀ᵐ u, ((system q v col root D).matrix u).det ≠ 0 →
      (system q v col root D).solve u (Sum.inr root) ≠ 0 := by
  classical
  set S := system q v col root D
  have hnull : ∀ Z : Finset (HalfEdge (Fin t) (Fin s)), ∀ᵐ u, (S.matrix u).det ≠ 0 →
      pattern q v col root D u = Z → S.solve u (Sum.inr root) = 0 → False := by
    intro Z
    suffices volume {u | (S.matrix u).det ≠ 0 ∧ pattern q v col root D u = Z ∧
        S.solve u (Sum.inr root) = 0} = 0 by
      rw [ae_iff]
      refine measure_mono_null (fun u hu => ?_) this
      simp only [mem_ofPred_eq, Classical.not_imp, not_false_eq_true, and_true] at hu
      exact hu
    rcases eq_empty_or_nonempty {u | (S.matrix u).det ≠ 0 ∧ pattern q v col root D u = Z ∧
        S.solve u (Sum.inr root) = 0} with he | ⟨u₁, hd, hp, h0⟩
    · rw [he, measure_empty]
    have hZ : ∀ h ∈ Z, D.pair h ∈ Z := fun h hh => hp ▸ pair_mem_pattern (hp.symm ▸ hh)
    have hne : Z ≠ Finset.univ := by
      intro e
      obtain ⟨l, l', hll⟩ := hq
      have hall : ∀ a b, Clustered D Z a b := fun a b => by
        induction hconn a b with
        | refl => exact Relation.EqvGen.refl a
        | tail _ hbc ih =>
          obtain ⟨h, h1, h2⟩ := hbc
          exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨h, e ▸ Finset.mem_univ h, h1, h2⟩)
      refine hll (funext fun i => ?_)
      have key := pointMap_eq_of_clustered (x := S.solve u₁)
        (fun h hh i => edgeMap_eq_zero_of_mem_pattern hd (hp.symm ▸ hh) i)
        (hall (Sum.inr l) (Sum.inr l')) i.castSucc
      fin_cases i <;> simpa [pointMap, coordinate, h0] using key
    by_cases hk : ∃ x ∈ collapsed v col root D Z, x (Sum.inr root) ≠ 0
    · refine measure_mono_null (fun u hu => ?_)
        (volume_pattern q v col root D Z (coordinate (Sum.inr root)) 0
          (by simpa [coordinate] using hk))
      exact ⟨hu.1, hu.2.1, by simpa [coordinate] using hu.2.2⟩
    push Not at hk
    have hlt := finrank_collapsed_parameter_lt hZ hconn hne hd
    rw [inf_eq_left.2 fun x hx => LinearMap.mem_ker.2 (hk x hx)] at hlt
    exact measure_mono_null
      (t := {u | (S.matrix u).det ≠ 0 ∧ pattern q v col root D u = Z})
      (fun u hu => ⟨hu.1, hu.2.1⟩)
      (volume_pattern_unbalanced q v col root D Z hlt)
  filter_upwards [ae_all_iff.2 hnull] with u hu hd h0
  exact hu _ hd rfl h0

end Null

section Bound

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasureSpace (X i)] {g π : ∀ i, X i → ℝ}

/-- The masses inside the interval bound the iterated integral. -/
theorem abs_iterated_le_mass (h : IsDensityFamily g π) (L : List ι) {a a' b : ℝ} (ha : a ≤ a') :
    |iterated g π L a' b| ≤
      (L.map fun i => ∫ x in {x | π i x ∈ Ioo a b}, |g i x|).prod := by
  induction L generalizing a' with
  | nil => simp [iterated]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons,
      ← integral_indicator (s := {x | π i x ∈ Ioo a b}) (h.measurable i measurableSet_Ioo),
      ← integral_mul_const, iterated_cons_eq_indicator h, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (((h.integrable i).abs.indicator (h.measurable i measurableSet_Ioo)).mul_const _)
      (ae_of_all _ fun x => ?_)
    by_cases hx : π i x ∈ Ioo a' b
    · rw [indicator_of_mem (show x ∈ {y | π i y ∈ Ioo a' b} from hx),
        indicator_of_mem (show x ∈ {y | π i y ∈ Ioo a b} from ⟨ha.trans_lt hx.1, hx.2⟩),
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (ih (ha.trans hx.1.le)) (abs_nonneg _)
    · rw [indicator_of_notMem (show x ∉ {y | π i y ∈ Ioo a' b} from hx), norm_zero]
      refine mul_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _) ?_
      exact List.prod_nonneg fun y hy => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        exact integral_nonneg fun z => abs_nonneg _

end Bound

variable {n : ℕ} (p q v : Feet n)

/-- **Lines that move far apart.**  A list with a piece on lines of different rates leaves every
bounded interval. -/
theorem tendsto_iterated_far {A B : ℝ → ℝ} {a b : ℝ} (hA : ∀ᶠ c in atTop, a ≤ A c)
    (hB : ∀ᶠ c in atTop, B c ≤ b) {L : List (Piece n)}
    (hL : ∃ P ∈ L, ∃ l l', q (P.col l) ≠ q (P.col l')) :
    Tendsto (fun c : ℝ => iterated (pieceDensity (p + c • q) v) (pieceParameter (p + c • q) v) L
      (A c) (B c)) atTop (𝓝 0) := by
  classical
  set bd : ∀ P : Piece n, Coord P.t (P.s + 1) → ℝ :=
    fun P u => ∏ h ∈ P.graph.edgeTails, hemisphereDensity (u h) (u (P.graph.pair h))
  have hbd : ∀ P, Integrable (bd P) := fun P =>
    integrable_prod_hemisphereDensity P.graph.pair_pair
      (Invariance.isEdgeDirection_edgeTails P.graph)
  have hfam := fun c : ℝ => isDensityFamily_piece (p + c • q) v
  set m : ℝ → Piece n → ℝ := fun c P =>
    ∫ u in {u | pieceParameter (p + c • q) v P u ∈ Ioo a b}, |pieceDensity (p + c • q) v P u|
  have hm0 : ∀ c P, 0 ≤ m c P := fun c P => integral_nonneg fun u => abs_nonneg _
  have hmle : ∀ c P, m c P ≤ ∫ u, bd P u := fun c P => by
    refine (setIntegral_le_integral ((hfam c).integrable P).abs
      (ae_of_all _ fun u => abs_nonneg _)).trans ?_
    exact integral_mono ((hfam c).integrable P).abs (hbd P) fun u =>
      abs_slopeIntegrand_le (p + c • q) v P.col 0 P.graph u
  obtain ⟨P, hP, hq⟩ := hL
  have hP0 : Tendsto (fun c => m c P) atTop (𝓝 0) := by
    have key : Tendsto (fun c : ℝ => ∫ u, {u | pieceParameter (p + c • q) v P u ∈ Ioo a b}.indicator
        (fun u => |pieceDensity (p + c • q) v P u|) u) atTop (𝓝 (∫ _ : Coord P.t (P.s + 1), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (bd P) ?_ ?_ (hbd P) ?_
      · exact Eventually.of_forall fun c => ((hfam c).integrable P).abs.1.indicator
          ((hfam c).measurable P measurableSet_Ioo)
      · refine Eventually.of_forall fun c => ae_of_all _ fun u => ?_
        refine (norm_indicator_le_norm_self _ u).trans ?_
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_slopeIntegrand_le (p + c • q) v P.col 0 P.graph u
      · filter_upwards [ae_farParameter_ne_zero (q := q) (v := v) (root := (0 : Fin (P.s + 1)))
          (fun x y => (P.connected x).trans (Diagram.Linked.symm (P.connected y))) hq] with u hu
        refine tendsto_const_nhds.congr' ?_
        by_cases hd : ((system p v P.col 0 P.graph).matrix u).det = 0
        · refine Eventually.of_forall fun c => ?_
          have : pieceDensity (p + c • q) v P u = 0 := indicator_of_notMem
            (fun hm => hm.1 (by rw [matrix_system_eq (q := p)]; exact hd)) _
          simp [indicator_apply, this]
        have hne := hu (by rwa [matrix_system_eq (q := p)])
        rw [← drift_feetRate (p := p)] at hne
        set d := (system p v P.col 0 P.graph).drift (feetRate q P.col 0 P.graph) 0 u (Sum.inr 0)
        have hlin : ∀ c : ℝ, pieceParameter (p + c • q) v P u =
            pieceParameter p v P u + c * d := fun c => by
          rw [pieceParameter, system_add_smul, SlopeSystem.solve_shift]
          rfl
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · filter_upwards [((tendsto_id.atTop_mul_const_of_neg hneg).eventually_lt_atBot
            (a - pieceParameter p v P u))] with c hc
          rw [indicator_of_notMem]
          intro hm
          rw [mem_ofPred_eq, hlin] at hm
          simp only [id] at hc
          linarith [hm.1]
        · filter_upwards [((tendsto_id.atTop_mul_const hpos).eventually_gt_atTop
            (b - pieceParameter p v P u))] with c hc
          rw [indicator_of_notMem]
          intro hm
          rw [mem_ofPred_eq, hlin] at hm
          simp only [id] at hc
          linarith [hm.2]
    rw [integral_zero] at key
    refine key.congr fun c => ?_
    exact integral_indicator ((hfam c).measurable P measurableSet_Ioo)
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hP
  have hlim : Tendsto (fun c => (L₁.map fun Q => ∫ u, bd Q u).prod *
      (L₂.map fun Q => ∫ u, bd Q u).prod * m c P) atTop (𝓝 0) := by
    simpa using hP0.const_mul
      ((List.map (fun Q => ∫ u, bd Q u) L₁).prod * (List.map (fun Q => ∫ u, bd Q u) L₂).prod)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hA, hB] with c hca hcb
  rw [Real.norm_eq_abs]
  refine (abs_iterated_le_mass (hfam c) _ hca).trans ?_
  have hsub : ∀ Q, (∫ u in {u | pieceParameter (p + c • q) v Q u ∈ Ioo a (B c)},
      |pieceDensity (p + c • q) v Q u|) ≤ m c Q := fun Q =>
    setIntegral_mono_set ((hfam c).integrable Q).abs.integrableOn
      (ae_of_all _ fun u => abs_nonneg _)
      (Eventually.of_forall fun u (hu : _ ∈ Ioo a (B c)) => ⟨hu.1, hu.2.trans_le hcb⟩)
  refine (List.prod_map_le_prod_map₀ _ (fun Q => m c Q)
    (fun Q _ => integral_nonneg fun u => abs_nonneg _) fun Q _ => hsub Q).trans ?_
  rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  have h1 : ∀ K : List (Piece n),
      0 ≤ (K.map fun Q => m c Q).prod ∧
        (K.map fun Q => m c Q).prod ≤ (K.map fun Q => ∫ u, bd Q u).prod := fun K =>
    ⟨List.prod_nonneg fun y hy => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        exact hm0 c j,
      List.prod_map_le_prod_map₀ _ _ (fun Q _ => hm0 c Q) fun Q _ => hmle c Q⟩
  calc (L₁.map fun Q => m c Q).prod * (m c P * (L₂.map fun Q => m c Q).prod)
      = (L₁.map fun Q => m c Q).prod * (L₂.map fun Q => m c Q).prod * m c P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (h1 L₁).2 (h1 L₂).2 (h1 L₂).1 ((h1 L₁).1.trans (h1 L₁).2)) (hm0 c P)

end Jacobi.Strands

end
