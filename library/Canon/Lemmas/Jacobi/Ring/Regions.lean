/-
The configurations of a thin ring with a given pattern of clusters.
-/
import Canon.Lemmas.Jacobi.Ring.Calculus
import Canon.Lemmas.Jacobi.Ring.Uniform
import Canon.Lemmas.Jacobi.Universality.Localisation
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# The configurations with a given pattern

At the distance `ε` a pattern puts two vertices in one cluster if their points are at most `√ε`
apart.  Away from the bad configurations every configuration has one pattern, and its blown up
coordinates are bounded with differences bounded below.  Almost every choice of coordinates gives
for small `ε` an admissible configuration with the pattern exactly if it is allowed at `ε = 0`.

## Main definitions

* `Jacobi.ThinRing.Pattern.region`: the configurations with the pattern.
* `Jacobi.ThinRing.Pattern.domainAt`: their coordinates.

## Main results

* `Jacobi.ThinRing.Pattern.exists_region`, `Jacobi.ThinRing.Pattern.eq_of_mem_region`
* `Jacobi.ThinRing.Pattern.exists_preimage_bounds`
* `Jacobi.ThinRing.Pattern.eventually_param_lt_iff`
* `Jacobi.ThinRing.Pattern.ae_eventually_mem_domainAt_iff`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Jacobi.ThinRing.Pattern

open Convergence (Config)

variable {R : RingData} {t s : ℕ}

/-- The configurations with the pattern: clusters within `√ε` and the nearest laps. -/
def region (P : Pattern t s R.laps) (ε : ℝ) : Set (Config t s) :=
  {c | (∀ v w, P.anchor v = P.anchor w ↔
      ‖Diagram.knotPosition (ringCurve R ε) c v - Diagram.knotPosition (ringCurve R ε) c w‖ ≤ √ε) ∧
    ∀ l, P.winding l = round ((c.1 l - P.anchorParam c l) * (R.laps / (2 * Real.pi)))}

/-- The coordinates of the admissible configurations with the pattern. -/
def domainAt (P : Pattern t s R.laps) (D : Diagram (Fin t) (Fin s)) (ε : ℝ) :
    Set (Config t s) :=
  P.blowUp ε ⁻¹' (D.knotConfigurationDomain (ringCurve R ε) ∩ P.region ε)

theorem measurableSet_region (P : Pattern t s R.laps) (ε : ℝ) : MeasurableSet (P.region ε) := by
  have hc := Convergence.continuous_knotPosition (t := t) (s := s) (contDiff_ringCurve R ε)
  refine MeasurableSet.inter (s₁ := {c : Config t s | ∀ v w, P.anchor v = P.anchor w ↔
    ‖Diagram.knotPosition (ringCurve R ε) c v - Diagram.knotPosition (ringCurve R ε) c w‖ ≤ √ε})
    ?_ ?_
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun w => ?_
    have h : MeasurableSet {c : Config t s | ‖Diagram.knotPosition (ringCurve R ε) c v -
        Diagram.knotPosition (ringCurve R ε) c w‖ ≤ √ε} :=
      measurableSet_le ((hc v).sub (hc w)).norm.measurable measurable_const
    by_cases e : P.anchor v = P.anchor w
    · simpa [e] using h
    · simpa [e, compl_def] using h.compl
  · show MeasurableSet {c : Config t s | ∀ l,
      P.winding l = round ((c.1 l - P.anchorParam c l) * (R.laps / (2 * Real.pi)))}
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun l => ?_
    have hx : Measurable fun c : Config t s => c.1 l - P.anchorParam c l := by
      refine ((measurable_pi_apply l).comp measurable_fst).sub ?_
      unfold anchorParam
      rcases P.anchor (Sum.inr l) with i | a
      · exact measurable_const
      · exact (measurable_pi_apply a).comp measurable_fst
    simp only [round_eq]
    exact measurableSet_eq_fun measurable_const
      (Int.measurable_floor.comp ((hx.mul_const _).add_const _))

theorem measurableSet_domainAt {P : Pattern t s R.laps} (hP : P.Valid)
    (D : Diagram (Fin t) (Fin s)) (ε : ℝ) : MeasurableSet (P.domainAt D ε) :=
  ((Universality.measurableSet_domain D (contDiff_ringCurve R ε).continuous).inter
    (measurableSet_region P ε)).preimage (continuous_blowUp hP ε).measurable

/-- A configuration has at most one pattern. -/
theorem eq_of_mem_region {P Q : Pattern t s R.laps} (hP : P.Valid) (hQ : Q.Valid) {ε : ℝ}
    {c : Config t s} (hcP : c ∈ P.region ε) (hcQ : c ∈ Q.region ε) : P = Q := by
  have hiff : ∀ v w, P.anchor v = P.anchor w ↔ Q.anchor v = Q.anchor w := fun v w =>
    (hcP.1 v w).trans (hcQ.1 v w).symm
  have hle : ∀ {A B : Pattern t s R.laps}, A.Valid → B.Valid →
      (∀ v w, A.anchor v = A.anchor w ↔ B.anchor v = B.anchor w) →
        ∀ v, rank (A.anchor v) ≤ rank (B.anchor v) := fun {A B} hA hB h v => by
    rw [← (h (B.anchor v) v).2 (hB.idem v)]
    exact hA.first _
  have hanchor : P.anchor = Q.anchor := funext fun v => rank_injective
    (le_antisymm (hle hP hQ hiff v) (hle hQ hP (fun v w => (hiff v w).symm) v))
  have hlap : P.lap = Q.lap := funext fun l => by
    have h : P.winding l = Q.winding l := by
      rw [hcP.2 l, hcQ.2 l]
      unfold anchorParam
      rw [hanchor]
    unfold winding at h
    exact Fin.ext (by omega)
  cases P; cases Q; simp_all

/-- Away from the bad configurations every configuration has a pattern. -/
theorem exists_region {ε δ M : ℝ} (hMε : M * ε ≤ √ε) (hδ : 2 * √ε < δ)
    {c : Config t s} (hIco : ∀ l, c.1 l ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hgood : c ∉ badSet R t s ε δ M) :
    ∃ P : Pattern t s R.laps, P.Valid ∧ c ∈ P.region ε := by
  classical
  set x := Diagram.knotPosition (ringCurve R ε) c
  set near : Fin t ⊕ Fin s → Fin t ⊕ Fin s → Prop := fun v w => ‖x v - x w‖ ≤ √ε
  have hsymm : ∀ v w, near v w → near w v := fun v w h => by
    simpa only [near, norm_sub_rev] using h
  have hrefl : ∀ v, near v v := fun v => by simp [near, Real.sqrt_nonneg]
  have htrans : ∀ u v w, near u v → near v w → near u w := fun u v w h h' => by
    by_contra hn
    have hne : u ≠ w := fun e => hn (e ▸ hrefl w)
    refine hgood (Or.inl ⟨u, w, hne, Or.inr ⟨hMε.trans_lt (not_le.1 hn), ?_⟩⟩)
    calc ‖x u - x w‖ ≤ ‖x u - x v‖ + ‖x v - x w‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ √ε + √ε := add_le_add h h'
      _ < δ := by linarith
  have hmin : ∀ v, ∃ a, near v a ∧ ∀ u, near v u → rank a ≤ rank u := fun v => by
    obtain ⟨a, ha, hmin⟩ := (Finset.univ.filter (near v)).exists_min_image rank
      ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hrefl v⟩⟩
    exact ⟨a, (Finset.mem_filter.1 ha).2, fun u hu =>
      hmin u (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)⟩
  choose anc hnear hfirst using hmin
  have hanc : ∀ v w, near v w → anc v = anc w := fun v w h => rank_injective
    (le_antisymm (hfirst v _ (htrans v w _ h (hnear w)))
      (hfirst w _ (htrans w v _ (hsymm v w h) (hnear v))))
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  set a : Fin s → ℝ := fun l => Sum.elim (fun _ => 0) c.1 (anc (Sum.inr l))
  set j : Fin s → ℤ := fun l => round ((c.1 l - a l) * (R.laps / (2 * Real.pi))) with hj
  have hjb : ∀ l, -(R.laps : ℤ) ≤ j l ∧ j l ≤ R.laps := fun l => by
    obtain ⟨h1, h2⟩ := hIco l
    have ha : a l ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      simp only [a]
      rcases anc (Sum.inr l) with i | b
      · exact ⟨le_rfl, by positivity⟩
      · exact hIco b
    set z := (c.1 l - a l) * (R.laps / (2 * Real.pi))
    have hfac : (0 : ℝ) < R.laps / (2 * Real.pi) := by positivity
    have e : 2 * Real.pi * (R.laps / (2 * Real.pi)) = R.laps := by field_simp
    have hzlt : z < R.laps := e ▸ mul_lt_mul_of_pos_right (by linarith [ha.1]) hfac
    have hzgt : -(R.laps : ℝ) < z := by
      rw [← e, ← neg_mul]
      exact mul_lt_mul_of_pos_right (by linarith [ha.2]) hfac
    obtain ⟨h4, h5⟩ := abs_le.1 (abs_sub_round z)
    constructor <;> by_contra! hc
    · have : (j l : ℝ) + 1 ≤ -(R.laps : ℝ) := by exact_mod_cast hc
      simp only [hj] at this; linarith
    · have : (R.laps : ℝ) + 1 ≤ (j l : ℝ) := by exact_mod_cast hc
      simp only [hj] at this; linarith
  refine ⟨⟨anc, fun l => ⟨(j l + R.laps).toNat, by have := hjb l; omega⟩⟩,
    ⟨fun v => (hanc v _ (hnear v)).symm, fun v => hfirst v v (hrefl v), fun l hl => ?_⟩,
    fun v w => ⟨fun h => ?_, hanc v w⟩, fun l => ?_⟩
  · have := hjb l
    have h0 : j l = 0 := by
      simp only [hj, a]
      rw [show anc (Sum.inr l) = Sum.inr l from hl]
      simp
    simp [winding, h0]
  · exact htrans v _ w (hnear v) (hsymm w _ (by rw [show anc v = anc w from h]; exact hnear w))
  · have := hjb l
    show ((j l + R.laps).toNat : ℤ) - R.laps = j l
    omega

theorem anchorParam_blowUp {P : Pattern t s R.laps} (hP : P.Valid) (ε : ℝ) (y : Config t s)
    (l : Fin s) : P.anchorParam (P.blowUp ε y) l = P.anchorParam y l := by
  obtain ⟨a, ha⟩ := exists_anchor_leg hP l
  have h := isAnchor_anchor hP (Sum.inr l)
  rw [ha] at h
  simp [anchorParam, ha, blowUp, param, h]

/-- Two points of a cluster differ by `ε` times the difference of their shapes. -/
theorem norm_knotPosition_sub {P : Pattern t s R.laps} (hP : P.Valid) {ε : ℝ} (hε : 0 ≤ ε)
    (y : Config t s) {v w : Fin t ⊕ Fin s} (h : P.anchor v = P.anchor w) :
    ‖Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) v -
        Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) w‖ =
      ε * ‖P.shape ε y v - P.shape ε y w‖ := by
  rw [knotPosition_blowUp hP, knotPosition_blowUp hP, h, add_sub_add_left_eq_sub, ← smul_sub,
    norm_smul, Real.norm_of_nonneg hε]

/-- **Bounds in the coordinates.**  Away from the bad configurations the coordinates are bounded,
and so are the functions of the edges from below. -/
theorem exists_preimage_bounds {P : Pattern t s R.laps} (hP : P.Valid)
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M) :
    ∃ B b ε₁ : ℝ, 0 < b ∧ 0 < ε₁ ∧ ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ y, y ∈ P.domainAt D ε →
      P.blowUp ε y ∉ badSet R t s ε δ M → ‖y‖ ≤ B ∧ ∀ h, b ≤ ‖P.edgeValue D ε y h‖ := by
  obtain ⟨a, ε₀, ha, -, hε₀, -, hstep⟩ := exists_step_bounds R
  have hM0 : 0 < M := by linarith
  refine ⟨2 * Real.pi + δ⁻¹ + M + M / a, min M⁻¹ δ, min ε₀ (min (δ ^ 2 / 2) (M⁻¹ ^ 2)),
    lt_min (inv_pos.2 hM0) hδ, lt_min hε₀ (lt_min (by positivity) (by positivity)),
    fun ε hε hle y hy hgood => ?_⟩
  obtain ⟨⟨hIco, -, -⟩, hrel, hwind⟩ := hy
  set x := Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) with hx
  have hsδ : √ε < δ := by
    rw [Real.sqrt_lt' hδ]
    linarith [hle.trans ((min_le_right _ _).trans (min_le_left _ _)), pow_pos hδ 2]
  have hMs : M * ε ≤ √ε := by
    have h : √ε ≤ M⁻¹ :=
      Real.sqrt_le_iff.2 ⟨(inv_pos.2 hM0).le, hle.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    calc M * ε = M * √ε * √ε := by rw [mul_assoc, Real.mul_self_sqrt hε.le]
      _ ≤ 1 * √ε := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left h hM0.le).trans (mul_inv_cancel₀ hM0.ne').le)
          (Real.sqrt_nonneg ε)
      _ = √ε := one_mul _
  simp only [badSet, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hgood
  obtain ⟨hpair, hfar⟩ := hgood
  -- within a cluster the shapes are at most `M` apart
  have hclose : ∀ v w, P.anchor v = P.anchor w → ‖P.shape ε y v - P.shape ε y w‖ ≤ M := by
    intro v w h
    rcases eq_or_ne v w with rfl | hne
    · simpa using hM0.le
    · have h1 := (hrel v w).1 h
      have h2 : ‖x v - x w‖ ≤ M * ε := by
        by_contra! h3
        exact absurd (((hpair v w hne).2 h3).trans h1) (not_le.2 hsδ)
      rw [hx, norm_knotPosition_sub hP hε.le y h, mul_comm M] at h2
      exact le_of_mul_le_mul_left h2 hε
  have hπ := Real.pi_pos
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  have hnn : 0 ≤ δ⁻¹ ∧ 0 ≤ M / a := ⟨by positivity, by positivity⟩
  refine ⟨?_, fun h => ?_⟩
  · rw [norm_prod_le_iff, pi_norm_le_iff_of_nonneg (by positivity),
      pi_norm_le_iff_of_nonneg (by positivity)]
    refine ⟨fun l => ?_, fun i => ?_⟩
    · by_cases hl : P.IsAnchor (Sum.inr l)
      · have h1 := hIco l
        simp only [blowUp, param, if_pos hl] at h1
        rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
        linarith [h1.2]
      · set j := P.winding l
        set δ' := ε * y.1 l
        have hδ' : |δ'| ≤ Real.pi / R.laps := by
          have h1 := hwind l
          rw [anchorParam_blowUp hP] at h1
          simp only [blowUp, param_eq hP, offset, if_neg hl] at h1
          set z := (P.anchorParam y l + (P.winding l : ℝ) * (2 * Real.pi / R.laps) + ε * y.1 l -
            P.anchorParam y l) * (R.laps / (2 * Real.pi)) with hz
          have h2 := abs_sub_round z
          rw [← h1] at h2
          have e : z - P.winding l = δ' * (R.laps / (2 * Real.pi)) := by
            simp only [hz, δ']; field_simp; ring
          rw [e, abs_mul, abs_of_pos (div_pos hn (by positivity : (0 : ℝ) < 2 * Real.pi))] at h2
          rw [le_div_iff₀ hn]
          calc |δ'| * R.laps = |δ'| * (R.laps / (2 * Real.pi)) * (2 * Real.pi) := by field_simp
            _ ≤ 1 / 2 * (2 * Real.pi) := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = Real.pi := by ring
        have h3 := (hstep j (P.anchorParam y l) δ' ε (abs_winding_le l) hδ' hε
          (hle.trans (min_le_left _ _))).1
        have h4 : |δ'| ≤ if (R.laps : ℤ) ∣ j then |δ'| else max |δ'| ε := by
          split_ifs
          exacts [le_rfl, le_max_left _ _]
        have h5 := hclose (Sum.inr l) (P.anchor (Sum.inr l)) (hP.idem _).symm
        rw [shape_leg hP, offset, if_neg hl, shape, if_pos (isAnchor_anchor hP _), sub_zero] at h5
        have h6 : ‖stepDifference R j (P.anchorParam y l) δ' δ' ε‖ ≤ ε * M := by
          rw [show stepDifference R j (P.anchorParam y l) δ' δ' ε =
              stepDifference R j (P.anchorParam y l) δ' (ε * y.1 l) (ε * 1) by rw [mul_one],
            stepDifference_smul, norm_smul, Real.norm_of_nonneg hε.le]
          exact mul_le_mul_of_nonneg_left h5 hε.le
        have h7 : a * |δ'| ≤ ε * M := ((mul_le_mul_of_nonneg_left h4 ha.le).trans h3).trans h6
        have h8 : |y.1 l| ≤ M / a := by
          rw [le_div_iff₀ ha]
          simp only [δ', abs_mul, abs_of_pos hε] at h7
          exact le_of_mul_le_mul_left (by linarith) hε
        rw [Real.norm_eq_abs]
        linarith
    · by_cases hi : P.IsAnchor (Sum.inl i)
      · have h1 := hfar (Sum.inl i)
        simp only [blowUp, Diagram.knotPosition, Sum.elim_inl, if_pos hi] at h1
        have h2 : ‖y.2 i‖ ≤ δ⁻¹ := by rw [inv_eq_one_div, le_div_iff₀' hδ]; exact h1
        linarith
      · have h1 := hclose (Sum.inl i) (P.anchor (Sum.inl i)) (hP.idem _).symm
        rw [shape, if_neg hi, shape, if_pos (isAnchor_anchor hP _), sub_zero, Sum.elim_inl] at h1
        linarith
  · have hne := hD h
    have hd := hpair _ _ hne
    have he := knotPosition_sub_blowUp hP D ε y h
    unfold pairScale at he
    split_ifs at he with e
    · have h1 := hd.1
      rw [he, norm_smul, Real.norm_of_nonneg hε.le] at h1
      refine (min_le_left _ _).trans ((inv_le_iff_one_le_mul₀ hM0).2 ?_)
      exact le_of_mul_le_mul_left (a := ε) (by linarith) hε
    · have h1 : M * ε < ‖x (Diagram.vertexOf (D.pair h)) - x (Diagram.vertexOf h)‖ :=
        hMs.trans_lt (not_le.1 fun h' => e ((hrel _ _).2 h'))
      have h2 := hd.2 h1
      rw [he, one_smul] at h2
      exact (min_le_right _ _).trans h2

/-! ### The limit of the coordinates -/

/-- A closed set that meets every line in a direction in a countable set is null. -/
theorem volume_eq_zero_of_line {A : Set (Config t s)} (hA : IsClosed A) (e : Config t s)
    (h : ∀ y, {r : ℝ | y + r • e ∈ A}.Countable) : volume A = 0 := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h1 := (ae_ae_add_linearMap_mem_iff (μ := (volume : Measure ℝ)) (ν := volume)
    (LinearMap.toSpanSingleton ℝ (Config t s) e) hA.isOpen_compl.measurableSet).1
      (ae_of_all _ fun y => (h y).ae_notMem volume)
  simpa [ae_iff] using h1

/-- The unit vector of the coordinate of a leg. -/
def legDirection (a : Fin s) : Config t s := (Pi.single a 1, 0)

theorem anchorParam_add_legDirection (P : Pattern t s R.laps) {a : Fin s}
    (y : Config t s) (r : ℝ) (l : Fin s) :
    P.anchorParam (y + r • legDirection a) l =
      P.anchorParam y l + if P.anchor (Sum.inr l) = Sum.inr a then r else 0 := by
  unfold anchorParam legDirection
  rcases P.anchor (Sum.inr l) with i | b
  · simp
  · simp [Pi.single_apply]

/-- The coordinates with two anchors at one point at `ε = 0` form a null set. -/
theorem volume_basePoint_eq {v w : Fin t ⊕ Fin s} (hvw : v ≠ w) :
    volume {y : Config t s | basePoint R 0 y v = basePoint R 0 y w} = 0 := by
  have hcl : IsClosed {y : Config t s | basePoint R 0 y v = basePoint R 0 y w} :=
    isClosed_eq (continuous_basePoint 0 v) (continuous_basePoint 0 w)
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  rcases v with i | a
  · refine volume_eq_zero_of_line hcl (0, Pi.single i (EuclideanSpace.single 0 1)) fun y =>
      Subsingleton.countable fun r hr r' hr' => ?_
    have h : ∀ r : ℝ, basePoint R 0 (y + r • ((0 : Fin s → ℝ),
        Pi.single i (EuclideanSpace.single 0 1))) w = basePoint R 0 y w := fun r => by
      rcases w with j | b
      · have : j ≠ i := fun e => hvw (by rw [e])
        simp [basePoint, this]
      · simp [basePoint]
    have h1 := hr.trans (h r)
    have h2 := hr'.trans (h r')
    simp only [basePoint, Sum.elim_inl, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same] at h1 h2
    simpa using congrArg (fun z : Space => z 0) (add_left_cancel (h1.trans h2.symm))
  · rcases w with i | b
    · refine volume_eq_zero_of_line hcl (0, Pi.single i (EuclideanSpace.single 0 1)) fun y =>
        Subsingleton.countable fun r hr r' hr' => ?_
      simp only [mem_ofPred_eq, basePoint, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.smul_snd,
        Prod.fst_add, Prod.smul_fst, smul_zero, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same] at hr hr'
      simpa using congrArg (fun z : Space => z 0) (add_left_cancel (hr.symm.trans hr'))
    · refine volume_eq_zero_of_line hcl (legDirection a) fun y =>
        (countable_range fun k : ℤ => (k * (2 * Real.pi) - R.laps * (y.1 a - y.1 b)) / R.laps).mono
          fun r hr => ?_
      have hba : b ≠ a := fun e => hvw (by rw [e])
      simp [basePoint, ringCurve, legDirection, hba] at hr
      obtain ⟨k, hk⟩ := R.base_injective _ _ hr
      refine ⟨k, ?_⟩
      field_simp
      linarith

/-- The coordinates with two vertices of a cluster at one point at `ε = 0` form a null set. -/
theorem volume_shape_eq {P : Pattern t s R.laps} (hP : P.Valid) {v w : Fin t ⊕ Fin s}
    (hvw : v ≠ w) (h : P.anchor v = P.anchor w) :
    volume {y : Config t s | P.shape 0 y v = P.shape 0 y w} = 0 := by
  wlog hv : ¬ P.IsAnchor v generalizing v w
  · have hw : ¬ P.IsAnchor w := fun hw => hvw (((not_not.1 hv).symm.trans h).trans hw)
    have := this hvw.symm h.symm hw
    simpa [eq_comm] using this
  have hcl : IsClosed {y : Config t s | P.shape 0 y v = P.shape 0 y w} :=
    isClosed_eq (continuous_shape P 0 v) (continuous_shape P 0 w)
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  rcases v with i | a
  · refine volume_eq_zero_of_line hcl (0, Pi.single i (EuclideanSpace.single 0 1)) fun y =>
      Subsingleton.countable fun r hr r' hr' => ?_
    have hw : ∀ r : ℝ, P.shape 0 (y + r • ((0 : Fin s → ℝ),
        Pi.single i (EuclideanSpace.single 0 1))) w = P.shape 0 y w := fun r => by
      unfold shape
      split_ifs
      · rfl
      · rcases w with j | b
        · have : j ≠ i := fun e => hvw (by rw [e])
          simp [this]
        · simp [anchorParam]
    have h1 := hr.trans (hw r)
    have h2 := hr'.trans (hw r')
    simp only [shape, if_neg hv, Sum.elim_inl, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_same] at h1 h2
    simpa using congrArg (fun z : Space => z 0) (add_left_cancel (h1.trans h2.symm))
  · refine volume_eq_zero_of_line hcl (legDirection a) fun y =>
      Subsingleton.countable fun r hr r' hr' => ?_
    have hna : ∀ l, P.anchor (Sum.inr l) ≠ Sum.inr a := fun l e =>
      hv (e ▸ isAnchor_anchor hP (Sum.inr l))
    have hw : ∀ r : ℝ, P.shape 0 (y + r • legDirection a) w = P.shape 0 y w := fun r => by
      unfold shape
      split_ifs
      · rfl
      · rcases w with j | b
        · simp [legDirection]
        · have hba : b ≠ a := fun e => hvw (by rw [e])
          simp only [Sum.elim_inr]
          rw [anchorParam_add_legDirection, if_neg (hna b), add_zero]
          simp [legDirection, hba]
    have h1 := hr.trans (hw r)
    have h2 := hr'.trans (hw r')
    simp only [shape, if_neg hv, Sum.elim_inr] at h1 h2
    rw [anchorParam_add_legDirection, if_neg (hna a), add_zero] at h1 h2
    simp only [zero_mul, stepDifference, legDirection, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1 h2
    have h3 := add_right_cancel (h1.trans h2.symm)
    have hne : Convergence.chord R.base (R.laps * P.anchorParam y a, (R.laps : ℝ) * 0) ≠ 0 := by
      simpa [Convergence.chord] using R.base_immersed (R.laps * P.anchorParam y a)
    have h4 := sub_eq_zero.2 h3
    rw [← sub_smul, smul_eq_zero, or_iff_left hne, ← sub_mul, mul_eq_zero,
      or_iff_left hn.ne'] at h4
    linarith

theorem tendsto_param (P : Pattern t s R.laps) (y : Config t s) (l : Fin s) :
    Tendsto (fun ε => P.param ε y l) (𝓝[>] 0) (𝓝 (P.param 0 y l)) := by
  have h : Continuous fun ε => P.param ε y l := by
    unfold param
    split_ifs <;> fun_prop
  exact h.continuousAt.mono_left nhdsWithin_le_nhds

/-- For small `ε` the parameters are ordered as at `ε = 0`. -/
theorem eventually_param_lt_iff {P : Pattern t s R.laps} (hP : P.Valid) (y : Config t s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b, (P.param ε y a < P.param ε y b ↔ P.LimitBefore y a b) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    rcases lt_trichotomy (P.param 0 y a) (P.param 0 y b) with h | h | h
    · exact ((tendsto_param P y a).eventually_lt (tendsto_param P y b) h).mono fun ε e =>
        iff_of_true e (Or.inl h)
    · have h0 := h
      simp only [param_eq hP, zero_mul, add_zero] at h0
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [LimitBefore, h, lt_irrefl, true_and, false_or]
      rw [param_eq hP, param_eq hP, h0, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hε]
    · exact ((tendsto_param P y b).eventually_lt (tendsto_param P y a) h).mono fun ε e =>
        iff_of_false e.not_gt fun h' => h'.elim (fun h'' => h.not_gt h'') fun h'' => h.ne' h''.1

/-- **The limit of the coordinates.**  Almost every choice is for small `ε` admissible exactly if
it is allowed at `ε = 0`. -/
theorem ae_eventually_mem_domainAt_iff {P : Pattern t s R.laps} (hP : P.Valid)
    (D : Diagram (Fin t) (Fin s)) :
    ∀ᵐ y : Config t s, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (y ∈ P.domainAt D ε ↔ y ∈ P.limitDomain) := by
  have h1 : ∀ᵐ y : Config t s, ∀ l, P.param 0 y l ≠ 0 ∧ P.param 0 y l ≠ 2 * Real.pi := by
    refine eventually_all.2 fun l => ?_
    obtain ⟨a, ha⟩ := exists_anchor_leg hP l
    have hc : ∀ c : ℝ, ∀ᵐ y : Config t s, P.param 0 y l ≠ c := fun c => by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      have hcont : Continuous fun y : Config t s => P.param 0 y l := by
        simp only [param_eq hP, zero_mul, add_zero]
        exact ((contDiff_anchorParam P l).continuous.comp
          (continuous_const.prodMk continuous_id (f := fun _ => (0 : ℝ)))).add continuous_const
      refine volume_eq_zero_of_line (isClosed_eq hcont continuous_const) (legDirection a) fun y =>
        Subsingleton.countable fun r hr r' hr' => ?_
      simp only [mem_ofPred_eq, param_eq hP, anchorParam_add_legDirection, if_pos ha, zero_mul]
        at hr hr'
      linarith
    exact (hc 0).and (hc _)
  have h2 : ∀ᵐ y : Config t s, ∀ v w, P.anchor v ≠ P.anchor w →
      basePoint R 0 y (P.anchor v) ≠ basePoint R 0 y (P.anchor w) := by
    refine eventually_all.2 fun v => eventually_all.2 fun w => ?_
    by_cases e : P.anchor v = P.anchor w
    · exact Eventually.of_forall fun y he => absurd e he
    · refine (ae_iff.2 ?_).mono fun y hy _ => hy
      simpa using volume_basePoint_eq (R := R) e
  have h3 : ∀ᵐ y : Config t s, ∀ v w, v ≠ w → P.anchor v = P.anchor w →
      P.shape 0 y v ≠ P.shape 0 y w := by
    refine eventually_all.2 fun v => eventually_all.2 fun w => ?_
    by_cases e : v ≠ w ∧ P.anchor v = P.anchor w
    · refine (ae_iff.2 ?_).mono fun y hy _ _ => hy
      simpa using volume_shape_eq hP e.1 e.2
    · exact Eventually.of_forall fun y he he' => absurd ⟨he, he'⟩ e
  filter_upwards [h1, h2, h3] with y hp hb hs
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  have hπ := Real.pi_pos
  -- parameters
  have hpar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ l,
      (P.param ε y l ∈ Ico 0 (2 * Real.pi) ↔ P.param 0 y l ∈ Ioo 0 (2 * Real.pi)) := by
    refine eventually_all.2 fun l => ?_
    have ht := tendsto_param P y l
    rcases lt_or_gt_of_ne (hp l).1 with h | h
    · exact (ht.eventually_lt_const h).mono fun ε h' =>
        iff_of_false (fun e => e.1.not_gt h') fun e => e.1.not_gt h
    · rcases lt_or_gt_of_ne (hp l).2 with h' | h'
      · exact ((ht.eventually_const_lt h).and (ht.eventually_lt_const h')).mono fun ε e =>
          iff_of_true ⟨e.1.le, e.2⟩ ⟨h, h'⟩
      · exact (ht.eventually_const_lt h').mono fun ε e =>
          iff_of_false (fun e' => e'.2.not_gt e) fun e' => e'.2.not_gt h'
  -- the order
  have hord := eventually_param_lt_iff hP y
  -- the clusters
  have hsq : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hclus : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v w,
      (P.anchor v = P.anchor w ↔ ‖Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) v -
          Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) w‖ ≤ √ε) ∧
        (v ≠ w → Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) v ≠
          Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) w) := by
    refine eventually_all.2 fun v => eventually_all.2 fun w => ?_
    have hline : Continuous fun ε : ℝ => (ε, y) := continuous_id.prodMk continuous_const
    by_cases e : P.anchor v = P.anchor w
    · have hc : Continuous fun ε : ℝ => P.shape ε y v - P.shape ε y w :=
        (((contDiff_shape P v).continuous.comp hline).sub
          ((contDiff_shape P w).continuous.comp hline))
      have ht : Tendsto (fun ε : ℝ => P.shape ε y v - P.shape ε y w) (𝓝[>] 0)
          (𝓝 (P.shape 0 y v - P.shape 0 y w)) := hc.continuousAt.mono_left nhdsWithin_le_nhds
      have hsmall : Tendsto (fun ε : ℝ => √ε * ‖P.shape ε y v - P.shape ε y w‖) (𝓝[>] 0) (𝓝 0) := by
        simpa using hsq.mul ht.norm
      by_cases hvw : v = w
      · subst hvw
        exact Eventually.of_forall fun ε =>
          ⟨iff_of_true rfl (by simp [Real.sqrt_nonneg]), fun h => absurd rfl h⟩
      · filter_upwards [self_mem_nhdsWithin, hsmall.eventually_lt_const one_pos,
          ht.eventually_ne (sub_ne_zero.2 (hs v w hvw e))] with ε hε hsm hne
        have hε' : (0 : ℝ) < ε := hε
        have he := norm_knotPosition_sub hP hε'.le y e
        refine ⟨iff_of_true e ?_, fun _ heq => ?_⟩
        · rw [he]
          calc ε * ‖P.shape ε y v - P.shape ε y w‖ =
                √ε * (√ε * ‖P.shape ε y v - P.shape ε y w‖) := by
                rw [← mul_assoc, Real.mul_self_sqrt hε'.le]
            _ ≤ √ε * 1 := mul_le_mul_of_nonneg_left hsm.le (Real.sqrt_nonneg ε)
            _ = √ε := mul_one _
        · rw [heq, sub_self, norm_zero] at he
          exact mul_ne_zero hε'.ne' (norm_ne_zero_iff.2 hne) he.symm
    · set d : ℝ → Space := fun ε =>
        Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) v -
          Diagram.knotPosition (ringCurve R ε) (P.blowUp ε y) w with hd
      have hc : Continuous d := by
        simp only [hd, knotPosition_blowUp hP]
        exact (((contDiff_basePoint _).continuous.comp hline).add
          (continuous_id.smul ((contDiff_shape P v).continuous.comp hline))).sub
          (((contDiff_basePoint _).continuous.comp hline).add
            (continuous_id.smul ((contDiff_shape P w).continuous.comp hline)))
      have hd0 : d 0 ≠ 0 := by
        simp only [hd, knotPosition_blowUp hP, zero_smul, add_zero]
        exact sub_ne_zero.2 (hb v w e)
      have ht : Tendsto d (𝓝[>] 0) (𝓝 (d 0)) := hc.continuousAt.mono_left nhdsWithin_le_nhds
      filter_upwards [hsq.eventually_lt ht.norm (by simpa using hd0)] with ε hε
      refine ⟨iff_of_false e (not_le.2 hε), fun _ heq => ?_⟩
      simp [hd, heq] at hε
      exact absurd hε (not_lt.2 (Real.sqrt_nonneg ε))
  -- the laps
  have hlaps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ l, P.winding l = round
      (((P.blowUp ε y).1 l - P.anchorParam (P.blowUp ε y) l) * (R.laps / (2 * Real.pi))) := by
    refine eventually_all.2 fun l => ?_
    have ht : Tendsto (fun ε : ℝ => ε * P.offset y l * (R.laps / (2 * Real.pi))) (𝓝[>] 0) (𝓝 0) := by
      have := ((tendsto_id (α := ℝ) (x := 𝓝 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul_const (P.offset y l) |>.mul_const
          ((R.laps : ℝ) / (2 * Real.pi))
      simpa using this
    filter_upwards [ht.eventually (Ico_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) one_half_pos)]
      with ε hε
    rw [anchorParam_blowUp hP]
    simp only [blowUp, param_eq hP]
    rw [show (P.anchorParam y l + P.winding l * (2 * Real.pi / R.laps) + ε * P.offset y l -
        P.anchorParam y l) * (R.laps / (2 * Real.pi)) =
        (P.winding l : ℝ) + ε * P.offset y l * (R.laps / (2 * Real.pi)) by field_simp; ring,
      round_intCast_add, round_eq_zero_iff.2 hε, add_zero]
  filter_upwards [hpar, hord, hclus, hlaps] with ε hpar hord hclus hlaps
  simp only [domainAt, mem_preimage, mem_inter_iff, Diagram.knotConfigurationDomain, region,
    limitDomain, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hI, ⟨r, hr, hr'⟩, -⟩, -⟩
    refine ⟨fun l => (hpar l).1 (hI l), ⟨r, hr, hr'.imp fun {a b} => (hord a b).1⟩,
      fun v w hvw => ?_⟩
    split_ifs with e
    exacts [hs v w hvw e, hb v w e]
  · rintro ⟨hI, ⟨r, hr, hr'⟩, -⟩
    refine ⟨⟨fun l => (hpar l).2 (hI l), ⟨r, hr, hr'.imp fun {a b} => (hord a b).2⟩,
      fun v w h => ?_⟩, fun v w => (hclus v w).1, hlaps⟩
    by_contra hne
    exact (hclus v w).2 hne h

end Jacobi.ThinRing.Pattern

end
