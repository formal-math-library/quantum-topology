/-
Relative signs of solutions and gauge transformations near one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.FlatEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.SignedList
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.PersistentList
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedGauge

/-!
# Relative signs and gauge transformations near one

A gauge transformation whose distance from one is at most one is a square.  So the linearised
problems at a solution and at its transform have the relative sign one.

## Main results

* `FurtherProofs.PropertyP.exists_gaugeGroup_mul_self`: square roots of gauge transformations.
* `FurtherProofs.PropertyP.HasEndLimit.isNear`: connections with the same limit.
* `FurtherProofs.PropertyP.HasRelativeSign.gaugeTransform`: the relative signs of transforms.
* `FurtherProofs.PropertyP.IsRegularToward.hasRelativeSign_gaugeTransform`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {e : Fin 4 → (x : M) → TangentSpace I x} {m : M → ℍ[ℝ]}

/-- **Square roots** of gauge transformations near one. -/
theorem exists_gaugeGroup_mul_self (ht : IsTwist e q) (hm : m ∈ gaugeGroup I q)
    (h1 : ∀ z, ‖m z - 1‖ ≤ 1) {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) :
    ∃ n ∈ gaugeGroup I q, n * n = m ∧ ∀ i z,
      ‖gaugeTransform e n A i z - A i z‖ ≤ ‖gaugeTransform e m A i z - A i z‖ := by
  have hw1 : ∀ z, 1 ≤ ‖1 + m z‖ := fun z => by
    have h2 := norm_add_le (1 + m z) (1 - m z)
    rw [add_add_sub_cancel, ← two_smul ℝ, norm_smul, norm_one, mul_one, Real.norm_two,
      norm_sub_rev] at h2
    linarith [h1 z]
  have hw0 : ∀ z, 1 + m z ≠ 0 := fun z h => by
    have := hw1 z
    rw [h, norm_zero] at this
    linarith
  have hws : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => 1 + m z := contMDiff_const.add hm.1
  refine ⟨_, normalise_mem_gaugeGroup ht hws hw0 fun g z => ?_, funext fun z => ?_, fun i z => ?_⟩
  · rw [isTwisted_of_mem_gaugeGroup ht hm g z, mul_add, add_mul, mul_one,
      mul_inv_cancel₀ (ht.ne_zero g)]
  · have h2 : (1 + m z) * (1 + m z) = ((‖1 + m z‖ * ‖1 + m z‖ : ℝ) : ℍ[ℝ]) * m z := by
      have h3 : star (m z) * m z = 1 := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hm.2.1, one_mul,
          Quaternion.coe_one]
      rw [← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.self_mul_star, mul_assoc, star_add,
        star_one, add_mul _ _ (m z), h3, one_mul, add_comm (m z)]
    rw [Pi.mul_apply, smul_mul_smul_comm, h2, Quaternion.coe_mul_eq_smul, smul_smul,
      mul_mul_mul_comm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 z)), one_mul, one_smul]
  · rw [gaugeTransform_normalize_sub hws (hw0 z) ((hA i).2.1 z) ((hA i).2.1 z),
      norm_gaugeTransform_sub (hm.2.1 z)]
    have h2 : defect e A A (fun z => 1 + m z) i z = defect e A A m i z := by
      have h3 := frameDeriv_fun_add e i (mdifferentiableAt_const (c := (1 : ℍ[ℝ])))
        (hm.1.mdifferentiableAt (x := z) (by simp))
      rw [frameDeriv_fun_const, zero_add] at h3
      rw [defect, defect, h3]
      noncomm_ring
    rw [h2]
    refine (norm_im_le _).trans ?_
    rw [norm_mul, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hw1 z))

variable [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [Fintype G]
  {he : IsLocalFrameOn I E₄ ∞ e univ} {P : Perturbation (I := I) e q} {ι κ Φ : Type*} [Fintype ι]
  [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] [FiniteDimensional ℂ Φ]
  {C : Insertions e G ι κ Φ} {s : M → ℝ} {X X' A A' : Fin 4 → M → ℍ[ℝ]} {x x' : ι → M} {K₀ : ℝ≥0}
  {N : ℝ}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- Connections which are near each other have the same limits. -/
theorem HasEndLimit.of_isNear (h : HasEndLimit he P s A X) (hs : Measurable s)
    (hn : IsNear e A' A) : HasEndLimit he P s A' X := by
  have h1 : toForm (A' - X) = toForm (A' - A) + toForm (A - X) := by
    rw [toForm_sub, toForm_sub, toForm_sub, sub_add_sub_cancel]
  obtain ⟨c, hc⟩ := hn.exists_norm_le
  obtain ⟨m, hm⟩ := h.exists_norm_le
  refine ⟨h.isConnection, h.selfDualCurvature_add, ?_, c.toNNReal + m, fun y hy => ?_⟩
  · rw [h1, indicator_add']
    exact (hn.memLp_two.indicator (measurableSet_lt measurable_const hs)).add h.memLp
  · rw [h1]
    exact norm_add_le_of_le ((hc y).trans (Real.le_coe_toNNReal c)) (hm y hy)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- A solution is a limit of the connections near it. -/
theorem IsSolution.hasEndLimit (hX : IsSolution he P X) (hs : Measurable s) (hn : IsNear e A X) :
    HasEndLimit he P s A X := by
  obtain ⟨c, hc⟩ := hn.exists_norm_le
  exact ⟨hX.isConnection, fun i y _ => hX.selfDualCurvature_add i y,
    hn.memLp_two.indicator (measurableSet_lt measurable_const hs), c.toNNReal, fun y _ =>
      (hc y).trans (Real.le_coe_toNNReal c)⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- Limits on a smaller end. -/
theorem HasEndLimit.mono (h : HasEndLimit he P s A X) {s' : M → ℝ} (hs' : Measurable s')
    (hle : ∀ y, s' y ≤ s y) : HasEndLimit he P s' A X where
  isConnection := h.isConnection
  selfDualCurvature_add i y hy := h.selfDualCurvature_add i y (hy.trans_le (hle y))
  memLp := by
    have h1 : {y | 0 < s' y} ∩ {y | 0 < s y} = {y | 0 < s' y} :=
      inter_eq_left.2 fun y hy => lt_of_lt_of_le hy (hle y)
    rw [← h1, ← indicator_indicator]
    exact h.memLp.indicator (measurableSet_lt measurable_const hs')
  exists_norm_le := h.exists_norm_le.imp fun _ hm y hy => hm y (hy.trans_le (hle y))

omit [I.Boundaryless] [SigmaCompactSpace M] [Fintype G] in
/-- Connections with the same limit are near each other if there is only one end. -/
theorem HasEndLimit.isNear (h : HasEndLimit he P s A X) (h' : HasEndLimit he P s A' X)
    (hs : Continuous s) (hs0 : IsCompact {y | s y ≤ 0}) (hA : IsConnection I q A)
    (hA' : IsConnection I q A') : IsNear e A A' := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc := hA.continuous_toForm_sub hA'
  have hm : MeasurableSet {y | 0 < s y} := measurableSet_lt measurable_const hs.measurable
  obtain ⟨K, hK⟩ := hs0.exists_bound_of_continuousOn hc.continuousOn
  have h1 : toForm (A - A') = toForm (A - X) - toForm (A' - X) := by
    rw [toForm_sub, toForm_sub, toForm_sub, sub_sub_sub_cancel_right]
  obtain ⟨b, hb⟩ := h.exists_norm_le
  obtain ⟨b', hb'⟩ := h'.exists_norm_le
  refine ⟨?_, max K (b + b'), fun y => ?_⟩
  · rw [← indicator_self_add_compl {y | 0 < s y} (toForm (A - A'))]
    refine MemLp.add ?_ ?_
    · rw [h1, indicator_sub']
      exact h.memLp.sub h'.memLp
    · have h2 : {y | 0 < s y}ᶜ = {y | s y ≤ 0} := by
        ext y
        simp
      have : IsFiniteMeasure ((frameVolume e).restrict {y | s y ≤ 0}) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hs0.measure_lt_top⟩
      rw [memLp_indicator_iff_restrict hm.compl, h2]
      exact MemLp.of_bound hc.aestronglyMeasurable K
        (ae_restrict_of_forall_mem hs0.measurableSet hK)
  · rcases le_or_gt (s y) 0 with hy | hy
    · exact (hK y hy).trans (le_max_left _ _)
    · rw [h1]
      exact (norm_sub_le_of_le (hb y hy) (hb' y hy)).trans (le_max_right _ _)

variable (ht : IsTwist e q) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hC : C.IsAdmissible P)
include ht hK₀ hd hN hC

omit [FiniteDimensional ℂ Φ] in
/-- **Transforms of regular solutions** which are near them have the same limits. -/
theorem IsRegularToward.gaugeTransform_of_isNear (h : IsRegularToward he P C s X A x)
    (hs : Measurable s) {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q)
    (hn : IsNear e (PropertyP.gaugeTransform e u A) A) :
    IsRegularToward he P C s X (PropertyP.gaugeTransform e u A) x :=
  have h1 := h.gaugeTransform ht hs hK₀ hd hN hC hu (hn.exists_norm_le_of_bounded h.exists_norm_le)
  { h1 with hasEndLimit := h.hasEndLimit.of_isNear hs hn }

/-- **Regular solutions** have a relative sign if their linearised equations differ by a compact
operator. -/
theorem IsRegularToward.exists_hasRelativeSign (h : IsRegularToward he P C s X A x)
    (h' : IsRegularToward he P C s X A' x')
    (hD : ∀ {D D'}, IsLinearization he P A D → IsLinearization he P A' D' →
      D' - D ∈ approximable _ _) :
    ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ HasRelativeSign he P C A x A' x' r := by
  have := FiniteDimensional.complexToReal Φ
  have := FiniteDimensional.complete ℝ Φ
  obtain ⟨⟨D₀, l₀⟩, h0, hinv⟩ := h.isRegular
  obtain ⟨⟨D₁, l₁⟩, h1, hinv'⟩ := h'.isRegular
  have hDD := hD h0.isLinearization h1.isLinearization
  have hm : ∀ {A x}, IsRegularToward he P C s X A x →
      MemLp (deformationPotential he A) ∞ (frameVolume e) := fun h =>
    memLp_top_deformationPotential (fun i => (h.isSolution.isConnection i).1.continuous) hN
      h.exists_norm_le.choose_spec
  refine ⟨_, relSign_eq_one_or hinv hinv' (border_sub_mem_approximable hDD _ _ _ _),
    h.isRegular.hasRelativeSign h'.isRegular ht hC hK₀ hd hN h.isSolution.isConnection
      h'.isSolution.isConnection h.exists_norm_le h'.exists_norm_le hD
        fun {D D' l l'} h2 h3 => ?_⟩
  obtain ⟨rfl, h4⟩ := h0.eq ht h.isSolution.isConnection (hm h) hK₀ hd hC h2
  obtain ⟨rfl, h5⟩ := h1.eq ht h'.isSolution.isConnection (hm h') hK₀ hd hC h3
  exact relSign_border_congr hinv hinv' h4 h5 hDD

/-- **Transforms of regular solutions** have the same relative sign. -/
theorem HasRelativeSign.gaugeTransform {r : ℤ} (hr : HasRelativeSign he P C A x A' x' r)
    (h : IsRegularToward he P C s X A x) (h' : IsRegularToward he P C s X A' x') {u : M → ℍ[ℝ]}
    (hu : u ∈ gaugeGroup I q) (hU : IsRegularToward he P C s X' (PropertyP.gaugeTransform e u A) x)
    (hU' : IsRegularToward he P C s X' (PropertyP.gaugeTransform e u A') x')
    (hD : ∀ {D D'}, IsLinearization he P (PropertyP.gaugeTransform e u A) D →
      IsLinearization he P (PropertyP.gaugeTransform e u A') D' → D' - D ∈ approximable _ _) :
    HasRelativeSign he P C (PropertyP.gaugeTransform e u A) x (PropertyP.gaugeTransform e u A') x'
      r := by
  have := FiniteDimensional.complexToReal Φ
  obtain ⟨r', -, hr'⟩ := hU.exists_hasRelativeSign ht hK₀ hd hN hC hU' hD
  obtain ⟨⟨D₀, l₀⟩, h0, -⟩ := h.isRegular
  obtain ⟨⟨D₁, l₁⟩, h1, -⟩ := h'.isRegular
  obtain ⟨D', l', hl', hrel⟩ := exists_relSign_gaugeTransform (A := fun j => cond j A' A)
    (x := fun j => cond j x' x) (D := fun j => cond j D₁ D₀) (l := fun j => cond j l₁ l₀) ht hK₀ hd
    hN hC hu (by rintro (_ | _); exacts [h, h']) (by rintro (_ | _); exacts [hU, hU'])
    (by rintro (_ | _); exacts [h0, h1])
  obtain ⟨-, -, h2, h3⟩ := hr' (hl' false) (hl' true)
  exact h3.symm.trans ((hrel h2).2.trans (hr h0 h1).2.2.2) ▸ hr'

omit [T2Space M] [SigmaCompactSpace M] [Fintype G] ht hK₀ hd hN hC in
/-- The cocycle rule. -/
theorem HasRelativeSign.trans {A'' : Fin 4 → M → ℍ[ℝ]} {x'' : ι → M} {r r' : ℤ}
    (h : HasRelativeSign he P C A x A' x' r) (h' : HasRelativeSign he P C A' x' A'' x'' r')
    (hA : IsRegularInsertion he P C A' x') : HasRelativeSign he P C A x A'' x'' (r * r') := by
  have := FiniteDimensional.complexToReal Φ
  obtain ⟨⟨D₁, l₁⟩, h1, -⟩ := hA
  intro D D' l l' h2 h3
  obtain ⟨h4, h5, h6, h7⟩ := h h2 h1
  obtain ⟨-, h8, h9, h10⟩ := h' h1 h3
  refine ⟨h4, h8, sub_add_sub_cancel D' D₁ D ▸ add_mem h9 h6, ?_⟩
  rw [← h7, ← h10, relSign_mul_relSign h4 h5 h8 (border_sub_mem_approximable h6 _ _ _ _)
    (border_sub_mem_approximable h9 _ _ _ _)]

omit [T2Space M] [SigmaCompactSpace M] [Fintype G] ht hK₀ hd hN hC in
/-- Relative signs are symmetric. -/
theorem HasRelativeSign.symm {r : ℤ} (h : HasRelativeSign he P C A x A' x' r) :
    HasRelativeSign he P C A' x' A x r := by
  have := FiniteDimensional.complexToReal Φ
  intro D D' l l' h1 h2
  obtain ⟨h3, h4, h5, h6⟩ := h h2 h1
  refine ⟨h4, h3, neg_sub D D' ▸ neg_mem h5, ?_⟩
  rw [← h6, relSign_comm h3 h4 (border_sub_mem_approximable h5 _ _ _ _)]

/-- **Gauge transformations near one** do not change the sign of a regular solution. -/
theorem IsRegularToward.hasRelativeSign_gaugeTransform (h : IsRegularToward he P C s X A x)
    (hs : Measurable s) (hm : m ∈ gaugeGroup I q) (hm1 : ∀ z, ‖m z - 1‖ ≤ 1)
    (hmA : IsNear e (PropertyP.gaugeTransform e m A) A)
    (happ : ∀ {A A'}, IsSolution he P A → IsSolution he P A' → (∃ K, ∀ i x, ‖A i x‖ ≤ K) →
      (∃ K, ∀ i x, ‖A' i x‖ ≤ K) → IsNear e A' A → ∀ {D D'}, IsLinearization he P A D →
        IsLinearization he P A' D' → D' - D ∈ approximable _ _) :
    HasRelativeSign he P C A x (PropertyP.gaugeTransform e m A) x 1 := by
  have hA := h.isSolution.isConnection
  obtain ⟨n, hn, rfl, hle⟩ := exists_gaugeGroup_mul_self ht hm hm1 hA
  rw [gaugeTransform_mul (hn.1.mdifferentiable (by simp)) (hn.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hn)] at hmA hle ⊢
  have hle' : ∀ z, ‖toForm (PropertyP.gaugeTransform e n A - A) z‖ ≤
      ‖toForm (PropertyP.gaugeTransform e n (PropertyP.gaugeTransform e n A) - A) z‖ := fun z => by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hle i z) 2)
  have hnA : IsNear e (PropertyP.gaugeTransform e n A) A :=
    ⟨hmA.memLp_two.of_le ((hA.gaugeTransform ht he hn).continuous_toForm_sub
      hA).aestronglyMeasurable (ae_of_all _ hle'), hmA.exists_norm_le.imp fun c hc z =>
        (hle' z).trans (hc z)⟩
  have h1 := h.gaugeTransform_of_isNear ht hK₀ hd hN hC hs hn hnA
  have h2 : IsNear e (PropertyP.gaugeTransform e n (PropertyP.gaugeTransform e n A))
      (PropertyP.gaugeTransform e n A) := hmA.trans hnA.symm
  have h3 := h1.gaugeTransform_of_isNear ht hK₀ hd hN hC hs hn h2
  obtain ⟨r, hr, hr'⟩ := h.exists_hasRelativeSign ht hK₀ hd hN hC h1
    (happ h.isSolution h1.isSolution h.exists_norm_le h1.exists_norm_le hnA)
  have h4 := hr'.trans (hr'.gaugeTransform ht hK₀ hd hN hC h h1 hn h1 h3
    (happ h1.isSolution h3.isSolution h1.exists_norm_le h3.exists_norm_le h2)) h1.isRegular
  rcases hr with rfl | rfl <;> simpa using h4

end FurtherProofs.PropertyP
