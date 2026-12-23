/-
Indicial roots at a knot by weighted spaces of square-integrable fields.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Fields
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.LocalGain
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Slice

/-!
# Indicial roots at a knot by weighted spaces

An indicial root at a knot is the degree of a homogeneous solution that is bounded near the boundary
off the knot.  One may ask instead that the solution lie there in `y ^ (λ + 1/2) L²`, for any `λ`
between the neighbouring indicial roots `-1` and `1` at the boundary: near the edge a solution of
finite mass at one of these weights has finite mass at all of them.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_heightMass_ne_top`: the change of the weight.
* `FurtherNotions.NahmPole.isKnotIndicialRoot_iff_memLp`: the indicial roots by weighted spaces.
-/

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Topology

noncomputable section

namespace KapustinWitten.KnotEstimate

section Mass

variable {F : Type*} [NormedAddCommGroup F] {T : Set Coord} {u : Coord → F}

/-- On a set of bounded height a lower weight gives a smaller mass, up to a constant. -/
theorem heightMass_le_of_le {p q M : ℝ} (hpq : p ≤ q) (hT : MeasurableSet T)
    (hM : ∀ z ∈ T, z 3 ≤ M) :
    heightMass T p u ≤ ENNReal.ofReal ((M ^ (q - p)) ^ 2) * heightMass T q u := by
  rw [heightMass, heightMass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (hT.inter isOpen_upperFour.measurableSet)
    fun z ⟨hz, (hz0 : 0 < z 3)⟩ => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hz0.le _)
    (norm_nonneg _)) ?_ 2)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc z 3 ^ (-p) = z 3 ^ (q - p) * z 3 ^ (-q) := by rw [← Real.rpow_add hz0]; ring_nf
    _ ≤ M ^ (q - p) * z 3 ^ (-q) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hz0.le (hM z hz) (sub_nonneg.2 hpq)) (Real.rpow_nonneg hz0.le _)

/-- Where the density is bounded the mass is finite. -/
theorem exists_heightMass_ne_top_of_bounded {ν C : ℝ} {z : Coord}
    (h : ∀ᶠ w in 𝓝[{w | 0 < w 3}] z, w 3 ^ (-ν) * ‖u w‖ ≤ C) :
    ∃ O, IsOpen O ∧ z ∈ O ∧ heightMass O ν u ≠ ⊤ := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h)
  refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C ^ 2)) (measure_ball_lt_top (μ := volume)
      (x := z) (r := r)).ne) ?_⟩
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' (Metric.isOpen_ball.measurableSet.inter isOpen_upperFour.measurableSet)
    fun w hw => ?_).trans (lintegral_mono_set inter_subset_left)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (le_of_lt hw.2) _)
    (norm_nonneg _)) (hb w hw.1 hw.2) 2)

/-- A continuous field that has finite mass near the points of a compact set at the edge has finite
mass near the set. -/
theorem exists_heightMass_ne_top_of_isCompact {ν : ℝ} {K : Set Coord} (hK : IsCompact K)
    (hu : ContinuousOn u {z | 0 < z 3})
    (h : ∀ z ∈ K, z 3 = 0 → ∃ O, IsOpen O ∧ z ∈ O ∧ heightMass O ν u ≠ ⊤) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ heightMass O ν u ≠ ⊤ := by
  refine hK.induction_on (p := fun I => ∃ O, IsOpen O ∧ I ⊆ O ∧ heightMass O ν u ≠ ⊤)
    ⟨∅, isOpen_empty, Subset.rfl, by simp [heightMass]⟩
    (fun I J hIJ ⟨O, hO, hJ, hfin⟩ => ⟨O, hO, hIJ.trans hJ, hfin⟩) ?_ fun z hz => ?_
  · rintro I J ⟨O, hO, hI, hfin⟩ ⟨O', hO', hJ, hfin'⟩
    refine ⟨O ∪ O', hO.union hO', union_subset_union hI hJ, ?_⟩
    rw [heightMass, union_inter_distrib_right]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hfin'⟩) (lintegral_union_le _ _ _)
  · obtain ⟨O, hO, hzO, hfin⟩ : ∃ O, IsOpen O ∧ z ∈ O ∧ heightMass O ν u ≠ ⊤ := by
      rcases lt_trichotomy (z 3) 0 with h3 | h3 | h3
      · refine exists_heightMass_ne_top_of_bounded (C := 0) (eventually_nhdsWithin_iff.2 ?_)
        filter_upwards [(continuous_apply 3).continuousAt.eventually (gt_mem_nhds h3)] with w hw hw'
        exact (lt_asymm hw hw').elim
      · exact h z hz h3
      · refine exists_heightMass_ne_top_of_bounded (C := z 3 ^ (-ν) * ‖u z‖ + 1)
          (nhdsWithin_le_nhds ?_)
        have h1 : ContinuousAt (fun w : Coord => w 3 ^ (-ν)) z :=
          (continuous_apply 3).continuousAt.rpow_const (.inl h3.ne')
        exact ((h1.mul (hu.continuousAt (isOpen_upperFour.mem_nhds h3)).norm).eventually
          (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO), O, hO, Subset.rfl, hfin⟩

/-- A field on three coordinates is square integrable on a compact set if the field of four
coordinates with the same values has finite mass near the part of the cylinder over it. -/
theorem integrableOn_sq_of_heightMass {u : (Fin 3 → ℝ) → F} (hu : ContinuousOn u upperThree)
    {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) {N : Set Coord}
    (hKN : ∀ w : Coord, w 0 ∈ Icc (0 : ℝ) 1 → Fin.tail w ∈ K → w ∈ N)
    (hfin : heightMass N 0 (fun w => u (Fin.tail w)) ≠ ⊤) :
    IntegrableOn (fun x => ‖u x‖ ^ 2) (K ∩ upperThree) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm e
  have he : ∀ p : ℝ × (Fin 3 → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p => by
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hm : MeasurableSet (K ∩ upperThree) := hK.measurableSet.inter isOpen_upperThree.measurableSet
  have hae : AEStronglyMeasurable (fun x => ‖u x‖ ^ 2) (volume.restrict (K ∩ upperThree)) :=
    ((hu.norm.pow 2).aestronglyMeasurable isOpen_upperThree.measurableSet).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)
  refine ⟨hae, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x =>
    sq_nonneg _)).2 (lt_of_le_of_lt ?_ hfin.lt_top)⟩
  have h1 := lintegral_prod_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
    (ν := volume.restrict (K ∩ upperThree)) (f := fun _ => 1) aemeasurable_const
    hae.aemeasurable.ennreal_ofReal
  rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    one_mul] at h1
  rw [← h1, Measure.prod_restrict, heightMass,
    ← hmp.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding]
  refine (setLIntegral_congr_fun (measurableSet_Icc.prod hm) fun p hp => ?_).trans_le
    (lintegral_mono_set fun p hp => ?_)
  · simp [he]
  · rw [mem_preimage, he]
    exact ⟨hKN _ hp.1 hp.2.1, hp.2.2⟩

end Mass

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The system at a function that does not depend on the coordinate along the knot. -/
theorem System.op_tail {u : (Fin 3 → ℝ) → F} {z : Coord}
    (hu : DifferentiableAt ℝ u (Fin.tail z)) :
    S.op (fun w => u (Fin.tail w)) z = S.opThree u (Fin.tail z) := by
  have hd : ∀ μ : Fin 4, fderiv ℝ (fun w : Coord => u (Fin.tail w)) z (Pi.single μ 1) =
      fderiv ℝ u (Fin.tail z) (tailMap (Pi.single μ 1)) := fun μ => by
    have h1 : HasFDerivAt (fun w => u (tailMap w)) ((fderiv ℝ u (tailMap z)).comp tailMap) z :=
      hu.hasFDerivAt.comp z tailMap.hasFDerivAt
    exact DFunLike.congr_fun h1.fderiv _
  have hT0 : tailMap (Pi.single 0 1) = 0 := funext fun j => by simp [tailMap]
  have hT : ∀ j : Fin 3, tailMap (Pi.single j.succ 1) = Pi.single j 1 := fun j =>
    funext fun i => by simp [tailMap, Pi.single_apply, Fin.succ_inj]
  simp only [System.op, hd, System.opThree, Fin.sum_univ_three, System.spatial]
  rw [show (Pi.single 3 1 : Coord) = Pi.single (Fin.succ 2) 1 from rfl, hT,
    show (Pi.single (Fin.castSucc 0) 1 : Coord) = Pi.single 0 1 from rfl, hT0,
    show (Pi.single (Fin.castSucc 1) 1 : Coord) = Pi.single (Fin.succ 0) 1 from rfl, hT,
    show (Pi.single (Fin.castSucc 2) 1 : Coord) = Pi.single (Fin.succ 1) 1 from rfl, hT]
  simp
  abel

/-- A solution of finite mass at a weight has finite mass at a weight higher by at most one. -/
theorem System.exists_heightMass_ne_top_step {ν₀ ν : ℝ} (h₀ : -(1 / 2) < ν₀) (h : ν ≤ ν₀ + 1)
    (h₁ : ν < 3 / 2) {K O : Set Coord} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hedge : ∀ z ∈ K, z 3 = 0 → 0 < z 1 ^ 2 + z 2 ^ 2) {u : Coord → F}
    (hu : ContDiffOn ℝ 2 u {z | 0 < z 3}) (hop : ∀ z : Coord, 0 < z 3 → S.op u z = 0)
    (hfin : heightMass O ν₀ u ≠ ⊤) : ∃ N, IsOpen N ∧ K ⊆ N ∧ heightMass N ν u ≠ ⊤ := by
  set W : Set Coord := {z | z 3 ≠ 0} ∪ {z | 0 < z 1 ^ 2 + z 2 ^ 2}
  have hW : IsOpen W := (isOpen_ne_fun (continuous_apply 3) continuous_const).union
    (isOpen_lt continuous_const (by fun_prop))
  have hKW : K ⊆ O ∩ W := fun z hz => ⟨hKO hz, (em (z 3 = 0)).elim (fun h0 => .inr (hedge z hz h0))
    .inl⟩
  obtain ⟨K₁, hK₁, hKK₁, hK₁W⟩ := exists_compact_between hK (hO.inter hW) hKW
  obtain ⟨K₂, hK₂, hKK₂, hK₂W⟩ := exists_compact_between hK₁ (hO.inter hW) hK₁W
  obtain ⟨M, hM⟩ := hK₂.bddAbove_image (continuous_apply (3 : Fin 4)).continuousOn
  have hM' : ∀ z ∈ interior K₂, z 3 ≤ M := fun z hz => hM ⟨z, interior_subset hz, rfl⟩
  have hfin' : ∀ p ≤ ν₀, heightMass (interior K₂) p u ≠ ⊤ := fun p hp =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      ((heightMass_le_of_le hp isOpen_interior.measurableSet hM').trans (mul_le_mul_right
        (heightMass_mono isOpen_interior.measurableSet (fun z hz => (hK₂W (interior_subset hz)).1)
          fun _ _ => rfl) _))
  refine ⟨interior K₁, isOpen_interior, hKK₁, ?_⟩
  rcases le_total ν ν₀ with hν | hν
  · exact ne_top_of_le_ne_top (hfin' ν hν) (heightMass_mono isOpen_interior.measurableSet
      (interior_subset.trans hKK₂) fun _ _ => rfl)
  obtain ⟨C, hC⟩ := S.exists_local_gain h₀ hν h₁ hK₁ isOpen_interior hKK₂
    fun z hz h0 => (hK₁W hz).2.resolve_left fun h => h h0
  refine ne_top_of_le_ne_top ?_ ((heightMass_mono isOpen_interior.measurableSet interior_subset
    fun _ _ => rfl).trans (hC u hu (hfin' ν₀ le_rfl)))
  have h0 : heightMass (interior K₂) (ν - 1) (S.op u) = 0 := by
    rw [heightMass, setLIntegral_congr_fun (g := fun _ => 0)
      (isOpen_interior.measurableSet.inter isOpen_upperFour.measurableSet) fun z hz => by
        simp [hop z hz.2], lintegral_zero]
  rw [h0, zero_add]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin' _ (by linarith))

/-- **The change of the weight.**  Near the edge off the knot a solution of finite mass at one of
the weights above `-1/2` has finite mass at all weights below `3/2`. -/
theorem System.exists_heightMass_ne_top {ν₀ ν : ℝ} (h₀ : -(1 / 2) < ν₀) (h₁ : ν < 3 / 2)
    {K O : Set Coord} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hedge : ∀ z ∈ K, z 3 = 0 → 0 < z 1 ^ 2 + z 2 ^ 2) {u : Coord → F}
    (hu : ContDiffOn ℝ 2 u {z | 0 < z 3}) (hop : ∀ z : Coord, 0 < z 3 → S.op u z = 0)
    (hfin : heightMass O ν₀ u ≠ ⊤) : ∃ N, IsOpen N ∧ K ⊆ N ∧ heightMass N ν u ≠ ⊤ := by
  rcases le_or_gt ν (ν₀ + 1) with h | h
  · exact S.exists_heightMass_ne_top_step h₀ h h₁ hK hO hKO hedge hu hop hfin
  obtain ⟨N, hN, hKN, hfin'⟩ := S.exists_heightMass_ne_top_step h₀ le_rfl (h.trans h₁) hK hO hKO
    hedge hu hop hfin
  exact S.exists_heightMass_ne_top_step (by linarith) (by linarith) h₁ hK hN hKN hedge hu hop hfin'

end KapustinWitten.KnotEstimate

namespace FurtherNotions.NahmPole

open KapustinWitten KapustinWitten.KnotEstimate _root_.NahmPole
open scoped Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

universe u

/-- A continuous field of finite mass is square integrable with the weight. -/
theorem memLp_of_heightMass {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Set Coord}
    (hT : MeasurableSet T) {ν : ℝ} {u : Coord → F} (hu : ContinuousOn u {z | 0 < z 3})
    (h : heightMass T ν u ≠ ⊤) :
    MemLp (fun w => w 3 ^ (-ν) • u w) 2 (volume.restrict (T ∩ {w | 0 < w 3})) := by
  have hc : ContinuousOn (fun w : Coord => w 3 ^ (-ν) • u w) {z | 0 < z 3} :=
    ((continuous_apply 3).continuousOn.rpow_const fun z hz => .inl (ne_of_gt hz)).smul hu
  refine (memLp_two_iff_integrable_sq_norm ((hc.aestronglyMeasurable
    isOpen_upperFour.measurableSet).mono_measure (Measure.restrict_mono inter_subset_right
      le_rfl))).2 ?_
  refine (integrableOn_of_heightMass hT (fun z _ hz =>
    hu.continuousAt (isOpen_upperFour.mem_nhds hz)) h).congr_fun (fun z hz => ?_)
      (hT.inter isOpen_upperFour.measurableSet)
  simp only [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _), height_sq hz.2]

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {A Φ : Coord → Fin 4 → Matrix n n ℂ}

section Carrier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] Matrix n n ℂ} {proj : Matrix n n ℂ →ₗ[ℝ] V}
  (hG : Gauge.IsCompactSimpleUnitaryGroup G) (hM : IsModelKnotSolution G t H A Φ)
  (hV : IsLieCarrier G inc proj) {S : System (Blocks V)}
  (hsymb : ∀ j : Fin 3, S.symbol j = symbolMap (Pi.single j.castSucc 1))
  (hzero : ∀ z : Coord, 0 < z 3 → ∀ w, S.zero (Fin.tail z) w =
    remainderMap inc proj (0, A z, Φ z) w) {a ϕ : Coord → Fin 4 → Matrix n n ℂ}
  (h : ∀ z : Coord, 0 < z 3 → ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ ϕ z ∧
    (∀ μ, a z μ ∈ Submodule.span ℂ (Gauge.lieAlgebra G) ∧
      ϕ z μ ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) ∧
    jetLinearization 1 0 (A z) (Φ z) (jet a z, jet ϕ z) = 0 ∧
    ∀ r : ℝ, a (Function.update z 0 r) = a z ∧ ϕ (Function.update z 0 r) = ϕ z)

include hG hM hV hsymb hzero h

/-- The two parts of a solution, as fields of four coordinates: they solve the system and are
bounded by the solution. -/
theorem op_part {L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ} (hL : L = skewPart n ∨ L = crossPart n) :
    ContDiffOn ℝ 2 (fun w : Coord => acrossPart proj L a ϕ (Fin.tail w)) {z | 0 < z 3} ∧
      (∀ z : Coord, 0 < z 3 → S.op (fun w : Coord => acrossPart proj L a ϕ (Fin.tail w)) z = 0) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ z : Coord, 0 < z 3 →
        ‖acrossPart proj L a ϕ (Fin.tail z)‖ ≤ B * ‖(a z, ϕ z)‖ := by
  obtain ⟨hc, hop, -⟩ := opThree_part hG hM hV hsymb hzero hL h
  obtain ⟨B, hB, hle⟩ := exists_norm_acrossPart_le proj L
  refine ⟨(hc.of_le (by exact WithTop.coe_le_coe.2 le_top)).comp tailMap.contDiff.contDiffOn
    fun z hz => hz, fun z hz => ?_, B, hB, fun z hz => ?_⟩
  · rw [S.op_tail ((hc.contDiffAt (isOpen_upperThree.mem_nhds
      (tail_mem_upperThree hz))).differentiableAt (by simp))]
    exact hop _ hz
  · have h1 : (Fin.cons 0 (Fin.tail z) : Coord) = Function.update z 0 0 := by
      conv_rhs => rw [← Fin.cons_self_tail z, Fin.update_cons_zero]
    have h2 := hle a ϕ (Fin.tail z)
    rwa [h1, ((h z hz).2.2.2.2 0).1, ((h z hz).2.2.2.2 0).2] at h2

/-- A solution that is bounded near a point of the edge off the knot is square integrable there with
every weight below `3/2`. -/
theorem exists_memLp_of_bounded {z : Coord} (hz : 0 < z 1 ^ 2 + z 2 ^ 2) {C : ℝ}
    (hb : ∀ᶠ w in 𝓝[{w | 0 < w 3}] z, ‖a w‖ ≤ C ∧ ‖ϕ w‖ ≤ C) {ν : ℝ} (hν : ν < 3 / 2) :
    ∃ N ∈ 𝓝 z, MemLp (fun w => w 3 ^ (-ν) • (a w, ϕ w)) 2
      (volume.restrict (N ∩ {w | 0 < w 3})) := by
  have key : ∀ L, L = skewPart n ∨ L = crossPart n → ∃ N, IsOpen N ∧ z ∈ N ∧
      heightMass N ν (fun w : Coord => acrossPart proj L a ϕ (Fin.tail w)) ≠ ⊤ := fun L hL => by
    obtain ⟨hc, hop, B, hB, hle⟩ := op_part hG hM hV hsymb hzero h hL
    obtain ⟨O, hO, hzO, hfin⟩ := exists_heightMass_ne_top_of_bounded (ν := 0) (C := B * C)
      (u := fun w : Coord => acrossPart proj L a ϕ (Fin.tail w)) (z := z) <| by
        filter_upwards [hb, self_mem_nhdsWithin] with w hw hw0
        rw [neg_zero, Real.rpow_zero, one_mul]
        exact (hle w hw0).trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2 hw) hB.le)
    obtain ⟨N, hN, hzN, hfin'⟩ := S.exists_heightMass_ne_top (by norm_num) hν isCompact_singleton hO
      (singleton_subset_iff.2 hzO) (fun w hw _ => (mem_singleton_iff.1 hw) ▸ hz) hc hop hfin
    exact ⟨N, hN, hzN rfl, hfin'⟩
  obtain ⟨N, hN, hzN, hfin⟩ := key _ (.inl rfl)
  obtain ⟨N', hN', hzN', hfin'⟩ := key _ (.inr rfl)
  have hm := (hN.inter hN').measurableSet
  have hmem := fun {L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ} (hL : L = skewPart n ∨ L = crossPart n)
      (hf : heightMass (N ∩ N') ν (fun w : Coord => acrossPart proj L a ϕ (Fin.tail w)) ≠ ⊤) =>
    (LinearMap.toContinuousLinearMap (unblock inc)).comp_memLp' (memLp_of_heightMass hm
      (op_part hG hM hV hsymb hzero h hL).1.continuousOn hf)
  refine ⟨N ∩ N', (hN.inter hN').mem_nhds ⟨hzN, hzN'⟩, MemLp.ae_eq ?_
    ((hmem (.inl rfl) (ne_top_of_le_ne_top hfin (heightMass_mono hm inter_subset_left
      fun _ _ => rfl))).sub ((hmem (.inr rfl) (ne_top_of_le_ne_top hfin' (heightMass_mono hm
        inter_subset_right fun _ _ => rfl))).const_smul Complex.I))⟩
  refine (ae_restrict_mem (hm.inter isOpen_upperFour.measurableSet)).mono fun w hw => ?_
  have h1 := (opThree_part hG hM hV hsymb hzero (.inl rfl) h).2.2 w hw.2
  have h2 := (opThree_part hG hM hV hsymb hzero (.inr rfl) h).2.2 w hw.2
  have h3 : (a w, ϕ w) = unblock inc (acrossPart proj (skewPart n) a ϕ (Fin.tail w)) -
      Complex.I • unblock inc (acrossPart proj (crossPart n) a ϕ (Fin.tail w)) := by
    rw [← h1, ← h2]
    exact Prod.ext (funext fun μ => (skewPart_sub_crossPart _).symm)
      (funext fun μ => (skewPart_sub_crossPart _).symm)
  show unblock inc (w 3 ^ (-ν) • acrossPart proj (skewPart n) a ϕ (Fin.tail w)) -
    Complex.I • unblock inc (w 3 ^ (-ν) • acrossPart proj (crossPart n) a ϕ (Fin.tail w)) =
      w 3 ^ (-ν) • (a w, ϕ w)
  rw [map_smul, map_smul, h3, smul_sub, smul_comm Complex.I]

/-- If a solution is square integrable with a weight above `-1/2` near the edge off the knot, then
its two parts are square integrable there. -/
theorem integrableOn_acrossPart {ν : ℝ} (hν : -(1 / 2) < ν)
    (hb : ∀ z : Coord, z 3 = 0 → ![z 1, z 2] ≠ 0 → ∃ N ∈ 𝓝 z,
      MemLp (fun w => w 3 ^ (-ν) • (a w, ϕ w)) 2 (volume.restrict (N ∩ {w | 0 < w 3})))
    {L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ} (hL : L = skewPart n ∨ L = crossPart n)
    {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (h0 : (0 : Fin 3 → ℝ) ∉ K) :
    IntegrableOn (fun x => ‖acrossPart proj L a ϕ x‖ ^ 2) (K ∩ upperThree) := by
  obtain ⟨hc, hop, B, hB, hle⟩ := op_part hG hM hV hsymb hzero h hL
  have hcons : Continuous fun p : ℝ × (Fin 3 → ℝ) => (Fin.cons p.1 p.2 : Coord) :=
    continuous_pi fun μ => by
      refine Fin.cases ?_ (fun j => ?_) μ
      · simpa using continuous_fst
      · simp only [Fin.cons_succ]
        fun_prop
  set K' : Set Coord := (fun p : ℝ × (Fin 3 → ℝ) => (Fin.cons p.1 p.2 : Coord)) '' (Icc 0 1 ×ˢ K)
  have hK' : IsCompact K' := (isCompact_Icc.prod hK).image hcons
  have hne : ∀ z ∈ K', z 3 = 0 → ![z 1, z 2] ≠ 0 := by
    rintro _ ⟨⟨c, x⟩, hx, rfl⟩ h3 h12
    refine h0 ?_
    have h4 : x = 0 := funext fun i => by
      fin_cases i
      exacts [congrFun h12 0, congrFun h12 1, h3]
    exact h4 ▸ hx.2
  obtain ⟨O, hO, hK'O, hfin⟩ := exists_heightMass_ne_top_of_isCompact (ν := ν) hK' hc.continuousOn
    fun z hz hz3 => by
      obtain ⟨N, hN, hmem⟩ := hb z hz3 (hne z hz hz3)
      obtain ⟨O, hON, hO, hzO⟩ := mem_nhds_iff.1 hN
      refine ⟨O, hO, hzO, ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top
        (r := B ^ 2)) (hmem.integrable_norm_pow two_ne_zero).lintegral_lt_top.ne) ?_⟩
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heightMass]
      refine (setLIntegral_mono' (hO.measurableSet.inter isOpen_upperFour.measurableSet)
        fun w hw => ?_).trans (lintegral_mono_set (inter_subset_inter_left _ hON))
      have hw0 : 0 ≤ w 3 ^ (-ν) := Real.rpow_nonneg (le_of_lt hw.2) _
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, norm_smul, Real.norm_of_nonneg hw0,
        mul_left_comm]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hw0 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hle w hw.2) hw0) 2)
  obtain ⟨N, -, hK'N, hfin'⟩ := S.exists_heightMass_ne_top (ν := 0) hν (by norm_num) hK' hO hK'O
    (fun z hz hz3 => lt_of_le_of_ne (by positivity) fun h4 => hne z hz hz3 <| by
      obtain ⟨h5, h6⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h4.symm
      simp [pow_eq_zero_iff two_ne_zero |>.1 h5, pow_eq_zero_iff two_ne_zero |>.1 h6]) hc hop hfin
  exact integrableOn_sq_of_heightMass (opThree_part hG hM hV hsymb hzero hL h).1.continuousOn hK
    (fun w hw hwK => hK'N ⟨(w 0, Fin.tail w), ⟨hw, hwK⟩, Fin.cons_self_tail w⟩) hfin'

end Carrier

/-- **Indicial roots at a knot by weighted spaces.**  Let `λ` lie between the indicial roots `-1`
and `1` at the boundary off the knot.  Then `γ` is an indicial root at the knot exactly when the
linearised equations have a solution `(a, ϕ) ≠ 0` of degree `γ`, with values in the complexified Lie
algebra, that does not depend on the coordinate along the knot and lies in `y ^ (λ + 1/2) L²` near
each boundary point off the knot. -/
theorem isKnotIndicialRoot_iff_memLp (hG : Gauge.IsCompactSimpleUnitaryGroup G) {lam : ℝ}
    (hlam : lam ∈ Ioo (-1 : ℝ) 1) (γ : ℂ) :
    IsKnotIndicialRoot G t H A Φ γ ↔ IsModelKnotSolution G t H A Φ ∧
      ∃ a ϕ : Coord → Fin 4 → Matrix n n ℂ, (∃ z : Coord, 0 < z 3 ∧ (a z, ϕ z) ≠ 0) ∧
        (∀ z : Coord, 0 < z 3 → ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ ϕ z ∧
          (∀ μ, a z μ ∈ Submodule.span ℂ (Gauge.lieAlgebra G) ∧
            ϕ z μ ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) ∧
          jetLinearization 1 0 (A z) (Φ z) (jet a z, jet ϕ z) = 0 ∧
          (∀ r : ℝ, a (Function.update z 0 r) = a z ∧ ϕ (Function.update z 0 r) = ϕ z) ∧
          ∀ c : ℝ, 0 < c → a (c • z) = (c : ℂ) ^ γ • a z ∧ ϕ (c • z) = (c : ℂ) ^ γ • ϕ z) ∧
        ∀ z : Coord, z 3 = 0 → ![z 1, z 2] ≠ 0 → ∃ N ∈ 𝓝 z,
          MemLp (fun w => w 3 ^ (-(lam + 1 / 2)) • (a w, ϕ w)) 2
            (volume.restrict (N ∩ {w | 0 < w 3})) := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨proj, hproj⟩ :=
    (Submodule.span ℝ (Gauge.lieAlgebra G)).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
  have hproj' := fun X => LinearMap.congr_fun hproj X
  have hV : IsLieCarrier G (Submodule.span ℝ (Gauge.lieAlgebra G)).subtype proj :=
    { mem := fun X => X.2
      proj_inc := hproj'
      inc_proj := fun M hM' => congrArg Subtype.val (hproj' ⟨M, hM'⟩)
      inner := fun _ _ => rfl }
  refine ⟨fun ⟨hM, a, ϕ, hne, h, hb⟩ => ⟨hM, a, ϕ, hne, h, fun z hz hz' => ?_⟩,
    fun ⟨hM, a, ϕ, ⟨z₁, hz₁, hne⟩, h, hb⟩ => ?_⟩ <;>
  obtain ⟨S, hsymb, hzero⟩ := exists_system G hG t hM.1.1 H hM.1.2 A Φ hM proj hproj'
  · obtain ⟨C, hC⟩ := hb z hz hz'
    refine exists_memLp_of_bounded hG hM hV hsymb hzero (fun z hz =>
      let ⟨h1, h2, h3, h4, h5, _⟩ := h z hz
      ⟨h1, h2, h3, h4, h5⟩) (lt_of_le_of_ne (by positivity) fun h4 => hz' ?_) hC
        (by linarith [hlam.2])
    obtain ⟨h5, h6⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h4.symm
    simp [pow_eq_zero_iff two_ne_zero |>.1 h5, pow_eq_zero_iff two_ne_zero |>.1 h6]
  · refine (isKnotIndicialRoot_iff_of_carrier hG hM hV hsymb hzero γ).2
      (hasRoot_of_integrableOn hG hM hV hsymb hzero hz₁ hne h fun L hL K hK h0 => ?_)
    exact integrableOn_acrossPart hG hM hV hsymb hzero (fun z hz =>
      let ⟨h1, h2, h3, h4, h5, _⟩ := h z hz
      ⟨h1, h2, h3, h4, h5⟩) (by linarith [hlam.1]) hb hL hK h0

end FurtherNotions.NahmPole

end
