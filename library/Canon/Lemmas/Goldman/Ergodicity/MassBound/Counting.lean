/-
The measure of thickened slices.
-/
import Canon.Lemmas.Goldman.Ergodicity.MassBound.AdjointBall
import Canon.Lemmas.Goldman.Ergodicity.RelatorLaw
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The measure of thickened slices

A slice of tuples is thickened to a family `y` over `K × B ε` on which the relator stays within
`L ε` of the centre, and further by conjugation with the transversal over `B r`.  If no two points
of the slices are conjugate and their stabilisers are central, a conjugate of a point returns to
the thickened slices only by elements within a multiple of `r` of the centre, so the total measure
of the thickened slices is at most a multiple of `r ^ k` times the probability that the relator is
within `L ε` of the centre, hence of `r ^ k * ε ^ k`.

## Main results

* `Goldman.conjTuple`: conjugation of tuples.
* `Goldman.measure_le_mul_of_forall_measure_le`: averaging over conjugations.
* `Goldman.exists_sum_measure_thickening_le`: the bound.
-/

open Filter Function MeasureTheory Set Metric LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Goldman

variable {G : Type*} [Group G] {J : Type*}

/-- Conjugation of a tuple by an element. -/
def conjTuple (k : G) (x : J → G) : J → G := fun j => k * x j * k⁻¹

/-- Conjugations of tuples compose. -/
theorem conjTuple_mul (k l : G) (x : J → G) : conjTuple (k * l) x = conjTuple k (conjTuple l x) :=
  funext fun j => by simp [conjTuple, mul_assoc]

/-- Conjugation of a tuple by `1`. -/
@[simp] theorem conjTuple_one (x : J → G) : conjTuple 1 x = x :=
  funext fun j => by simp [conjTuple]

/-- Conjugating a tuple conjugates the values of words. -/
theorem lift_conjTuple (k : G) (x : J → G) (w : FreeGroup J) :
    FreeGroup.lift (conjTuple k x) w = k * FreeGroup.lift x w * k⁻¹ :=
  (DFunLike.congr_fun (FreeGroup.ext_hom ((MulAut.conj k).toMonoidHom.comp (FreeGroup.lift x))
    (FreeGroup.lift (conjTuple k x)) fun j => by simp [conjTuple]) w).symm

/-- Conjugation of tuples is continuous. -/
theorem continuous_conjTuple [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous fun p : G × (J → G) => conjTuple p.1 p.2 :=
  continuous_pi fun j => by unfold conjTuple; fun_prop

/-- **Averaging over conjugations.** If the conjugations that carry any given tuple into a closed
set `A` form a set of measure at most `b`, the measure of `A` is at most `b` times the measure of
any invariant set containing it. -/
theorem measure_le_mul_of_forall_measure_le [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype J] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {A S : Set (J → G)}
    (hA : IsClosed A) (hS : MeasurableSet S) (hAS : A ⊆ S) (hinv : ∀ k, ∀ x ∈ S, conjTuple k x ∈ S)
    {b : ℝ≥0∞} (hb : ∀ x, μ {k | conjTuple k x ∈ A} ≤ b) :
    Measure.pi (fun _ : J => μ) A ≤ b * Measure.pi (fun _ : J => μ) S := by
  have hP : MeasurableSet ((fun p : G × (J → G) => conjTuple p.1 p.2) ⁻¹' A) :=
    (hA.preimage continuous_conjTuple).measurableSet
  have hk : ∀ k : G, Measure.pi (fun _ : J => μ) (conjTuple k ⁻¹' A) =
      Measure.pi (fun _ : J => μ) A := fun k =>
    (measurePreserving_pi (fun _ => μ) (fun _ => μ) (f := fun _ z => k * z * k⁻¹) fun _ =>
      (measurePreserving_mul_right μ k⁻¹).comp (measurePreserving_mul_left μ k)).measure_preimage
        hA.measurableSet.nullMeasurableSet
  calc Measure.pi (fun _ : J => μ) A
      = ∫⁻ k, Measure.pi (fun _ : J => μ) (conjTuple k ⁻¹' A) ∂μ := by simp [hk]
    _ = (μ.prod (Measure.pi fun _ : J => μ))
          ((fun p : G × (J → G) => conjTuple p.1 p.2) ⁻¹' A) := (Measure.prod_apply hP).symm
    _ = ∫⁻ x, μ {k | conjTuple k x ∈ A} ∂Measure.pi (fun _ : J => μ) :=
        Measure.prod_apply_symm hP
    _ ≤ ∫⁻ x, S.indicator (fun _ => b) x ∂Measure.pi (fun _ : J => μ) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ S
        · simpa [hx] using hb x
        · rw [Set.indicator_of_notMem hx, show {k | conjTuple k x ∈ A} = (∅ : Set G) from
            Set.eq_empty_iff_forall_notMem.2 fun k hk' => hx (by
              simpa [← conjTuple_mul] using hinv k⁻¹ _ (hAS hk')), measure_empty]
    _ = b * Measure.pi (fun _ : J => μ) S := lintegral_indicator_const hS b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G]
  {C : Submodule ℝ E} {g : ℕ}

omit [CompactSpace G] [T2Space G] in
/-- The transversal stays within a multiple of the norm of the identity in the adjoint action. -/
theorem exists_transversal_mem_adjointBall :
    ∃ LT > 0, ∃ r₀ > 0, ContinuousOn (transversal E (G := G) C) (closedBall 0 r₀) ∧
      ∀ c : C, ‖c‖ ≤ r₀ → transversal E C c ∈ (adjointBall E (LT * ‖c‖) : Set G) := by
  obtain ⟨hts, ht0, -⟩ := rightLogDeriv_transversal (G := G) C
  have hf : DifferentiableAt ℝ (fun c => chartAd 𝓘(ℝ, E) (transversal E (G := G) C c)) 0 :=
    (contDiffAt_chartAd 𝓘(ℝ, E) hts.self_of_nhds).differentiableAt (by simp)
  obtain ⟨LT, hLT, hbound⟩ := hf.hasFDerivAt.isBigO_sub.exists_pos
  obtain ⟨r₀, hr₀, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hts.and hbound.bound)
  refine ⟨LT, hLT, r₀, hr₀, fun c hc => (hball hc).1.continuousAt.continuousWithinAt,
    fun c hc => ?_⟩
  have := (hball (mem_closedBall_zero_iff.2 hc)).2
  simpa [mem_adjointBall, ht0] using this

variable [ConnectedSpace G] {X : Type*} [TopologicalSpace X]

/-- If two compact slices of tuples are conjugate only by central elements, nearby points of the
thickened slices are conjugate only by elements with small adjoint action. -/
theorem eventually_forall_conjTuple_eq {J : Type*} {K K' : Set X}
    (hK : IsCompact K) (hK' : IsCompact K')
    {y y' : X × C → (J → G)} {δ : ℝ} (hδ : 0 < δ) (hy : ContinuousOn y (K ×ˢ closedBall 0 δ))
    (hy' : ContinuousOn y' (K' ×ˢ closedBall 0 δ)) {P : Prop}
    (hfree : ∀ q ∈ K, ∀ q' ∈ K', ∀ k : G, conjTuple k (y (q, 0)) = y' (q', 0) →
      P ∧ k ∈ Subgroup.center G) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w : C × C in 𝓝 0, ∀ p ∈ (univ : Set G) ×ˢ (K ×ˢ K'),
      p.2.1 ∈ K → p.2.2 ∈ K' → ‖w.1‖ ≤ δ → ‖w.2‖ ≤ δ →
        conjTuple p.1 (y (p.2.1, w.1)) = y' (p.2.2, w.2) → P ∧ p.1 ∈ adjointBall E r := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  refine (isCompact_univ.prod (hK.prod hK')).eventually_forall_of_forall_eventually fun p hp => ?_
  by_cases he : conjTuple p.1 (y (p.2.1, 0)) = y' (p.2.2, 0)
  · obtain ⟨hP, hc⟩ := hfree _ hp.2.1 _ hp.2.2 _ he
    have hn : Continuous fun z : (C × C) × G × X × X =>
        ‖chartAd 𝓘(ℝ, E) z.2.1 - ContinuousLinearMap.id ℝ E‖ :=
      (((continuous_chartAd (E := E) (G := G)).comp
        (continuous_fst.comp continuous_snd)).sub continuous_const).norm
    have h0 : ‖chartAd 𝓘(ℝ, E) p.1 - ContinuousLinearMap.id ℝ E‖ < r := by
      rwa [(mem_center_iff_chartAd_eq_id p.1).1 hc, sub_self, norm_zero]
    exact ((hn.tendsto (0, p)).eventually (eventually_lt_nhds h0)).mono
      fun z hz _ _ _ _ _ => ⟨hP, hz.le⟩
  · let D : Set ((C × C) × G × X × X) :=
      {z | z.2.2.1 ∈ K ∧ z.2.2.2 ∈ K' ∧ ‖z.1.1‖ ≤ δ ∧ ‖z.1.2‖ ≤ δ}
    have h1 : ContinuousOn (fun z : (C × C) × G × X × X => y (z.2.2.1, z.1.1)) D :=
      hy.comp (by fun_prop) fun z hz => ⟨hz.1, mem_closedBall_zero_iff.2 hz.2.2.1⟩
    have h2 : ContinuousOn (fun z : (C × C) × G × X × X => y' (z.2.2.2, z.1.2)) D :=
      hy'.comp (by fun_prop) fun z hz => ⟨hz.2.1, mem_closedBall_zero_iff.2 hz.2.2.2⟩
    have hc : ContinuousOn (fun z : (C × C) × G × X × X =>
        (conjTuple z.2.1 (y (z.2.2.1, z.1.1)), y' (z.2.2.2, z.1.2))) D :=
      (continuous_conjTuple.comp_continuousOn
        ((continuous_fst.comp continuous_snd).continuousOn.prodMk h1)).prodMk h2
    obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hc _ isClosed_diagonal.isOpen_compl
    have hpD : ((0 : C × C), p) ∈ D :=
      ⟨hp.2.1, hp.2.2, by simpa using hδ.le, by simpa using hδ.le⟩
    have hpO : ((0 : C × C), p) ∈ O := (hOeq.subset ⟨he, hpD⟩).1
    filter_upwards [hO.mem_nhds hpO] with z hz h1 h2 h3 h4 h5
    exact absurd h5 (hOeq.superset ⟨hz, h1, h2, h3, h4⟩).1

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- The slice `K`, thickened by `y` over the ball of radius `ε` and conjugated by the transversal
over the ball of radius `r`. -/
def thickening {X : Type*} (C : Submodule ℝ E) (y : X × C → (Fin g ⊕ Fin g → G)) (K : Set X)
    (r ε : ℝ) : Set (Fin g ⊕ Fin g → G) :=
  (fun p : C × (X × C) => conjTuple (transversal E C p.1) (y p.2)) ''
    (closedBall 0 r ×ˢ (K ×ˢ closedBall 0 ε))

/-- All conjugates of the slice `K` thickened by `y` over the ball of radius `ε`. -/
def saturation {X : Type*} (y : X × C → (Fin g ⊕ Fin g → G)) (K : Set X) (ε : ℝ) :
    Set (Fin g ⊕ Fin g → G) :=
  (fun p : G × (X × C) => conjTuple p.1 (y p.2)) '' (univ ×ˢ (K ×ˢ closedBall 0 ε))

omit [T2Space G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The saturation of a compact slice is compact. -/
theorem isCompact_saturation {X : Type*} [TopologicalSpace X] {y : X × C → (Fin g ⊕ Fin g → G)}
    {K : Set X} {ε : ℝ} (hK : IsCompact K) (hy : ContinuousOn y (K ×ˢ closedBall 0 ε)) :
    IsCompact (saturation y K ε) :=
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  (isCompact_univ.prod (hK.prod (isCompact_closedBall _ _))).image_of_continuousOn
    (continuous_conjTuple.comp_continuousOn (continuous_fst.continuousOn.prodMk
      (hy.comp continuous_snd.continuousOn fun _ hp => hp.2)))

omit [ConnectedSpace G] in
/-- If a thickened slice returns to itself only by elements with adjoint action within `r` of the
identity, its measure is at most the measure of a ball of the adjoint action times the measure of
its saturation. -/
theorem measure_thickening_le {X : Type*} [TopologicalSpace X]
    {y : X × C → (Fin g ⊕ Fin g → G)} {K : Set X} {r ε M LT : ℝ} (hK : IsCompact K)
    (hy : ContinuousOn y (K ×ˢ closedBall 0 ε))
    (hTc : ContinuousOn (transversal E (G := G) C) (closedBall 0 r))
    (hT : ∀ c : C, ‖c‖ ≤ r → transversal E C c ∈ (adjointBall E (LT * r) : Set G))
    (hM : ∀ k : G, ‖chartAd 𝓘(ℝ, E) k‖ ≤ M)
    (hmove : ∀ q ∈ K, ∀ q' ∈ K, ∀ w w' : C, ‖w‖ ≤ ε → ‖w'‖ ≤ ε → ∀ h : G,
      conjTuple h (y (q, w)) = y (q', w') → h ∈ adjointBall E r) :
    Measure.pi (fun _ : Fin g ⊕ Fin g => μ) (thickening C y K r ε) ≤
      μ (adjointBall E (M * (M * (M * (LT * r)) + r) + LT * r)) *
        Measure.pi (fun _ : Fin g ⊕ Fin g => μ) (saturation y K ε) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  have hcl : IsClosed (thickening C y K r ε) :=
    (((isCompact_closedBall (0 : C) r).prod
      (hK.prod (isCompact_closedBall _ _))).image_of_continuousOn
      (continuous_conjTuple.comp_continuousOn ((hTc.comp continuous_fst.continuousOn
        fun p hp => hp.1).prodMk (hy.comp continuous_snd.continuousOn
          fun p hp => hp.2)))).isClosed
  refine measure_le_mul_of_forall_measure_le μ hcl
    (isCompact_saturation hK hy).isClosed.measurableSet
    ?_ ?_ fun x => ?_
  · rintro _ ⟨⟨c, q⟩, ⟨-, hq⟩, rfl⟩
    exact ⟨(transversal E C c, q), ⟨mem_univ _, hq⟩, rfl⟩
  · rintro k _ ⟨⟨k', q⟩, ⟨-, hq⟩, rfl⟩
    exact ⟨(k * k', q), ⟨mem_univ _, hq⟩, conjTuple_mul _ _ _⟩
  rcases Set.eq_empty_or_nonempty {k | conjTuple k x ∈ thickening C y K r ε} with
    h | ⟨k₀, ⟨c₀, q₀, w₀⟩, ⟨hc₀, hq₀, hw₀⟩, h₀⟩
  · rw [h, measure_empty]
    exact zero_le
  refine le_trans (measure_mono (t := (fun k => k * k₀⁻¹) ⁻¹'
    adjointBall E (M * (M * (M * (LT * r)) + r) + LT * r)) ?_)
    (measure_preimage_mul_right μ k₀⁻¹ _).le
  rintro k ⟨⟨c, q, w⟩, ⟨hc, hq, hw⟩, hk⟩
  simp only at h₀ hk
  rw [mem_closedBall_zero_iff] at hc hc₀ hw hw₀
  have hh := hmove q₀ hq₀ q hq w₀ w hw₀ hw
    ((transversal E C c)⁻¹ * (k * k₀⁻¹) * transversal E C c₀) (by
      rw [conjTuple_mul, h₀, ← conjTuple_mul, mul_assoc, inv_mul_cancel_right, conjTuple_mul,
        ← hk, ← conjTuple_mul, inv_mul_cancel, conjTuple_one])
  have h1 := mul_mem_adjointBall (hM _) (hT c hc)
    (mul_mem_adjointBall (hM _) hh (inv_mem_adjointBall (hM _) (hT c₀ hc₀)))
  simpa [mul_assoc] using h1

omit [ConnectedSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
/-- Disjoint saturations on which the relator stays within `L ε` of the centre have total measure
at most the probability that the relator is within `M * L * M * ε` of the centre. -/
theorem sum_measure_saturation_le {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    {y : ι → X × C → (Fin g ⊕ Fin g → G)} {K : ι → Set X} {ε M L : ℝ}
    (hK : ∀ i, IsCompact (K i)) (hy : ∀ i, ContinuousOn (y i) (K i ×ˢ closedBall 0 ε))
    (hM : ∀ k : G, ‖chartAd 𝓘(ℝ, E) k‖ ≤ M)
    (hR : ∀ i, ∀ q ∈ K i, ∀ w : C, ‖w‖ ≤ ε →
      FreeGroup.lift (y i (q, w)) (freeRelator g) ∈ adjointBall E (L * ε))
    (hmove : ∀ i j, ∀ q ∈ K i, ∀ q' ∈ K j, ∀ w w' : C, ‖w‖ ≤ ε → ‖w'‖ ≤ ε → ∀ h : G,
      conjTuple h (y i (q, w)) = y j (q', w') → i = j) :
    ∑ i, Measure.pi (fun _ : Fin g ⊕ Fin g => μ) (saturation (y i) (K i) ε) ≤
      Measure.pi (fun _ : Fin g ⊕ Fin g => μ)
        {x | FreeGroup.lift x (freeRelator g) ∈ adjointBall E (M * (L * ε) * M)} := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  rw [← tsum_fintype (L := SummationFilter.unconditional ι),
    ← measure_iUnion ?_ fun i => (isCompact_saturation (hK i) (hy i)).isClosed.measurableSet]
  · refine measure_mono (iUnion_subset fun i => ?_)
    rintro _ ⟨⟨h, q, w⟩, ⟨-, hq, hw⟩, rfl⟩
    show FreeGroup.lift (conjTuple h _) _ ∈ adjointBall E _
    rw [lift_conjTuple]
    exact conj_mem_adjointBall h hM (hR i q hq w (mem_closedBall_zero_iff.1 hw))
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨h, q, w⟩, ⟨-, hq, hw⟩, rfl⟩ ⟨⟨h', q', w'⟩, ⟨-, hq', hw'⟩, he⟩
    refine hij (hmove i j q hq q' hq' w w' (mem_closedBall_zero_iff.1 hw)
      (mem_closedBall_zero_iff.1 hw') (h'⁻¹ * h) ?_)
    simp only at he
    rw [conjTuple_mul, ← he, ← conjTuple_mul, inv_mul_cancel, conjTuple_one]

/-- **The measure of thickened slices.** The total measure of thickened slices of points that are
pairwise not conjugate, with central stabilisers, is at most a multiple of `r ^ k * ε ^ k`. -/
theorem exists_sum_measure_thickening_le (hC : Disjoint (centerSubmodule 𝓘(ℝ, E) G) C)
    (hg : 2 ≤ g) {L : ℝ} (hL : 0 < L) :
    ∃ A : ℝ≥0, ∀ {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X] (K : ι → Set X)
      (y : ι → X × C → (Fin g ⊕ Fin g → G)) (δ : ℝ), 0 < δ → (∀ i, IsCompact (K i)) →
      (∀ i, ContinuousOn (y i) (K i ×ˢ closedBall 0 δ)) →
      (∀ i, ∀ q ∈ K i, ∀ w : C, ‖w‖ ≤ δ →
        FreeGroup.lift (y i (q, w)) (freeRelator g) ∈ adjointBall E (L * ‖w‖)) →
      (∀ i j, ∀ q ∈ K i, ∀ q' ∈ K j, ∀ k : G, conjTuple k (y i (q, 0)) = y j (q', 0) →
        i = j ∧ k ∈ Subgroup.center G) →
      ∃ r₁ > 0, ∀ r, 0 < r → r ≤ r₁ → ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ →
        ∑ i, Measure.pi (fun _ : Fin g ⊕ Fin g => μ) (thickening C (y i) (K i) r ε) ≤
          A * ENNReal.ofReal (r ^ Module.finrank ℝ C * ε ^ Module.finrank ℝ C) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨M, hM1, hM⟩ := exists_norm_chartAd_le (E := E) (G := G)
  obtain ⟨Kb, hKb⟩ := exists_measure_adjointBall_le (G := G) μ hC
  obtain ⟨Kr, hKr⟩ := exists_measure_lift_freeRelator_preimage_le (G := G) E μ hg
  obtain ⟨LT, hLT, r₀, hr₀, hTc, hTb⟩ :=
    exists_transversal_mem_adjointBall (G := G) (C := C)
  set k := Module.finrank ℝ C
  set L₂ := M * (M * (M * LT) + 1) + LT with hL₂
  have hL₂0 : 0 < L₂ := by positivity
  set L₁ := M * L * M with hL₁
  have hL₁0 : 0 < L₁ := by positivity
  refine ⟨Kb * (L₂ ^ k).toNNReal * (Kr * (Kb * (L₁ ^ k).toNNReal)), ?_⟩
  intro ι _ X _ K y δ hδ hK hy hR hfree
  refine ⟨r₀, hr₀, fun r hr hr1 => ?_⟩
  -- separation of the orbits of nearby points
  have hsep := fun i j => eventually_forall_conjTuple_eq (hK i) (hK j) hδ (hy i) (hy j)
    (hfree i j) hr
  obtain ⟨ε₀, hε₀, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (eventually_all.2 fun i => eventually_all.2 fun j => hsep i j)
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, fun ε hε hε1 => ?_⟩
  have hεδ : ε ≤ δ := hε1.trans (min_le_right _ _)
  have hsub : ∀ i, ContinuousOn (y i) (K i ×ˢ closedBall 0 ε) := fun i =>
    (hy i).mono (Set.prod_mono le_rfl (closedBall_subset_closedBall hεδ))
  have hmove : ∀ i j, ∀ q ∈ K i, ∀ q' ∈ K j, ∀ w w' : C, ‖w‖ ≤ ε → ‖w'‖ ≤ ε → ∀ h : G,
      conjTuple h (y i (q, w)) = y j (q', w') → i = j ∧ h ∈ adjointBall E r :=
    fun i j q hq q' hq' w w' hw hw' h he => by
      refine hball (a := (w, w')) ?_ i j (h, q, q') ⟨mem_univ _, hq, hq'⟩ hq hq' (hw.trans hεδ)
        (hw'.trans hεδ) he
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (hw.trans (hε1.trans (min_le_left _ _)))
        (hw'.trans (hε1.trans (min_le_left _ _)))
  have hT : ∀ c : C, ‖c‖ ≤ r → transversal E C c ∈ (adjointBall E (LT * r) : Set G) :=
    fun c hc => adjointBall_mono (mul_le_mul_of_nonneg_left hc hLT.le) (hTb c (hc.trans hr1))
  have hone : ∀ i, Measure.pi (fun _ : Fin g ⊕ Fin g => μ) (thickening C (y i) (K i) r ε) ≤
      Kb * ENNReal.ofReal ((L₂ * r) ^ k) *
        Measure.pi (fun _ : Fin g ⊕ Fin g => μ) (saturation (y i) (K i) ε) := fun i => by
    refine (measure_thickening_le μ (hK i) (hsub i)
      (hTc.mono (closedBall_subset_closedBall hr1)) hT hM fun q hq q' hq' w w' hw hw' h he =>
        (hmove i i q hq q' hq' w w' hw hw' h he).2).trans (mul_le_mul' ?_ le_rfl)
    rw [show M * (M * (M * (LT * r)) + r) + LT * r = L₂ * r by rw [hL₂]; ring]
    exact hKb _ (by positivity)
  have htotal : ∑ i, Measure.pi (fun _ : Fin g ⊕ Fin g => μ) (saturation (y i) (K i) ε) ≤
      Kr * (Kb * ENNReal.ofReal ((L₁ * ε) ^ k)) := by
    refine (sum_measure_saturation_le μ hK hsub hM (L := L) (fun i q hq w hw =>
      adjointBall_mono (mul_le_mul_of_nonneg_left hw hL.le) (hR i q hq w (hw.trans hεδ)))
      fun i j q hq q' hq' w w' hw hw' h he => (hmove i j q hq q' hq' w w' hw hw' h he).1).trans ?_
    rw [show M * (L * ε) * M = L₁ * ε by rw [hL₁]; ring]
    exact (hKr _ (isClosed_adjointBall _).measurableSet fun z hz x hx =>
      mul_mem_adjointBall_of_mem_center hz hx).trans (mul_le_mul' le_rfl (hKb _ (by positivity)))
  refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul' le_rfl htotal).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, ENNReal.ofReal_mul (p := L₂ ^ k) (by positivity),
    ENNReal.ofReal_mul (p := L₁ ^ k) (by positivity),
    ENNReal.ofReal_mul (p := r ^ k) (by positivity)]
  push_cast
  rw [show ((L₂ ^ k).toNNReal : ℝ≥0∞) = ENNReal.ofReal (L₂ ^ k) from rfl,
    show ((L₁ ^ k).toNNReal : ℝ≥0∞) = ENNReal.ofReal (L₁ ^ k) from rfl]
  ring

end Goldman

end
