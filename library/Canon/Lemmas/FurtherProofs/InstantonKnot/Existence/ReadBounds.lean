/-
Uniform bounds for one-forms read in a frame of the lift.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.BundleFrame

/-!
# Bounds for one-forms in a frame of the lift

The frame of the lift is given off a curve, but the size of a one-form read in it is that of the
form in the charts of the closed manifold.  So it is bounded by the sizes on finitely many compact
pieces of charts.

## Main results

* `FurtherProofs.InstantonKnot.exists_frame_pieces`: finitely many compact pieces on which a frame
  of the manifold is bounded.
* `FurtherProofs.InstantonKnot.exists_norm_read_le`: the bound.
* `FurtherProofs.InstantonKnot.exists_norm_read_le_of_gram`: the bound by the metric.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open InstantonFloer.Closed (OrientedFrame Form)
open FarTopology.Excision.ParallelFrame FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

open LiftFrame (components)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

variable (A) in
/-- Finitely many compact pieces of charts cover a closed manifold, and on them the components of a
frame are bounded. -/
theorem exists_frame_pieces [CompactSpace M] : ∃ (T : Set (A.Index × Set (Coord 3))) (C : ℝ),
    T.Finite ∧ (∀ q ∈ T, IsCompact q.2 ∧ q.2 ⊆ A.domain q.1) ∧ ∀ m, ∃ q ∈ T, ∃ x ∈ q.2,
      A.chart q.1 x = m ∧ ∀ a, ‖components A q.1 x (e.toFun a (A.chart q.1 x))‖ ≤ C := by
  suffices h : ∃ (T : Set (A.Index × Set (Coord 3))) (C : ℝ), T.Finite ∧
      (∀ q ∈ T, IsCompact q.2 ∧ q.2 ⊆ A.domain q.1) ∧ ∀ m ∈ (univ : Set M), ∃ q ∈ T, ∃ x ∈ q.2,
        A.chart q.1 x = m ∧ ∀ a, ‖components A q.1 x (e.toFun a (A.chart q.1 x))‖ ≤ C by
    simpa using h
  refine isCompact_univ.induction_on (p := fun s => ∃ (T : Set (A.Index × Set (Coord 3))) (C : ℝ),
    T.Finite ∧ (∀ q ∈ T, IsCompact q.2 ∧ q.2 ⊆ A.domain q.1) ∧ ∀ m ∈ s, ∃ q ∈ T, ∃ x ∈ q.2,
      A.chart q.1 x = m ∧ ∀ a, ‖components A q.1 x (e.toFun a (A.chart q.1 x))‖ ≤ C)
    ⟨∅, 0, finite_empty, by simp, by simp⟩ ?_ ?_ fun m _ => ?_
  · rintro s t hst ⟨T, C, hT, hTc, h⟩
    exact ⟨T, C, hT, hTc, fun m hm => h m (hst hm)⟩
  · rintro s t ⟨T, C, hT, hTc, h⟩ ⟨T', C', hT', hTc', h'⟩
    refine ⟨T ∪ T', max C C', hT.union hT', fun q hq => hq.elim (hTc q) (hTc' q), ?_⟩
    rintro m (hm | hm)
    · obtain ⟨q, hq, x, hx, hxm, hxC⟩ := h m hm
      exact ⟨q, Or.inl hq, x, hx, hxm, fun a => (hxC a).trans (le_max_left _ _)⟩
    · obtain ⟨q, hq, x, hx, hxm, hxC⟩ := h' m hm
      exact ⟨q, Or.inr hq, x, hx, hxm, fun a => (hxC a).trans (le_max_right _ _)⟩
  · obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
    obtain ⟨V, τ, hVo, hxV, hVreg, ho, hτ, hτs⟩ := exists_chartInverse A (isRegularPoint_of_mem hx)
    obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset hVo hxV
    have hKd : K ⊆ A.domain i := fun r hr => (hVreg (hKV hr)).1
    let F : Fin 3 → M → Coord 3 := fun a m => mfderiv (𝓡 3) 𝓘(ℝ, Coord 3) τ m (e.toFun a m)
    have hF : ∀ a, ContinuousAt (F a) (A.chart i x) := fun a =>
      (Manifold.contMDiffAt_mfderiv_section ho ⟨x, hxV, rfl⟩ hτs
        (Manifold.contMDiff_totalSpace_of_isLocalFrameOn e.isFrame a _)).continuousAt
    refine ⟨A.chart i '' interior K ∩ {m | ∀ a, ‖F a m‖ ≤ ∑ a, ‖F a (A.chart i x)‖ + 1},
      mem_nhdsWithin_of_mem_nhds (inter_mem ?_ ?_), {(i, K)}, ∑ a, ‖F a (A.chart i x)‖ + 1,
      finite_singleton _, by simpa using ⟨hK, hKd⟩, ?_⟩
    · exact (A.isOpen_image i _ isOpen_interior (interior_subset.trans hKd)).mem_nhds
        ⟨x, hxK, rfl⟩
    · refine eventually_all.2 fun a => ((hF a).norm.eventually (gt_mem_nhds (lt_add_of_le_of_pos
        (Finset.single_le_sum (f := fun a => ‖F a (A.chart i x)‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ a)) one_pos))).mono fun m hm => hm.le
    · rintro m ⟨⟨r, hr, rfl⟩, hm⟩
      refine ⟨_, rfl, r, interior_subset hr, rfl, fun a => ?_⟩
      rw [components_eq_mfderiv hVo hVreg ho hτ hτs (hKV (interior_subset hr))]
      exact hm a

section Read

variable {P : BifoldBundle A} {U : Opens M} {L : SpinLift P U} (σ : LiftFrame L)

/-- The size of a one-form read in a frame of the lift is its size in any chart. -/
theorem norm_read_le {b : FrameOneForm A} (hb : P.IsOneForm b) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (hU : A.chart i x ∈ U) (a : Fin 3) :
    ‖σ.read e b a ⟨A.chart i x, hU⟩‖ ≤ ‖spinCLM‖ *
      ‖∑ μ, components A i x (e.toFun a (A.chart i x)) μ • b i x μ‖ := by
  obtain ⟨q, hq⟩ := σ.exists_lifts_turn hx
  set r := σ.read e b a ⟨A.chart i x, hU⟩
  have hr : r.re = 0 := (isConnection_read e σ hb a).2 _
  have h1 := σ.turn_mul_skewOf_read e hb hx hU a
  rw [← skewOf_conj hq] at h1
  have h2 : skewOf (q * r * star q) =
      ∑ μ, components A i x (e.toFun a (A.chart i x)) μ • b i x μ := by
    rw [← mul_one (skewOf _), ← (lifts_star hq).2, ← mul_assoc, h1, mul_assoc, (lifts_star hq).2,
      mul_one]
  have hre : (q * r * star q).re = 0 := by
    rw [← imQuaternion_vecPart hr]
    exact re_conj _ _
  have h3 : spinValue (skewOf (q * r * star q)) = q * r * star q := by
    rw [spinValue_skewOf, imQuaternion_vecPart hre]
  have h4 : ‖q * r * star q‖ = ‖r‖ := by simp [hq.1]
  rw [← h4, ← h3, ← h2]
  exact spinCLM.le_opNorm _

/-- **The size of a one-form read in a frame of the lift** is bounded by its sizes on finitely many
compact pieces of charts. -/
theorem exists_norm_read_le [CompactSpace M] : ∃ (T : Set (A.Index × Set (Coord 3))) (K : ℝ),
    T.Finite ∧ (∀ q ∈ T, IsCompact q.2 ∧ q.2 ⊆ A.domain q.1) ∧ 0 ≤ K ∧ ∀ b, P.IsOneForm b → ∀ R : ℝ,
      (∀ q ∈ T, ∀ x ∈ q.2, ∀ μ, ‖b q.1 x μ‖ ≤ R) → ∀ a u, ‖σ.read e b a u‖ ≤ K * R := by
  obtain ⟨T, C, hT, hTc, h⟩ := exists_frame_pieces A e
  refine ⟨T, ‖spinCLM‖ * (3 * |C|), hT, hTc, by positivity, fun b hb R hR a u => ?_⟩
  obtain ⟨⟨i, K⟩, hq, x, hx, hxu, hxC⟩ := h u
  have hU : A.chart i x ∈ U := hxu ▸ u.2
  obtain rfl : (⟨A.chart i x, hU⟩ : U) = u := Subtype.ext hxu
  refine (norm_read_le e σ hb ((hTc _ hq).2 hx) hU a).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  refine (Finset.sum_le_card_nsmul _ _ (|C| * R) fun μ _ => ?_).trans (le_of_eq ?_)
  · rw [norm_smul]
    exact mul_le_mul (((PiLp.norm_apply_le _ μ).trans (hxC a)).trans (le_abs_self C))
      (hR _ hq x hx μ) (norm_nonneg _) (abs_nonneg C)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, Nat.cast_ofNat]

/-- **The size of a one-form read in a frame of the lift** is bounded by its size in the metric. -/
theorem exists_norm_read_le_of_gram [CompactSpace M] (g : BifoldMetric A) :
    ∃ K : ℝ, 0 < K ∧ ∀ b, P.IsOneForm b → ∀ ε : ℝ, 0 ≤ ε → (∀ i, ∀ x ∈ A.domain i,
      ∀ c : EuclideanSpace ℝ (Fin 3), ∑ μ, ∑ ν, g.gram i x μ ν * c μ * c ν ≤ 1 →
        ‖∑ μ, c μ • b i x μ‖ ≤ ε) → ∀ a u, ‖σ.read e b a u‖ ≤ K * ε := by
  obtain ⟨T, K, hT, hTc, hK0, hK⟩ := exists_norm_read_le e σ
  have hG : ∀ q ∈ T, ∃ G : ℝ, ∀ x ∈ q.2, ∀ μ, |g.gram q.1 x μ μ| ≤ G := fun q hq => by
    have h : ∀ μ, ∃ G, ∀ x ∈ q.2, ‖g.gram q.1 x μ μ‖ ≤ G := fun μ =>
      (hTc q hq).1.exists_bound_of_continuousOn
        (((g.contDiffOn_gram q.1 μ μ).continuousOn).mono (hTc q hq).2)
    choose G hG using h
    exact ⟨∑ μ, |G μ|, fun x hx μ => (hG μ x hx).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun μ => |G μ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)))⟩
  choose! G hG using hG
  obtain ⟨G₀, hG₀⟩ := (hT.image G).bddAbove
  set s := √(max G₀ 1)
  have hs : 0 < s := Real.sqrt_pos.2 (one_pos.trans_le (le_max_right _ _))
  have hs2 : s ^ 2 = max G₀ 1 := Real.sq_sqrt (zero_le_one.trans (le_max_right _ _))
  refine ⟨K * s + 1, by positivity, fun b hb ε hε hbε a u => ?_⟩
  refine (hK b hb (s * ε) (fun q hq x hx μ => ?_) a u).trans ?_
  · have h1 := hbε q.1 x ((hTc q hq).2 hx) (EuclideanSpace.single μ s⁻¹) (by
      simp only [PiLp.single_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [mul_assoc, ← mul_inv, ← sq, hs2, ← div_eq_mul_inv,
        div_le_one (one_pos.trans_le (le_max_right _ _))]
      exact (le_abs_self _).trans ((hG q hq x hx μ).trans
        ((hG₀ ⟨q, hq, rfl⟩).trans (le_max_left _ _))))
    simp only [PiLp.single_apply, ite_smul, zero_smul_end3, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs] at h1
    rwa [inv_mul_le_iff₀ hs] at h1
  · nlinarith

end Read

end FurtherProofs.InstantonKnot

end
