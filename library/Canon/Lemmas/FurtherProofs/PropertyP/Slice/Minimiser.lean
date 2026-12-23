/-
The form of least norm among the transforms of a connection by weak gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedSpaces
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakGauge

/-!
# The nearest transform

Let `b` range over the square integrable forms for which `A + b` is the transform of `A₀` by a weak
gauge transformation.  Among those with norm at most `δ` in `L⁴` there is one with least norm in
`L²`.

## Main definition

* `FurtherProofs.PropertyP.IsWeakTransform he q A₀ A b u`: the transform of `A₀` by `u` is
  `A + b`.

## Main result

* `FurtherProofs.PropertyP.exists_isWeakTransform_le`: the form of least norm.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The norms of a sequence which converges in the mean bound those of the limit, also with other
exponents. -/
theorem eLpNorm_le_of_convergesInMean {X V : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] {p r : ℝ≥0∞} (hp : p ≠ 0) {F : ℕ → X → V} {f : X → V}
    (hF : ConvergesInMean p ν F f) {C : ℝ≥0∞} (hC : ∀ᶠ n in atTop, eLpNorm (F n) r ν ≤ C) :
    eLpNorm f r ν ≤ C :=
  eLpNorm_le_of_tendstoInMeasure hC
    (tendstoInMeasure_of_tendsto_eLpNorm hp (fun n => (hF.1 n).1) hF.2.1.1 hF.2.2)
    fun n => (hF.1 n).1

/-- Convex combinations of functions have at most the norm of the functions. -/
theorem IsTailWeight.eLpNorm_sum_le {X V : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {w : ℕ →₀ ℝ} (hw : IsTailWeight n w)
    {p C : ℝ≥0∞} (hp : 1 ≤ p) {b : ℕ → X → V} (hb : ∀ k, AEStronglyMeasurable (b k) ν)
    (hC : ∀ k, n ≤ k → eLpNorm (b k) p ν ≤ C) :
    eLpNorm (fun x => w.sum fun k a => a • b k x) p ν ≤ C := by
  have h : (fun x => w.sum fun k a => a • b k x) = ∑ k ∈ w.support, w k • b k := funext fun x => by
    rw [Finset.sum_apply]
    rfl
  rw [h]
  refine (MeasureTheory.eLpNorm_sum_le (fun k _ => (hb k).const_smul _) hp).trans ?_
  simp only [eLpNorm_const_smul]
  exact hw.sum_mul_le hC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A₀ A : Fin 4 → M → ℍ[ℝ]}

/-- The weak gauge transformation `u` carries `A₀` to the sum of `A` and the square integrable
twisted form `b`. -/
structure IsWeakTransform (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ])
    (A₀ A : Fin 4 → M → ℍ[ℝ]) (b : M → FormSpace) (u : M → ℍ[ℝ]) : Prop where
  memLp : MemLp b 2 (frameVolume e)
  isCarried : IsCarried (twistForm q) imaginaryForms b
  isWeakGauge : IsWeakGauge he q A₀ (fun i x => A i x + b x i) u

variable [T2Space M] [SigmaCompactSpace M]

/-- The trivial gauge transformation. -/
theorem isWeakTransform_one (he : IsLocalFrameOn I E ∞ e univ) {b : M → FormSpace}
    (hb : MemLp b 2 (frameVolume e)) (hbc : IsCarried (twistForm q) imaginaryForms b) :
    IsWeakTransform he q (fun i x => A i x + b x i) A b 1 where
  memLp := hb
  isCarried := hbc
  isWeakGauge := by
    have := isLocallyFiniteMeasure_frameVolume he
    have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
    have h : (fun i x => (1 : M → ℍ[ℝ]) x * (A i x + b x i) - (A i x + b x i) * (1 : M → ℍ[ℝ]) x) =
        fun i => frameDeriv e i fun _ : M => (1 : ℍ[ℝ]) := by
      funext i x
      simp [frameDeriv_fun_const]
    refine ⟨fun _ => norm_one, fun g x => by simp, ?_⟩
    rw [h]
    refine ⟨fun K hK => ?_, fun i K hK => ?_, fun i =>
      isWeakFrameDeriv_frameDeriv he i contMDiff_const⟩
    · have : IsFiniteMeasure ((frameVolume e).restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact memLp_const 1
    · exact (MemLp.zero : MemLp (0 : M → ℍ[ℝ]) 2 _).ae_eq
        (ae_of_all _ fun x => (frameDeriv_fun_const e i 1 x).symm)

/-- **The nearest transform**: there is a transform with least norm in `L²` among those with a bound
of the norm in `L⁴`. -/
theorem exists_isWeakTransform_le (ht : IsTwist e q)
    (hA₀ : ∀ i (K : Set M), IsCompact K → MemLp (A₀ i) 2 ((frameVolume e).restrict K))
    (hA : ∀ i (K : Set M), IsCompact K → MemLp (A i) 2 ((frameVolume e).restrict K)) {δ : ℝ≥0∞}
    {b₀ : M → FormSpace} {u₀ : M → ℍ[ℝ]} (h₀ : IsWeakTransform he q A₀ A b₀ u₀)
    (hδ : eLpNorm b₀ 4 (frameVolume e) ≤ δ) :
    ∃ b u, IsWeakTransform he q A₀ A b u ∧ eLpNorm b 4 (frameVolume e) ≤ δ ∧
      ∀ b' u', IsWeakTransform he q A₀ A b' u' → eLpNorm b' 4 (frameVolume e) ≤ δ →
        eLpNorm b 2 (frameVolume e) ≤ eLpNorm b' 2 (frameVolume e) := by
  set μ := frameVolume e
  set S : Set ℝ≥0∞ := {r | ∃ b u, IsWeakTransform he q A₀ A b u ∧ eLpNorm b 4 μ ≤ δ ∧
    eLpNorm b 2 μ = r}
  obtain ⟨r, hr, hlim, hrS⟩ := exists_seq_tendsto_sInf (S := S) ⟨_, b₀, u₀, h₀, hδ, rfl⟩
    (OrderBot.bddBelow S)
  choose b u hbu hb4 hbr using hrS
  obtain ⟨φ, w, p, v, hφ, hw, hp, -, hv⟩ := exists_weakGauge_limit ht.ne_zero hA₀ hA
    (fun n => (hbu n).memLp) (R := (eLpNorm (b 0) 2 μ).toNNReal) (fun n => by
      rw [ENNReal.coe_toNNReal (hbu 0).memLp.eLpNorm_ne_top, hbr, hbr]
      exact hr (Nat.zero_le n)) fun n => (hbu n).isWeakGauge
  -- a twisted representative of the limit
  have hp2 := hp.2.1
  obtain ⟨p', hpp', hp'⟩ : hp2.toLp p ∈ twistedLp (twistForm q) imaginaryForms 2 μ := by
    refine (isClosed_twistedLp imaginaryForms.closed_of_finiteDimensional).mem_of_tendsto
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hp.1 _ hp2).2 hp.2.2)
      (Eventually.of_forall fun n => ?_)
    refine ⟨_, (hp.1 n).coeFn_toLp, fun x => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ ((hbu (φ k)).isCarried.mem x), fun g x => ?_⟩
    simp only [Finsupp.sum, map_sum, map_smul, (hbu (φ _)).isCarried.smul]
  have hpp : p =ᵐ[μ] p' := hp2.coeFn_toLp.symm.trans hpp'
  have hle : ∀ {r C : ℝ≥0∞} (N : ℕ), 1 ≤ r → (∀ k, N ≤ k → eLpNorm (b (φ k)) r μ ≤ C) →
      eLpNorm p' r μ ≤ C := fun {r C} N h1 hC => by
    rw [← eLpNorm_congr_ae hpp]
    refine eLpNorm_le_of_convergesInMean two_ne_zero hp ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hw n).eLpNorm_sum_le h1 (fun k => (hbu (φ k)).memLp.1) fun k hk => hC k (hn.trans hk)
  refine ⟨p', v, ⟨hp2.ae_eq hpp, hp', hv p' hpp⟩, hle 0 (by norm_num) fun k _ => hb4 _,
    fun b' u' h' hδ' => ?_⟩
  refine le_trans (ge_of_tendsto' hlim fun N => ?_) (sInf_le ⟨b', u', h', hδ', rfl⟩)
  refine hle N one_le_two fun k hk => ?_
  rw [hbr]
  exact hr (hk.trans (hφ.id_le k))

end FurtherProofs.PropertyP
