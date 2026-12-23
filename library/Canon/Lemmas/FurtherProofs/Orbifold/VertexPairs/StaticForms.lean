/-
Decaying one-forms on the static part of a four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TameTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderPrimitive
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticPart

/-!
# Decaying one-forms on a static part

A part of a four-orbifold with cylindrical ends is the product of the line and an open part of a
closed three-orbifold.  A one-form which decays exponentially on the ends is cut off to a one-form
on the cylinder over the three-orbifold.  It decays exponentially in both directions.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.integral_sum_inner_eq_zero`: the
  pairing of the term of the equation and the curvature in the direction of the line.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.exists_covForm_eq`: one-forms which
  are closed in this direction are exact.
-/

open scoped Manifold ContDiff NNReal Quaternion RealInnerProductSpace Topology
open Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (norm_tailForm_le timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- Sections along a line which tend to zero and have the same covariant derivative agree. -/
private theorem eq_of_hasDerivAt_lie {b c f g : ℝ → ℍ[ℝ]}
    (hf : ∀ t, HasDerivAt f (b t - ⁅c t, f t⁆) t) (hg : ∀ t, HasDerivAt g (b t - ⁅c t, g t⁆) t)
    (hf0 : Tendsto f atTop (𝓝 0)) (hg0 : Tendsto g atTop (𝓝 0)) : f = g := by
  have h1 (t : ℝ) : HasDerivAt (fun t => ‖(f - g) t‖ ^ 2) 0 t := by
    refine ((hf t).sub (hg t)).norm_sq.congr_deriv ?_
    have h2 (p q : ℍ[ℝ]) : ⟪p, ⁅q, p⁆⟫ = 0 := by
      simp [Quaternion.inner_def, Ring.lie_def]
      ring
    have h3 : b t - ⁅c t, f t⁆ - (b t - ⁅c t, g t⁆) = -⁅c t, (f - g) t⁆ := by
      simp only [Ring.lie_def, Pi.sub_apply, mul_sub, sub_mul]
      abel
    rw [h3, inner_neg_right, h2, neg_zero, mul_zero]
  have h2 : Tendsto (fun t => ‖(f - g) t‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hf0.sub hg0).norm.pow 2
  refine funext fun t => sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))
  exact tendsto_nhds_unique (l := atTop) (tendsto_const_nhds.congr fun s =>
    is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t s) h2

namespace QuaternionBundle.Ends.HasStaticPart

variable {W : F.Ends N ε} {τ : (M → FormSpace) → M → FormSpace} {Y : SliceDatum J}
  {j : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O K : Set Y.Slice} {e : Bool → κ}
  {i : ∀ b, Y.Slice → (N (e b)).Slice} (h : W.HasStaticPart τ Y j O K e i) {a : M → FormSpace}
include h

omit [J.Boundaryless] [I.Boundaryless] in
theorem isOpen : IsOpen O := by
  have h1 := j.open_source.preimage (Continuous.prodMk_right (0 : ℝ))
  rwa [h.source_eq, mk_preimage_prod_right (mem_univ _)] at h1

omit [J.Boundaryless] [I.Boundaryless] in
/-- The time on the static part grows like the absolute value. -/
theorem exists_le_time : ∃ c, ∀ t, ∀ y ∈ O, |t| - c ≤ W.time (j (t, y)) := by
  obtain ⟨c, hc⟩ := ((W.isEndSystem.isCompact_le 0).image
    W.isEndSystem.contMDiff.continuous).bddBelow
  refine ⟨1 + |c|, fun t y hy => ?_⟩
  rcases le_or_gt |t| 1 with ht | ht
  · have h1 := hc ⟨_, h.time_le hy ht, rfl⟩
    linarith [neg_abs_le c]
  · rw [h.time_apply hy ht]
    linarith [abs_nonneg c]

/-- **One-forms on the static part**, cut off. -/
theorem exists_isConnection_smul {L : Set Y.Slice} (hL : IsClosed L) (hLO : L ⊆ O) :
    ∃ θ : Y.Slice → ℝ, (∀ (b : M → FormSpace) t, ∀ y ∈ L,
      (fun p : ℝ × Y.Slice => θ p.2 • b (j p)) =ᶠ[𝓝 (t, y)] b ∘ j) ∧
        (∀ y ∉ O, θ y = 0) ∧ (∀ y, |θ y| ≤ 1) ∧
      (∀ b, F.IsConnection b → Y.bundle.cylinder.IsConnection fun p => θ p.2 • b (j p)) ∧
        ∀ a ∈ W.decayingForms, ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p, Y.bundle.cylinder.forms.orderSize m
          (fun p => θ p.2 • a (j p)) p ≤ C * ENNReal.ofReal (Real.exp (-δ * |p.1|)) := by
  obtain ⟨L', hL', hLL', hL'O⟩ := exists_compact_between hL.isCompact h.isOpen hLO
  obtain ⟨θ, hθ, h1, h0, h2⟩ := exists_isSmoothFunction_one_nhds J hL hLL'
  have hs : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun p : ℝ × Y.Slice => θ p.2 :=
    ContMDiff.comp (g := θ ∘ OrbifoldSpace.proj) hθ contMDiff_snd
  have hD {b : M → FormSpace} (hb : F.IsConnection b) : ∃ D, Y.bundle.cylinder.IsConnection D ∧
      (∀ p : ℝ × Y.Slice, p.2 ∈ L' → D =ᶠ[𝓝 p] b ∘ j) ∧
        (fun p => θ p.2 • b (j p)) = fun p => θ p.2 • D p := by
    obtain ⟨D, hD, hDb⟩ := exists_isConnection_comp (F' := Y.bundle.cylinder) h.isIdentification hb
      (isClosed_univ.prod hL'.isClosed) (h.source_eq ▸ prod_mono_right hL'O)
    refine ⟨D, hD, fun p hp => hDb p ⟨mem_univ _, hp⟩, funext fun p => ?_⟩
    by_cases hp : p.2 ∈ L'
    · rw [(hDb p ⟨mem_univ _, hp⟩).eq_of_nhds, Function.comp_apply]
    · rw [h0 _ hp, zero_smul, zero_smul]
  refine ⟨θ, fun b t y hy => ?_, fun y hy => h0 y fun hy' => hy (hL'O hy'),
    fun y => abs_le.2 ⟨by linarith [(h2 y).1], (h2 y).2⟩, fun b hb => ?_, fun a ha => ?_⟩
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (eventually_nhdsSet_iff_forall.1 h1 y hy)] with p hp
    exact (congrArg (· • b (j p)) hp).trans (one_smul ℝ _)
  · obtain ⟨D, hD, -, hDb⟩ := hD hb
    exact hDb ▸ hD.smul hs
  · obtain ⟨D, hD, hDa, he⟩ := hD ha.1
    obtain ⟨δ, hδ, hd⟩ := ha.2
    refine ⟨δ, hδ, fun m => ?_⟩
    obtain ⟨C, hC⟩ := hd m
    obtain ⟨c, hc⟩ := h.exists_le_time
    have hθ' : (MetricBundle.trivial Y.frame ℝ).IsSmooth θ := MetricBundle.isSmooth_trivial.2 hθ
    obtain ⟨B, hB⟩ := hθ'.exists_orderSize_le_of_isCompact isCompact_univ m
    have hB' (p : ℝ × Y.Slice) : (MetricBundle.trivial Y.frame.cylinder ℝ).orderSize m
        (fun q => θ q.2) p ≤ B := by
      rw [← MetricBundle.cylinder_trivial, MetricBundle.orderSize_cylinder _ m hθ']
      exact hB _ (mem_univ _)
    obtain ⟨Q, hQ⟩ := (MetricBundle.isParallelPairing_smul
      Y.bundle.cylinder.forms).exists_orderSize_le_mul m B
    refine ⟨Q * C * (Real.exp (δ * c)).toNNReal, fun p => ?_⟩
    rw [he]
    by_cases hp : p.2 ∈ L'
    · have hp' := h.mem_source (hL'O hp)
      refine (hQ (fun q => θ q.2) D p (MetricBundle.isSmooth_trivial.2 hs) hD.1 (hB' p)).trans ?_
      have h2 : Y.bundle.cylinder.forms.orderSize m (a ∘ j) p = F.forms.orderSize m a (j p) :=
        h.isIdentification.forms.orderSize_comp m hp' (ha.1.1.isSmoothAt _)
      have h3 : -δ * W.time (j p) ≤ δ * c + -δ * |p.1| := by
        linarith [mul_le_mul_of_nonneg_left (hc p.1 p.2 (hL'O hp)) hδ.le]
      rw [MetricBundle.orderSize_congr_of_eventuallyEq m (hDa p hp), h2,
        ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
      refine mul_le_mul_right ((hC (j p)).trans (mul_le_mul_right ?_ _)) _
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h3)
    · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m]
      · exact zero_le
      · rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [(hL'.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hp] with q hq
        rw [h0 _ hq, zero_smul, Pi.zero_apply]

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {A : M → FormSpace}

/-- **The pairing of the term and the curvature** of a connection without curvature in the direction
of the first vector, after a change which decays exponentially. -/
theorem integral_sum_inner_eq_zero (hA : F.IsConnection A)
    (h0 : ∀ x (k : Fin 3), F.curvature A 0 k.succ x = 0) (ha : a ∈ W.decayingForms) :
    ∫ x, ∑ k : Fin 3, ⟪F.curvature (A + a) 0 k.succ x, τ (A + a) x k.succ⟫ ∂T.volume = 0 := by
  by_cases hi : Integrable (fun x => ∑ k : Fin 3,
    ⟪F.curvature (A + a) 0 k.succ x, τ (A + a) x k.succ⟫) T.volume
  swap
  · exact integral_undef hi
  obtain ⟨θ, hθ, -, -, hb, hd⟩ := h.exists_isConnection_smul h.isClosed h.subset
  obtain ⟨δ, hδ, hd⟩ := hd a ha
  replace hb := hb a ha.1
  set b : ℝ × Y.Slice → FormSpace := fun p => θ p.2 • a (j p)
  have hba (t : ℝ) (y : Y.Slice) (hy : y ∈ K) : b =ᶠ[𝓝 (t, y)] a ∘ j := hθ a t y hy
  obtain ⟨D, hD, hDA⟩ := h.exists_isConnection hA
  obtain ⟨C, hC⟩ := hd 0
  -- the function of the slices of the connection is constant
  have hc (t : ℝ) : Y.term.function (timeSlice D t) = Y.term.function (timeSlice D 0) := by
    have h1 (t : ℝ) : HasDerivAt (fun s => Y.term.function (timeSlice D s)) 0 t := by
      refine (Y.term.hasDerivAt_function_timeSlice hD t).congr_deriv
        ((integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _))
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hy : y ∈ K
      · rw [h.curvature_eq hA hDA hy, h0, inner_zero_right]
      · rw [Y.term.toFun_eq_zero_of_notMem h.isClosed h.dependsOn
          (hD.isConnectionPath_timeSlice.isConnection t) hy, PiLp.zero_apply, inner_zero_left]
    exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  have hlim {s : ℕ → ℝ} (hs : Tendsto (fun n => |s n|) atTop atTop) :
      Tendsto (fun n => Y.term.function (timeSlice (D + b) (s n))) atTop
        (𝓝 (Y.term.function (timeSlice D 0))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (?_ : Tendsto (fun n => Y.term.bound * (C * Real.exp (-δ * |s n|)) *
        Y.frame.volume.real univ) atTop (𝓝 0)))
    · rw [← hc (s n), Real.dist_eq]
      refine SliceTerm.abs_function_sub_le (hD.isConnectionPath_timeSlice.isConnection _)
        (hb.isConnectionPath_timeSlice.isConnection (s n)) fun y => ?_
      have h1 := hC (s n, y)
      rw [MetricBundle.orderSize_zero, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      exact (norm_tailForm_le _).trans h1
    · have h1 := Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
      simpa using ((h1.const_mul (C : ℝ)).const_mul (Y.term.bound : ℝ)).mul_const
        (Y.frame.volume.real univ)
  have h2 := tendsto_setIntegral_of_monotone (μ := T.volume) (s := fun n : ℕ => {x | W.time x ≤ n})
    (fun n => measurableSet_le W.isEndSystem.contMDiff.continuous.measurable measurable_const)
    (fun m n hmn x (hx : W.time x ≤ m) => hx.trans (Nat.cast_le.2 hmn)) hi.integrableOn
  have h3 : ⋃ n : ℕ, {x | W.time x ≤ n} = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (W.time x))
  rw [h3, Measure.restrict_univ] at h2
  have h4 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h5 := (hlim (tendsto_abs_atTop_atTop.comp h4)).sub (hlim (s := fun n => -(n + 1))
    ((tendsto_abs_atTop_atTop.comp h4).congr fun n => (abs_neg ((n : ℝ) + 1)).symm))
  rw [sub_self] at h5
  refine tendsto_nhds_unique h2 (h5.congr fun n => ?_)
  simp only [real_inner_comm (τ _ _ _)]
  exact (h.integral_inner (hA.add ha.1) (hD.add hb) (fun t y hy => (hDA t y hy).add (hba t y hy))
    n.cast_nonneg).2.symm

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Covariant exterior derivatives on the static part. -/
theorem covExtDeriv_eq {A : M → FormSpace} {B b : ℝ × Y.Slice → FormSpace} {p : ℝ × Y.Slice}
    (hp : p ∈ j.source) (ha : F.IsConnection a) (hB : B p = A (j p)) (hb : b =ᶠ[𝓝 p] a ∘ j)
    (l m : Fin 4) : Y.bundle.cylinder.covExtDeriv B b l m p = F.covExtDeriv A a l m (j p) := by
  have h1 : Y.bundle.cylinder.extDeriv b l m p = F.extDeriv a l m (j p) := by
    rw [← h.isIdentification.extDeriv_comp hp (ha.1.isDiffAt _), MetricBundle.extDeriv,
      MetricBundle.deriv_congr_of_eventuallyEq hb, MetricBundle.deriv_congr_of_eventuallyEq hb]
    rfl
  rw [covExtDeriv, covExtDeriv, h1, hB, hb.eq_of_nhds, Function.comp_apply]

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **Decaying one-forms on the static part are exact** if they are closed in the direction of the
line. -/
theorem exists_covForm_eq (hA : F.IsConnection A) (hb : ∃ C, ∀ x, ‖A x‖ ≤ C) {R : ℝ}
    (hA0 : ∀ t, R < t → ∀ y ∈ O, A (j (t, y)) 0 = 0)
    (h0 : ∀ p ∈ j.source, ∀ k : Fin 3, F.curvature A 0 k.succ (j p) = 0) (ha : a ∈ W.decayingForms)
    (hd : ∀ p ∈ j.source, ∀ k : Fin 3, F.covExtDeriv A a 0 k.succ (j p) = 0) :
    ∃ f : M → ℍ[ℝ], ∀ x ∈ j.target,
      F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm A f x = a x := by
  obtain ⟨C, hC⟩ := hb
  -- near each point of the slice
  have key (y : O) : ∃ V ∈ 𝓝 y.1, ∃ f : ℝ × Y.Slice → ℍ[ℝ], Y.bundle.cylinder.IsSmooth f ∧
      (∀ p, (f p).re = 0) ∧ (∀ z, Tendsto (fun t => f (t, z)) atTop (𝓝 0)) ∧
        ∀ t, ∀ z ∈ V, ∀ k, Y.bundle.cylinder.deriv k f (t, z) =
          a (j (t, z)) k - ⁅A (j (t, z)) k, f (t, z)⁆ := by
    obtain ⟨L, hL, hyL, hLO⟩ := exists_compact_subset h.isOpen y.2
    obtain ⟨θ, hθ, hθ0, hθ1, hc, hs⟩ := h.exists_isConnection_smul hL.isClosed hLO
    obtain ⟨δ, hδ, hs⟩ := hs a ha
    have hj (t : ℝ) {z : Y.Slice} (hz : z ∈ L) : (t, z) ∈ j.source := h.mem_source (hLO hz)
    obtain ⟨f, hf, hre, hf0, hfb⟩ := exists_covForm_eq_of_expDecays (U := L) (R := R) (hc A hA)
      (hc a ha.1) hδ (fun m => by
        obtain ⟨C, hC⟩ := hs m
        refine ⟨C, (eventually_ge_atTop 0).mono fun s hs => iSup_le fun y => ?_⟩
        simpa only [abs_of_nonneg hs] using hC (s, y))
      (fun p _ => by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 _)).trans (hC (j p)))
      (fun t z hz k => by
        rw [curvature_congr (hθ A t z hz)]
        exact (curvature_comp (F' := Y.bundle.cylinder) h.isIdentification (hj t hz)
          (hA.1.isDiffAt _) 0 k.succ).trans (h0 _ (hj t hz) k))
      (fun t z hz k => (h.covExtDeriv_eq (hj t hz) ha.1 (hθ A t z hz).eq_of_nhds (hθ a t z hz) 0
        k.succ).trans (hd _ (hj t hz) k))
      fun p hp => by
        by_cases hy : p.2 ∈ O
        · rw [PiLp.smul_apply, hA0 p.1 hp p.2 hy, smul_zero]
        · rw [hθ0 _ hy, zero_smul, PiLp.zero_apply]
    refine ⟨L, mem_interior_iff_mem_nhds.1 hyL, f, hf, hre, hf0, fun t z hz k => ?_⟩
    have h2 := congrArg (fun v : FormSpace => v k) (hfb t z hz)
    beta_reduce at h2
    rw [covForm_apply, (hθ A t z hz).eq_of_nhds, (hθ a t z hz).eq_of_nhds] at h2
    exact eq_sub_of_add_eq h2
  choose V hV f hf hre hlim hfa using key
  -- they agree
  classical
  set g : M → ℍ[ℝ] := fun x => if hx : (j.symm x).2 ∈ O then f ⟨_, hx⟩ (j.symm x) else 0 with hgdef
  have hg {p : ℝ × Y.Slice} (hp : p ∈ j.source) (y : O) (hpy : p.2 ∈ V y) : g (j p) = f y p := by
    have hpO : p.2 ∈ O := (h.source_eq.le hp).2
    simp only [hgdef, j.left_inv hp, dif_pos hpO]
    have h1 (z : O) (hz : p.2 ∈ V z) (t : ℝ) :=
      (MetricBundle.hasDerivAt_cylinder ((hf z).isDiffAt (t, p.2))).congr_deriv (hfa z t p.2 hz 0)
    exact congrFun (eq_of_hasDerivAt_lie
      (h1 ⟨p.2, hpO⟩ (mem_of_mem_nhds (hV ⟨p.2, hpO⟩))) (h1 y hpy) (hlim _ _) (hlim _ _)) p.1
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := j.image_source_eq_target ▸ hx
  have hpO : p.2 ∈ O := (h.source_eq.le hp).2
  have hpV := mem_of_mem_nhds (hV ⟨p.2, hpO⟩)
  have hg' : g ∘ j =ᶠ[𝓝 p] f ⟨p.2, hpO⟩ := by
    filter_upwards [j.open_source.mem_nhds hp,
      continuous_snd.continuousAt.preimage_mem_nhds (hV ⟨p.2, hpO⟩)] with q h1 h2
    exact hg h1 _ h2
  have hs : F.IsSmoothAt g (j p) := (h.isIdentification.isSmoothAt_comp_iff hp).1
    (((hf _).isSmoothAt p).congr_of_eventuallyEq hg')
  refine ⟨hs, (congrArg _ (hg hp _ hpV)).trans (hre _ p), PiLp.ext fun k => ?_⟩
  rw [covForm_apply, hg hp _ hpV]
  refine (congrArg (· + _) ((h.isIdentification.deriv_comp hp hs.isDiffAt k).symm.trans
    ((MetricBundle.deriv_congr_of_eventuallyEq hg' k).trans (hfa _ p.1 p.2 hpV k)))).trans ?_
  exact sub_add_cancel _ _

end QuaternionBundle.Ends.HasStaticPart

end FurtherProofs.Orbifold
