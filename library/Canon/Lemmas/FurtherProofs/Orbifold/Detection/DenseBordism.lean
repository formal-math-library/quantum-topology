/-
Countably many cylinder functions on the ends of a bordism of orbifolds detect all obstructions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Bordism
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.DenseTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsTerms

/-!
# Dense sequences of terms over a bordism

Cylinder functions on a common slice of some ends of a bordism detect all obstructions at solutions
with limits.  A dense sequence of them does so too: the terms of a convergent sequence converge, and
they vanish at late times, as the solution is near critical connections there.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_toFun_eq_zero`: terms which vanish
  near the critical connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.eq_zero_of_isDense`: detection.
-/

open scoped Manifold Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (headForm norm_headForm norm_tailForm_le)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

section Far

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {A : M → FormSpace} [Finite κ] [∀ k, ConnectedSpace (N k).Slice]
  {x : ∀ k, (N k).CriticalClass}

/-- **Terms which vanish near the critical connections** vanish far out at a solution with
limits. -/
theorem exists_forall_toFun_eq_zero (hN : ∀ k, (N k).term.IsRegular)
    (hA : F.IsConnection A) (hx : A ∈ W.withLimits x)
    (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) {ρ : ℝ≥0} (hρ : 0 < ρ) (r : ℝ) :
    ∃ r', ∀ R : Perturbation F, W.VanishesWithin R ρ r → ∀ z, r' < W.time z → R.toFun A z = 0 := by
  obtain ⟨g, hg, B, A₁, -, hA₁B, -, δ, hδ, h1⟩ := exists_orderSize_sub_le_exp hN hA hx h
  obtain ⟨C, hC⟩ := h1 0
  have h2 : Tendsto (fun t => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul (C : ℝ)
  obtain ⟨r', hr'⟩ := eventually_atTop.1 (h2.eventually_le_const (NNReal.coe_pos.2 hρ))
  refine ⟨max r' (max r 1), fun R hR z hz => ?_⟩
  obtain ⟨l, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq
    ((lt_max_of_lt_right (lt_max_of_lt_right one_pos)).trans hz)
  have h3 (y : (N l).Slice) : W.time ((W.endAt l).map (p.1, y)) = ε l * p.1 :=
    W.isEndSystem.apply_map l (p.1, y) (((W.endAt l).mem_source_map _).2
      (((W.endAt l).mem_source_map p).1 hp))
  have h4 : max r' (max r 1) < ε l * p.1 := hz.trans_eq (h3 p.2)
  have h5 : R.toFun (F.gaugeTransform g A) ((W.endAt l).map p) = 0 := by
    refine hR l _ p.1 (B l).1 (hA.gaugeTransform hg)
      ((le_max_left r 1).trans_lt ((le_max_right _ _).trans_lt h4)) (B l).2 (fun y => ?_) p.2
    have h6 : (W.toEnd l).slice (F.gaugeTransform g A) p.1 y - (B l).1 y = WithLp.toLp 2 fun i =>
        (F.gaugeTransform g A ((W.endAt l).map (p.1, y)) -
          A₁ ((W.endAt l).map (p.1, y))) i.succ := by
      rw [hA₁B l p.1 y ((le_max_right r 1).trans_lt ((le_max_right _ _).trans_lt h4))]
      rfl
    rw [h6]
    refine (norm_tailForm_le _).trans
      (le_trans ?_ (hr' (ε l * p.1) ((le_max_left _ _).trans h4.le)))
    have h7 := hC ((W.endAt l).map (p.1, y))
    rwa [MetricBundle.orderSize_zero, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity), h3 y] at h7
  refine PiLp.ext fun i => ?_
  have h6 := congrArg (fun a : FormSpace => a i) h5
  rw [R.toFun_gaugeTransform hA hg] at h6
  have h7 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hg ((W.endAt l).map p)
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right h7)).resolve_left (inv_ne_zero h7)

end Far

open OrbifoldSpace RegularPart

variable {N₀ : SliceDatum (𝓡 3)} {κ κ₁ : Type*} {N₁ : κ₁ → SliceDatum (𝓡 3)} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {W : F.Ends (Sum.elim (fun _ : κ => N₀) N₁) (Sum.elim ε ε₁)} {φ : ℝ → ℝ} {P Q : Perturbation F}
  {A ψ : M → FormSpace}

/-- Slice terms which converge define terms which converge. -/
private theorem tendsto_toFun (hφ : IsEndCutoff φ) {V : ℕ → Perturbation F}
    {R : ℕ → SliceTerm N₀.bundle} {R' : SliceTerm N₀.bundle} {m : ℝ≥0}
    (hV : ∀ n, W.HasTerms φ (Sum.rec (fun _ => R n) fun _ => 0) (V n))
    (hQ : W.HasTerms φ (Sum.rec (fun _ => R') fun _ => 0) Q)
    (hm : ∀ n, (R n).bound ≤ m) (hR : ∀ a x, N₀.bundle.IsConnection a →
      Tendsto (fun n => (R n).toFun a x) atTop (𝓝 (R'.toFun a x)))
    (hA : F.IsConnection A) (z : M) :
    Tendsto (fun n => (V n).toFun A z) atTop (𝓝 (Q.toFun A z)) ∧ ∀ n, ‖(V n).toFun A z‖ ≤ m := by
  rcases le_or_gt (W.time z) 0 with h0 | h0
  · simp [(hV _).toFun_eq_zero hA h0, hQ.toFun_eq_zero hA h0]
  obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h0
  · have ht := ((W.endAt (.inl k)).mem_source_map p).1 hp
    have hA' : N₀.bundle.IsConnection ((W.toEnd (.inl k)).slice A p.1) :=
      (W.toEnd (.inl k)).isConnection_slice hA ht
    have h3 (n) : (V n).toFun A ((W.endAt (.inl k)).map p) = φ (ε k * p.1) •
        headForm 3 ℍ[ℝ] ((R n).toFun ((W.toEnd (.inl k)).slice A p.1) p.2) :=
      (hV n).isWeightedTerm (.inl k) A hA p.1 ht p.2
    have h4 : Q.toFun A ((W.endAt (.inl k)).map p) = φ (ε k * p.1) •
        headForm 3 ℍ[ℝ] (R'.toFun ((W.toEnd (.inl k)).slice A p.1) p.2) :=
      hQ.isWeightedTerm (.inl k) A hA p.1 ht p.2
    refine ⟨?_, fun n => ?_⟩
    · exact h4 ▸ ((((headForm 3 ℍ[ℝ]).toContinuousLinearMap.continuous.tendsto _).comp
        (hR _ p.2 hA')).const_smul (φ (ε k * p.1))).congr fun n => (h3 n).symm
    · refine (congrArg norm (h3 n)).trans_le ?_
      rw [norm_smul, norm_headForm]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hφ.abs_le _)).trans ?_
      exact NNReal.coe_le_coe.2 ((enorm_le_coe.1 ((R n).enorm_le p.2 hA')).trans (hm n))
  · have h3 {V : Perturbation F} {R : SliceTerm N₀.bundle}
        (hV : W.HasTerms φ (Sum.rec (fun _ => R) fun _ => 0) V) :
        V.toFun A ((W.endAt (.inr k)).map p) = 0 :=
      (hV.isWeightedTerm (.inr k) A hA p.1 (((W.endAt (.inr k)).mem_source_map p).1 hp) p.2).trans
        ((congrArg (φ (ε₁ k * p.1) • ·) (map_zero (headForm 3 ℍ[ℝ]))).trans (smul_zero _))
    exact ⟨h3 hQ ▸ tendsto_const_nhds.congr fun n => (h3 (hV n)).symm, fun n =>
      (congrArg norm (h3 (hV n))).trans_le (norm_zero.trans_le m.coe_nonneg)⟩

variable [ConnectedSpace N₀.Slice] {U : Opens (RegularPart (𝓡 3) N₀.Slice)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {A₀ : Form U} [T2Space M]
  [ConnectedSpace M] [Fintype κ] [Finite κ₁] [∀ k, ConnectedSpace (N₁ k).Slice]

/-- **Countably many cylinder functions detect all obstructions** over a bordism. -/
theorem eq_zero_of_isDense [Nonempty κ] (h : N₀.bundle.IsPart e A₀)
    (hS : N₀.term.IsRegular) (hS' : N₀.term.IsOblique) (hN₁ : ∀ k, (N₁ k).term.IsRegular)
    (hε : Function.Injective ε) (hφ : IsEndCutoff φ)
    (hP : W.HasTerms φ (fun k => (Sum.elim (fun _ : κ => N₀) N₁ k).term) P)
    {x : ∀ k, (Sum.elim (fun _ : κ => N₀) N₁ k).CriticalClass} (hx : A ∈ W.withLimits x)
    (hA : F.IsSolution P.toFun A) (hψ : P.IsObstruction A ψ) {R : ℕ → SliceTerm N₀.bundle}
    (hR : N₀.term.IsDense e A₀ R)
    (h0 : ∀ i Q, W.HasTerms φ (Sum.rec (fun _ => R i) fun _ => 0) Q →
      ∫ y, ⟪ψ y, Q.toFun A y⟫ ∂T.volume = 0) : ψ = 0 := by
  refine W.eq_zero_of_isObstruction h hS hS' hN₁ hε hφ hP hx hA hψ fun D R' Q hR' hD hQ => ?_
  obtain ⟨u, m, r, hr, hu, hlim⟩ := hR.exists_tendsto D hR' hD
  have (k : κ ⊕ κ₁) : ConnectedSpace (Sum.elim (fun _ : κ => N₀) N₁ k).Slice := by
    rcases k with k | k
    exacts [‹ConnectedSpace N₀.Slice›, ‹∀ k, ConnectedSpace (N₁ k).Slice› k]
  have hN (k : κ ⊕ κ₁) : (Sum.elim (fun _ : κ => N₀) N₁ k).term.IsRegular := by
    rcases k with k | k
    exacts [hS, hN₁ k]
  choose V hV hVs using fun n => W.exists_hasTerms hφ.contDiff one_half_pos
    (fun t ht => hφ.eq_zero t ht.le) (fun t ht => hφ.eq_one t ht.le)
      (Sum.rec (fun _ => R (u n)) fun _ => 0)
  obtain ⟨r', hr'⟩ := W.exists_forall_toFun_eq_zero (ρ := r.toNNReal) hN hA.isConnection hx
    ((hP.isAdapted fun t ht => hφ.eq_one t ht.le).exists_isSolutionAfter (C := fun _ _ => ())
      hA.isConnection (l := ()) ((Perturbation.equation_problem_eq_zero_iff hA.isConnection).2 hA))
    (Real.toNNReal_pos.2 hr) 0
  have h1 (n z) (hz : r' < W.time z) : (V n).toFun A z = 0 := by
    refine hr' (V n) ((hV n).vanishesWithin ?_) z hz
    rintro (k | k) X a hX ha h
    · exact (hu n).2 X a hX ha fun x => (h x).trans_eq (Real.coe_toNNReal _ hr.le)
    · rfl
  have h2 (n) : ∫ y, ⟪ψ y, (V n).toFun A y⟫ ∂T.volume = 0 := h0 (u n) (V n) (hV n)
  have h3 (z) := tendsto_toFun hφ hV hQ (fun n => (hu n).1) hlim hA.isConnection z
  have h5 : Tendsto (fun n => ∫ y, ⟪ψ y, (V n).toFun A y⟫ ∂T.volume) atTop
      (𝓝 (∫ y, ⟪ψ y, Q.toFun A y⟫ ∂T.volume)) := by
    refine tendsto_integral_of_dominated_convergence
      ({z | W.time z ≤ r'}.indicator fun z => ‖ψ z‖ * m) (fun n => ?_) ?_
        (fun n => .of_forall fun z => ?_) (.of_forall fun z => tendsto_const_nhds.inner (h3 z).1)
    · exact (hψ.isSmooth.stronglyMeasurable.inner
        ((V n).isSmooth hA.isConnection).stronglyMeasurable).aestronglyMeasurable
    · have h5 := W.isEndSystem.isCompact_le r'
      exact (integrable_indicator_iff h5.isClosed.measurableSet).2
        ((hψ.isSmooth.continuous_norm.mul continuous_const).continuousOn.integrableOn_compact h5)
    · by_cases hz : z ∈ {z | W.time z ≤ r'}
      · rw [indicator_of_mem hz]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((h3 z).2 n) (norm_nonneg _))
      · rw [indicator_of_notMem hz, h1 n z (not_le.1 hz), inner_zero_right, norm_zero]
  exact tendsto_nhds_unique h5 (by simp only [h2]; exact tendsto_const_nhds)

end FurtherProofs.Orbifold.QuaternionBundle.Ends
