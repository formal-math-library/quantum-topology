/-
Solutions near given critical connections tend to them after a gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TameTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GaugeLimits

/-!
# Solutions near given critical connections

On a four-orbifold with cylindrical ends let a connection be close to given critical connections of
the slices, and solve the equation of anti-self-duality with the slice terms far out.  After a gauge
transformation it tends exponentially to these critical connections, with all derivatives.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_temporal_orderSize_sub_le_exp_of_mem_near`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_orderSize_sub_le_exp_of_mem_near`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- Gauge transformations which do not depend on the time far out keep exponential decay. -/
private theorem exists_orderSize_conj_le (W : F.Ends N ε) {v : M → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup)
    {s : ∀ k, (N k).Slice → ℍ[ℝ]} {R : ℝ}
    (h : ∀ k t y, R < ε k * t → v ((W.endAt k).map (t, y)) = s k y) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ z, F.forms.IsSmooth z → ∀ x, F.forms.orderSize m
      (fun x => WithLp.toLp 2 fun i => (v x)⁻¹ * z x i * v x) x ≤ C * F.forms.orderSize m z x := by
  have hs {v : M → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup) {s : ∀ k, (N k).Slice → ℍ[ℝ]}
      (h : ∀ k t y, R < ε k * t → v ((W.endAt k).map (t, y)) = s k y) :=
    W.exists_orderSize_le_of_static hv.1 (G' := fun k => (N k).bundle.toMetricBundle.cylinder)
      (fun k => (W.endAt k).isIdentification)
      (fun k c => (N k).bundle.toMetricBundle.isIdentification_translate c)
      ⟨R, fun k y s t hs ht => (h k s y hs).trans (h k t y ht).symm⟩ m
  have hv' := inv_mem_gaugeGroup hv
  obtain ⟨C, hC⟩ := hs hv h
  obtain ⟨C', hC'⟩ := hs hv' fun k t y ht => congrArg (·⁻¹) (h k t y ht)
  obtain ⟨K, hK⟩ := F.isParallelPairing_mul.flip.forms.exists_orderSize_le_mul m C
  obtain ⟨K', hK'⟩ := F.isParallelPairing_mul.forms.exists_orderSize_le_mul m C'
  refine ⟨K' * K, fun z hz x => ?_⟩
  have h1 := F.isParallelPairing_mul.flip.forms.isSmooth hv.1 hz
  have h2 := (hK' _ _ x hv'.1 h1 (hC' x)).trans (mul_le_mul' le_rfl (hK _ _ x hv.1 hz (hC x)))
  rw [ENNReal.coe_mul, mul_assoc]
  refine Eq.trans_le (congrArg (F.forms.orderSize m · x) (funext fun y => PiLp.ext fun i => ?_)) h2
  exact mul_assoc _ _ _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [Finite κ]

omit [J.Boundaryless] [T2Space M] in
/-- Connections near critical connections of the slices are bounded. -/
theorem isField_of_mem_near {W : F.Ends N ε} {A : M → FormSpace} (hA : F.IsConnection A)
    {B : ∀ k, {B // (N k).term.IsCritical B}} (hB : A ∈ W.near B) : F.theory.IsField A := by
  obtain ⟨A₀, R, hA₀, hn, h⟩ := hB
  obtain ⟨C, hC⟩ := hn.exists_norm_le
  obtain ⟨K, hK⟩ := (isField_of_mem_constant (W := W) (B := B) ⟨hA₀, R, h⟩).2
  exact ⟨hA, C + K, fun x => (norm_le_norm_sub_add _ (A₀ x)).trans (add_le_add (hC x) (hK x))⟩

variable [∀ k, ConnectedSpace (N k).Slice]

variable (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular) {A : M → FormSpace}
  (hA : F.IsConnection A) {B : ∀ k, {B // (N k).term.IsCritical B}} (hB : A ∈ W.near B)
  (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R)
include hN hA hB h

/-- **Solutions near given critical connections** tend to them with all derivatives, after a gauge
transformation.  Far out they have no component in the direction of the time. -/
theorem exists_temporal_orderSize_sub_le_exp_of_mem_near :
    ∃ g ∈ F.gaugeGroup, (∀ k, ∃ R, ∀ p : ℝ × (N k).Slice, R < ε k * p.1 →
      F.gaugeTransform g A ((W.endAt k).map p) 0 = 0) ∧ ∃ A₁ : M → FormSpace, F.IsConnection A₁ ∧
        (∀ k t y, 1 < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm ((B k).1 y)) ∧
          ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x,
            F.forms.orderSize m (fun x => F.gaugeTransform g A x - A₁ x) x ≤
              C * ENNReal.ofReal (Real.exp (-δ * W.time x)) := by
  obtain ⟨g₀, hg₀, h0, B₀, A₀, hA₀, hA₀B, -, δ, hδ, hd⟩ :=
    exists_temporal_orderSize_sub_le_exp hN hA (W.near_subset B hB) h
  have hg₀A := hA.gaugeTransform hg₀
  obtain ⟨C₁, hC₁⟩ := hd 1
  have hn : F.gaugeTransform g₀ A ∈ W.near B₀ := ⟨A₀, 1, hA₀,
    ⟨(exists_isJet_of_exp (hg₀A.1.sub hA₀.1) hδ hC₁).1,
      (exists_norm_le_of_exp (hg₀A.1.sub hA₀.1) hδ hC₁).2⟩, hA₀B⟩
  obtain ⟨g, hg⟩ := exists_boundedGaugeGroup (isField_of_mem_near hA hB)
    (isField_of_mem_near hg₀A hn) ⟨g₀, hg₀, rfl⟩
  rw [← hg] at h0 hd hn hg₀A
  obtain ⟨s, hs, hw⟩ := W.exists_isNearOne_mul_eq hN hB g⁻¹ (by
    refine Eq.subst (motive := (· ∈ W.near B₀)) ?_ hn
    exact congrArg (F.gaugeTransform · A) (funext fun x => (inv_inv (g.1.1 x)).symm))
  obtain ⟨w, -, R, hwR⟩ := hw 1 one_pos
  have hv := (w * g⁻¹).1.2
  set v := (w * g⁻¹).1.1
  have hsB (k : κ) : (N k).bundle.gaugeTransform (s k).1 (B₀ k).1 = (B k).1 := by
    rw [hs k, ← gaugeTransform_mul (inv_mem_gaugeGroup (s k).2) (s k).2]
    refine (congrArg ((N k).bundle.gaugeTransform · _) (funext fun y => ?_)).trans
      (gaugeTransform_one _)
    exact inv_mul_cancel₀ (ne_zero_of_mem_gaugeGroup (s k).2 y)
  obtain ⟨A₁, hA₁, hA₁B⟩ := exists_isConnection_eq (Φ := W.toEnd) W.isEndSystem
    (b := fun k => (B k).1) fun k => (B k).2.1
  have hvs {k : κ} {q : ℝ × (N k).Slice} (hq : R < ε k * q.1) :
      v ∘ (W.endAt k).map =ᶠ[𝓝 q] fun q => (s k).1 q.2 :=
    eventually_of_mem ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
      hq) fun q hq => hwR k q.1 q.2 hq
  have hA₀₁ (x : M) (hx : max R 1 < W.time x) : F.gaugeTransform v A₀ x = A₁ x := by
    obtain ⟨k, q, hq, rfl⟩ := W.isEndSystem.exists_map_eq
      (one_pos.trans ((le_max_right R 1).trans_lt hx))
    obtain ⟨h1, h2⟩ := max_lt_iff.1 (hx.trans_eq (W.isEndSystem.apply_map k q hq))
    exact ((W.toEnd k).gaugeTransform_map_eq hq (s k).2.1 (hvs h1) (hA₀B k q.1 q.2 h2)).trans
      ((congrArg (fun B => liftForm (B q.2)) (hsB k)).trans (hA₁B k q.1 q.2 h2).symm)
  have hfar (x : M) (hx : max R 1 < W.time x) : F.gaugeTransform (g.1.1 * v) A x - A₁ x =
      WithLp.toLp 2 fun i => (v x)⁻¹ * (F.gaugeTransform g.1.1 A x - A₀ x) i * v x :=
    PiLp.ext fun i => by
      rw [gaugeTransform_mul g.1.2 hv, ← hA₀₁ x hx]
      exact (congrArg₂ (· - ·) (gaugeTransform_apply _ _ _ i)
        (gaugeTransform_apply _ _ _ i)).trans ((add_sub_add_right_eq_sub _ _ _).trans
          ((sub_mul _ _ _).symm.trans (congrArg (· * _) (mul_sub _ _ _).symm)))
  refine ⟨g.1.1 * v, mul_mem g.1.2 hv, fun k => ?_, A₁, hA₁, hA₁B, (exists_orderSize_le_exp_iff
    ((hA.gaugeTransform (mul_mem g.1.2 hv)).1.sub hA₁.1)).2 fun k => ⟨δ, hδ, fun m => ?_⟩⟩
  · obtain ⟨R', hR'⟩ := h0 k
    refine ⟨max (max R 0) R', fun q hq => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ : (R < ε k * q.1 ∧ 0 < ε k * q.1) ∧ R' < ε k * q.1 := by
      simpa only [max_lt_iff] using hq
    have h4 := (W.toEnd k).gaugeTransform_map_eq (A := F.gaugeTransform g.1.1 A)
      (((W.endAt k).mem_source_map q).2 h2) (s k).2.1 (hvs h1)
      (a := fun _ => WithLp.toLp 2 fun i => F.gaugeTransform g.1.1 A ((W.endAt k).map q) i.succ)
      (PiLp.ext (Fin.cases (hR' q h3) fun i => rfl))
    rw [gaugeTransform_mul g.1.2 hv]
    exact congrArg (fun a : FormSpace => a 0) h4
  obtain ⟨C, hC⟩ := hd m
  obtain ⟨K, hK⟩ := W.exists_orderSize_conj_le hv hwR m
  refine ⟨K * C, max R 1 + 1, fun p hp => ?_⟩
  have hp' := W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 (by
    linarith [le_max_right R 1]))
  refine (MetricBundle.orderSize_congr_of_eventuallyEq m (eventually_of_mem
    ((isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).mem_nhds
      ((lt_add_one _).trans_le (hp.trans_eq hp'.symm))) hfar)).trans_le
        ((hK _ (hg₀A.1.sub hA₀.1) _).trans ((mul_le_mul' le_rfl (hC _)).trans_eq ?_))
  rw [ENNReal.coe_mul, mul_assoc]
  exact congrArg (fun t => K * (C * ENNReal.ofReal (Real.exp (-δ * t)))) hp'

/-- **Solutions near given critical connections** tend to them with all derivatives, after a gauge
transformation. -/
theorem exists_orderSize_sub_le_exp_of_mem_near :
    ∃ g ∈ F.gaugeGroup, ∃ A₁ : M → FormSpace, F.IsConnection A₁ ∧
      (∀ k t y, 1 < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm ((B k).1 y)) ∧
        ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x,
          F.forms.orderSize m (fun x => F.gaugeTransform g A x - A₁ x) x ≤
            C * ENNReal.ofReal (Real.exp (-δ * W.time x)) := by
  obtain ⟨g, hg, -, h1⟩ := W.exists_temporal_orderSize_sub_le_exp_of_mem_near hN hA hB h
  exact ⟨g, hg, h1⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
