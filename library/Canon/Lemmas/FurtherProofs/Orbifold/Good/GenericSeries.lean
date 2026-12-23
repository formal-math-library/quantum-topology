/-
Series of perturbations of the Chern-Simons function with regular instantons over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Coefficients
import Canon.Lemmas.FurtherProofs.Orbifold.Good.CriticalSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Good.InstantonTrajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.TrajectoryEnds
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.Ends

/-!
# Generic series of terms

Let the critical connections of a perturbation of the Chern-Simons function be non-degenerate, and
let countably many terms vanish near them.  Then a series of these terms with small coefficients,
added to the perturbation, makes all instantons regular at which the linearised equation is onto
together with the terms.  The other coefficients form a set of the first category.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_forall_isRegularWith_empty`: generic
  coefficients.
* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_isSeries_isRegularWith_empty`: the series.
-/

open scoped Quaternion NNReal
open Set MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm headForm imaginaryPart pathForm timeSlice toForm
  toForm_imaginaryPart)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N] [ConnectedSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {R : ℕ → SliceTerm F}

/-- **The linearised equation over a cylinder is onto** together with some terms if and only if no
obstruction is orthogonal to them. -/
theorem isOntoWith_line_iff {A : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {𝓢 : Set (SliceTerm F)} :
    S.line.IsOntoWith ((fun R => R.line) '' 𝓢) A ↔ S.IsRegularWith 𝓢 A := by
  refine ⟨fun h ψ hψ h𝓢 => ?_, fun h hA' hb' C hC p hp hp𝓢 => ?_⟩
  · obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_cylinder
    have hC := F.cylinder.imaginaryForms.isEmbedded hC
    have hψ2 : MemLp (fun x => imaginaryPart (ψ x)) 2 T.cylinder.volume :=
      imaginaryPart.comp_memLp' hψ.memLp
    have hp : ∀ᵐ x ∂T.cylinder.volume, toForm (hψ2.toLp _ x) = ψ x :=
      hψ2.coeFn_toLp.mono fun x hx => by rw [hx, toForm_imaginaryPart (hψ.re_eq_zero x)]
    have h1 := h hA hb hC _ (hψ.inner_sliceDeriv_eq_zero hA hb hC hp)
      (forall_mem_image.2 fun R hR => (integral_congr_ae (hp.mono fun x hx => by
        rw [hx])).trans (h𝓢 R hR))
    have h2 : (fun x => ‖ψ x‖) =ᵐ[T.cylinder.volume] fun _ => 0 := by
      filter_upwards [hp, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h3 h4
      rw [← h3, h1, h4, Pi.zero_apply, map_zero, norm_zero]
    exact funext fun x => norm_eq_zero.1 (congrFun ((hψ.isSmooth.continuous_norm.ae_eq_iff_eq
      T.cylinder.volume continuous_const).1 h2) x)
  · obtain ⟨ψ, hψ, hpψ⟩ := exists_isObstruction hA' hb' hC hp
    obtain rfl := h ψ hψ fun R hR => (integral_congr_ae (hpψ.mono fun x hx => by
      rw [hx])).symm.trans (hp𝓢 _ (mem_image_of_mem (fun R => R.line) hR))
    refine Lp.ext ?_
    filter_upwards [hpψ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h1 h2
    rw [h2]
    exact toForm.injective (h1.trans (map_zero toForm).symm)

variable [IsNearlyDouble I N]

/-- **Generic coefficients.**  Let countably many terms vanish near the critical connections of a
regular term.  There are weights `B i` such that for series `W c` of the terms with the coefficients
`c i * s i`, where the products `s i * B i` are summable, the following holds.  Small coefficients
do not change the critical connections, and off a set of the first category all instantons are
regular at which the linearised equation is onto together with the terms. -/
theorem IsRegular.exists_forall_isRegularWith_empty (hS : S.IsRegular) (hS' : S.IsSmoothTerm)
    (hR : ∀ i, S.IsDirection (R i)) : ∃ B : ℕ → ℝ≥0, ∀ s : ℕ → ℝ≥0, (∀ i, 0 < s i) →
      (Summable fun i => s i * B i) → ∀ W : lp (fun _ : ℕ => ℝ) 1 → SliceTerm F,
        (∀ c, (W c).IsSmoothTerm) → (∀ c, IsSeries R (fun i => c i * s i) (W c)) → ∃ δ > 0,
          (∀ c, ‖c‖ < δ →
            (S + W c).IsRegular ∧ ∀ X, (S + W c).IsCritical X ↔ S.IsCritical X) ∧
          ∃ Z : Set (lp (fun _ : ℕ => ℝ) 1), IsMeagre Z ∧ ∀ c ∉ Z, ‖c‖ < δ → ∀ A,
            (S + W c).IsInstanton A → (S + W c).IsRegularWith (range R) A →
              (S + W c).IsRegularWith ∅ A := by
  borelize N
  have hE : finrank ℝ E = 3 := T.finrank_eq
  let M : SliceDatum I := ⟨N, T, F, S⟩
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace (Sum.elim (fun _ => M) (fun _ => M) k).Slice := by
    rcases k with k | k <;> exact ‹ConnectedSpace N›
  -- the weights
  obtain ⟨B, hB⟩ := hS.exists_forall_isSeries hR
  choose r hr0 hr using fun i => (hR i).exists_toFun_eq_zero
  obtain ⟨K, hK⟩ := M.cylinder.isEndSystem.exists_isCurvatureBound fun k =>
    (M.cylinder.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨K', hK'⟩ := M.cylinder.exists_isCurvatureBound_forms
  obtain ⟨D, hD⟩ := M.cylinder.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨B', hB'⟩ := Perturbation.exists_forall_isGenericSeries
    (fun i => (hR i).isSmoothTerm.hasSmoothBounds_perturbation contDiff_const _ :
      ∀ i, (R i).line.HasSmoothBounds) M.cylinder.isEndSystem.isSecondExhaustion hK hK' hD
  refine ⟨fun i => B i + B' i + (1 + (r i).toNNReal⁻¹) *
    ((R i).line.bound + (R i).line.majorant.bound), fun s hs hsB W hW hWs => ?_⟩
  have hle {b : ℕ → ℝ≥0} (hb : ∀ i, b i ≤ B i + B' i + (1 + (r i).toNNReal⁻¹) *
      ((R i).line.bound + (R i).line.majorant.bound)) : Summable fun i => s i * b i :=
    NNReal.summable_of_le (fun i => mul_le_mul' le_rfl (hb i)) hsB
  obtain ⟨δ, hδ, h1⟩ := exists_forall_tsum_le_one (hle fun i => le_self_add.trans le_self_add)
  have hreg (c : lp (fun _ : ℕ => ℝ) 1) (hc : ‖c‖ < δ) := hB _ _ (hWs c) (h1 c hc)
  refine ⟨δ, hδ, hreg, ?_⟩
  have hadd (c : lp (fun _ : ℕ => ℝ) 1) (A : ℝ × N → FormSpace) :
      (S.line + (W c).line).toFun A = (S + W c).line.toFun A := funext fun p => by
    rw [line_toFun]
    exact (congrArg₂ (· + ·) (line_toFun S p) (line_toFun (W c) p)).trans
      (map_add (headForm 3 ℍ[ℝ]) _ _).symm
  let S' (c : lp (fun _ : ℕ => ℝ) 1) : ∀ k : Fin 1 ⊕ Fin 1,
      SliceTerm (Sum.elim (fun _ => M) (fun _ => M) k).bundle
    | .inl _ => S + W c
    | .inr _ => S + W c
  have k1 (U : Set (ℝ × N)) (hU : IsClopen U) (h : U.Nonempty) :
      ∃ y ∈ U, 0 < M.cylinder.time y := by
    obtain rfl := hU.eq_univ h
    let y : N := Classical.arbitrary N
    have h1 : M.cylinder.time (1 + 1, y) = 1 * 1 := M.cylinder.isEndSystem.apply_map (.inr 0)
      (1, y) (((M.cylinder.endAt (.inr 0)).mem_source_map (1, y)).2 (zero_lt_one.trans_eq
        (mul_one 1).symm))
    exact ⟨_, mem_univ _, (zero_lt_one.trans_eq (mul_one 1).symm).trans_eq h1.symm⟩
  have k2 : Perturbation.IsSeriesOf (fun i => (R i).line) s fun c => (W c).line := by
    intro c A p hA
    rw [line_toFun]
    refine ((headForm 3 ℍ[ℝ]).toContinuousLinearMap.hasSum ((hWs c).hasSum_toFun p.2
      (hA.isConnectionPath_timeSlice.isConnection p.1))).congr_fun fun i => ?_
    rw [line_toFun, smul_smul]
    exact (map_smul (headForm 3 ℍ[ℝ]) _ _).symm
  have k3 (i : ℕ) {X} (hX : S.IsCritical X) {A : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A)
      (t : ℝ) (h : ∀ x, ‖timeSlice A t x - X x‖ ≤ (r i).toNNReal) (y : N) :
      (R i).line.toFun A (t, y) = 0 := by
    rw [line_toFun, hr i X _ hX (hA.isConnectionPath_timeSlice.isConnection t) fun x =>
      (h x).trans_eq (Real.coe_toNNReal _ (hr0 i).le)]
    exact map_zero _
  have k4 (c : lp (fun _ : ℕ => ℝ) 1) : (S.line + (W c).line).IsSmoothTerm :=
    (hS'.perturbation _ _).add ((hW c).perturbation _ _)
  have k5 (c : lp (fun _ : ℕ => ℝ) 1) (hc : ‖c‖ < δ) (k) : (S' c k).IsRegular := by
    rcases k with k | k <;> exact (hreg c hc).1
  have k6 (c : lp (fun _ : ℕ => ℝ) 1) (hc : ‖c‖ < δ) (k X) (hX : (S' c k).IsCritical X) :
      (Sum.elim (fun _ => M) (fun _ => M) k).term.IsCritical X := by
    rcases k with k | k <;> exact ((hreg c hc).2 X).1 hX
  have k7 (c : lp (fun _ : ℕ => ℝ) 1) :
      ((S.line + (W c).line).family Unit).IsAdapted (M.cylinder.withTerm (S' c)) := by
    refine ⟨0, fun k A _ t y _ => ?_⟩
    rcases k with k | k <;> exact (congrFun (hadd c A) _).trans (line_toFun _ _)
  obtain ⟨Z, hZ, h2⟩ := M.cylinder.exists_isMeagre_isOntoWith_empty (r₀ := 0)
    (U := {c | ‖c‖ < δ}) k1 (hB' s hs (hle fun i => le_add_self.trans le_self_add)) k2
    (fun i => Real.toNNReal_pos.2 (hr0 i)) (by
      rintro i (k | k) A t X hA - hX h <;> exact k3 i hX hA _ h) (hle fun i => le_add_self)
    (fun c _ => k4 c) k5 k6 (fun c _ => k7 c) (by rintro (k | k) <;> exact hS)
  refine ⟨Z, hZ, fun c hcZ hc A hA h => ?_⟩
  obtain ⟨X, Y, a, ha, u, hu, he⟩ := hA.exists_isTrajectory hE (hreg c hc).1
  rw [← isRegularWith_gaugeTransform_iff hA.isConnection hu, he] at h ⊢
  have hI := ha.isInstanton
  have hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K := by
    obtain ⟨K, hK⟩ := (ha.hasNondegenerateEnds hE (hreg c hc).1).orderSize_le 0
    exact ⟨K, fun p => enorm_le_coe.1 ((MetricBundle.orderSize_zero ..).symm.trans_le (hK p))⟩
  let M' : SliceDatum I := ⟨N, T, F, S + W c⟩
  have : ConnectedSpace M'.Slice := ‹ConnectedSpace N›
  obtain ⟨x, y, A₀, q, hA₀, hA', hq⟩ :=
    IsInstanton.exists_mem_withLimits (N := M') (hreg c hc).1 hI
  rw [← isOntoWith_line_iff hI.isConnection hb] at h ⊢
  refine (h2 c hc hcZ _ ⟨hI.isConnection, hb⟩ ⟨hI.isConnection, fun i p => ?_⟩
    ⟨fun
      | .inl _ => x
      | .inr _ => y, A₀, q, hA₀, hA', fun
      | .inl 0 => hq (.inl 0)
      | .inr 0 => hq (.inr 0)⟩
    (h.congr (fun B _ => (hadd c B).symm) ?_)).congr (fun B _ => hadd c B) ?_
  · rw [hadd, line_toFun]
    exact hI.selfDualCurvature_add p.1 (mem_univ _) p.2 i
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, mem_range_self i, rfl⟩
  · simp

/-- **A generic series.**  Let countably many terms vanish near the critical connections of a
regular term, and let the weights `s i` be so small that all series of the terms with coefficients
up to `s i` are smooth terms.  Then one of these series makes all instantons regular at which the
linearised equation is onto together with the terms, and it does not change the critical
connections. -/
theorem IsRegular.exists_isSeries_isRegularWith_empty (hS : S.IsRegular) (hS' : S.IsSmoothTerm)
    (hR : ∀ i, S.IsDirection (R i)) : ∃ B : ℕ → ℝ≥0, ∀ s : ℕ → ℝ≥0, (∀ i, 0 < s i) →
      (Summable fun i => s i * B i) → (∀ c : ℕ → ℝ, (∀ i, |c i| ≤ s i) →
        ∃ W : SliceTerm F, W.IsSmoothTerm ∧ IsSeries R c W) →
      ∃ (c : ℕ → ℝ) (W : SliceTerm F), (∀ i, |c i| ≤ s i) ∧ W.IsSmoothTerm ∧ IsSeries R c W ∧
        (S + W).IsRegular ∧ (∀ X, (S + W).IsCritical X ↔ S.IsCritical X) ∧
          ∀ A, (S + W).IsInstanton A → (S + W).IsRegularWith (range R) A →
            (S + W).IsRegularWith ∅ A := by
  obtain ⟨B, hB⟩ := hS.exists_forall_isRegularWith_empty hS' hR
  refine ⟨B, fun s hs hsB h => ?_⟩
  obtain ⟨W, hW⟩ := exists_forall_isSeries_mul h
  obtain ⟨δ, hδ, h1, Z, hZ, h2⟩ := hB s hs hsB W (fun c => (hW c).1) fun c => (hW c).2
  obtain ⟨c, hc, hcZ⟩ := (dense_of_mem_residual hZ).inter_open_nonempty _ Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (lt_min hδ one_pos)⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hc
  refine ⟨_, W c, fun i => ?_, (hW c).1, (hW c).2, (h1 c hc.1).1, (h1 c hc.1).2, h2 c hcZ hc.1⟩
  rw [abs_mul, NNReal.abs_eq]
  exact mul_le_of_le_one_left (s i).2 ((lp.norm_apply_le_norm one_ne_zero c i).trans hc.2.le)

end FurtherProofs.Orbifold.SliceTerm
