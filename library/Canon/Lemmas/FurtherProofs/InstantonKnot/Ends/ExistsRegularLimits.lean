/-
Sets of solutions of small dimension have regular local limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.EndSegments
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.EnergyBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SmallLimits

/-!
# Solutions of small dimension have regular limits

A sequence of solutions of one dimension below eight on a four-manifold with ends has a limit on the
compact sets, and also near times which tend to infinity on an end.  The dimensions of the limits
and of what is lost elsewhere add up, and each bubble counts eight.  So there are no bubbles, and
the limits are regular.

## Main results

* `QuaternionBundle.Ends.IsRegularUpTo.hasSmallLimits`: limits are solutions of small dimension.
* `QuaternionBundle.Ends.IsRegularUpTo.hasRegularLimits`: limits are regular.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {ι : Type*}

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- **The charge of a segment** on an end converges, and it gives the dimension. -/
private theorem exists_isSegmentBetween [J.Boundaryless] [BoundarylessManifold I M]
    {l : Ultrafilter ι} {A : ι → M → FormSpace} {k : κ} {D : ι → ℝ × (N k).Slice → FormSpace}
    {t b : ι → ℝ} {u x : (N k).CriticalClass} [ConnectedSpace (N k).Slice]
    (hN : (N k).term.IsRegular) {c : (N k).CriticalClass → (N k).CriticalClass → ℝ}
    (hc : (N k).IsGrading c) (hA : ∀ n, F.IsConnection (A n))
    (hE : ∃ C : ℝ≥0, ∀ n, ∫⁻ x, F.endDensity W.time (A n) x ∂T.volume ≤ C)
    (hDA : ∀ n (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D n =ᶠ[𝓝 p] A n ∘ (W.endAt k).map)
    (h : if 0 < ε k then (N k).IsSegment l D t b u x else
      (N k).IsSegment l D (fun n => -b n) (fun n => -t n) x u)
    (ht : Tendsto t l atTop) (htb : ∀ᶠ n in l, t n ≤ b n) :
    ∃ (q : ℝ) (e : ℕ), W.IsSegmentBetween l A t b k u x q ∧ Tendsto (fun n => if 0 < ε k then
        (N k).bundle.intervalCharge (D n) (t n) (b n) else
          (N k).bundle.intervalCharge (D n) (-b n) (-t n)) l (𝓝 q) ∧
      8 * q + (if 0 < ε k then c u x else c x u) = e := by
  obtain ⟨C, hC⟩ := hE
  have hD (n : ι) : (N k).bundle.cylinder.IsConnection (D n) := by
    split_ifs at h <;> exact h.isConnection n
  have h1 : ∀ᶠ n in l, |∫ s in (ε k * t n)..(ε k * b n), (N k).bundle.sliceEnergy (D n) s| ≤ C := by
    filter_upwards [ht.eventually_ge_atTop 1, htb] with n h1 h2
    rw [← ENNReal.ofReal_le_ofReal_iff C.coe_nonneg, W.ofReal_abs_integral_sliceEnergy (hA n) (hD n)
      (by linarith) h2 fun p hp => hDA n p (by linarith), ENNReal.ofReal_coe_nnreal]
    exact (setLIntegral_le_lintegral _ _).trans (hC n)
  unfold IsSegmentBetween
  split_ifs at h ⊢ with hk
  · have hk : ε k = 1 :=
      (mul_self_eq_one_iff.1 (W.sign_mul_self k)).resolve_right (by rintro h'; linarith)
    simp only [hk, one_mul] at h1
    obtain ⟨q, hq, hqt⟩ := h.exists_isChain hN ⟨C, h1.mono fun n => (le_abs_self _).trans⟩
    exact ⟨q, (hq.exists_nat hc).imp fun e he => ⟨⟨D, hDA, h, hqt⟩, hqt, he⟩⟩
  · have hk : ε k = -1 :=
      (mul_self_eq_one_iff.1 (W.sign_mul_self k)).resolve_left (by rintro h'; linarith)
    simp only [hk, neg_one_mul] at h1
    obtain ⟨q, hq, hqt⟩ := h.exists_isChain hN ⟨C, h1.mono fun n hn => by
      rw [intervalIntegral.integral_symm]
      exact (neg_le_abs _).trans hn⟩
    exact ⟨q, (hq.exists_nat hc).imp fun e he => ⟨⟨D, hDA, h, hqt⟩, hqt, he⟩⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [J.Boundaryless] [Finite κ]
  {P : Perturbation F} {d : ℤ}

variable {c₀ : (∀ k, (N k).CriticalClass) → ℝ}
  {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [J.Boundaryless] [Finite κ] in
/-- The charge of a solution is given by its dimension and its limits. -/
private theorem IsGrading.charge_eq (hc : W.IsGrading P.problem univ c₀ c) {A : M → FormSpace}
    {x : ∀ k, (N k).CriticalClass}
    (hA : ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x d)) :
    F.charge A = (d - c₀ x) / 8 := by
  obtain ⟨d₁, hd₁, hd, -⟩ := hc.exists_int (mem_univ ()) hA.1.isField hA.1.equation_eq_zero hA.2.1
  rw [hasDimension_eq hA.2.2 hd₁]
  linarith

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Finite κ] in
/-- The dimensions of solutions are not negative. -/
private theorem IsRegularUpTo.nonneg (hW : W.IsRegularUpTo P d) {A : M → FormSpace}
    {x : ∀ k, (N k).CriticalClass}
    (hA : ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x d)) : 0 ≤ d := by
  by_contra! h
  exact h.not_ge ((hW.isRegularTo x).nonneg ⟨hA.1, hA.2.1⟩ hA.2.2 le_rfl)

/-- **The energies of the solutions of one dimension** are bounded. -/
private theorem IsRegularUpTo.exists_lintegral_le (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hW : W.IsRegularUpTo P d) :
    ∃ C : ℝ≥0, ∀ {A x}, ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x d) →
      ∫⁻ x, F.endDensity W.time A x ∂T.volume ≤ C := by
  rcases lt_or_ge d 0 with hd | hd
  · exact ⟨0, fun hA => (hd.not_ge (hW.nonneg hA)).elim⟩
  have (k : κ) := (hW.isMorse k).connectedSpace
  have (k : κ) : Finite (N k).CriticalClass := (hW.isMorse k).finite
  obtain ⟨c₀, c, -, hc, -⟩ := hW.exists_isGrading hE hE' hd
  obtain ⟨R, hR⟩ := hW.isCylindrical.isAdapted
  obtain ⟨b, hb⟩ := (finite_range fun x => (d - c₀ x) / 8).bddAbove
  obtain ⟨C, hC⟩ := W.exists_lintegral_endDensity_le (fun k => (hW.isMorse k).isRegular)
    (P.family Unit).isSmoothFamily_metric isCompact_empty (fun _ _ _ => rfl) () R P.bound b
  refine ⟨C, fun {A x} hA => hC.self_of_nhds P.toFun A x hR hA.1.isField.1
    (fun y => enorm_le_coe.1 (P.enorm_le y hA.1.isField.1)) ?_ hA.2.1 ?_⟩
  · rw [← P.family_term ()]
    exact hA.1.equation_eq_zero
  · rw [hc.charge_eq hA]
    exact hb (mem_range_self x)

/-- **Solutions of one dimension** with the same limits at the ends. -/
private theorem IsRegularUpTo.exists_limit_of_eq (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hW : W.IsRegularUpTo P d) (hd0 : 0 ≤ d) (hd : d ≤ 7) {l : Ultrafilter ι}
    {A : ι → M → FormSpace} {x : ∀ k, (N k).CriticalClass}
    (hA : ∀ n, ((), A n) ∈ P.problem.solutions (W.ofDimension P.problem x d))
    {τ : ι → ℝ} (hτ : Tendsto τ l atTop) :
    (∃ y, ∃ d' ≤ d, ∃ B, ((), B) ∈ P.problem.solutions (W.ofDimension P.problem y d') ∧
      ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
        ∀ x, W.time x ≤ R → ‖F.gaugeTransform g (A n) x - B x‖ ≤ δ) ∧
    ∀ k, W.HasEndLimit l A k τ d := by
  have := Fintype.ofFinite κ
  have (k : κ) := (hW.isMorse k).connectedSpace
  have hN (k : κ) := (hW.isMorse k).isRegular
  obtain ⟨c₀, c, -, hc, hi⟩ := hW.exists_isGrading hE hE' hd0
  obtain ⟨C, hC⟩ := hW.exists_lintegral_le hE hE'
  have hAc (n : ι) : F.IsConnection (A n) := (hA n).1.isField.1
  have hC' (S : ι → Set M) : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in S n, F.endDensity W.time (A n) x ∂T.volume ≤ C :=
    ⟨C, .of_forall fun n => (setLIntegral_le_lintegral _ _).trans (hC (hA n))⟩
  -- the limit on the compact sets
  obtain ⟨t, ht, htτ, hq⟩ := W.exists_quiet (hτ.atTop_div_const two_pos) hAc (hC' _)
  obtain ⟨u, B, m, hB⟩ := hW.isCylindrical.isAdapted.exists_isLimitBefore (C := fun _ _ => ())
    (l₀ := ()) (z := fun n => ((), A n)) hM hN tendsto_const_nhds ht hAc
    (fun r => .of_forall fun n x _ => congrFun (hA n).1.equation_eq_zero x) (hC' _) hq
  -- the ends
  obtain ⟨R, hR⟩ := hW.isCylindrical.isAdapted
  obtain ⟨b, D, hb, -, hDA, hD, hch⟩ := exists_isSegment hN hAc (fun n => (hA n).2.1)
    ⟨R, fun n k => (hR k).isSolutionAfter (Perturbation.isSolution_of_problem (hA n).1)⟩ ht
    (W.tendsto_lintegral_of_quiet ht hq) (u := u) (fun δ hδ => by
      obtain ⟨S, hS⟩ := hB.exists_isNear hδ
      filter_upwards [hS, ht.eventually_ge_atTop S] with n hn hnS k
      have h1 : ε k * (ε k * t n) = t n := by rw [← mul_assoc, W.sign_mul_self, one_mul]
      exact hn k _ (hnS.trans_eq h1.symm) h1.le) fun n => 2 * τ n
  choose q e hseg hq he using fun k => exists_isSegmentBetween (hN k) (hc.isGrading k) hAc
    ⟨C, fun n => hC (hA n)⟩ (hDA k) (hD k) ht (by
      filter_upwards [htτ 0, hτ.eventually_ge_atTop 0] with n h1 h2
      linarith [hb n])
  -- the dimensions
  obtain ⟨d', hd', hBd, -, h0⟩ := hc.exists_int (mem_univ ()) hB.isField hB.equation_eq_zero
    hB.mem_withLimits
  simp only [fun n => hc.charge_eq (hA n)] at hch
  have h2 := tendsto_nhds_unique hch (tendsto_const_nhds.sub
    (hB.tendsto_charge.add (tendsto_finsetSum _ fun k _ => hq k)))
  have h3 := hc.eq_add u x
  rw [finsum_eq_sum_of_fintype] at h3
  have h4 := Finset.sum_congr (rfl : (Finset.univ : Finset κ) = Finset.univ) fun k _ => he k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  have h5 : d = d' + 8 * m + ∑ k, (e k : ℤ) := by
    have h5 : (d : ℝ) = ((d' + 8 * m + ∑ k, (e k : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h5
  have h6 (k : κ) : (e k : ℤ) ≤ ∑ k, (e k : ℤ) :=
    Finset.single_le_sum (fun k _ => Int.natCast_nonneg _) (Finset.mem_univ k)
  have h7 : 0 ≤ ∑ k, (e k : ℤ) := Finset.sum_nonneg fun k _ => Int.natCast_nonneg _
  have h8 := h0 rfl
  obtain rfl : m = 0 := by omega
  refine ⟨⟨u, d', by omega, B, ⟨⟨hB.isField, hB.equation_eq_zero, rfl⟩, hB.mem_withLimits, hd'⟩,
    fun R δ => hB.eventually_norm_sub_le ht R⟩, fun k => ?_⟩
  have h9 : ((e k : ℤ) : ℝ) ≤ d := Int.cast_le.2 ((h6 k).trans (by omega))
  exact (hseg k).hasEndLimit (hW.isMorse k) (hc.isGrading k) (hi k)
    ((he k).trans_le (by exact_mod_cast h9)) hd hτ
    (tendsto_atTop_mono' l (f₁ := fun n => τ n / 2) ((htτ 0).mono fun n hn => by
      linarith) (hτ.atTop_div_const two_pos))
    (tendsto_atTop_mono (fun n => (by linarith [hb n] : τ n ≤ b n - τ n)) hτ)

/-- **The limits of solutions of small dimension** are solutions and trajectories, and their
dimensions are not larger, if each component of the manifold has an end. -/
theorem IsRegularUpTo.hasSmallLimits (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hW : W.IsRegularUpTo P d) (hd : d ≤ 7) {A : ℕ → M → FormSpace}
    (hA : ∀ n, ∃ x, ((), A n) ∈ P.problem.solutions (W.ofDimension P.problem x d)) :
    W.HasSmallLimits P (hyperfilter ℕ) ∅ Nat.cast A d := by
  have (k : κ) : Finite (N k).CriticalClass := (hW.isMorse k).finite
  obtain ⟨x, hx⟩ := Ultrafilter.eventually_exists_iff.1 (.of_forall hA)
  obtain ⟨ψ, -, h1, h2⟩ := exists_eventually_eq_self hx
  have h {τ : ℕ → ℝ} (hτ : Tendsto τ (hyperfilter ℕ) atTop) :=
    hW.exists_limit_of_eq hE hE' hM (hW.nonneg (h1 0)) hd h1 hτ
  obtain ⟨C, hC⟩ := hW.exists_lintegral_le hE hE'
  exact HasSmallLimits.congr (A := A ∘ ψ) ⟨⟨C, .of_forall fun n =>
    (setLIntegral_le_lintegral _ _).trans (hC (h1 n))⟩, (h (tendsto_natCast_atTop_atTop.mono_left
      Nat.hyperfilter_le_atTop)).1, fun ht _ => (h ht).2 _⟩ .rfl (h2.mono fun n hn => congrArg A hn)

/-- **Solutions of small dimension have regular limits** if each component of the manifold has an
end. -/
theorem IsRegularUpTo.hasRegularLimits (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hW : W.IsRegularUpTo P d) (hd : d ≤ 7) : W.HasRegularLimits P
      {A | ∃ x, ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x d)} where
  isSolution := fun ⟨x, hA⟩ => Perturbation.isSolution_of_problem hA.1
  exists_norm_le := fun ⟨x, hA⟩ => hA.1.isField.2
  exists_lintegral_le := (hW.exists_lintegral_le hE hE').imp fun C hC A ⟨x, hA⟩ => hC hA
  exists_limit hA := by
    obtain ⟨y, d', hd', B, hB, h⟩ := (hW.hasSmallLimits hE hE' hM hd hA).exists_limit
    exact ⟨B, P.isOntoAt (hW.isRegularTo y) ⟨hB.1, hB.2.1⟩ hB.2.2 hd', h⟩
  exists_limit_far {A k t} hA ht := by
    obtain ⟨s, s', d', hd', B, hB, h⟩ :=
      (hW.hasSmallLimits hE hE' hM hd hA).hasEndLimit ht fun h => h.elim
    exact ⟨B, (N k).perturbation.isOntoAt (hW.isRegularTo_perturbation k s s') ⟨hB.1, hB.2.1⟩
      hB.2.2 hd', h⟩

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
