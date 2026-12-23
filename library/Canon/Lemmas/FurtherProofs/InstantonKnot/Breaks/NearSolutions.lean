/-
Near solutions do not have smaller dimensions than solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ConstantDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.RegularFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.DimensionsFrom
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.InnerPart

/-!
# Near solutions

Connections which solve the equation of a family up to an error which is bounded and small off a set
of small volume do not have smaller dimensions than the solutions for the limit of the parameters.
For otherwise there would be a broken limit, and its dimensions add up.

## Main results

* `FurtherProofs.InstantonKnot.Family.IsAdapted.exists_forall_le`: the theorem.
* `FurtherProofs.InstantonKnot.Family.IsCylindrical.exists_hasDimensionsFrom`: the dimensions for
  equations which differ on a set of small volume.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ}
  {c₀ : (∀ k, (N k).CriticalClass) → ℝ} {c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ}
  {l₀ : Λ} {D : Set M}

/-- **Near solutions do not have smaller dimensions.** -/
theorem Family.IsAdapted.exists_forall_le (hP : P.IsAdapted W)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h₀ : W.HasIndices P.fixedTerm c₀) (hc : ∀ k, (N k).IsGrading (c k))
    (hadd : ∀ x y, c₀ y = c₀ x + ∑ᶠ k, if 0 < ε k then c k (x k) (y k) else c k (y k) (x k))
    (hl₀ : ∀ y, ((P.metric l₀).toFun y).PosDef) (hD : P.IsRigidOn l₀ D) {m : ℤ}
    (hm : ∀ A x, F.theory.IsField A → (P.problem C).equation (l₀, A) = 0 → A ∈ W.withLimits x →
      m ≤ 8 * F.charge A + c₀ x) (b : ℝ≥0) :
    ∃ δ > 0, ∀ᶠ l in 𝓝 l₀, ∀ A x, F.theory.IsField A → A ∈ W.withLimits x →
      (∀ y ∉ D, (P.problem C).equation (l, A) y = 0) →
      (∀ y ∈ D, ‖(P.problem C).equation (l, A) y‖ ≤ b) →
      T.volume {y ∈ D | δ < ‖(P.problem C).equation (l, A) y‖} ≤ ENNReal.ofReal δ →
        m ≤ 8 * F.charge A + c₀ x := by
  have := Fintype.ofFinite κ
  by_contra! h
  have h1 (n : ℕ) : ∃ l A x, dist l l₀ < (n + 1 : ℝ)⁻¹ ∧ F.theory.IsField A ∧ A ∈ W.withLimits x ∧
      (∀ y ∉ D, (P.problem C).equation (l, A) y = 0) ∧
      (∀ y ∈ D, ‖(P.problem C).equation (l, A) y‖ ≤ b) ∧
      T.volume {y ∈ D | (n + 1 : ℝ)⁻¹ < ‖(P.problem C).equation (l, A) y‖} ≤
        ENNReal.ofReal (n + 1 : ℝ)⁻¹ ∧ 8 * F.charge A + c₀ x < m := by
    have h2 : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    obtain ⟨l, ⟨A, x, h3⟩, hl⟩ := ((h _ h2).and_eventually (Metric.ball_mem_nhds l₀ h2)).exists
    exact ⟨l, A, x, hl, h3⟩
  choose l A x hl hA hx h0 hb hD0 hlt using h1
  -- the dimensions are integers
  have hint (n : ℕ) : 8 * F.charge (A n) + c₀ (x n) ≤ m - 1 := by
    obtain ⟨A₀, R, hA₀, hn, hk⟩ := hx n
    obtain ⟨R', hR'⟩ := hP.exists_forall_isSolutionAfter_of_notMem C hD.isCompact
    obtain ⟨d, -, hd⟩ := h₀.exists_hasDimension_of_constant (f := fun _ _ => ()) hN hP
      (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) hl₀ hA₀ hk
    have h2 := hlt n
    rw [QuaternionBundle.Ends.charge_eq hN hA₀ hn hk (hA n).1 fun k =>
      ⟨R', hR' (l n, A n) (hA n).1 (h0 n) k⟩] at h2 ⊢
    have h3 : 8 * F.charge A₀ + c₀ (x n) = ((d - finrank ℝ Λ : ℤ) : ℝ) := by
      push_cast
      rw [hd, finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero]
      ring
    rw [h3] at h2 ⊢
    have h4 : d - finrank ℝ Λ ≤ m - 1 := Int.le_sub_one_of_lt (by exact_mod_cast h2)
    exact_mod_cast h4
  -- a subsequence with the same limits
  obtain ⟨x₀, hx₀⟩ := Finite.exists_infinite_fiber x
  obtain ⟨φ, hφ, hφx⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hx₀))
  have hφ0 : Tendsto (fun n => (φ n + 1 : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) := by
    have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simp only [one_div] at h2
    exact (h2.comp hφ.tendsto_atTop).mono_left Nat.hyperfilter_le_atTop
  have hlφ : Tendsto (fun n => l (φ n)) (hyperfilter ℕ) (𝓝 l₀) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hl (φ n)).le) hφ0)
  have hD0φ : T.IsSmallOn b D (hyperfilter ℕ) fun n =>
      (P.problem C).equation (l (φ n), A (φ n)) := by
    refine ⟨.of_forall fun n => hb (φ n), fun δ hδ => (hφ0.eventually_le_const hδ).mono fun n hn =>
      (measure_mono ?_).trans ((hD0 (φ n)).trans (ENNReal.ofReal_le_ofReal hn))⟩
    exact fun y hy => ⟨hy.1, hn.trans_lt hy.2⟩
  obtain ⟨B, u, k, q, hB⟩ := hP.exists_isBrokenLimit_of_isRigidOn (C := C) (x := x₀)
    (z := fun n => (l (φ n), A (φ n))) hW hN
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) hlφ (fun n => hA (φ n)) hD
    (fun n => h0 (φ n)) hD0φ (fun n => (hφx n : x (φ n) = x₀) ▸ hx (φ n))
    ⟨(m - 1 - c₀ x₀) / 8, fun n => by
      have h2 := hint (φ n)
      rw [show x (φ n) = x₀ from hφx n] at h2
      show F.charge (A (φ n)) ≤ _
      linarith⟩
  -- the dimensions of the limit
  obtain ⟨t, -, h2, h3⟩ := hB.exists_isLimitBefore
  choose e he using fun j => (h3 j).exists_nat (hc j)
  have h4 : F.charge B + k + ∑ᶠ j, q j ≤ (m - 1 - c₀ x₀) / 8 :=
    le_of_tendsto hB.tendsto_charge (.of_forall fun n => by
      have h2 := hint (φ n)
      rw [show x (φ n) = x₀ from hφx n] at h2
      show F.charge (A (φ n)) ≤ _
      linarith)
  have h5 := hm B u h2.isField h2.equation_eq_zero h2.mem_withLimits
  have h6 := hadd u x₀
  rw [finsum_eq_sum_of_fintype] at h4 h6
  have h7 := Finset.sum_congr (rfl : (Finset.univ : Finset κ) = Finset.univ) fun j _ => he j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h7
  have h8 : (0 : ℝ) ≤ ∑ j, (e j : ℝ) := by positivity
  have h9 : (0 : ℝ) ≤ k := by positivity
  linarith

/-- **Equations which differ on a set of small volume** do not have solutions of smaller
dimensions. -/
theorem Family.IsCylindrical.exists_hasDimensionsFrom (hP : P.IsCylindrical W)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3) (hN : ∀ k, (N k).IsMorse)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {m : ℤ} (hm : P.HasDimensionsFrom W {l₀} m) (hD : P.IsRigidOn l₀ D) (b : ℝ≥0) (Λ' : Type*)
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] :
    ∃ δ > 0, ∀ᶠ l in 𝓝 l₀, ∀ (P' : Family F Λ') (l' : Λ') (S : Set M), P'.IsCylindrical W →
      P'.metric l' = P.metric l → S ⊆ D → T.volume S ≤ ENNReal.ofReal δ →
      (∀ A, F.IsConnection A → (∀ y ∉ S, P'.term l' A y = P.term l A y) ∧
        ∀ y, ‖P'.term l' A y - P.term l A y‖ ≤ b) →
      P'.HasDimensionsFrom W {l'} (m + finrank ℝ Λ' - finrank ℝ Λ) := by
  have := Fintype.ofFinite κ
  have (k : κ) := (hN k).finite
  have hNr (k : κ) := (hN k).isRegular
  have hS (N : SliceDatum J) : ∃ R, ∀ i, (N.cylinder.toEnd i).IsSliceTermAfter
      N.perturbation.toFun R :=
    ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  obtain ⟨c₀, c, h₀, hc, hc', hadd⟩ :=
    W.exists_hasIndices hE hE' hNr hP.isAdapted fun k => hS (N k)
  obtain ⟨δ, hδ, h⟩ := hP.isAdapted.exists_forall_le (C := fun _ _ => ()) hW hNr h₀
    (fun k => (hN k).isGrading hE' (hc k) (hc' k)) hadd (hP.posDef l₀) hD (m := m - finrank ℝ Λ)
    (fun A x hA he hx => by
      obtain ⟨d, hd, hd'⟩ := h₀.exists_hasDimension hNr hP.isAdapted
        (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) (z := (l₀, A)) (hP.posDef l₀)
          hA he hx
      have h1 : m ≤ d := hm (l₀, A) ⟨⟨hA, he, rfl⟩, hx, hd⟩ rfl
      rw [finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero] at hd'
      have h2 : (m : ℝ) ≤ d := by exact_mod_cast h1
      push_cast
      linarith) b
  refine ⟨δ, hδ, h.mono fun l hl P' l' S hP' hG hSD hSv hτ x d z hz hzl => ?_⟩
  obtain ⟨l'', A⟩ := z
  obtain rfl : l'' = l' := hzl
  obtain ⟨⟨hA, he, -⟩, hx, hd⟩ := hz
  obtain ⟨c₀', -, h₀', -⟩ := W.exists_hasIndices hE hE' hNr hP'.isAdapted fun k => hS (N k)
  obtain ⟨d', hd', hd''⟩ := h₀'.exists_hasDimension hNr hP'.isAdapted
    (F.theory.isCondition_of_subsingleton fun (_ : Λ') _ => ()) (z := (l'', A)) (hP'.posDef l'')
      hA he hx
  obtain rfl := QuaternionBundle.Ends.hasDimension_eq hd hd'
  obtain ⟨η, hη⟩ := (eventually_all.2 fun k => (N k).eventually_hasGap).exists
  have h1 : c₀' x = c₀ x := by
    rw [h₀'.eq_innerPart_add hNr hP'.isAdapted hη, h₀.eq_innerPart_add hNr hP.isAdapted hη]
  have he' (y : M) : (P.problem fun _ _ => ()).equation (l, A) y =
      -(P'.term l'' A y - P.term l A y) := by
    have h2 : F.theory.equation (P.metric l) A y + P'.term l'' A y = 0 := hG ▸ congrFun he y
    have h3 : (P.problem fun _ _ => ()).equation (l, A) y =
      F.theory.equation (P.metric l) A y + P.term l A y := rfl
    rw [h3, eq_neg_of_add_eq_zero_left h2]
    abel
  have h2 := hl A x hA hx (fun y hy => ?_) (fun y _ => ?_) ?_
  · rw [finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero, h1] at hd''
    push_cast at h2
    have h3 : ((m + finrank ℝ Λ' - finrank ℝ Λ : ℤ) : ℝ) ≤ d := by
      push_cast
      linarith
    exact_mod_cast h3
  · rw [he', (hτ A hA.1).1 y fun h => hy (hSD h), sub_self, neg_zero]
  · rw [he', norm_neg]
    exact (hτ A hA.1).2 y
  · refine (measure_mono fun y hy => ?_).trans hSv
    by_contra hyS
    have h3 := hy.2
    rw [he', (hτ A hA.1).1 y hyS, sub_self, neg_zero, norm_zero] at h3
    exact hδ.not_gt h3

end FurtherProofs.InstantonKnot
