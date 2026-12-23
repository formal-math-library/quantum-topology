/-
Solutions on product ends tend exponentially to a critical point after a gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.SliceQuiet
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ExpLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearSlice
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlowNeckEnds

/-!
# Limits of solutions on product ends

On a product end let the perturbation be a slice term with a quiet system of flat connections.  Then
a solution of finite energy which is near the connection `x k` on late slices has a transform which
tends exponentially to a transform of `x k`.  The gauge transformation of the slices is needed: in
general it does not extend to the manifold.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem.exists_hasExpLimit`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N]
  [T2Space N] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {s : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {S : SliceTerm hf q}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsManifold J ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace N] [BorelSpace N] in
/-- Constant forms in the frame of the manifold. -/
theorem IsProductPart.apply_eq_of_isConstantAt {O : Set ℝ} (h : IsProductPart G f e O s R j)
    {X : Fin 4 → M → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]} {t : ℝ} (hX : IsConstantAt R j X β t) (y : N)
    (i : Fin 4) :
    X i (j (t, y)) = ∑ l : Fin 3, R y l.succ i • β l y := by
  have h1 : X i (j (t, y)) = ∑ k, R y k i • productForm R j X k (t, y) := by
    simp only [productForm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_column_mul_column (h.turn_mem y), ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h1, Fin.sum_univ_succ, (hX y).1, smul_zero, zero_add]
  exact Finset.sum_congr rfl fun l _ => by rw [(hX y).2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsManifold J ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace N] [BorelSpace N] in
/-- Forms which are constant in the frame of the manifold. -/
theorem IsProductPart.isConstantAt_of_apply_eq {O : Set ℝ} (h : IsProductPart G f e O s R j)
    {X : Fin 4 → M → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]} {t : ℝ}
    (hX : ∀ y i, X i (j (t, y)) = ∑ l : Fin 3, R y l.succ i • β l y) :
    IsConstantAt R j X β t := fun y => by
  have h1 : ∀ k, productForm R j X k (t, y) =
      ∑ l : Fin 3, (if k = l.succ then (1 : ℝ) else 0) • β l y := fun k => by
    simp only [productForm, hX, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_row_mul_row (h.turn_mem y)]
  refine ⟨(h1 0).trans (Finset.sum_eq_zero fun l _ => ?_), fun l => (h1 _).trans (by simp)⟩
  rw [if_neg (Fin.succ_ne_zero l).symm, zero_smul]

/-- **Limits of solutions.** -/
theorem SliceTerm.IsQuietSystem.exists_hasExpLimit (hS : S.IsQuietSystem x)
    (h : IsProductEnd G f e s R j) (ht : IsTwist e q) (ht' : IsTwist f q) (hs : Continuous s)
    (hP : P.IsEndTerm S s R j fun _ => 1) (hA : IsConnection I q A)
    (hi : Integrable (energyDensity he A) (frameVolume e)) {c : ℝ}
    (h0 : ∀ y, c < s y → ∀ i, selfDualCurvature he A i y + P.toFun A i y = 0) {k : κ}
    (hk : IsAsymptotic q hf R j A (x k)) (t₀ : ℝ) :
    ∃ u ∈ gaugeGroup J q, ∃ g ∈ gaugeGroup I q, (∀ y, s y ≤ t₀ → g y = 1) ∧
      HasExpLimit s R j (gaugeTransform e g A) (gaugeTransform f u (x k)) := by
  obtain ⟨ε₀, hε₀, δ, hδ, K, H⟩ := hS.exists_near_Ici
  obtain ⟨a, ha, hB⟩ := hP.exists_isSlowSolution h ht ht' hs.measurable hA hi (c := max c t₀)
    (fun y hy => h0 y ((le_max_left _ _).trans_lt hy)) hε₀
  have ha0 : 0 < a := (le_max_left _ _).trans_lt ha
  have hat : t₀ < a := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ha
  obtain ⟨k', w, hws, hw, hk'⟩ := H _ a hB
  -- the two critical points are equivalent
  have hkk' : IsGaugeEquivalent f q (x k) (x k') := by
    obtain ⟨ρ, hρ, hρ0⟩ := (((eventually_isGaugeEquivalent_of_near hf ht' (hS.isCritical k).1
      (hS.isCritical k').1).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
        self_mem_nhdsWithin).exists
    obtain ⟨b, hb, hkb⟩ := hk ρ hρ0
    have h2 : Tendsto (fun t => K * Real.exp (-δ * (t - a))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t => -δ * (t - a)) atTop atBot :=
        (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.2 hδ)
      simpa using (Real.tendsto_exp_atBot.comp h3).const_mul K
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := (((eventually_ge_atTop (a + 1)).and (eventually_ge_atTop b)).and
      (h2.eventually (ge_mem_nhds hρ0))).exists
    obtain ⟨v, hv, hvk⟩ := (hkb t ht2).exists_gauge
    have h4 := (h.isProductPart.isConnectionPath he ht ht' hA (φ := fun _ => t) contDiff_const
      fun _ => hb.trans_le ht2).isConnection 0
    exact hρ _ _ v (w t) h4 h4 hv (hw t) hvk (fun i y => ((hk' t ht1).norm_sub_le i y).trans ht3)
      (by simpa using hρ0.le)
  obtain ⟨u', hu', huk⟩ := hkk'
  obtain ⟨X, hX, hXc⟩ := h.isProductPart.exists_isConnection he ht ht' hs isOpen_Ioi
    (isClosed_Ici (a := a + 1)) (Ici_subset_Ioi.2 (by linarith)) (hS.isCritical k').1
  obtain ⟨v, hv, hv1⟩ := h.isProductPart.exists_near_of_isQuietSlice he ht' hA hws hw
    (Z := Ici (a + 1)) (Ici_subset_Ioi.2 (by linarith)) hk'
  have hv2 := fun z (hz : a + 1 ≤ s z) => hv1 X z hz (hXc _ hz)
  have hv3 : ∀ z, a + 1 ≤ s z → ∀ i, ‖gaugeTransform e v A i z -
      ∑ l : Fin 3, R (j.symm z).2 l.succ i • x k' l (j.symm z).2‖ ≤
        2 * K * Real.exp (δ * a) * Real.exp (-δ * s z) := fun z hz i => by
    have hz0 : 0 < s z := by linarith
    obtain ⟨y, hy⟩ := h.exists_eq hz0
    have hy' : j.symm z = (s z, y) := by
      conv_lhs => rw [← hy, j.left_inv (h.mem_source (p := (s z, y)) hz0)]
    have h1 := h.isProductPart.apply_eq_of_isConstantAt (hXc _ hz) y i
    rw [hy] at h1
    rw [hy', ← h1]
    refine (PiLp.norm_apply_le (toForm (gaugeTransform e v A - X) z) i).trans
      ((hv2 z hz).2.2.1.trans_eq ?_)
    rw [mul_assoc (2 * K), ← Real.exp_add, mul_assoc]
    ring_nf
  obtain ⟨v', hv', g, hg, hg1, hlim⟩ := h.exists_hasExpLimit he hf ht ht' hs hA (hS.isCritical k').1
    hv (c := a + 1) (by linarith) (fun z hz => ⟨(hv2 z hz).1, (hv2 z hz).2.1⟩) hδ hv3
  refine ⟨u' * v', mul_mem hu' hv', g, hg, fun y hy => hg1 y (by linarith), ?_⟩
  rwa [gaugeTransform_mul (hu'.1.mdifferentiable (by simp)) (hv'.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hu'), huk]

end FurtherProofs.PropertyP
