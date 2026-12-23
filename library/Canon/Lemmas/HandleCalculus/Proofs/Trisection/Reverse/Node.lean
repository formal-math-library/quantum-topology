/-
The node of the reversed field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldChain
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Existence
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Belt
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush

/-!
# Turning a field upside down

The opposite field of a pseudo-gradient with a node is a pseudo-gradient of the negative function
and has a node too: its cut is an upper cut with the opposite sign, and its tubes are the belt
tubes of the boxes of the old node in that cut.

## Main results

* `Canon.IsPseudoGradient.neg_field`: the opposite field.
* `HandleCalculus.Trisect.hasCrossedBoxes_of_isFieldNode`: the boxes of a node and an upper cut.
* `HandleCalculus.Trisect.exists_isFieldNode_neg`: the node of the opposite field.
* `HandleCalculus.Trisect.isGenericField_neg`: the opposite of a generic field is generic.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- The opposite field is a pseudo-gradient of the negative function. -/
theorem _root_.Canon.IsPseudoGradient.neg_field {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    {X : M → EuclideanSpace ℝ (Fin n)} (h : IsPseudoGradient f X) :
    IsPseudoGradient (fun x => -f x) fun x => -X x := by
  refine ⟨h.contMDiff_field.neg_section, fun p hp => ?_, fun x hx => ?_⟩
  · simp [h.eq_zero p (isCriticalPoint_neg_iff.1 hp)]
  · rw [isCriticalPoint_neg_iff] at hx
    rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) x =
      -differential (𝓡 n) 𝓘(ℝ, ℝ) f x from mfderiv_neg]
    simpa using h.pos x hx

end HandleCalculus.Cerf

namespace HandleCalculus.Trisect

open HandleCalculus.Cerf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}
  {f : M → ℝ} {v : M → ℝ}

/-- The zeros of the opposite field are those of the field, with complementary indices. -/
theorem isLinearZero_neg_iff {p : M} {i : ℕ} :
    IsLinearZero (fun x => -X x) p i ↔ i ≤ 4 ∧ IsLinearZero X p (4 - i) := by
  refine ⟨fun h => ⟨h.1, by simpa using h.neg⟩, fun ⟨hi, h⟩ => ?_⟩
  simpa [Nat.sub_sub_self hi] using h.neg

variable [T2Space M] [CompactSpace M]

/-- The boxes of a node have crossed sides for its cut and any upper cut. -/
theorem hasCrossedBoxes_of_isFieldNode (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hN : IsFieldNode X φ N) (hv : IsFlowCut X v)
    (hv2 : ∀ p i, IsLinearZero X p i → (v p < 0 ↔ i ≤ 2))
    {c : Fin N.count → ℂ × ℂ → M} (hc : ∀ i, IsFlowBox φ (c i))
    (hcen : ∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p)
    (hside : ∀ i s w, ∃ t, φ t (c i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w)) :
    HasCrossedBoxes X φ N.cut v c := by
  have par : ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ∃ s w, ((Circle.exp s : ℂ), squash w) = q :=
    fun q h1 h2 => by
      refine ⟨Complex.arg q.1, unsquash q.2, Prod.ext ?_ (squash_unsquash h2)⟩
      show (Circle.exp (Complex.arg q.1) : ℂ) = q.1
      have := Complex.norm_mul_exp_arg_mul_I q.1
      rw [h1, Complex.ofReal_one, one_mul] at this
      rw [Circle.coe_exp, this]
  refine
    { isConvergentFlow_of_isPseudoGradient hf hX hN.isFlow hN.isLinearZero with
      cut_low := hN.isFlowCut
      cut_high := hv
      low_neg_iff := hN.neg_iff
      high_neg_iff := hv2
      isFlowBox := hc
      zero_iff := hcen
      crossed := fun i q h1 h2 => ?_
      once := fun i j q q' h1 h2 h1' h2' t e => ?_ }
  · obtain ⟨s, w, rfl⟩ := par q h1 h2
    obtain ⟨t, ht⟩ := hside i s w
    exact ⟨t, ht ▸ hN.isTubeSystem.mem i _⟩
  · obtain ⟨s, w, rfl⟩ := par q h1 h2
    obtain ⟨s', w', rfl⟩ := par q' h1' h2'
    obtain ⟨u, hu⟩ := hside i s w
    obtain ⟨u', hu'⟩ := hside j s' w'
    have h0 : φ (u' + t + -u) (N.tube i (s, w)) = N.tube j (s', w') := by
      rw [hN.isFlow.map_add, ← hu, hN.isFlow.neg_apply, hN.isFlow.map_add, e, hu']
    have ht : u' + t + -u = 0 := hN.isFlowCut.eq_of_zero hN.isFlow (x := N.tube i (s, w))
      (by rw [h0]; exact hN.isTubeSystem.mem j _)
      (by rw [hN.isFlow.map_zero]; exact hN.isTubeSystem.mem i _)
    rw [ht, hN.isFlow.map_zero] at h0
    obtain ⟨rfl, rfl, k, hk⟩ := hN.isTubeSystem.injective _ _ _ _ _ _ h0
    refine ⟨rfl, Prod.ext ?_ rfl⟩
    show (Circle.exp s : ℂ) = Circle.exp s'
    rw [(Circle.exp_eq_exp.2 ⟨k, by linarith⟩ : Circle.exp s = Circle.exp s')]

/-- **The node of the opposite field**: the negative upper cut with the belt tubes of the boxes. -/
theorem exists_isFieldNode_neg (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hN : IsFieldNode X φ N) (hv : IsFlowCut X v)
    (hv2 : ∀ p i, IsLinearZero X p i → (v p < 0 ↔ i ≤ 2)) :
    ∃ c : Fin N.count → ℂ × ℂ → M, HasCrossedBoxes X φ N.cut v c ∧
      (∀ i s w, ∃ t, φ t (c i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w)) ∧
      IsFieldNode (fun x => -X x) (fun t => φ (-t))
        ⟨fun x => -v x, N.count, fun i => beltTube φ v (c i)⟩ := by
  obtain ⟨c, hc, hdis, hcen, hside⟩ := hN.exists_boxes
  have hB := hasCrossedBoxes_of_isFieldNode hf hX hN hv hv2 hc hcen hside
  refine ⟨c, hB, hside, ?_⟩
  have hbelt := hB.isTubeSystem_beltTube
  refine
    { contMDiff_field := hX.contMDiff_field.neg_section
      isFlow := hN.isFlow.reverse
      isLinearZero := fun p hp => ?_
      isFlowCut := hB.isFlowCut_neg
      neg_iff := fun p i hp => ?_
      noConnection := fun x p q i hp hi hq hbot htop => ?_
      isTubeSystem := { hbelt with mem := fun i z => neg_eq_zero.2 (hbelt.mem i z) }
      exists_boxes := ⟨fun i => beltBox (c i), fun i => isFlowBox_beltBox (hc i),
        fun i j hij => (hdis hij).mono ?_ ?_, fun p => ?_, fun i s w => ?_⟩ }
  · obtain ⟨i, hi⟩ := hN.isLinearZero p (neg_eq_zero.1 hp)
    exact ⟨4 - i, hi.neg⟩
  · obtain ⟨hi4, hp'⟩ := isLinearZero_neg_iff.1 hp
    show -v p < 0 ↔ i ≤ 1
    have h0 := hv.ne_zero_of_field_eq_zero hp'.field_eq_zero
    rw [neg_lt_zero, ← not_le, le_iff_lt_or_eq, or_iff_left h0, hv2 p _ hp']
    omega
  · obtain ⟨hi4, hp'⟩ := isLinearZero_neg_iff.1 hp
    obtain ⟨-, hq'⟩ := isLinearZero_neg_iff.1 hq
    have htop' : Tendsto (fun t => φ t x) atTop (𝓝 p) := by
      simpa [comp_def] using hbot.comp tendsto_neg_atTop_atBot
    have hbot' : Tendsto (fun t => φ t x) atBot (𝓝 q) := by
      simpa [comp_def] using htop.comp tendsto_neg_atBot_atTop
    rcases hi.lt_or_eq with hlt | rfl
    · refine absurd htop' (not_tendsto_of_isFlowCut hN.isFlowCut hN.isFlow ?_
        ((hN.neg_iff p _ hp').2 (by omega)) hbot')
      exact (hN.isFlowCut.ne_zero_of_field_eq_zero hq'.field_eq_zero).lt_or_gt.resolve_left
        fun h => absurd ((hN.neg_iff q _ hq').1 h) (by norm_num)
    · have e := hN.noConnection x q p 2 hq' le_rfl hp' hbot' htop'
      have hfix : Tendsto (fun t => φ t x) atBot (𝓝 p) := tendsto_const_nhds.congr fun t => by
        rw [e, hN.isFlow.eq_self_of_field_eq_zero hN.contMDiff_field hp'.field_eq_zero]
      rw [e, tendsto_nhds_unique hfix hbot']
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(z.2, z.1), ⟨hz.2, hz.1⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(z.2, z.1), ⟨hz.2, hz.1⟩, rfl⟩
  · rw [isLinearZero_neg_iff, and_iff_right (by norm_num), hcen p]
    rfl
  · obtain ⟨t, ht⟩ := hB.exists_flow_belt i (s, w)
    refine ⟨t, ?_⟩
    show φ (-t) (beltBox (c i) (boxSide (s, w))) = _
    rw [← ht, hN.isFlow.neg_apply]

/-- The opposite of a generic field is generic. -/
theorem isGenericField_neg (h : IsGenericField X) : IsGenericField fun x => -X x := by
  obtain ⟨⟨f, hf, hX⟩, φ, N, hN⟩ := h
  obtain ⟨v, hv, hv2⟩ := exists_cut_two hf hX hN
  obtain ⟨c, -, -, hN'⟩ := exists_isFieldNode_neg hf hX hN hv hv2
  exact ⟨⟨fun x => -f x, hf.neg, hX.neg_field⟩, _, _, hN'⟩

end HandleCalculus.Trisect

end
