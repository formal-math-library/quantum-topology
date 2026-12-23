/-
A tube pushed through the meridian region of another one slides over it.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Collar
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Tube
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Down

/-!
# A crossing in a meridian region is a slide

In a tube about a circle let the meridian region over a short arc of the normal directions be the
thickened square less the circle, the angle of the square being the angle of the tube.  A tube
which runs there over the line `y = -3` and afterwards over the graph of `slideGraph` is slid
over the tube of the circle: bending the region into a collar of the circle gives the slide.

## Main definitions

* `HandleCalculus.Cerf.meridianMap T a ε c μ`: the meridian region.

## Main results

* `HandleCalculus.Cerf.exists_isSlide_of_meridianCrossing`: it is a slide, up to isotopies and
  changes of parameters.
* `HandleCalculus.Cerf.eqvGen_isKeptMove_of_meridianCrossing`: hence the nodes are joined by
  moves which are no births.
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- A meridian region of a tube: over the angles of the normal coordinate within `μ` of that of
`c`, the angle of the tube is that of the square. -/
def meridianMap {α : Type*} (T : ℝ × ℂ → α) (a ε : ℝ) (c : ℂ) (μ : ℝ) (p : ℂ × ℝ) : α :=
  T (a + ε * p.1.arg, c * ((‖p.1‖ : ℂ) * Complex.exp ((μ * p.2 : ℝ) * Complex.I)))

/-- Far from the hole the bend is the meridian region. -/
theorem bendMap_eq_meridianMap {α : Type*} (T : ℝ × ℂ → α) (a ε : ℝ) (c : ℂ) (η μ : ℝ)
    {p : ℂ × ℝ} (h : 9 / 5 ≤ ‖p.1‖) : bendMap T a ε c η μ p = meridianMap T a ε c μ p := by
  rw [bendMap, meridianMap, bend_of_ge η μ h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {S : Set M} {m : ℕ} {T : Fin m → ℝ × ℂ → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Closed tubes of any radius are compact. -/
theorem IsTubeSystem.isCompact_tube_image (hT : IsTubeSystem S T) (i : Fin m) (r : ℝ) :
    IsCompact (T i '' (univ ×ˢ closedBall (0 : ℂ) r)) := by
  have e : T i '' (univ ×ˢ closedBall (0 : ℂ) r) =
      T i '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : ℂ) r) := by
    refine (image_subset_iff.2 ?_).antisymm (image_mono (prod_mono (subset_univ _) Subset.rfl))
    rintro ⟨s, w⟩ ⟨-, hw⟩
    obtain ⟨s', hs', e⟩ := hT.exists_mem_Icc i s w
    exact ⟨(s', w), ⟨hs', hw⟩, e.symm⟩
  rw [e]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image (hT.contMDiff i).continuous

variable [T2Space M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- **A crossing in a meridian region is a slide.**  A tube pushed through a meridian region of
the tube `j`, whose node tube is narrower, is slid over it, up to isotopies and changes of
parameters of the tubes. -/
theorem exists_isSlide_of_meridianCrossing {N : Node M} (hN : N.IsRegular)
    {T' : Fin N.count → ℝ × ℂ → M} (hT' : IsTubeSystem N.level T') {T : ℝ × ℂ → M}
    (hT : IsTubeSystem N.level fun _ : Fin 1 => T) {i j : Fin N.count} (hij : i ≠ j) {l : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hj : ∀ s w, N.tube j (s, w) = T (s, shrinkDisc l w))
    (hkeep : ∀ k, k ≠ i → T' k = N.tube k) {a ε μ : ℝ} {c : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hc : c ≠ 0) (hμ : |μ| ≤ 1) (hμ0 : μ ≠ 0)
    (hdis : ∀ k, k ≠ i → k ≠ j → ∀ p ∈ crossingDomain, p.1 ≠ 0 → ∀ s w, ‖w‖ ≤ 1 →
      meridianMap T a ε c μ p ≠ N.tube k (s, w))
    (hwin : ∀ p ∈ crossingDomain, p.1 ≠ 0 → ∀ s w, ‖w‖ ≤ 1 →
      N.tube i (s, w) = meridianMap T a ε c μ p →
        ∃ (x : ℝ) (k : ℤ), |x| < 8 ∧ s = x / 16 + k * (2 * Real.pi))
    (hform : ∀ (x : ℝ) (w : ℂ), |x| < 8 → ‖w‖ ≤ 1 →
      N.tube i (x / 16, w) = meridianMap T a ε c μ (⟨x, -3 + w.re / 8⟩, w.im / 8) ∧
      T' i (x / 16, w) = meridianMap T a ε c μ (⟨x, slideGraph x + w.re / 8⟩, w.im / 8))
    (hout : ∀ s w, ‖w‖ ≤ 1 → (∀ k : ℤ, 4 / 16 ≤ |s - k * (2 * Real.pi)|) →
      T' i (s, w) = N.tube i (s, w)) :
    ∃ N₁ N₂ : Node M,
      Relation.EqvGen
        (fun A B : Node M => A.IsRegular ∧ B.IsRegular ∧ (A.IsTubeIsotopy B ∨ A.IsReparam B))
        N N₁ ∧
      N₁.IsRegular ∧ N₂.IsRegular ∧ N₁.IsSlide N₂ ∧
      Relation.EqvGen
        (fun A B : Node M => A.IsRegular ∧ B.IsRegular ∧ (A.IsTubeIsotopy B ∨ A.IsReparam B))
        N₂ (N.withTube T') := by
  have hN' : (N.withTube T').IsRegular := hN.withTube hT'
  set L : Set M := (⋃ k ∈ {k | k ≠ j}, N.tube k '' (univ ×ˢ closedBall (0 : ℂ) 2)) ∪
    T' i '' (univ ×ˢ closedBall (0 : ℂ) 2)
  have hL : IsClosed L := ((toFinite _).isCompact_biUnion fun k _ =>
    hN.isTubeSystem.isCompact_tube_image k 2).isClosed.union
      (hT'.isCompact_tube_image i 2).isClosed
  have hcore : ∀ t, T (t, 0) = N.tube j (t, 0) := fun t => by
    rw [hj t 0, show shrinkDisc l 0 = 0 by simp [shrinkDisc]]
  obtain ⟨δ, hδ, hav⟩ := hT.exists_radius_notMem hL fun _ t => by
    rintro (h | ⟨⟨s, w⟩, -, e⟩)
    · simp only [mem_iUnion] at h
      obtain ⟨k, hk, ⟨s, w⟩, -, e⟩ := h
      exact hk (hN.isTubeSystem.injective k j s t w 0 (e.trans (hcore t))).1
    · refine hij (hT'.injective i j s t w 0 ?_).1
      rw [e, hkeep j hij.symm, hcore]
  have hav₁ : ∀ k, k ≠ j → ∀ s w t z, ‖w‖ ≤ 2 → ‖z‖ < δ → N.tube k (s, w) ≠ T (t, z) :=
    fun k hk s w t z hw hz e => hav 0 t z hz
      (.inl (mem_biUnion hk ⟨(s, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, e⟩))
  have hav₂ : ∀ k, k ≠ j → ∀ s w t z, ‖w‖ ≤ 2 → ‖z‖ < δ → T' k (s, w) ≠ T (t, z) := by
    intro k hk s w t z hw hz e
    rcases eq_or_ne k i with rfl | hki
    · exact hav 0 t z hz (.inr ⟨(s, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, e⟩)
    · exact hav₁ k hk s w t z hw hz (by rw [← hkeep k hki]; exact e)
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  set η := min 1 (δ / (8 * ‖c‖))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηc : 8 * η * ‖c‖ ≤ δ := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (δ / (8 * ‖c‖)))
    linarith
  obtain ⟨hreg, hmove⟩ := eqvGen_sameHandles_collar hN hT hl hl1 hj hδ hav₁ (a := a) hc hη hηc
    hμ hμ0 hε
  obtain ⟨hreg', hmove'⟩ := eqvGen_sameHandles_collar hN' hT hl hl1
    (fun s w => (congrFun (hkeep j hij.symm) (s, w)).trans (hj s w)) hδ hav₂ (a := a) hc hη
    hηc hμ hμ0 hε
  -- the values of the bend
  have hval : ∀ p ∈ slideDomain, (∃ t z, ‖z‖ < δ ∧ bendMap T a ε c η μ p = T (t, z)) ∨
      ∃ q ∈ crossingDomain, q.1 ≠ 0 ∧ bendMap T a ε c η μ p = meridianMap T a ε c μ q := by
    intro p hp
    have hr : 0 < ‖p.1‖ := lt_trans (by norm_num) hp.1
    rcases norm_bend_lt_or_mem_sector (δ := δ / ‖c‖) hη hη1
        (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), le_div_iff₀ hcn]; linarith) hμ hμ0 hr
        hp.2.2.2 with h | ⟨R, θ, hR, hRle, hθ, e⟩
    · exact .inl ⟨_, _, by rw [norm_mul, mul_comm]; exact (lt_div_iff₀ hcn).1 h, rfl⟩
    · set ζ : ℂ := ((R / ‖p.1‖ : ℝ) : ℂ) * p.1
      have hpos : 0 < R / ‖p.1‖ := by positivity
      have hre : |p.1.re| ≤ ‖p.1‖ := Complex.abs_re_le_norm _
      have him : |p.1.im| ≤ ‖p.1‖ := Complex.abs_im_le_norm _
      have hbound : ∀ x, |x| ≤ ‖p.1‖ → |x| < 8 → |R / ‖p.1‖ * x| < 8 := fun x hx hx8 => by
        rw [abs_mul, abs_of_pos hpos, div_mul_eq_mul_div, div_lt_iff₀ hr]
        rcases hRle with h | h <;> nlinarith [abs_nonneg x]
      have hτ : |θ / μ| < 1 := by rwa [abs_div, div_lt_one (abs_pos.2 hμ0)]
      refine .inr ⟨(ζ, θ / μ), ⟨?_, ?_, hτ⟩,
        mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (norm_pos_iff.1 hr), ?_⟩
      · simpa [ζ] using hbound _ hre hp.2.1
      · simpa [ζ] using hbound _ him hp.2.2.1
      · have hn : ‖ζ‖ = R := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
            div_mul_cancel₀ _ hr.ne']
        simp only [bendMap, meridianMap, ζ, Complex.arg_real_mul _ hpos, e]
        rw [show (‖((R / ‖p.1‖ : ℝ) : ℂ) * p.1‖ : ℝ) = R from hn, mul_div_cancel₀ θ hμ0]
  -- the slide between the bent nodes
  set U := Function.update (fun k p => N.tube k (p.1, squeeze p.2)) j (collarTube T a ε c η μ)
  set U' := Function.update (fun k p => T' k (p.1, squeeze p.2)) j (collarTube T a ε c η μ)
  have hU : ∀ k, k ≠ j → ∀ s w, ‖w‖ ≤ 1 → U k (s, w) = N.tube k (s, w) := fun k hk s w hw => by
    simp [U, Function.update_of_ne hk, squeeze_of_norm_le hw]
  have hU' : ∀ k, k ≠ j → ∀ s w, ‖w‖ ≤ 1 → U' k (s, w) = T' k (s, w) := fun k hk s w hw => by
    simp [U', Function.update_of_ne hk, squeeze_of_norm_le hw]
  refine ⟨_, _, hmove, hreg, hreg', ⟨rfl, rfl, Equiv.refl _, i, j, bendMap T a ε c η μ, hij,
    (contMDiffOn_bendMap hT hε).mono slideDomain_subset_bendRegion,
    (injOn_bendMap hT hε hη hη1 hμ hμ0 hc).mono slideDomain_subset_bendRegion,
    fun p hp => injective_mfderiv_bendMap hT hε hη hη1 hμ hμ0 hc
      (slideDomain_subset_bendRegion hp),
    fun p _ => hT.mem 0 _, fun (k : Fin N.count) hki hkj => ?_, fun (k : Fin N.count) hki => ?_,
    fun s w hw => ?_, fun s w hw h => ?_, fun x w hx hw => ?_, fun s w hw hs => ?_⟩,
    .symm _ _ hmove'⟩
  · change Disjoint _ (U k '' (univ ×ˢ closedBall (0 : ℂ) 1))
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨⟨s, w⟩, ⟨-, hw⟩, e⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [hU k hkj s w hw] at e
    rcases hval p hp with ⟨t, z, hz, e'⟩ | ⟨q, hq, hq0, e'⟩
    · exact hav₁ k hkj s w t z (hw.trans one_le_two) hz (e.trans e')
    · exact hdis k hki hkj q hq hq0 s w hw (e'.symm.trans e.symm)
  · change U' k = U k
    rcases eq_or_ne k j with rfl | hkj
    · simp [U, U']
    · simp [U, U', Function.update_of_ne hkj, hkeep k hki]
  · change U j (s, w) = _
    simp only [U, Function.update_self, collarTube, squeeze_of_norm_le hw, bendMap, planarTube]
    have hρ : 0 < 1 + w.re / 8 := by
      have := (abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1
      linarith
    set z := (((1 + w.re / 8 : ℝ)) : ℂ) * (Circle.exp s : ℂ)
    have hn : ‖z‖ = 1 + w.re / 8 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ.le]
    have hexp : Circle.exp z.arg = Circle.exp s := by
      refine Circle.ext ?_
      rw [circleExp_arg (norm_pos_iff.1 (hn ▸ hρ)), hn, mul_div_assoc,
        mul_comm, div_mul_cancel₀]
      exact Complex.ofReal_ne_zero.2 hρ.ne'
    rw [hn, apply_add_sign_mul (hT.periodic 0) hε hexp]
  · obtain ⟨p, hp, e⟩ := h
    change bendMap T a ε c η μ p = U i (s, w) at e
    rw [hU i hij s w hw] at e
    rcases hval p hp with ⟨t, z, hz, e'⟩ | ⟨q, hq, hq0, e'⟩
    · exact absurd (e.symm.trans e') (hav₁ i hij s w t z (hw.trans one_le_two) hz)
    · exact hwin q hq hq0 s w hw (e.symm.trans e')
  · have hbd := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    obtain ⟨h1, h2⟩ := hform x w hx hw
    refine ⟨?_, ?_⟩
    · change U i (x / 16, w) = _
      rw [hU i hij _ w hw, h1, bendMap_eq_meridianMap]
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      show 9 / 5 ≤ |-3 + w.re / 8|
      rw [le_abs]; right; linarith
    · change U' i (x / 16, w) = _
      rw [hU' i hij _ w hw, h2, bendMap_eq_meridianMap]
      rcases le_or_gt 2 |x| with hx2 | hx2
      · exact le_trans (by linarith) ((Complex.abs_re_le_norm _).trans' hx2)
      · refine le_trans ?_ (Complex.abs_im_le_norm _)
        show 9 / 5 ≤ |slideGraph x + w.re / 8|
        have : (1 : ℝ) ≤ (9 - x ^ 2) / 5 := by nlinarith [sq_abs x, abs_nonneg x]
        rw [slideGraph, Real.smoothTransition.one_of_one_le this, le_abs]
        left; linarith
  · change U' i (s, w) = U i (s, w)
    rw [hU' i hij s w hw, hU i hij s w hw]
    exact hout s w hw hs

omit [IsManifold (𝓡 4) ∞ M] in
/-- A tube pushed through a meridian region of the tube `j`, whose node tube is narrower, is
slid over it: the two nodes are joined by moves which are no births. -/
theorem eqvGen_isKeptMove_of_meridianCrossing {N : Node M} (hN : N.IsRegular)
    {T' : Fin N.count → ℝ × ℂ → M} (hT' : IsTubeSystem N.level T') {T : ℝ × ℂ → M}
    (hT : IsTubeSystem N.level fun _ : Fin 1 => T) {i j : Fin N.count} (hij : i ≠ j) {l : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hj : ∀ s w, N.tube j (s, w) = T (s, shrinkDisc l w))
    (hkeep : ∀ k, k ≠ i → T' k = N.tube k) {a ε μ : ℝ} {c : ℂ} (hε : ε = 1 ∨ ε = -1)
    (hc : c ≠ 0) (hμ : |μ| ≤ 1) (hμ0 : μ ≠ 0)
    (hdis : ∀ k, k ≠ i → k ≠ j → ∀ p ∈ crossingDomain, p.1 ≠ 0 → ∀ s w, ‖w‖ ≤ 1 →
      meridianMap T a ε c μ p ≠ N.tube k (s, w))
    (hwin : ∀ p ∈ crossingDomain, p.1 ≠ 0 → ∀ s w, ‖w‖ ≤ 1 →
      N.tube i (s, w) = meridianMap T a ε c μ p →
        ∃ (x : ℝ) (k : ℤ), |x| < 8 ∧ s = x / 16 + k * (2 * Real.pi))
    (hform : ∀ (x : ℝ) (w : ℂ), |x| < 8 → ‖w‖ ≤ 1 →
      N.tube i (x / 16, w) = meridianMap T a ε c μ (⟨x, -3 + w.re / 8⟩, w.im / 8) ∧
      T' i (x / 16, w) = meridianMap T a ε c μ (⟨x, slideGraph x + w.re / 8⟩, w.im / 8))
    (hout : ∀ s w, ‖w‖ ≤ 1 → (∀ k : ℤ, 4 / 16 ≤ |s - k * (2 * Real.pi)|) →
      T' i (s, w) = N.tube i (s, w)) :
    Relation.EqvGen Node.IsKeptMove N (N.withTube T') := by
  obtain ⟨N₁, N₂, hl₁, h₁, h₂, hs, hl₂⟩ := exists_isSlide_of_meridianCrossing hN hT' hT hij
    hl hl1 hj hkeep hε hc hμ hμ0 hdis hwin hform hout
  have he : ∀ A B : Node M, A.IsRegular ∧ B.IsRegular ∧ (A.IsTubeIsotopy B ∨ A.IsReparam B) →
      A.IsKeptMove B := fun A B h =>
    ⟨h.1, h.2.1, .inr (h.2.2.elim .inl fun h => .inr (.inl h))⟩
  exact .trans _ _ _ (Relation.EqvGen.mono he _ _ hl₁)
    (.trans _ _ _ (.rel _ _ ⟨h₁, h₂, .inr (.inr (.inr hs))⟩)
      (Relation.EqvGen.mono he _ _ hl₂))

end HandleCalculus.Cerf

end
