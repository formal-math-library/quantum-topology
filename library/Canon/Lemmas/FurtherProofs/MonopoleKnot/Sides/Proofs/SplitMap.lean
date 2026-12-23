/-
The map of a product context, made constant on the side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Laws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SwapComplexity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SwapEdge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SwapFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.DualCurves
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Complexity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MirrorContext
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Smaller fibres from a product context

The map of a product context turns outside the side, which is the product of a surface and an
interval.  Made constant on the side, in one direction at the upper end and in the other at the
lower end, it has a smaller fibre.  Its class is that of the first map without a map that turns once
across the side.

## Main results

* `MonopoleKnot.Sides.exists_isConnectedFibre_swapped`: the map with the smaller fibre.
* `MonopoleKnot.Sides.exists_eq_mul_exp`: its class.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Complex (exp I)
open AlgebraicTopology (eulerCharacteristic)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP InstantonKnot

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A connected regular fibre of complexity at least two has genus at least two. -/
theorem isConnectedFibre_of_two_le [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (oN : Manifold.Orientation (𝓡 3) N) {E : N → ℂ} (hE : IsCircleMap E)
    (hr : ∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) (hc : IsConnected {x | E x = 1})
    (hg : 2 ≤ complexity E) : IsConnectedFibre E := by
  obtain ⟨T, _, _, _, _, _, _, J, r, hJ, hr'⟩ := exists_isCollar hE.contMDiff hE.norm_eq_one hr hc
  obtain ⟨oT⟩ := hJ.nonempty_orientation hr'.le hE.contMDiff oN
  obtain ⟨n, hT⟩ := exists_isOfType oT
  rw [hJ.complexity_eq, hT.eulerCharacteristic_eq_of_punctured] at hg
  obtain ⟨e⟩ := hJ.nonempty_homeomorph
  exact ⟨hE, hr, hc, (hasDualCurves_of_two_le hT (by push_cast at hg; omega)).of_homeomorph
    ((Homeomorph.Set.univ T).trans e)⟩

/-- Every component of the part of a connected space where a function is not positive contains a
zero of the function, if there is one. -/
private theorem exists_mem_component {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] {q : X → ℝ} (hq : Continuous q) (h0 : ∃ x, q x = 0) {x : X}
    (hx : x ∈ {x | q x ≤ 0}) : ∃ y ∈ connectedComponentIn {x | q x ≤ 0} x, q y = 0 := by
  by_contra! h1
  have hC : IsPreconnected (connectedComponentIn {x | q x ≤ 0} x) :=
    isPreconnected_connectedComponentIn
  have hxC := mem_connectedComponentIn hx
  have h2 : connectedComponentIn {x | q x ≤ 0} x = connectedComponentIn {x | q x < 0} x :=
    (hC.subset_connectedComponentIn hxC fun y hy => lt_of_le_of_ne
      (connectedComponentIn_subset {x | q x ≤ 0} x hy) (h1 y hy)).antisymm
        (connectedComponentIn_mono _ fun y (hy : q y < 0) => hy.le)
  have h3 : IsClopen (connectedComponentIn {x | q x ≤ 0} x) :=
    ⟨isClosed_of_closure_subset (hC.closure.subset_connectedComponentIn (subset_closure hxC)
      (closure_minimal (connectedComponentIn_subset _ _) (isClosed_le hq continuous_const))),
      h2 ▸ (isOpen_lt hq continuous_const).connectedComponentIn⟩
  obtain ⟨y, hy⟩ := h0
  exact h1 y (h3.eq_univ ⟨x, hxC⟩ ▸ mem_univ y) hy

/-- The sign of the angle next to the side. -/
private theorem im_nonpos_iff {h X : N → ℝ} {E : N → ℂ} {ρ : ℝ → ℝ} {δ η M : ℝ} {Φ : ℝ → N → N}
    {V : (x : N) → TangentSpace (𝓡 3) x} (B : IsSwapBand h X E ρ δ η M Φ V) {x : N}
    (hx : 0 ≤ h x) : ((E x).im ≤ 0 ↔ 0 ≤ X x) ∧ (0 ≤ (E x).im ↔ X x ≤ 0) := by
  obtain ⟨h1, h2⟩ := B.apply_eq x (neg_le_iff_add_nonneg.2 (add_nonneg hx B.pos.le))
  have h3 : X x ∈ Icc (-(π / 2)) (π / 2) := abs_le.1 h1.le
  have h4 : (0 : ℝ) ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨neg_nonpos.2 Real.pi_div_two_pos.le, Real.pi_div_two_pos.le⟩
  have h5 := Real.strictMonoOn_sin.le_iff_le h4 h3
  have h6 := Real.strictMonoOn_sin.le_iff_le h3 h4
  rw [Real.sin_zero] at h5 h6
  rw [h2, Complex.neg_im, Complex.exp_ofReal_mul_I_im, neg_nonpos, neg_nonneg]
  exact ⟨h5, h6⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {u : S × ℝ → N} {q q' : S → ℝ} {h : N → ℝ} {a b E : N → ℂ} {μ : ℝ → ℝ}

/-- **The smaller fibre.**  The map of a product context is turned to a constant in one direction at
the upper end of the side and in the other at the lower end. -/
theorem exists_isConnectedFibre_swapped (oS : Manifold.Orientation (𝓡 2) S)
    (oN : Manifold.Orientation (𝓡 3) N) (H : IsProductContext u q q' h a b E) (hq : IsFlip q)
    (hq' : IsFlip q') (hg : 2 ≤ complexity E + eulerCharacteristic S) :
    ∃ X ρ δ η M Φ V κ, IsSwapBand h X E ρ δ η M Φ V ∧ {x | -δ ≤ h x} ⊆ range u ∧
      (∀ x, -δ ≤ h x → h x ≤ 0 → (κ x = 1 ∧ ∃ s, ∃ t ≥ 1, u (s, t) = x) ∨
        κ x = -1 ∧ ∃ s, ∃ t ≤ -1, u (s, t) = x) ∧ IsConnectedFibre (swapped h X E ρ κ) ∧
      complexity (swapped h X E ρ κ) = complexity E + eulerCharacteristic S := by
  classical
  have hh := H.isCompactSide.contMDiff
  have hu := H.isOpenEmbedding
  have hz := H.apply_eq_zero_iff
  have T := H.toTurnsOutside
  have hO : u '' {p | p.2 ≠ 0} ∈ 𝓝ˢ {x | h x = 0} :=
    (hu.isOpenMap _ (isOpen_ne_fun continuous_snd continuous_const)).mem_nhdsSet.2 fun x hx => by
      obtain ⟨s, t, -, rfl⟩ := (H.nonneg_iff x).1 (Eq.ge hx)
      refine ⟨(s, t), ?_, rfl⟩
      rcases (hz _).1 hx with h2 | h2 <;> simp only at h2 <;> simp [h2]
  obtain ⟨X, ρ, δ, η, M, Φ, V, B, hB⟩ := exists_isSwapBand T hO
  -- the sign of the end
  let κ : N → ℝ := fun x => if ∃ p : S × ℝ, 0 < p.2 ∧ u p = x then 1 else -1
  have hκ1 : ∀ s t, 0 < t → κ (u (s, t)) = 1 := fun s t ht => if_pos ⟨(s, t), ht, rfl⟩
  have hκ2 : ∀ s t, t ≤ 0 → κ (u (s, t)) = -1 := fun s t ht => if_neg fun ⟨p, hp, e⟩ =>
    (hu.injective e ▸ hp).not_ge ht
  have hκ : ∀ x, |h x| ≤ δ → (∀ᶠ y in 𝓝 x, κ y = 1) ∨ ∀ᶠ y in 𝓝 x, κ y = -1 := fun x hx => by
    obtain ⟨⟨s, t⟩, ht, rfl⟩ := hB hx
    rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h2 | h2
    · refine Or.inr ?_
      filter_upwards [hu.isOpenMap.image_mem_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds (show (s, t).2 < 0 from h2))]
      rintro _ ⟨⟨s', t'⟩, h3, rfl⟩
      exact hκ2 _ _ h3.le
    · refine Or.inl ?_
      filter_upwards [hu.isOpenMap.image_mem_nhds
        ((isOpen_lt continuous_const continuous_snd).mem_nhds (show 0 < (s, t).2 from h2))]
      rintro _ ⟨⟨s', t'⟩, h3, rfl⟩
      exact hκ1 _ _ h3
  -- the complexity
  obtain ⟨e1, e2⟩ := H.eulerCharacteristic_edge oS hq hq'
    (fun x hx => B.apply_eq x (by rw [hx]; exact neg_nonpos.2 B.pos.le)) fun s =>
      ⟨hκ1 s 1 one_pos, hκ2 s (-1) (by norm_num)⟩
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := Canon.isOrientableManifold_of_manifoldOrientation oN.toOther
  have hc : complexity (swapped h X E ρ κ) = complexity E + eulerCharacteristic S := by
    have h2 := B.complexity_eq T hN (κ := fun _ => -1) fun _ _ => Or.inr (.of_forall fun _ => rfl)
    rw [B.complexity_neg_one T, e2] at h2
    rw [B.complexity_eq T hN hκ, e1, h2]
    ring
  -- the parts of the edge which belong to the fibre
  have hX0 : ∀ x, 0 ≤ h x → (E x).im = 0 → X x = 0 := fun x hx h2 =>
    ((im_nonpos_iff B hx).2.1 h2.ge).antisymm ((im_nonpos_iff B hx).1.1 h2.le)
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hpart : ∀ (r : ℝ) (p : S → ℝ), Continuous p → (∃ s, p s = 0) → (∀ s, h (u (s, r)) = 0) →
      (∀ s, (κ (u (s, r)) * X (u (s, r)) ≤ 0 ↔ p s ≤ 0) ∧ (p s = 0 → X (u (s, r)) = 0)) →
      ∀ s, κ (u (s, r)) * X (u (s, r)) ≤ 0 →
      (connectedComponentIn {y | h y = 0 ∧ κ y * X y ≤ 0} (u (s, r)) ∩ {y | X y = 0}).Nonempty := by
    intro r p hp hp0 hr hpX s hs
    obtain ⟨s', h2, h3⟩ := exists_mem_component hp hp0 ((hpX s).1.1 hs)
    refine ⟨u (s', r), (isPreconnected_connectedComponentIn.image (fun s => u (s, r))
      (hu.continuous.comp (by fun_prop)).continuousOn).subset_connectedComponentIn
        ⟨s, mem_connectedComponentIn ((hpX s).1.1 hs), rfl⟩ ?_ ⟨s', h2, rfl⟩, (hpX s').2 h3⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hr t, (hpX t).1.2 (connectedComponentIn_subset {s | p s ≤ 0} s ht)⟩
  have hedge : ∀ x, h x = 0 → κ x * X x ≤ 0 →
      (connectedComponentIn {y | h y = 0 ∧ κ y * X y ≤ 0} x ∩ {y | X y = 0}).Nonempty := by
    intro x hx
    obtain ⟨s, t, -, rfl⟩ := (H.nonneg_iff x).1 hx.ge
    rcases (hz _).1 hx with h2 | h2 <;> simp only at h2 <;> subst h2
    · have h3 : ∀ s, h (u (s, -1)) = 0 := fun s => (hz _).2 (Or.inl rfl)
      refine hpart (-1) q' hq'.contMDiff.continuous hq'.exists_eq_zero h3
        (fun s => ⟨?_, fun h4 => hX0 _ (h3 s).ge ((H.sign_left s).2.1 h4)⟩) s
      rw [hκ2 s (-1) (by norm_num), neg_one_mul, neg_nonpos, ← (im_nonpos_iff B (h3 s).ge).1,
        ← not_lt, ← (H.sign_left s).1, not_lt]
    · have h3 : ∀ s, h (u (s, 1)) = 0 := fun s => (hz _).2 (Or.inr rfl)
      refine hpart 1 q hq.contMDiff.continuous hq.exists_eq_zero h3
        (fun s => ⟨?_, fun h4 => hX0 _ (h3 s).ge ((H.sign_right s).2.1 h4)⟩) s
      rw [hκ1 s 1 one_pos, one_mul, ← (im_nonpos_iff B (h3 s).ge).2, ← not_lt, ← (H.sign_right s).1,
        not_lt]
  have hA : IsConnected {x | h x < 0 ∧ E x = -1} := by
    refine ⟨?_, H.isPreconnected_level⟩
    obtain ⟨s, hs⟩ := hq.exists_eq_zero
    have h2 : h (u (s, 1)) = 0 := (hz _).2 (Or.inr rfl)
    refine closure_nonempty_iff.1 ⟨_, T.mem_closure_level h2 ?_⟩
    exact (eq_neg_one_iff (H.norm_eq_one _) (H.re_neg _ h2.ge)).2 ((H.sign_right s).2.1 hs)
  have hσ := B.isCircleMap T hκ
  refine ⟨X, ρ, δ, η, M, Φ, V, κ, B, fun x hx => ?_, fun x hx hx0 => ?_,
    isConnectedFibre_of_two_le oN hσ.1 hσ.2 (B.isConnected T hκ hA hedge) (hc ▸ hg), hc⟩
  · rcases le_or_gt 0 (h x) with h2 | h2
    · obtain ⟨s, t, -, rfl⟩ := (H.nonneg_iff x).1 h2
      exact ⟨_, rfl⟩
    · obtain ⟨p, -, rfl⟩ := hB (show |h x| ≤ δ from abs_le.2 ⟨hx, h2.le.trans B.pos.le⟩)
      exact ⟨_, rfl⟩
  · obtain ⟨⟨s, t⟩, -, rfl⟩ := hB (show |h x| ≤ δ from abs_le.2 ⟨hx, by linarith [B.pos]⟩)
    have h2 : t ≤ -1 ∨ 1 ≤ t := by
      by_contra! h3
      have h4 := hx0.antisymm ((H.nonneg_iff _).2 ⟨s, t, ⟨h3.1.le, h3.2.le⟩, rfl⟩)
      exact ((hz _).1 h4).elim h3.1.ne' h3.2.ne
    rcases h2 with h2 | h2
    · exact Or.inr ⟨hκ2 _ _ (h2.trans (by norm_num)), s, t, h2, rfl⟩
    · exact Or.inl ⟨hκ1 _ _ (zero_lt_one.trans_le h2), s, t, h2, rfl⟩

/-- **The class of the map of a product context** is the sum of that of a map `θ`, which turns once
across the side, and that of a map `σ` with a smaller connected fibre. -/
theorem exists_eq_mul_exp (oS : Manifold.Orientation (𝓡 2) S) (oN : Manifold.Orientation (𝓡 3) N)
    (H : IsProductContext u q q' h a b E) (hq : IsFlip q) (hq' : IsFlip q')
    (hg : 2 ≤ complexity E + eulerCharacteristic S) (hμ : ContDiff ℝ ∞ μ)
    (h0 : ∀ t ≤ 1 / 2, μ t = 0) (h1 : ∀ t ≥ 1, μ t = 1) :
    ∃ (θ σ : N → ℂ) (f : N → ℝ), IsCircleMap θ ∧ (∀ s t, θ (u (s, t)) = exp (2 * π * μ t * I)) ∧
      (∀ y ∉ range u, θ y = 1) ∧ (∀ y, h y < 0 → θ y = 1) ∧ IsConnectedFibre σ ∧
      complexity σ = complexity E + eulerCharacteristic S ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x, E x = θ x * σ x * exp (f x * I)) ∧
      ∀ s t, |t| ≤ 1 / 2 → σ (u (s, t)) = -1 ∧ f (u (s, t)) = 0 := by
  have hh := H.isCompactSide.contMDiff
  have hu := H.isOpenEmbedding
  obtain ⟨X, ρ, δ, η, M, Φ, V, κ, B, hB, hend, hσ, hc⟩ :=
    exists_isConnectedFibre_swapped oS oN H hq hq' hg
  let m : N → ℝ := extend u (fun p => μ p.2) 0
  have hm : ∀ s t, m (u (s, t)) = μ t := fun s t => hu.injective.extend_apply _ _ (s, t)
  have hm0 : ∀ y ∉ range u, m y = 0 := fun y hy => extend_apply' _ _ _ hy
  have hms : ∀ y ∈ range u, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ m y := by
    rintro _ ⟨p, rfl⟩
    exact (H.isLocalDiffeomorph p).contMDiffAt_comp_iff.1
      (((hμ.contMDiff.comp contMDiff_snd) p).congr_of_eventuallyEq (.of_forall fun p => hm p.1 p.2))
  have hout : ∀ y ∉ range u, ∀ᶠ z in 𝓝 y, h z < -δ := fun y hy =>
    hh.continuous.continuousAt.eventually_lt_const (not_le.1 fun h2 => hy (hB h2))
  have hmh : ∀ y, h y ≤ 0 → exp ((2 * π * m y : ℝ) * I) = 1 ∧
      ρ (h y) * (π * κ y - X y) + (ρ (h y) * (X y + π - 2 * π * m y) - π) = -π := by
    intro y hy
    rcases le_or_gt (-δ) (h y) with h2 | h2
    · rcases hend y h2 hy with ⟨h3, s, t, ht, rfl⟩ | ⟨h3, s, t, ht, rfl⟩
      · rw [hm, h1 t ht, h3]
        exact ⟨by simp, by ring⟩
      · rw [hm, h0 t (ht.trans (by norm_num)), h3]
        exact ⟨by simp, by ring⟩
    · have h3 : m y = 0 ∨ m y = 1 := by
        by_cases hyu : y ∈ range u
        · obtain ⟨⟨s, t⟩, rfl⟩ := hyu
          rw [hm]
          exact (le_or_gt t (1 / 2)).imp (h0 t) fun h3 => h1 t (not_lt.1 fun h4 => (not_lt.2
            ((H.nonneg_iff _).2 ⟨s, t, ⟨le_trans (by norm_num) h3.le, h4.le⟩, rfl⟩))
                (h2.trans_le (neg_nonpos.2 B.pos.le)))
        · exact Or.inl (hm0 y hyu)
      rw [B.eq_zero _ h2.le]
      refine ⟨?_, by ring⟩
      rcases h3 with h3 | h3 <;> simp [h3]
  refine ⟨fun x => exp ((2 * π * m x : ℝ) * I), swapped h X E ρ κ,
    fun x => ρ (h x) * (X x + π - 2 * π * m x) - π, ⟨fun y => ?_, fun y => ?_⟩, fun s t => ?_,
    fun y hy => ?_, fun y hy => (hmh y hy.le).1, hσ, hc, fun y => ?_, fun x => ?_, fun s t ht => ?_⟩
  · by_cases hy : y ∈ range u
    · exact (Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff.contMDiffAt.comp y
          (contMDiffAt_const.mul (hms y hy))
    · refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hout y hy] with z hz using (hmh z (hz.le.trans (neg_nonpos.2 B.pos.le))).1
  · exact Complex.norm_exp_ofReal_mul_I _
  · simp only [hm]
    push_cast
    rfl
  · simp only [hm0 y hy]
    simp
  · by_cases hy : y ∈ range u
    · exact ((B.contDiff.contMDiff.comp hh y).mul ((B.contMDiff_angle.contMDiffAt.add
        contMDiffAt_const).sub (contMDiffAt_const.mul (hms y hy)))).sub contMDiffAt_const
    · refine (contMDiffAt_const (c := -π)).congr_of_eventuallyEq ?_
      filter_upwards [hout y hy] with z hz
      rw [B.eq_zero _ hz.le, zero_mul, zero_sub]
  · beta_reduce
    rcases le_or_gt (h x) 0 with hx | hx
    · obtain ⟨h2, h3⟩ := hmh x hx
      rw [h2, swapped, if_pos hx, one_mul, mul_assoc, ← Complex.exp_add, ← add_mul,
        ← Complex.ofReal_add, h3]
      simp [Complex.exp_neg]
    · rw [swapped, if_neg hx.not_ge, B.eq_one _ hx.le, (B.apply_eq x
        (neg_le_iff_add_nonneg.2 (add_nonneg hx.le B.pos.le))).2,
        one_mul, mul_assoc, neg_one_mul, mul_neg, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  · obtain ⟨h2, h3⟩ := H.apply_eq s t ht
    obtain ⟨h4, h5⟩ := im_nonpos_iff B (h2 ▸ zero_le_one)
    have h6 : (E (u (s, t))).im = 0 := by rw [h3]; simp
    refine ⟨by rw [swapped, if_neg (by rw [h2]; norm_num)], ?_⟩
    beta_reduce
    rw [h2, B.eq_one 1 zero_le_one, (h5.1 h6.ge).antisymm (h4.1 h6.le), hm, h0 t (le_of_abs_le ht)]
    ring

end FurtherProofs.MonopoleKnot.Sides
