/-
Functions on the space with zeros of one sign.
-/
import Canon.Lemmas.Manifold.SupportedMovePoints
import Canon.Lemmas.Topology.TwoZeros

/-!
# Zeros of one sign

Two zeros of opposite signs of a function from the space to itself are moved close together, and
there they cancel.  So a function with finitely many zeros, none of them degenerate, can be changed
on a compact set so that all its zeros have the same sign.

## Main results

* `FurtherProofs.Orbifold.exists_forall_ne_zero_of_pair`: two zeros cancel.
* `FurtherProofs.Orbifold.exists_contDiff_sign_det_eq`: zeros of one sign.
-/

open scoped ContDiff Topology
open Set Metric Manifold

noncomputable section

namespace FurtherProofs.Orbifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Two zeros of opposite signs cancel** in a connected open set without other zeros. -/
theorem exists_forall_ne_zero_of_pair {f : E3 → E3} (hf : Continuous f) {U : Set E3}
    (hU : IsOpen U) (hUc : IsPreconnected U) {a b : E3} (hab : a ≠ b) (ha : a ∈ U) (hb : b ∈ U)
    (h0 : ∀ x ∈ U, f x = 0 ↔ x = a ∨ x = b) {A B : E3 →L[ℝ] E3} (hA : HasFDerivAt f A a)
    (hB : HasFDerivAt f B b) (hdet : A.det * B.det < 0) :
    ∃ (g : E3 → E3) (L : Set E3), Continuous g ∧ IsCompact L ∧ L ⊆ U ∧ (∀ x ∉ L, g x = f x) ∧
      ∀ x ∈ U, g x ≠ 0 := by
  classical
  have hE : 1 < Module.finrank ℝ E3 := by simp
  -- a small ball about the first zero
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ha)
  obtain ⟨v, hv⟩ := exists_norm_eq E3 (by positivity : 0 ≤ r / 4)
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; positivity)
  have hball : closedBall (a - v) (3 * ‖v‖) ⊆ U := by
    refine (closedBall_subset_closedBall' ?_).trans hrU
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hv]
    linarith
  have hb' : a - v - v ∈ U \ {a} := by
    refine ⟨hball ?_, fun h => hv0 ?_⟩
    · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      linarith [norm_nonneg v]
    · have h1 : a - v - v = a := h
      have h2 : (2 : ℝ) • v = a - (a - v - v) := by module
      rw [h1, sub_self] at h2
      exact (smul_eq_zero_iff_right two_ne_zero).1 h2
  -- the second zero is moved into it
  obtain ⟨Θ, hΘ, hΘb⟩ := exists_isSupportedFamily_apply_eq (hU.sdiff (finite_singleton a).isClosed)
    (isPreconnected_diff_finite (I := 𝓘(ℝ, E3)) (Module.one_lt_rank_of_one_lt_finrank hE) hU hUc
      (fun p _ => BoundarylessManifold.isInteriorPoint) (finite_singleton a)) ⟨hb, hab.symm⟩ hb'
  obtain ⟨Ξ, hΞ, hΞΘ⟩ := hΘ.exists_inverse
  have hΞb : Ξ 1 (a - v - v) = b := by rw [← hΘb, (hΞΘ 1 b).1]
  have hΞa : Ξ 1 a = a := hΞ.eq_of_notMem 1 fun h => h.2 rfl
  have h1 : ∀ x ∈ U, f (Ξ 1 x) = 0 ↔ x = a ∨ x = a - v - v := fun x hx => by
    have h2 := (hΞ.bijective 1).1.eq_iff (a := x) (b := a)
    rw [hΞa] at h2
    rw [h0 _ ((hΞ.mono sdiff_subset).mapsTo 1 hx), ← hΞb, (hΞ.bijective 1).1.eq_iff, h2]
  have hdΞ := hΞ.det_fderiv_pos 1 (a - v - v)
  have hBΞ : HasFDerivAt (f ∘ Ξ 1) (B ∘L fderiv ℝ (Ξ 1) (a - v - v)) (a - v - v) :=
    HasFDerivAt.comp _ (by rwa [hΞb])
      ((hΞ.contDiff 1).differentiable (by simp) (a - v - v)).hasFDerivAt
  have hΞc := (hΞ.contDiff 1).continuous
  obtain ⟨-, -, -, C, hC, hCU, hfix⟩ := hΞ
  have hAΞ : HasFDerivAt (f ∘ Ξ 1) A a := hA.congr_of_eventuallyEq (by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => (hCU h).2 rfl] with x hx
      using congrArg f (hfix 1 x hx))
  -- the two zeros cancel
  obtain ⟨h, hh, hh0, hhf⟩ := TwoZeros.exists_extension_ne_zero (g := f ∘ Ξ 1) (m := a - v) hv0
    (hf.comp hΞc).continuousOn (fun y hy h => by
      rw [sub_add_cancel]
      exact (h1 y (hball hy)).1 h)
    (by rw [sub_add_cancel]; exact (h1 a ha).2 (.inl rfl)) ((h1 _ hb'.1).2 (.inr rfl))
    (by rwa [sub_add_cancel]) hBΞ (by
      have h2 : (B ∘L fderiv ℝ (Ξ 1) (a - v - v)).det = B.det * (fderiv ℝ (Ξ 1) (a - v - v)).det :=
        LinearMap.det_comp _ _
      rw [h2, ← mul_assoc]
      exact mul_neg_of_neg_of_pos hdet hdΞ)
  let D := closedBall (a - v) (3 * ‖v‖)
  have hsph : ∀ x ∈ frontier D, h x = f (Ξ 1 x) := fun x hx =>
    hhf ((frontier_closedBall _ (by simpa using hv0)).le hx)
  refine ⟨fun x => if x ∈ D then h x else f (Ξ 1 x), C ∪ D, continuous_if hsph
    (by rwa [ofPred_mem_eq, isClosed_closedBall.closure_eq]) (hf.comp hΞc).continuousOn,
      hC.union (isCompact_closedBall _ _), union_subset (hCU.trans sdiff_subset) hball,
        fun x hx => ?_, fun x hx => ?_⟩
  · exact (if_neg fun h => hx (.inr h)).trans (congrArg f (hfix 1 x fun h => hx (.inl h)))
  · by_cases hxD : x ∈ D
    · exact ne_of_eq_of_ne (if_pos hxD) (hh0 x hxD)
    · refine ne_of_eq_of_ne (if_neg hxD) fun h2 => hxD ?_
      obtain rfl | rfl := (h1 x hx).1 h2
      · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel]
        linarith [norm_nonneg v]
      · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        linarith [norm_nonneg v]

/-- All pairs of zeros of opposite signs cancel.  The function is not changed near the other
zeros. -/
private theorem exists_continuous_sign_eq {Z : Finset E3} {f : E3 → E3} (hf : Continuous f)
    (hZ : ∀ x, f x = 0 ↔ x ∈ Z) {G : E3 → E3 →L[ℝ] E3} (hG : ∀ z ∈ Z, HasFDerivAt f (G z) z)
    (hd : ∀ z ∈ Z, (G z).det ≠ 0) :
    ∃ (g : E3 → E3) (W : Finset E3) (L : Set E3) (s : SignType), Continuous g ∧ IsCompact L ∧
      Disjoint L W ∧ (∀ x ∉ L, g x = f x) ∧ (∀ x, g x = 0 ↔ x ∈ W) ∧ W ⊆ Z ∧ s ≠ 0 ∧
        ∀ z ∈ W, SignType.sign (G z).det = s := by
  classical
  induction hn : Z.card using Nat.strong_induction_on generalizing Z f with
  | _ n ih =>
  by_cases hs : ∃ s : SignType, s ≠ 0 ∧ ∀ z ∈ Z, SignType.sign (G z).det = s
  · obtain ⟨s, hs0, hs⟩ := hs
    exact ⟨f, Z, ∅, s, hf, isCompact_empty, empty_disjoint _, fun _ _ => rfl, hZ, subset_rfl, hs0,
      hs⟩
  push Not at hs
  obtain ⟨a, ha, ha1⟩ := hs 1 one_ne_zero
  obtain ⟨b, hb, hb1⟩ := hs (-1) (by decide)
  have ha' : (G a).det < 0 := (hd a ha).lt_or_gt.resolve_right fun h => ha1 (sign_pos h)
  have hb' : 0 < (G b).det := (hd b hb).lt_or_gt.resolve_left fun h => hb1 (sign_neg h)
  have hab : a ≠ b := fun h => by
    subst h
    exact ha'.not_gt hb'
  let Y := (Z.erase a).erase b
  have hY (x) : x ∈ Z ↔ x ∈ Y ∨ x = a ∨ x = b := by
    simp only [Y, Finset.mem_erase]
    by_cases hxa : x = a
    · simp [hxa, ha]
    · by_cases hxb : x = b
      · simp [hxb, hb]
      · simp [hxa, hxb]
  have haY : a ∉ Y := by simp [Y]
  have hbY : b ∉ Y := by simp [Y]
  obtain ⟨g, L, hg, hL, hLY, hgf, hg0⟩ := exists_forall_ne_zero_of_pair hf
    (U := (Y : Set E3)ᶜ) Y.finite_toSet.isClosed.isOpen_compl (by
      rw [compl_eq_univ_sdiff]
      exact isPreconnected_diff_finite (I := 𝓘(ℝ, E3)) (Module.one_lt_rank_of_one_lt_finrank
        (by simp)) isOpen_univ isPreconnected_univ (fun p _ => BoundarylessManifold.isInteriorPoint)
          Y.finite_toSet) hab haY hbY
    (fun x hx => by
      rw [hZ, hY]
      exact or_iff_right hx) (hG a ha) (hG b hb) (mul_neg_of_neg_of_pos ha' hb')
  have hYZ : Y ⊆ Z := fun x hx => (hY x).2 (.inl hx)
  have hgY : ∀ x ∈ Y, g =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hLY h hx] with y hy using hgf y hy
  obtain ⟨g', W, L', s, hg', hL', hLW, hgg', hW, hWY, hs0, hs'⟩ := ih Y.card (by
      rw [← hn]
      exact Finset.card_lt_card ⟨hYZ, fun h => haY (h ha)⟩) hg (fun x => ⟨fun h => by
        by_contra hx
        exact hg0 x hx h, fun hx => by
          rw [(hgY x hx).self_of_nhds, hZ]
          exact hYZ hx⟩) (fun z hz => (hG z (hYZ hz)).congr_of_eventuallyEq (hgY z hz))
    (fun z hz => hd z (hYZ hz)) rfl
  exact ⟨g', W, L ∪ L', s, hg', hL.union hL', disjoint_union_left.2
    ⟨disjoint_left.2 fun x hx hxW => hLY hx (hWY hxW), hLW⟩, fun x hx =>
      (hgg' x fun h => hx (.inr h)).trans (hgf x fun h => hx (.inl h)), hW, hWY.trans hYZ, hs0, hs'⟩

/-- **Zeros of one sign**: a smooth function with finitely many zeros, none of them degenerate, is
changed on a compact set so that all its zeros are not degenerate and have the same sign. -/
theorem exists_contDiff_sign_det_eq {f : E3 → E3} (hf : ContDiff ℝ ∞ f)
    (hfin : {x | f x = 0}.Finite) (hd : ∀ x, f x = 0 → (fderiv ℝ f x).det ≠ 0) :
    ∃ (g : E3 → E3) (L : Set E3) (s : SignType), ContDiff ℝ ∞ g ∧ IsCompact L ∧
      (∀ x ∉ L, g x = f x) ∧ s ≠ 0 ∧ ∀ x, g x = 0 → SignType.sign (fderiv ℝ g x).det = s := by
  obtain ⟨g, W, L, s, hg, hL, hLW, hgf, hW, hWZ, hs0, hs⟩ := exists_continuous_sign_eq
    (Z := hfin.toFinset) hf.continuous (by simp) (G := fderiv ℝ f)
    (fun z _ => (hf.differentiable (by simp) z).hasFDerivAt)
    fun z hz => hd z (by simpa using hz)
  have hWo : IsOpen (W : Set E3)ᶜ := W.finite_toSet.isClosed.isOpen_compl
  obtain ⟨L', hL', hLL', hLW'⟩ := exists_compact_between hL hWo fun x hx => disjoint_left.1 hLW hx
  obtain ⟨c, hc, hcg⟩ := hL'.exists_forall_le' (f := fun x => ‖g x‖) hg.norm.continuousOn (a := 0)
    fun x hx => norm_pos_iff.2 fun h => hLW' hx ((hW x).1 h)
  obtain ⟨h, hh, hhg, hhS, -⟩ := hg.exists_contDiff_approx_and_eqOn ⊤ continuous_const (fun _ => hc)
    isOpen_interior.isClosed_compl (hL.isClosed.isOpen_compl.mem_nhdsSet.2 (compl_subset_compl.2
      hLL')) (hf.contDiffOn.congr hgf)
  have h1 : ∀ x ∉ L', h =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hL'.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (hhS fun h => hy (interior_subset h)).trans (hgf y fun h => hy (interior_subset (hLL' h)))
  refine ⟨h, L', s, hh, hL', fun x hx => (h1 x hx).self_of_nhds, hs0, fun x hx => ?_⟩
  have hxL : x ∉ L' := fun h2 => by
    have h3 := hhg x
    rw [hx, dist_zero_left] at h3
    exact h3.not_ge (hcg x h2)
  rw [(h1 x hxL).fderiv_eq]
  refine hs x ((hW x).1 ?_)
  rwa [hgf x fun h => hxL (interior_subset (hLL' h)), ← (h1 x hxL).self_of_nhds]

end FurtherProofs.Orbifold
