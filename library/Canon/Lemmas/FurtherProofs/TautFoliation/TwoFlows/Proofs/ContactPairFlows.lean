/-
The two flows of a contact pair.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.ContactPair
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Proofs.GenericDiscs
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.CommonField
import Canon.Lemmas.FurtherProofs.TautFoliation.Recurrence
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.CommonLines
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.GuidedField
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Points

/-!
# The two flows of a contact pair

A contact pair on a closed three-manifold has a common field `X` whose flow returns.  Small discs
across `X` are met by every orbit.  Both contact forms are changed until their Reeb fields are equal
to `X` near the discs and near finitely many lines between them.  These fields are a pair of flows
with discs.

## Main results

* `FurtherProofs.TautFoliation.IsContactPair.exists_discPair`: the pair of flows.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {o : Manifold.Orientation (𝓡 3) M} {β α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : M → E}

/-- **The two flows of a contact pair**: Reeb fields with common bounds that are a pair of flows
with discs as small as one likes. -/
theorem IsContactPair.exists_discPair [Nonempty M] (h : IsContactPair o β α α')
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e) (hei : Function.Injective e)
    (hed : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) :
    ∃ k > 0, ∃ K > 0, ∃ L > 0, ∃ τ₀ > 0, ∀ C > 0, ∀ r₀ > 0, ∃ r ∈ Ioo 0 r₀, ∃ (N : ℕ)
      (P : DiscPair M N) (D : FlowDiscs M N)
      (l l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      2 ≤ N ∧ IsReebField o e k K P.discs.field l ∧ IsReebField (-o) e k K P.partner.field l' ∧
        IsSmallDiscs o e L τ₀ r D ∧ P.discs.chart = D.chart ∧ P.discs.halfHeight = D.halfHeight ∧
        P.discs.HasHits ∧ P.partner.toFlowDiscs.HasHits ∧
        P.discs.HasLongReturns e (C * r) ∧ P.partner.toFlowDiscs.HasLongReturns e (C * r) := by
  obtain ⟨X, hX, hXp⟩ := h.exists_field
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX
  have hX0 : ∀ x, X x ≠ 0 := fun x h0 => by
    have h1 := (hXp x).2.1
    rw [h0] at h1
    exact h1.ne' ((α x).map_coord_zero 0 rfl)
  have hrec : ∀ V : Set M, IsOpen V → V.Nonempty → ∀ T, ∃ x ∈ V, ∃ t ≥ T, φ t x ∈ V :=
    fun V hV hne T => exists_return_of_extDeriv h.isSmoothForm h.isContactForm.1 h.isPositiveAt
      (X := X) hX (fun x => (hXp x).1) (fun x => (hXp x).2.1) hφ.contMDiff hφ.map_zero hφ.map_add
      hφ.isIntegralCurve hV hne T
  obtain ⟨L, hL, τ₀, hτ₀, hdiscs⟩ := exists_genericDiscs o hφ hX hX0 he hei hed
  obtain ⟨l₁, c₁, hc₁, hl₁, hl₁α⟩ := h.exists_isContactForm he hX fun x => (hXp x).2.1
  obtain ⟨l₂, c₂, hc₂, hl₂, hl₂α⟩ := h.symm.exists_isContactForm he hX fun x => (hXp x).2.2
  obtain ⟨n, χ, a, b, ⟨hχ, hcov, hab⟩, k, hk, K, hK, hG⟩ := exists_guidedField hφ hX he hei hed
    h.isContactForm.1 (fun x => (hXp x).2.1) hc₁ hl₁ hl₁α (θ := τ₀ / 8) (by positivity)
  obtain ⟨n', χ', a', b', ⟨hχ', hcov', hab'⟩, k', hk', K', hK', hG'⟩ := exists_guidedField hφ hX
    he hei hed h.isContactForm_neg.1 (fun x => (hXp x).2.2) hc₂ hl₂ hl₂α (θ := τ₀ / 8)
    (by positivity)
  obtain ⟨τ₁, hτ₁, hset⟩ := exists_forall_eventually_settles hφ hX hχ hcov hab
  obtain ⟨τ₂, hτ₂, hset'⟩ := exists_forall_eventually_settles hφ hX hχ' hcov' hab'
  obtain ⟨τ₃, hτ₃, r₄, hr₄, htwo⟩ := exists_forall_two_le hφ he.continuous hei hL
  obtain ⟨τ, hτ, hττ₁, hττ₂, hττ₃, hττ₀⟩ : ∃ τ > 0, τ ≤ τ₁ ∧ τ ≤ τ₂ ∧ τ ≤ τ₃ ∧ τ ≤ τ₀ / 16 :=
    ⟨min τ₁ (min τ₂ (min τ₃ (τ₀ / 16))), by positivity, by simp⟩
  refine ⟨min k k', lt_min hk hk', max K K', lt_max_of_lt_left hK, L, hL, τ₀, hτ₀,
    fun C hC r₀ hr₀ => ?_⟩
  have hR : 0 < 2 * (C + L) := by positivity
  obtain ⟨C₁, hC₁, r₁, hr₁, hG⟩ := hG _ hR
  obtain ⟨C₂, hC₂, r₂, hr₂, hG'⟩ := hG' _ hR
  obtain ⟨δ, hδ, hleave⟩ := exists_forall_notMem hφ hX0 he.continuous hei hτ₀
  obtain ⟨r₃, hr₃, hdiscs⟩ := hdiscs (max C₁ C₂ + 2 * (C + L)) (by positivity) τ hτ
  obtain ⟨r, hr, hrr₀, hrr₁, hrr₂, hrr₃, hrr₄, hrτ, hrδ⟩ : ∃ r > 0, r < r₀ ∧ r < r₁ ∧ r < r₂ ∧
      r < r₃ ∧ r < r₄ ∧ r < τ ∧ 2 * (C + L) * r < δ := by
    refine Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀, Ioo_mem_nhdsGT hr₁, Ioo_mem_nhdsGT hr₂, Ioo_mem_nhdsGT hr₃,
      Ioo_mem_nhdsGT hr₄, Ioo_mem_nhdsGT hτ,
      Ioo_mem_nhdsGT (show 0 < δ / (2 * (C + L)) by positivity)] with r g0 g1 g2 g3 g4 g5 g6
    exact ⟨g0.1, g0.2, g1.2, g2.2, g3.2, g4.2, g5.2, (lt_div_iff₀' hR).1 g6.2⟩
  obtain ⟨N, D, rfl, rfl, hsmall, hfar, hit, hgen⟩ := hdiscs r ⟨hr, hrr₃⟩
  -- the functions by which the model turns, and the lines
  obtain ⟨hhits, hset⟩ := hset τ hττ₁ N D hit
  obtain ⟨hhits', hset'⟩ := hset' τ hττ₂ N D hit
  obtain ⟨m, ⟨hm, hm'⟩, hm0⟩ := ((hset.and hset').and (eventually_ne_atTop 0)).exists
  obtain ⟨Z, hZ, hZgen, hZw, hZl⟩ := FlowDiscs.exists_points (τ₀ := τ₀)
    (hsmall.halfHeight_le.trans hrτ.le) hit (fun i x hx t ht hxt => by
      rw [hsmall.chart_flow i x hx t ht hxt]
      simp) ((finite_setOf_pow_eq hm0 1).union (finite_setOf_pow_eq hm0 (-1)))
    (fun w hw => norm_eq_one_of_pow_eq hm0 hw) fun i w hw => hgen m hm0 i w hw
  -- the two fields
  obtain ⟨S, hSc, hS1, hS2, hnear, hsource⟩ :=
    hsmall.exists_balls he.continuous (by positivity) hfar
  have hZgen' : ∀ x ∈ Z, ∀ y ∈ Z, ∀ t, |t| ≤ 2 * (2 * τ + τ₀ / 8) → D.flow t x = y → t = 0 :=
    fun x hx y hy t ht => hZgen x hx y hy t (ht.trans (by linarith))
  obtain ⟨Y, l, U, hY, hYl, hYg, hU, hYX, hSU, hZU⟩ := hG r ⟨hr, hrr₁⟩ N S hSc hS1
    (fun i j hij x hx y hy => (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le).trans
      (hS2 i j hij x hx y hy)) Z (2 * τ) hZ (by positivity) hZgen'
  obtain ⟨Y', l', U', hY', hYl', hYg', hU', hYX', hSU', hZU'⟩ := hG' r ⟨hr, hrr₂⟩ N S hSc hS1
    (fun i j hij x hx y hy => (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le).trans
      (hS2 i j hij x hx y hy)) Z (2 * τ) hZ (by positivity) hZgen'
  obtain ⟨P, hPc, hPh, hPY, hPY'⟩ := D.exists_discPair hrec hm0 (fun i w hw => D.hasRimLine
    (norm_eq_one_of_pow_eq hm0 hw) hit fun t ht => hgen m hm0 i w hw t (by linarith)) hZw hZl hY hY'
    (hU.inter hU') (hYX.mono inter_subset_left) (hYX'.mono inter_subset_right)
    (fun i => (hsource i).trans (subset_inter (hSU i) (hSU' i)))
    (fun x hx t ht => ⟨hZU x hx t ht, hZU' x hx t ht⟩) fun B hBc hBh hB hBt => hB.elim
      (fun hB => hm B hBc hBh (hB ▸ hYg) hBt) fun hB => hm' B hBc hBh (hB ▸ hYg') hBt
  have hlong : ∀ F : FlowDiscs M N, F.chart = D.chart → (∀ i, ∀ x ∈ S i, F.field x = D.field x) →
      F.HasLongReturns e (C * r) := fun F hFc hF => by
    refine FlowDiscs.HasLongReturns.of_eqOn (τ := τ₀) D.isFlow D.contMDiff_field
      (fun i j hij x hx y hy => ?_) (fun i x hx y hy => hF i y (hnear i x (hFc ▸ hx) y hy))
      (fun i x hx => ?_) (hFc ▸ hsmall.chart_flow)
    · rw [hFc] at hx hy
      exact (mul_le_mul_of_nonneg_right (by linarith [hC₁.trans_le (le_max_left C₁ C₂)])
        hr.le).trans (hfar i j hij x hx y hy)
    · obtain ⟨t, ht, ht1⟩ := hleave N S hSc (fun i x hx y hy => (hS1 i x hx y hy).trans hrδ.le)
        (fun i j hij => disjoint_left.2 fun y hy hy' => by
          have h1 := hS2 i j hij y hy y hy'
          rw [dist_self] at h1
          exact h1.not_gt (mul_pos (lt_max_of_lt_left hC₁) hr)) x
      exact ⟨t, ht, not_lt.1 fun h => ht1 i (hnear i x (hFc ▸ hx) _ h)⟩
  have hN : 2 ≤ N := htwo r hrr₄ N (fun i => (D.chart i).source) hsmall.dist_le fun x => by
    obtain ⟨t, ht, i, hi⟩ := hit x
    exact ⟨t, ⟨ht.1, ht.2.trans hττ₃⟩, i, hi.1⟩
  refine ⟨r, ⟨hr, hrr₀⟩, N, P, D, l, l', hN, ?_, ?_, hsmall, hPc, hPh, hhits _ hPc hPh (hPY ▸ hYg),
    hhits' _ hPc hPh ?_, hlong _ hPc fun i x hx => ?_, hlong _ hPc fun i x hx => ?_⟩
  · rw [hPY]
    exact hYl.mono (min_le_left _ _) (le_max_left _ _)
  · rw [hPY']
    exact hYl'.mono (min_le_right _ _) (le_max_right _ _)
  · change IsGuided _ _ _ _ _ _ _ P.partner.field
    rwa [hPY']
  · rw [hPY]
    exact hYX (hSU i hx)
  · exact (congrFun hPY' x).trans (hYX' (hSU' i hx))

end FurtherProofs.TautFoliation

end
