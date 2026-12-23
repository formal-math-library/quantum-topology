import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Grading
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Critical
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.LineLimits
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Symmetric
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Transport
import Canon.Lemmas.FurtherProofs.SeidelSmith.MirrorConnected
import Canon.Lemmas.FurtherProofs.SeidelSmith.SubmanifoldEq

/-!
# The nested matching of symmetric points

The Lagrangian of the nested matching of points symmetric to zero consists of the points of the
fibre that are their own mirror images.

## Main results

* `FurtherTheory.SymplecticKhovanov.mem_of_isMatching_of_mirror_eq`
* `FurtherTheory.SymplecticKhovanov.eq_of_isNested`
-/

open EmbeddedKahler Filter Function Polynomial FurtherProofs.SeidelSmith SeidelSmith.Transport Set
  SymplecticKhovanov Topology
open scoped ComplexConjugate ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

namespace AreSymmetric

variable {δ : Fin (n + 1) → ℝ → ℂ} (h : AreSymmetric δ)
include h

/-- The eigenvalues of the double loci are symmetric. -/
theorem conj_lociParameter (s : ℝ) : conj (lociParameter δ s).1 = -(lociParameter δ s).1 ∧
    ∀ k, (lociParameter δ s).2 (swapEnds n k) = -conj ((lociParameter δ s).2 k) := by
  have h1 : conj (∑ j, endpoints (fun k => δ k.succ) j) =
      -∑ j, endpoints (fun k => δ k.succ) j := by
    rw [map_sum, ← Finset.sum_neg_distrib, ← Equiv.sum_comp (swapEnds n)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h.succ.endpoints_swapEnds, map_neg, Complex.conj_conj]
  have h2 : conj (δ 0 (1 / 2)) = -δ 0 (1 / 2) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero, ← h]
    norm_num
  have h3 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
  refine ⟨?_, fun k => ?_⟩
  · simp only [lociParameter, map_sub, map_div₀, map_add, map_mul, map_natCast, map_one,
      Complex.conj_ofReal, h1, h2, h3]
    ring
  · simp only [lociParameter, map_sub, map_div₀, map_add, map_mul, map_natCast, map_one,
      Complex.conj_ofReal, h1, h2, h3, h.succ.endpoints_swapEnds]
    ring

/-- The double loci are their own mirror images. -/
theorem mirror_mem_lociPath (s : ℝ) {z : Slice (n + 1)} (hz : z ∈ lociPath δ s) :
    mirror (n + 1) z ∈ lociPath δ s :=
  mirror_mem_doubleLocus_of_symmetric (h.conj_lociParameter s).1 (h.conj_lociParameter s).2 hz

/-- After the collision the points that are their own mirror images have a double eigenvalue with
two eigenvectors. -/
theorem mem_lociPath_of_mirror_eq (hδ : IsCrossinglessMatching δ) {y : Slice (n + 1)}
    (hy : y ∈ fibre (n + 1) (collision δ 1)) (hm : mirror (n + 1) y = y) : y ∈ lociPath δ 1 := by
  have h1 := (mem_fibre_collision_one_iff hδ).1 hy
  refine ⟨h1, (two_le_finrank_ker_iff y _).2 fun a b => ?_⟩
  change (blockPolynomial y a b).eval (lociParameter δ 1).1 = 0
  have h2 : (lociParameter δ 1).1 = (lociParameter δ 1).1.im * Complex.I := by
    have h3 := congrArg Complex.re (h.conj_lociParameter 1).1
    rw [Complex.conj_re, Complex.neg_re] at h3
    exact Complex.ext (by simp [self_eq_neg.1 h3]) (by simp)
  have h4 := norm_eval_blockPolynomial_sq_le hm (lociParameter δ 1).1.im a b
  rw [← h2, ← charpoly_sliceMatrix, h1] at h4
  simpa using h4

end AreSymmetric

section Step

variable {δ : Fin (n + 1) → ℝ → ℂ} (h : IsCrossinglessMatching δ) (hδ : AreSymmetric δ)
include h

/-- The collision of the first arc is smooth. -/
theorem contDiff_collision : ContDiff ℝ ∞ (collision δ) := by
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  exact hε.contDiff_collision.comp (contDiff_prodMk_right 0)

include hδ

/-- **The collision carries the points that are their own mirror images** into the double locus. -/
theorem mem_vanishingSet_of_mirror_eq {K : Set (Slice (n + 1))}
    (hK : ∀ z ∈ lociPath δ 1, mirror (n + 1) z = z → z ∈ K) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    {y : Slice (n + 1)} (hy : y ∈ fibre (n + 1) (collision δ s)) (hy' : mirror (n + 1) y = y) :
    y ∈ vanishingSet (fun s => fibre (n + 1) (collision δ s)) K s := by
  have hn : 1 ≤ n + 1 := by omega
  have hG := isTameFamily_fibreEquation hn
  have hβ := contDiff_collision h
  have hO : ∀ t ∈ Ico s 1, collision δ t ∈ {μ | Injective μ} := fun t ht =>
    injective_collision h ⟨hs.1.trans ht.1, ht.2⟩
  have hF : ∀ t, level (fibreEquation (n + 1)) (collision δ t) = fibre (n + 1) (collision δ t) :=
    fun t => level_fibreEquation hn _
  have hm : ∀ t, ∀ z ∈ level (fibreEquation (n + 1)) (collision δ t),
      mirror (n + 1) z ∈ level (fibreEquation (n + 1)) (collision δ t) := fun t z hz => by
    rw [hF] at hz ⊢
    exact mirror_mem_fibre_of_symmetric (hδ.collision_swapEnds t) hz
  rw [← hF] at hy
  obtain ⟨u, rfl, hu⟩ := hG.exists_isLine hβ hs.2 hO 0 hy
  obtain ⟨k, hk⟩ : ∃ k, Tendsto u (𝓝[<] 1) (𝓝 k) := by
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := s) (b := 1)).exists_bound_of_continuousOn
      hβ.continuous.continuousOn
    obtain ⟨C, hC⟩ := exists_lift_fibreEquation hn R
    refine hu.exists_tendsto hG.contDiff hG.differentiable hβ hs.2 (C := C) fun t ht w => ?_
    obtain ⟨v, hv, hv'⟩ := hC _ (hR t ⟨ht.1, ht.2.le⟩) (u t) (hu t ht).1 w
    rw [((contDiff_fibreEquation _).differentiable (by simp) _).fderiv_restrictScalars ℝ]
    exact ⟨v, hv, hv'⟩
  have hum : ∀ t ∈ Ico s 1, mirror (n + 1) (u t) = u t := fun t ht =>
    hG.mirror_eq_of_isLine hβ ht.1 (fun x hx => hO x ⟨hx.1, hx.2.trans_lt ht.2⟩) (fun x _ => hm x)
      (hu.mono fun x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩) hy'
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico s 1 := Ico_mem_nhdsLT hs.2
  have hkm : mirror (n + 1) k = k :=
    tendsto_nhds_unique (((mirror (n + 1)).continuous.tendsto k).comp hk)
      (hk.congr' (hev.mono fun t ht => (hum t ht).symm))
  have hkF : k ∈ fibre (n + 1) (collision δ 1) := by
    rw [← hF]
    have h1 : Tendsto (fun t => (collision δ t, u t)) (𝓝[<] 1) (𝓝 (collision δ 1, k)) :=
      ((hβ.continuous.tendsto 1).mono_left nhdsWithin_le_nhds).prodMk_nhds hk
    exact tendsto_nhds_unique ((hG.contDiff.continuous.tendsto _).comp h1)
      (tendsto_const_nhds.congr' (hev.mono fun t ht => (hu t ht).1.symm))
  refine ⟨u, rfl, ?_, k, hK k (hδ.mem_lociPath_of_mirror_eq h hkF hkm) hkm, hk⟩
  simp only [← hF]
  exact (hG.isTransportLine_iff hO).2 hu

/-- The transport along the double loci reaches the points that are their own mirror images. -/
theorem mem_image_lociPath_of_mirror_eq {c σ : ℝ} {A : Set (Slice (n + 1))}
    {U : Slice (n + 1) → ℝ → Slice (n + 1)} (hU : IsRescaledTransport (lociPath δ) c σ U)
    (hc : ∀ y ∈ A, ‖y‖ ^ 2 / 4 ≤ c) (hA : ∀ z ∈ lociPath δ 0, mirror (n + 1) z = z → z ∈ A)
    {y : Slice (n + 1)} (hy : y ∈ lociPath δ 1) (hy' : mirror (n + 1) y = y) :
    y ∈ (fun z => U z (1 + σ)) '' A := by
  obtain ⟨W, _, _, _, G, O, hG, hβ, hO, hF⟩ := exists_isTameFamily_lociPath h
  have hF' := congrFun hF
  beta_reduce at hF'
  exact hG.mem_image_of_mirror_eq hβ (fun s _ => hO s)
    (fun s _ z hz => hF' s ▸ hδ.mirror_mem_lociPath s (hF' s ▸ hz)) (hF ▸ hU) hc
    (fun z hz => hA z (hF' 0 ▸ hz)) (hF' 1 ▸ hy) hy'

end Step

/-- **The Lagrangians of symmetric arcs** contain the points that are their own mirror images. -/
theorem mem_of_isMatching_of_mirror_eq (n : ℕ) {δ : Fin n → ℝ → ℂ} (hδ : AreSymmetric δ)
    {L : Set (Slice n)} (hL : IsMatchingLagrangian n δ L) {y : Slice n}
    (hy : y ∈ fibre n (endpoints δ)) (hy' : mirror n y = y) : y ∈ L := by
  induction n with
  | zero =>
    obtain rfl : L = univ := hL
    exact mem_univ y
  | succ n ih =>
    obtain ⟨h, L', c, σ, U, s₀, V, c', σ', U', hL', hU, hc, hs₀, hR, hU', hc', rfl⟩ := hL
    obtain rfl := hR.eq_vanishingSet
    have hn : 1 ≤ n + 1 := by omega
    -- the transport back from the collision
    have hs : ∀ r ∈ Icc (0 : ℝ) 1, s₀ * (1 - r) ∈ Ico (0 : ℝ) 1 := fun r hr =>
      ⟨mul_nonneg hs₀ (sub_nonneg.2 hr.2), by nlinarith [hr.1, hr.2, hR.lt_one]⟩
    have hF : ∀ t, fibre (n + 1) (collision δ t) =
        level (fibreEquation (n + 1)) (collision δ t) := fun t => (level_fibreEquation hn _).symm
    simp only [hF] at hU' ⊢
    refine (isTameFamily_fibreEquation hn).mem_image_of_mirror_eq
      (β := fun r => collision δ (s₀ * (1 - r)))
      ((contDiff_collision h).comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
      (fun r hr => injective_collision h (hs r hr)) (fun r _ z hz => ?_) hU' (by
        simpa only [hF] using hc') (fun z hz hz' => ?_) ?_ hy'
    · rw [← hF] at hz ⊢
      exact mirror_mem_fibre_of_symmetric (hδ.collision_swapEnds _) hz
    · have h1 := mem_vanishingSet_of_mirror_eq h hδ
        (K := (fun y => U (extendByZero n y) (1 + σ)) '' L') (fun w hw hw' => ?_) ⟨hs₀, hR.lt_one⟩
        (by simpa [hF] using hz) hz'
      · simpa only [hF] using h1
      have h2 := mem_image_lociPath_of_mirror_eq h hδ (A := extendByZero n '' L') hU (by
        rintro _ ⟨v, hv, rfl⟩
        exact norm_extendByZero v ▸ hc v hv) (fun x hx hx' => ?_) hw hw'
      · rwa [image_image] at h2
      rw [lociPath_zero] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      rw [mirror_extendByZero] at hx'
      exact mem_image_of_mem _
        (ih hδ.succ hL' hv (LeftInverse.injective truncation_extendByZero hx'))
    · rwa [← hF, sub_self, mul_zero, collision_zero]

/-- **The Lagrangian of the nested matching of symmetric points** consists of the points that are
their own mirror images. -/
theorem eq_of_isNested (hn : 1 ≤ n) {μ : Fin (2 * n) → ℝ} (hμ : StrictMono μ)
    (hμ' : ∀ k, μ k.rev = -μ k) {L : Set (Slice n)} (hL : IsNestedMatchingLagrangian n μ L) :
    L = {y | y ∈ fibre n (fun k => (μ k : ℂ)) ∧ mirror n y = y} := by
  have h0 : ∑ k, (μ k : ℂ) = 0 := by exact_mod_cast sum_eq_zero_of_symmetric hμ'
  have hi : Injective fun k => (μ k : ℂ) := Complex.ofReal_injective.comp hμ.injective
  have hc : IsPreconnected L := by
    obtain ⟨h, -⟩ := simplyConnected_of_isSpherePower (isSpherePower_of_isNested hL)
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  refine (SeidelSmith.eq_of_subset_of_isSubmanifold (isSubmanifold_mirror_eq hn h0 hi)
    (isExactPath_of_isNested hL).isSubmanifold (fun y hy => ?_)
    (isCompactExactLagrangian_mirror_eq hn h0 hi).isCompact (isConnected_mirror_eq h0 (fun k => ?_)
      fun k => ?_).nonempty hc).symm
  · exact mem_of_isMatching_of_mirror_eq n (areSymmetric_nestedArcs hμ') hL.2
      (fibre_endpoints_nestedArcs μ ▸ hy.1) hy.2
  · rw [hμ', Complex.conj_ofReal]
    push_cast
    rfl
  · exact Complex.ofReal_re (μ k) ▸ ne_zero_of_symmetric hμ hμ' k

end FurtherTheory.SymplecticKhovanov
