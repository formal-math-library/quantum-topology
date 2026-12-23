/-
Markings of bifold bundles near regular points.
-/
import Mathlib.Analysis.Complex.Convex
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ContractibleLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoOver
import Canon.Lemmas.Supplements.StrongMarking.PathConnected
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GluedBundle

/-!
# Markings near regular points

Let two bifold bundles have markings by the same curve.  Then near each regular point isomorphisms
of the bundles lift to isomorphisms of the markings.  On the curve this is so since both markings
have monodromy `-1` around it.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isCompatible_of_notMem`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-! ### Flat curves -/

/-- A star-shaped part of a chart is simply connected. -/
private theorem simplyConnectedSpace_image {M F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : OpenPartialHomeomorph M F) {K : Set F} {c : F}
    (hc : StarConvex ℝ c K) (hK : c ∈ K) (h : K ⊆ φ.target) :
    SimplyConnectedSpace (φ.symm '' K) := by
  have h1 : ContractibleSpace K := hc.contractibleSpace ⟨c, hK⟩
  have h2 : ContractibleSpace (φ.symm '' K) :=
    (φ.symm.homeomorphOfImageSubsetSource (s := K) h rfl).symm.contractibleSpace
  infer_instance

/-- The complement of a flat curve near one of its points has two simply connected parts which have
two connected parts in common. -/
private theorem IsFlatAt.exists_cover {M : Type*} [TopologicalSpace M] {w : Set M} {m : M}
    (h : IsFlatAt w m) (hm : m ∈ w) {N₀ : Set M} (hN₀ : N₀ ∈ 𝓝 m) : ∃ N V₁ V₂ D D' : Set M,
      IsOpen N ∧ m ∈ N ∧ N ⊆ N₀ ∧ IsOpen V₁ ∧ IsOpen V₂ ∧ SimplyConnectedSpace V₁ ∧
        SimplyConnectedSpace V₂ ∧ V₁ ∪ V₂ = N \ w ∧ V₁ ∩ V₂ = D ∪ D' ∧ IsOpen D ∧
          IsPreconnected D ∧ IsOpen D' ∧ IsPreconnected D' := by
  obtain ⟨k, φ, hφ, hw⟩ := h
  have h0 : (φ m).1 = 0 := (hw m hφ).1 hm
  have h1 : φ.target ∩ φ.symm ⁻¹' N₀ ∈ 𝓝 (φ m) :=
    Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source hφ))
      (φ.symm.continuousAt (φ.map_source hφ) (by simpa [φ.left_inv hφ] using hN₀))
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 h1
  set B := Metric.ball (φ m) ε
  let T (K : Set ℂ) : Set M := φ.symm '' (B ∩ Prod.fst ⁻¹' K)
  have hT {K : Set ℂ} (hK : IsOpen K) : IsOpen (T K) :=
    φ.symm.isOpen_image_of_subset_source (Metric.isOpen_ball.inter (hK.preimage continuous_fst))
      fun x hx => (hB hx.1).1
  have hmem {K : Set ℂ} {x} (hx : x ∈ B) : φ.symm x ∈ T K ↔ x.1 ∈ K := by
    refine ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨x, ⟨hx, h⟩, rfl⟩⟩
    rw [← φ.symm.injOn (hB hy.1).1 (hB hx).1 e]
    exact hy.2
  have hsc {K : Set ℂ} (r : ℝ) (hr : |r| = ε / 2) (hK : StarConvex ℝ (r : ℂ) K)
      (hrK : (r : ℂ) ∈ K) : SimplyConnectedSpace (T K) := by
    have h2 : ((r : ℂ), (φ m).2) ∈ B := by
      rw [Metric.mem_ball, Prod.dist_eq, h0, dist_zero_right, dist_self, Complex.norm_real,
        Real.norm_eq_abs, hr, max_eq_left (by positivity)]
      exact half_lt_self hε
    refine simplyConnectedSpace_image φ (c := ((r : ℂ), (φ m).2)) (StarConvex.inter ?_ ?_) ⟨?_, hrK⟩
      fun x hx => (hB hx.1).1
    · exact (convex_ball _ _).starConvex h2
    · exact StarConvex.linear_preimage (LinearMap.fst ℝ ℂ _) hK
    · exact h2
  have hpc {K : Set ℂ} (hK : Convex ℝ K) : IsPreconnected (T K) :=
    (((convex_ball _ _).inter (hK.linear_preimage (LinearMap.fst ℝ ℂ _))).isPreconnected).image _
      (φ.symm.continuousOn.mono fun x hx => (hB hx.1).1)
  have hw' {x} (hx : x ∈ B) : φ.symm x ∈ w ↔ x.1 = 0 := by
    rw [hw _ (φ.map_target (hB hx).1), φ.right_inv (hB hx).1]
  have hsub (K : Set ℂ) : T K ⊆ φ.symm '' B := image_mono inter_subset_left
  refine ⟨φ.symm '' B, T Complex.slitPlane, T {z | z.re < 0}, T ({z | z.re < 0} ∩ {z | 0 < z.im}),
    T ({z | z.re < 0} ∩ {z | z.im < 0}), ?_, ⟨φ m, Metric.mem_ball_self hε, φ.left_inv hφ⟩, ?_,
      hT Complex.isOpen_slitPlane, hT ?_, ?_, ?_, ?_, ?_, hT ?_, ?_, hT ?_, ?_⟩
  · exact φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball fun x hx => (hB hx).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (hB hx).2
  · exact isOpen_lt Complex.continuous_re continuous_const
  · exact hsc (ε / 2) (abs_of_pos (half_pos hε))
      (Complex.starConvex_ofReal_slitPlane (half_pos hε))
        (Complex.ofReal_mem_slitPlane.2 (half_pos hε))
  · have h2 : ((-(ε / 2) : ℝ) : ℂ) ∈ {z : ℂ | z.re < 0} := by simpa using hε
    exact hsc (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)])
      ((convex_halfSpace_re_lt 0).starConvex h2) h2
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := union_subset (hsub _) (hsub _) hy
      refine ⟨⟨x, hx, rfl⟩, fun h => ?_⟩
      rw [mem_union, hmem hx, hmem hx, (hw' hx).1 h] at hy
      simp [Complex.slitPlane] at hy
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      rw [hw' hx, Complex.ext_iff] at hy
      rw [mem_union, hmem hx, hmem hx, Complex.mem_slitPlane_iff]
      by_contra! h
      exact hy ⟨le_antisymm h.1.1 (not_lt.1 h.2), h.1.2⟩
  · ext y
    constructor
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := hsub _ hy.1
      rw [mem_inter_iff, hmem hx, hmem hx, Complex.mem_slitPlane_iff] at hy
      rw [mem_union, hmem hx, hmem hx]
      obtain ⟨h | h, h'⟩ := hy
      · exact (lt_asymm h h').elim
      · exact (lt_or_gt_of_ne h).symm.imp (fun h => ⟨h', h⟩) fun h => ⟨h', h⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := union_subset (hsub _) (hsub _) hy
      rw [mem_union, hmem hx, hmem hx] at hy
      rw [mem_inter_iff, hmem hx, hmem hx, Complex.mem_slitPlane_iff]
      rcases hy with h | h
      exacts [⟨.inr h.2.ne', h.1⟩, ⟨.inr h.2.ne, h.1⟩]
  · exact (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  · exact hpc ((convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_gt 0))
  · exact (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  · exact hpc ((convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_lt 0))

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U V W w : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {τ G : FrameZeroForm A}

/-- An isomorphism of bundles carries frames to frames. -/
theorem IsIsoOver.isFrameOver (hτ : IsIsoOver P Q W τ) (hV : V ⊆ W) (hG : IsFrameOver P V G) :
    IsFrameOver Q V fun i x => τ i x * G i x where
  isRotation hx hm := isRotation_mul (hτ.isRotation hx.1 (hV hm)) (hG.isRotation hx hm)
  mul_eq hx hy e hm := by
    rw [← mul_assoc, hτ.transition_mul hx hy e (hV hm), mul_assoc, hG.mul_eq hx hy e hm]
  continuousOn i := ((hτ.contDiffOn i).continuousOn.mono fun _ hx => ⟨hx.1.1, hV hx.2⟩).mul
    (hG.continuousOn i)

/-- **The monodromy around the curve** of a marking: the lifts of a frame across the curve over two
parts of the complement which have two common parts. -/
private theorem exists_isLiftedFrame_neg {L : SpinLift P (U \ (S ∪ w))} (hL : L.IsMarking U w)
    {m : M} (hm : m ∈ (w ∩ U) \ S) {N D D' : Set M} (hN : IsOpen N) (hmN : m ∈ N) (hNU : N ⊆ U \ S)
    (hG : IsFrameOver P N G) (hV : IsOpen V) (hW : IsOpen W) [SimplyConnectedSpace V]
    [SimplyConnectedSpace W] (h : V ∪ W = N \ w) (h' : V ∩ W = D ∪ D') (hD : IsOpen D)
    (hDc : IsPreconnected D) (hD' : IsOpen D') (hDc' : IsPreconnected D') :
    ∃ s s', IsLiftedFrame L V G s ∧ IsLiftedFrame L W G s' ∧
      (∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ D → s' p x = s p x) ∧
        ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ D' → s' p x = -s p x := by
  have := Supplements.StrongMarking.locallyPathConnectedSpace A
  have h1 : V ∪ W ⊆ U \ (S ∪ w) := fun x hx =>
    ⟨(hNU (h ▸ hx : x ∈ N \ w).1).1, fun h2 => h2.elim (hNU (h ▸ hx : x ∈ N \ w).1).2
      (h ▸ hx : x ∈ N \ w).2⟩
  have h2 : V ∪ W ⊆ N := h ▸ sdiff_subset
  obtain ⟨s, hs⟩ := exists_isLiftedFrame (L := L) hV (subset_union_left.trans h1)
    (hG.mono (subset_union_left.trans h2))
  obtain ⟨s', hs'⟩ := exists_isLiftedFrame (L := L) hW (subset_union_right.trans h1)
    (hG.mono (subset_union_right.trans h2))
  have hDV : D ∪ D' ⊆ V := h' ▸ inter_subset_left
  have hDW : D ∪ D' ⊆ W := h' ▸ inter_subset_right
  have hDR := hDV.trans (subset_union_left.trans h1)
  obtain ⟨s', hs', he⟩ : ∃ s', IsLiftedFrame L W G s' ∧
      ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ D → s' p x = s p x := by
    rcases (hs.mono (subset_union_left.trans hDV)).eq_or_eq_neg
      (hs'.mono (subset_union_left.trans hDW)) hD hDc (subset_union_left.trans hDR) with h3 | h3
    · exact ⟨s', hs', h3⟩
    · exact ⟨-s', hs'.neg, fun p hp x hx hx' => by simp [h3 p hp x hx hx']⟩
  refine ⟨s, s', hs, hs', he, ((hs.mono (subset_union_right.trans hDV)).eq_or_eq_neg
    (hs'.mono (subset_union_right.trans hDW)) hD' hDc'
      (subset_union_right.trans hDR)).resolve_left fun h3 => ?_⟩
  obtain ⟨t, ht⟩ := hs.union hs' hV hW fun p hp x hx hx' =>
    (h' ▸ hx' : A.chart p.1 x ∈ D ∪ D').elim (he p hp x hx) (h3 p hp x hx)
  exact hG.not_isLiftedFrame hL hm hN hmN hNU (h ▸ ht)

/-- **Isomorphisms lift near regular points** to isomorphisms of two markings by one curve. -/
theorem exists_isCompatible_of_notMem {L : SpinLift P (U \ (S ∪ w))}
    {L' : SpinLift Q (U \ (S ∪ w))} (hL : L.IsMarking U w) (hL' : L'.IsMarking U w) (hU : IsOpen U)
    (hS : IsClosed S) {O : Set M} (hO : IsOpen O) {τ : FrameZeroForm A} (hτ : IsIsoOver P Q O τ)
    {m : M} (hm : m ∈ O ∩ U) (hmS : m ∉ S) (hf : m ∈ w → IsFlatAt w m) :
    ∃ N, IsOpen N ∧ m ∈ N ∧ N ⊆ O ∧ L.IsCompatible L' (N \ (S ∪ w)) τ := by
  obtain ⟨N₀, G, hN₀, hmN₀, hG⟩ := exists_isFrameOver_nhds P hmS
  have h1 : IsOpen (N₀ ∩ O ∩ (U \ S)) := (hN₀.inter hO).inter (hU.sdiff hS)
  have hmN : m ∈ N₀ ∩ O ∩ (U \ S) := ⟨⟨hmN₀, hm.1⟩, hm.2, hmS⟩
  by_cases hmw : m ∈ w
  · obtain ⟨N, V, W, D, D', hN, hm', hNN, hV, hW, _, _, h2, h3, hD, hDc, hD', hDc'⟩ :=
      (hf hmw).exists_cover hmw (h1.mem_nhds hmN)
    have hNS : N \ (S ∪ w) = V ∪ W := by
      rw [h2]
      exact Subset.antisymm (sdiff_subset_sdiff_right subset_union_right)
        fun x hx => ⟨hx.1, fun h => h.elim (hNN hx.1).2.2 hx.2⟩
    have hVN : V ∪ W ⊆ N := h2 ▸ sdiff_subset
    have hG' := hG.mono fun x hx => (hNN hx).1.1
    have hG'' := hτ.isFrameOver (fun x hx => (hNN hx).1.2) hG'
    have hNU : N ⊆ U \ S := fun x hx => (hNN hx).2
    obtain ⟨s, t, hs, ht, h4, h5⟩ := exists_isLiftedFrame_neg hL ⟨⟨hmw, hm.2⟩, hmS⟩ hN hm' hNU hG'
      hV hW h2 h3 hD hDc hD' hDc'
    obtain ⟨s', t', hs', ht', h4', h5'⟩ := exists_isLiftedFrame_neg hL' ⟨⟨hmw, hm.2⟩, hmS⟩ hN hm'
      hNU hG'' hV hW h2 h3 hD hDc hD' hDc'
    refine ⟨N, hN, hm', fun x hx => (hNN hx).1.2, hNS ▸ (hs.isLiftedIso hs'
      (hG''.mono (subset_union_left.trans hVN))).union (ht.isLiftedIso ht'
        (hG''.mono (subset_union_right.trans hVN))) hV hW fun p hp q hq x hx y hy e hx' => ?_⟩
    rcases (h3 ▸ hx' : A.chart p.1 x ∈ D ∪ D') with h6 | h6
    · rw [h4 p hp x hx h6, h4' q hq y hy (e ▸ h6)]
    · rw [h5 p hp x hx h6, h5' q hq y hy (e ▸ h6), star_neg, neg_mul_neg]
  · have hmR : m ∈ U \ (S ∪ w) := ⟨hm.2, fun h => h.elim hmS hmw⟩
    have hG' := hG.mono (inter_subset_left.trans inter_subset_left : N₀ ∩ O ∩ (U \ S) ⊆ N₀)
    have hG'' := hτ.isFrameOver (inter_subset_left.trans inter_subset_right :
      N₀ ∩ O ∩ (U \ S) ⊆ O) hG'
    obtain ⟨N, s, hN, hm', hNN, hs⟩ := exists_isLiftedFrame_nhds L h1 hG' hmN hmR
    obtain ⟨N', s', hN', hm'', -, hs'⟩ := exists_isLiftedFrame_nhds L' h1 hG'' hmN hmR
    exact ⟨N ∩ N', hN.inter hN', ⟨hm', hm''⟩, fun x hx => (hNN hx.1).1.2, isCompatible_iff.2 ⟨_,
      ((hs.mono inter_subset_left).isLiftedIso (hs'.mono inter_subset_right)
        (hG''.mono fun x hx => hNN hx.1)).mono sdiff_subset⟩⟩

end FurtherProofs.Orbifold.Official
