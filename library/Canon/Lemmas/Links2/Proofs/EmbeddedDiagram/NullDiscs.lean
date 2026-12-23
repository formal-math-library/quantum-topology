/-
Disjoint curves of a surface that are null-homotopic on one side bound disjoint discs there.
-/
import Canon.Bridge.Proofs.Manifold.NullDisc
import Canon.Lemmas.Links2.Proofs.EmbeddedDiagram.PushOff
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.LevelFlow
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.BandPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideHeight
import Canon.Published2.BoundingDiscs

/-!
# Null-homotopic curves bound disjoint discs

Let a closed surface be the frontier of an open subset `U` of a closed three-manifold and let `K` be
a closed subset. Disjoint simple closed curves of the surface each of which is the rim of a map of
the disc into the closure of `U` off `K` bound disjoint smoothly embedded discs in `U` off `K`.

One disc after the other is embedded by Dehn's lemma, and the remaining maps are pushed off it.

## Main results

* `Published2.Links.EmbeddedDiagram.exists_discChart`: one disc, with a neighbourhood.
* `Published2.Links.EmbeddedDiagram.boundDisjointDiscsIn_of_null`: disjoint discs for all curves.
-/

open Canon Filter Function Metric Set Topology
open scoped ContDiff Manifold Real

namespace Published2.Links.EmbeddedDiagram

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {C : F × ℝ → X} {U : Set X}

/-- The parametrisation of the unit circle by one turn. -/
theorem norm_exp_turn (t : ℝ) : ‖Complex.exp (2 * π * Complex.I * t)‖ = 1 := by
  rw [show 2 * (π : ℂ) * Complex.I * t = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Every point of the unit circle is reached in one turn. -/
theorem exists_exp_turn {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, Complex.exp (2 * π * Complex.I * t) = z := by
  obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
  refine ⟨θ / (2 * π), congrArg Complex.exp ?_⟩
  push_cast
  field_simp

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The closure of a side is pushed into the side, by an arbitrarily small amount. -/
theorem exists_pushIn [Nonempty F] (h : IsSideCollar C U) :
    ∃ (Φ : ℝ × X → X) (δ : ℝ), 0 < δ ∧ Continuous Φ ∧ (∀ x, Φ (0, x) = x) ∧
      ∀ s x, 0 < s → s < δ → x ∈ closure U → Φ (s, x) ∈ U := by
  obtain ⟨k, hk, hneg, hpos, hnear⟩ := h.exists_height
  have hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0 := fun x hx hd => by
    obtain ⟨⟨p, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩ : x ∈ C '' (univ ×ˢ {0}) := by
      rw [← h.frontier_eq, h.isOpen.frontier_eq]
      exact ⟨not_not.1 fun h' => ((hpos x).2 h').ne' hx, fun h' => ((hneg x).2 h').ne hx⟩
    have hc : HasDerivAt (fun t : ℝ => k (C (p, t))) 1 0 := by
      refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht using hnear p t (abs_le.2 ht)
    have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => C (p, t)) 0 :=
      (h.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
        (by simp) 0
    have hm := mfderiv_comp (0 : ℝ) (hk.mdifferentiable (by simp) _) hl
    rw [hd, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at hm
    have h1 : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) 1 = (0 : ℝ) :=
      DFunLike.congr_fun (hc.hasFDerivAt.fderiv.symm.trans hm) (1 : ℝ)
    simp at h1
  obtain ⟨Φ, δ, hΦ⟩ := UniversalPairing.exists_levelFlow hk hreg
  refine ⟨fun p => Φ (-p.1) p.2, δ, hΦ.pos, hΦ.contMDiff.continuous.comp
    (continuous_fst.neg.prodMk continuous_snd), fun x => by simp [hΦ.zero], fun s x hs hsδ hx => ?_⟩
  have h1 : |s| < δ := by rwa [abs_of_pos hs]
  have h2 : k x ≤ 0 := not_lt.1 fun h => (hpos x).1 h hx
  refine (hneg _).1 (lt_of_le_of_ne (not_lt.1 fun h3 => ?_) fun h3 => ?_)
  · exact ((hΦ.pos_iff hk.continuous h1).1 h3).not_ge (h2.trans hs.le)
  · exact hs.not_ge ((hΦ.eq_zero_iff h1).1 h3 ▸ h2)

/-- **A null-homotopic curve bounds a disc.** A simple closed curve of the frontier of the side `U`
that is the rim of a map of the disc into the closure of `U` off the closed set `K` is the rim of a
smoothly embedded disc. A neighbourhood of this disc is the product of a disc and an interval,
misses `K`, lies in the closure of `U` over the unit disc, and meets the frontier in a given
neighbourhood of the curve. -/
theorem exists_discChart (h : IsSideCollar C U) (o : ManifoldOrientation (𝓡 2) F)
    {γ : SimpleClosedCurve (𝓡 2) F} {O : Set F} (hO : IsOpen O) (hγ : γ.range ⊆ O) {K : Set X}
    (hK : IsClosed K) {D : ℂ → X} (hD : ContinuousOn D (closedBall 0 1))
    (hDU : ∀ z ∈ closedBall 0 1, D z ∈ closure U \ K)
    (hrim : ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = C (γ t, 0)) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) X, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧
      closedBall 0 1 ×ˢ Icc (-1) 1 ⊆ e.source ∧ Disjoint e.target K ∧
      (∀ p ∈ e.source, (e p ∈ U ↔ ‖p.1‖ < 1) ∧ (e p ∈ frontier U ↔ ‖p.1‖ = 1)) ∧
      e.target ∩ frontier U ⊆ (fun p => C (p, 0)) '' O ∧
      (fun z => e (z, 0)) '' sphere 0 1 = (fun p => C (p, 0)) '' γ.range := by
  have : Nonempty F := ⟨γ 0⟩
  obtain ⟨k, hk, hneg, hpos, hnear⟩ := h.exists_height
  obtain ⟨Φ, δ, hδ, hΦ, hΦ0, hΦU⟩ := exists_pushIn h
  have hCc : Continuous C := h.isLocalDiffeomorph.contMDiff.continuous
  have hC0 : Continuous fun p => C (p, 0) := hCc.comp (continuous_id.prodMk continuous_const)
  have hkfr : ∀ x, x ∈ frontier U ↔ k x = 0 := fun x => by
    rw [h.isOpen.frontier_eq, Set.mem_sdiff, ← hneg, ← not_not (a := x ∈ closure U),
      ← mem_compl_iff, ← hpos]
    exact ⟨fun e => le_antisymm (not_lt.1 e.1) (not_lt.1 e.2), fun e => ⟨e.le.not_gt, e.ge.not_gt⟩⟩
  -- an annulus about the curve
  obtain ⟨e, he, hcore, heO⟩ := γ.exists_band_subset o (hO.inter (hK.isOpen_compl.preimage hC0))
    (subset_inter hγ (by
      rintro _ ⟨t, rfl⟩ (hm : C (γ t, 0) ∈ K)
      exact (hDU _ (mem_closedBall_zero_iff.2 (norm_exp_turn t).le)).2 (hrim t ▸ hm)))
  set b : ℂ → F := e ∘ planeBandCoord
  have hbO : ∀ z, b z ∈ O ∧ C (b z, 0) ∉ K := fun z => heO (mem_range_self _)
  have hbs : ∀ z, z ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ b z := fun z hz =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => (he.comp_planeBandCoord hw).1)
      (he.comp_planeBandCoord hz).2
  have hbi : InjOn b {z | z ≠ 0} := he.injOn_comp_planeBandCoord
  have hbγ : ∀ t : ℝ, b (Complex.exp (2 * π * Complex.I * t)) = γ t := fun t => by
    rw [show Complex.exp (2 * π * Complex.I * t) = planeBandPoint (t, 0) by simp [planeBandPoint]]
    exact (he.comp_planeBandCoord_planeBandPoint _).trans (hcore t)
  have hbD : ∀ z : ℂ, ‖z‖ = 1 → D z = C (b z, 0) := fun z hz => by
    obtain ⟨t, rfl⟩ := exists_exp_turn hz
    rw [hrim, hbγ]
  -- the size of the collar
  set A : Set ℂ := {z | ‖z‖ ∈ Icc (1 / 2 : ℝ) (3 / 2)}
  have hA0 : ∀ z ∈ A, z ≠ 0 := fun z hz h0 => by
    have h1 : (1 / 2 : ℝ) ≤ ‖z‖ := hz.1
    rw [h0, norm_zero] at h1
    linarith
  have hA : IsCompact A := (isCompact_closedBall (0 : ℂ) (3 / 2)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2
  obtain ⟨η, hη, hηK⟩ := Metric.eventually_nhds_iff.1
    ((hA.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun t z => C (b z, t) ∉ K)
      fun z hz => by
        have h1 : ContinuousAt (fun q : ℝ × ℂ => C (b q.2, q.1)) (0, z) :=
          hCc.continuousAt.comp (((hbs z (hA0 z hz)).contMDiffAt.continuousAt.comp
            (x := ((0 : ℝ), z)) continuousAt_snd).prodMk continuousAt_fst)
        exact h1.eventually_mem (hK.isOpen_compl.mem_nhds (hbO z).2)).and
    (((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      hD).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun t y => Φ (t, y) ∉ K) (by
        rintro _ ⟨z, hz, rfl⟩
        refine hΦ.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds ?_)
        rw [hΦ0]
        exact (hDU z hz).2)))
  set ε := min (η / 2) (min (δ / 2) (1 / 2))
  have hε : 0 < ε := lt_min (half_pos hη) (lt_min (half_pos hδ) (by norm_num))
  have hε2 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hεδ : ε < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hεη : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have habs : ∀ u ∈ Ioo (-1 : ℝ) 1, |-(ε * u)| < ε := fun u hu => by
    rw [abs_neg, abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε (abs_lt.2 hu)
  -- the collar of the annulus
  set ι : ℂ × ℝ → X := fun p => C (b p.1, -(ε * p.2))
  set Ω : Set (ℂ × ℝ) := {z : ℂ | ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)} ×ˢ Ioo (-1) 1
  have hΩ : IsOpen Ω := (isOpen_Ioo.preimage continuous_norm).prod isOpen_Ioo
  have hΩA : ∀ p ∈ Ω, p.1 ∈ A := fun p hp => Ioo_subset_Icc_self hp.1
  have hιd : ∀ p ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι p := fun p hp => by
    have h1 : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ fun u : ℝ => -(ε * u) := by
      convert (ContinuousLinearEquiv.smulLeft (Units.mk0 (-ε) (neg_ne_zero.2 hε.ne')) :
        ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph using 1
      ext u
      simp [Units.smul_def]
    have h2 := ((hbs p.1 (hA0 _ (hΩA p hp))).prodMap (h1 p.2)).comp (K := 𝓡 3) (P := X)
      (h.isLocalDiffeomorph _)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h2
  have hιi : InjOn ι Ω := fun p hp q hq hpq => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injective hpq)
    exact Prod.ext (hbi (hA0 _ (hΩA p hp)) (hA0 _ (hΩA q hq)) h1)
      (mul_left_cancel₀ hε.ne' (neg_injective h2))
  have hιk : ∀ p ∈ Ω, k (ι p) = -(ε * p.2) := fun p hp => hnear _ _ ((habs _ hp.2).le.trans hε2)
  have hιK : ∀ p ∈ Ω, ι p ∉ K := fun p hp => (hηK (by
    rw [Real.dist_eq, sub_zero]
    exact (habs _ hp.2).trans hεη)).1 _ (hΩA p hp)
  let H : X → ℝ := fun x => -k x / ε
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H :=
    (contDiff_neg.div_const ε : ContDiff ℝ ∞ fun s : ℝ => -s / ε).contMDiff.comp hk
  have hιH : ∀ p ∈ Ω, H (ι p) = p.2 := fun p hp => by
    change -k _ / ε = p.2
    rw [hιk p hp, neg_neg, mul_div_cancel_left₀ _ hε.ne']
  let W : Set X := (U ∪ ι '' Ω) \ K
  have hW : IsOpen W :=
    (h.isOpen.union (_root_.Manifold.isOpen_image_of_isLocalDiffeomorphAt hΩ hιd)).sdiff hK
  have hlevel : ∀ y ∈ W, H y = 0 → ∃ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ ι (z, 0) = y := by
    rintro y ⟨hy | ⟨p, hp, rfl⟩, -⟩ h0
    · have h1 : -k y / ε = 0 := h0
      rw [div_eq_zero_iff, neg_eq_zero] at h1
      exact absurd (h1.resolve_right hε.ne') ((hneg y).2 hy).ne
    · rw [hιH p hp] at h0
      exact ⟨p.1, hp.1, by rw [← h0]⟩
  -- the map of the disc pushed into the side
  let G : ℂ → X := fun z => Φ (ε * (1 - ‖z‖), D z)
  have hG : ContinuousOn G (closedBall 0 1) := hΦ.comp_continuousOn
    ((by fun_prop : ContinuousOn (fun z : ℂ => ε * (1 - ‖z‖)) _).prodMk hD)
  have hGι : ∀ z ∈ sphere (0 : ℂ) 1, G z = ι (z, 0) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    simp only [G, ι, hz, sub_self, mul_zero, hΦ0, neg_zero, hbD z hz]
  have hGW : MapsTo G (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y} := fun z hz => by
    have hz1 := mem_closedBall_zero_iff.1 hz
    rcases hz1.eq_or_lt with h1 | h1
    · have hmem : ((z, 0) : ℂ × ℝ) ∈ Ω :=
        ⟨by change ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2); rw [h1]; norm_num, by norm_num⟩
      rw [hGι z (mem_sphere_zero_iff_norm.2 h1)]
      exact ⟨⟨.inr ⟨_, hmem, rfl⟩, hιK _ hmem⟩, (hιH _ hmem).ge⟩
    · have h2 : 0 < ε * (1 - ‖z‖) := mul_pos hε (sub_pos.2 h1)
      have h3 : ε * (1 - ‖z‖) ≤ ε := mul_le_of_le_one_right hε.le (by linarith [norm_nonneg z])
      have h4 : G z ∈ U := hΦU _ _ h2 (h3.trans_lt hεδ) (hDU z hz).1
      refine ⟨⟨.inl h4, (hηK ?_).2 _ (mem_image_of_mem D hz)⟩,
        div_nonneg (neg_nonneg.2 ((hneg _).2 h4).le) hε.le⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos h2]
      exact h3.trans_lt hεη
  obtain ⟨r₀, d, τ, Θ, hr₀, -, -, hτ, hband, hΘd, hΘi, hΘW, hΘH⟩ :=
    Smoothing.exists_nullDisc (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num) (by norm_num) hW
      hH.contMDiffOn hιi hιd (fun p hp => ⟨.inr ⟨p, hp, rfl⟩, hιK p hp⟩) hιH hlevel hG hGW hGι
  -- the height is scaled
  let S : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (τ / 2) (half_pos hτ).ne'))
  have hSa : ∀ p, S p = (p.1, τ / 2 * p.2) := fun p => rfl
  set V : Set (ℂ × ℝ) := ball 0 2 ×ˢ Ioo (-2) 2
  have hSV : ∀ p ∈ V, S p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-τ) τ := fun p hp => by
    have h1 : -2 < p.2 ∧ p.2 < 2 := hp.2
    exact ⟨hp.1, by change -τ < τ / 2 * p.2; nlinarith, by change τ / 2 * p.2 < τ; nlinarith⟩
  obtain ⟨f, hfV, hft, hfe, hfs, hfs'⟩ :=
    _root_.Manifold.exists_openPartialHomeomorph_of_injOn (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (n := ∞)
      (f := Θ ∘ S) (isOpen_ball.prod isOpen_Ioo)
      (fun p hp q hq hpq => S.injective (hΘi (hSV p hp) (hSV q hq) hpq)) fun p hp =>
        (S.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := X) (hΘd _ (hSV p hp))
  have hout : ∀ p ∈ V, 1 ≤ ‖p.1‖ → ∃ q ∈ Ω, f p = ι q ∧ q.2 = 1 - ‖p.1‖ ∧
      (p.2 = 0 → q.1 = (‖p.1‖⁻¹ : ℝ) • p.1) := fun p hp h1 => by
    obtain ⟨h2, h3⟩ := hband _ (hSV p hp) (by change _ ≤ ‖p.1‖; linarith)
    refine ⟨_, h2, hfe ▸ h3, rfl, fun h4 => ?_⟩
    change (1 + d * (τ / 2 * p.2)) • ((‖p.1‖⁻¹ : ℝ) • p.1) = _
    rw [h4, mul_zero, mul_zero, add_zero, one_smul]
  have hmem : ∀ p ∈ V, (f p ∈ U ↔ ‖p.1‖ < 1) ∧ (f p ∈ frontier U ↔ ‖p.1‖ = 1) := fun p hp => by
    rw [← hneg, hkfr]
    rcases lt_or_ge ‖p.1‖ 1 with h1 | h1
    · have h2 : 0 < -k (f p) / ε := hfe ▸ hΘH _ ⟨mem_ball_zero_iff.2 h1, (hSV p hp).2⟩
      have h3 : k (f p) < 0 := neg_pos.1 ((div_pos_iff_of_pos_right hε).1 h2)
      exact ⟨iff_of_true h3 h1, iff_of_false h3.ne h1.ne⟩
    · obtain ⟨q, hq, hpq, hq2, -⟩ := hout p hp h1
      rw [hpq, hιk q hq, hq2]
      refine ⟨iff_of_false (by nlinarith) h1.not_gt, ?_⟩
      rw [neg_eq_zero, mul_eq_zero, or_iff_right hε.ne', sub_eq_zero, eq_comm]
  have hrimι : ∀ p ∈ V, ‖p.1‖ = 1 → ∃ z, f p = C (b z, 0) ∧ (p.2 = 0 → z = p.1) := fun p hp h1 => by
    obtain ⟨q, -, hpq, hq2, hq1⟩ := hout p hp h1.ge
    refine ⟨q.1, ?_, fun h0 => by rw [hq1 h0, h1, inv_one, one_smul]⟩
    rw [hpq]
    change C (b q.1, -(ε * q.2)) = _
    rw [hq2, h1, sub_self, mul_zero, neg_zero]
  have hV0 : ∀ z ∈ sphere (0 : ℂ) 1, ((z, 0) : ℂ × ℝ) ∈ V := fun z hz =>
    ⟨mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hz]; norm_num), by norm_num⟩
  have hfb : ∀ z ∈ sphere (0 : ℂ) 1, f (z, 0) = C (b z, 0) := fun z hz => by
    obtain ⟨w, h1, h2⟩ := hrimι _ (hV0 z hz) (mem_sphere_zero_iff_norm.1 hz)
    rw [h1, h2 rfl]
  refine ⟨f, hfs, hfs', ?_, ?_, fun p hp => hmem p (hfV.subset hp), ?_, ?_⟩
  · rw [hfV]
    exact prod_mono (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo (by norm_num)
      (by norm_num))
  · rw [hft, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hK
    exact (hΘW (hSV p hp)).2 hK
  · rintro y ⟨hy, hyU⟩
    rw [← f.right_inv hy] at hyU ⊢
    have h1 := hfV.subset (f.map_target hy)
    obtain ⟨z, hz, -⟩ := hrimι _ h1 ((hmem _ h1).2.1 hyU)
    exact ⟨b z, (hbO z).1, hz.symm⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := exists_exp_turn (mem_sphere_zero_iff_norm.1 hz)
      exact ⟨γ t, ⟨t, rfl⟩, ((hfb _ hz).trans (by rw [hbγ])).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      have h1 := mem_sphere_zero_iff_norm.2 (norm_exp_turn t)
      refine ⟨_, h1, (hfb _ h1).trans ?_⟩
      rw [hbγ]

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 3) ∞ X] in
/-- The disc at height zero of a smooth chart is a smoothly embedded disc. -/
theorem isSmoothDisc_of_chart {e : OpenPartialHomeomorph (ℂ × ℝ) X}
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (hsub : closedBall 0 1 ×ˢ {0} ⊆ e.source) :
    Manifold3.IsSmoothDisc (e '' (closedBall 0 1 ×ˢ {0})) ((fun z => e (z, 0)) '' sphere 0 1) := by
  have hs : ∀ z ∈ closedBall (0 : ℂ) 1, ((z, 0) : ℂ × ℝ) ∈ e.source := fun z hz => hsub ⟨hz, rfl⟩
  have hj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ fun z : ℂ => ((z, 0) : ℂ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine ⟨fun z => e (z, 0), ⟨{z | (z, 0) ∈ e.source}, e.open_source.preimage hj.continuous, hs,
    he.comp hj.contMDiffOn fun z hz => hz⟩, fun z hz w hw h =>
      congrArg Prod.fst (e.injOn (hs z hz) (hs w hw) h), fun z hz => ?_, ?_, rfl⟩
  · have h1 := _root_.Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn e he he' (hs z hz)
    have h2 : HasFDerivAt (fun z : ℂ => ((z, 0) : ℂ × ℝ)) ((ContinuousLinearMap.id ℝ ℂ).prod 0) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)
    rw [show (fun z => e (z, 0)) = e ∘ fun z => (z, (0 : ℝ)) from rfl,
      mfderiv_comp z (h1.mdifferentiableAt (by simp)) (hj.mdifferentiable (by simp) z),
      mfderiv_eq_fderiv, h2.fderiv, ← h1.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective.comp fun v w h =>
      congrArg Prod.fst h
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
      exact ⟨z, hz, rfl⟩

/-- **Disjoint null-homotopic curves bound disjoint discs.** Disjoint simple closed curves of the
frontier of the side `U`, each of which is the rim of a map of the disc into the closure of `U` off
the closed set `K`, bound pairwise disjoint smoothly embedded discs in `U` off `K`. -/
theorem boundDisjointDiscsIn_of_null (h : IsSideCollar C U) (o : ManifoldOrientation (𝓡 2) F)
    {ι : Type*} [Finite ι] {γ : ι → SimpleClosedCurve (𝓡 2) F}
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) {K : Set X} (hK : IsClosed K)
    (hnull : ∀ i, ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ closure U \ K) ∧
      ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = C (γ i t, 0)) :
    BoundingDiscs.BoundDisjointDiscsIn (U \ K) fun i => (fun p => C (p, 0)) '' (γ i).range := by
  classical
  set c : ι → Set X := fun i => (fun p => C (p, 0)) '' (γ i).range
  suffices key : ∀ s : Finset ι, ∃ Δ : ι → Set X,
      (∀ i ∈ s, IsClosed (Δ i) ∧ Manifold3.IsSmoothDisc (Δ i) (c i) ∧ Δ i \ c i ⊆ U \ K) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Δ i) (Δ j)) ∧
      ∀ j ∉ s, ∃ f : ℂ → X, Continuous f ∧ (∀ z, f z ∈ closure U \ (K ∪ ⋃ i ∈ s, Δ i)) ∧
        (∀ z, 1 ≤ ‖z‖ → f z ∈ c j) ∧
        ∀ t : ℝ, f (Complex.exp (2 * π * Complex.I * t)) = C (γ j t, 0) by
    have := Fintype.ofFinite ι
    obtain ⟨Δ, h1, h2, -⟩ := key Finset.univ
    exact ⟨Δ, fun i => (h1 i (Finset.mem_univ i)).2,
      fun i j hij => h2 i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅, by simp, by simp, fun j _ => ?_⟩
    obtain ⟨D, hD, hDU, hDγ⟩ := hnull j
    let r : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
    have hm : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => one_pos.trans_le (le_max_left _ _)
    have hr : Continuous r := ((continuous_const.max continuous_norm).inv₀ fun z => (hm z).ne').smul
      continuous_id
    have hrb : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hm z).le,
        inv_mul_le_iff₀ (hm z), mul_one]
      exact le_max_right _ _
    refine ⟨D ∘ r, hD.comp_continuous hr hrb, fun z => by simpa using hDU _ (hrb z), fun z hz => ?_,
      fun t => ?_⟩
    · obtain ⟨t, ht⟩ := exists_exp_turn (z := r z) (by
        change ‖((max 1 ‖z‖)⁻¹ : ℝ) • z‖ = 1
        rw [max_eq_right hz, Smoothing.norm_inv_norm_smul (norm_pos_iff.1 (one_pos.trans_le hz))])
      exact ⟨γ j t, ⟨t, rfl⟩, by rw [comp_apply, ← ht, hDγ]⟩
    · change D (((max 1 ‖_‖)⁻¹ : ℝ) • _) = _
      rw [norm_exp_turn, max_self, inv_one, one_smul, hDγ]
  | insert k s hks ih =>
    obtain ⟨Δ, hΔ, hΔd, hf⟩ := ih
    obtain ⟨f, hfc, hfU, -, hfγ⟩ := hf k hks
    set K' : Set X := K ∪ ⋃ i ∈ s, Δ i
    have hK' : IsClosed K' := hK.union (s.finite_toSet.isClosed_biUnion fun i hi => (hΔ i hi).1)
    set O : Set F := (⋃ i ∈ {i | i ≠ k}, (γ i).range)ᶜ
    have hO : IsOpen O := ((toFinite {i | i ≠ k}).isClosed_biUnion fun i _ =>
      (γ i).isCompact_range.isClosed).isOpen_compl
    have hkO : (γ k).range ⊆ O := fun p hp hm => by
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hm
      exact disjoint_left.1 (hγ hi) hpi hp
    obtain ⟨e, he, he', hsub, heK, hemem, heO, herim⟩ := exists_discChart h o hO hkO hK'
      hfc.continuousOn (fun z _ => hfU z) hfγ
    set E := e '' (closedBall 0 1 ×ˢ {0})
    have hsub0 : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ e.source := fun p hp =>
      hsub ⟨hp.1, (hp.2 : p.2 = 0).symm ▸ ⟨by norm_num, by norm_num⟩⟩
    have hEt : E ⊆ e.target := image_subset_iff.2 fun p hp => e.map_source (hsub0 hp)
    have hEK : Disjoint E K' := heK.mono_left hEt
    have hEc : IsClosed E := (((isCompact_closedBall _ _).prod
      isCompact_singleton).image_of_continuousOn (e.continuousOn.mono hsub0)).isClosed
    have hEd : Manifold3.IsSmoothDisc E (c k) := by
      have h1 := isSmoothDisc_of_chart he he' hsub0
      rwa [herim] at h1
    have hΔE : ∀ i ∈ s, update Δ k E i = Δ i := fun i hi =>
      update_of_ne (fun h : i = k => hks (h ▸ hi)) _ _
    have hΔK : ∀ i ∈ s, Δ i ⊆ K' := fun i hi => (subset_biUnion_of_mem (u := Δ) hi).trans
      subset_union_right
    have hUcl : ∀ x, x ∈ closure U ↔ x ∈ U ∨ x ∈ frontier U := fun x => by
      rw [closure_eq_self_union_frontier, mem_union]
    refine ⟨update Δ k E, fun i hi => ?_, fun i hi j hj hij => ?_, fun j hj => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [update_self]
        refine ⟨hEc, hEd, fun x hx => ?_⟩
        refine ⟨?_, fun hxK => disjoint_left.1 hEK hx.1 (.inl hxK)⟩
        obtain ⟨⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩, hxc⟩ := hx
        refine (hemem _ (hsub0 ⟨hz, rfl⟩)).1.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 =>
          hxc (herim.subset ⟨z, mem_sphere_zero_iff_norm.2 h1, rfl⟩))
      · rw [hΔE i hi]
        exact hΔ i hi
    · rcases Finset.mem_insert.1 hi with rfl | his <;> rcases Finset.mem_insert.1 hj with rfl | hjs
      · exact absurd rfl hij
      · rw [update_self, hΔE j hjs]
        exact hEK.mono_right (hΔK j hjs)
      · rw [update_self, hΔE i his]
        exact (hEK.mono_right (hΔK i his)).symm
      · rw [hΔE i his, hΔE j hjs]
        exact hΔd i his j hjs hij
    · rw [Finset.mem_insert, not_or] at hj
      obtain ⟨q, hqc, hqU, hqo, hqγ⟩ := hf j hj.2
      obtain ⟨g, hgc, hgU, hgq⟩ := exists_pushOff (A := closure U \ K') hsub
        (fun p hp => by
          rw [Set.mem_sdiff, and_iff_left (disjoint_left.1 heK (e.map_source hp)), hUcl,
            (hemem p hp).1, (hemem p hp).2, le_iff_lt_or_eq]) hqc hqU fun z hz hm => by
          obtain ⟨p, hp, hpq⟩ := hqo z hz
          have h1 : q z ∈ e.target := image_subset_iff.2 (fun p hp => e.map_source (hsub hp)) hm
          have h2 : q z ∈ frontier U := by
            rw [h.frontier_eq, ← hpq]
            exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩
          obtain ⟨p', hp', hpq'⟩ := heO ⟨h1, h2⟩
          have h3 : p' = p := congrArg Prod.fst (h.injective (hpq'.trans hpq.symm))
          exact hp' (mem_iUnion₂.2 ⟨j, hj.1, h3 ▸ hp⟩)
      refine ⟨g, hgc, fun z => ⟨(hgU z).1.1, ?_⟩, fun z hz => hgq z hz ▸ hqo z hz,
        fun t => (hgq _ (norm_exp_turn t).ge).trans (hqγ t)⟩
      rintro (hm | hm)
      · exact (hgU z).1.2 (.inl hm)
      · obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 hm
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact (hgU z).2 (by rwa [update_self] at hm)
        · exact (hgU z).1.2 (hΔK i hi (by rwa [hΔE i hi] at hm))

end Published2.Links.EmbeddedDiagram
