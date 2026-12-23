/-
The strings of a tangle near the circles.
-/
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Lemmas.Planar.SimilarNetwork
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Levels
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PictureMap
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Spiral
import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The strings of a tangle near the circles

The strings of a planar tangle cross the boundary circles of its discs. A chart of the disc makes
them straight near the circle.

## Main definitions

* `FurtherNotions.PlanarIsotopy.CrossesCircle`: a set crosses the unit circle at given angles.

## Main results

* `FurtherNotions.PlanarIsotopy.map_nhdsWithin_arc`: the strings near a point of an arc.
* `FurtherNotions.PlanarIsotopy.isCurveAt_support`: the strings away from the end points.
* `FurtherNotions.PlanarIsotopy.CrossesCircle.exists_straight`: the set becomes a union of rays.
* `FurtherNotions.PlanarIsotopy.exists_graph_of_crossing`: near its end a string is the graph of a
  function of the radius.
* `FurtherNotions.PlanarIsotopy.exists_crossesCircle`, `FurtherNotions.PlanarIsotopy.exists_rayChart`: the
  strings cross the circle of a disc, and they become rays in a chart of the disc.
-/

open Set Metric Filter Topology ComplexConjugate PlanarAlgebra
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### The strings of a tangle near a point

Near one of its points a system of disjoint curves is a single smooth curve, and near an end point
it is a single arc that stops there. -/

section StringPoints

open PlanarAlgebra

/-- A curve without double points over a compact set of parameters is an embedding. -/
theorem map_nhdsWithin_of_injOn {k : ℝ → ℂ} {J : Set ℝ} {t : ℝ} (hJ : IsCompact J)
    (hk : Continuous k) (hi : InjOn k J) (ht : t ∈ J) : map k (𝓝[J] t) = 𝓝[k '' J] (k t) := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  have h1 : IsEmbedding (J.domRestrict k) :=
    ((hk.comp continuous_subtype_val).isClosedEmbedding (injOn_iff_injective.1 hi)).isEmbedding
  have h2 := h1.map_nhds_eq ⟨t, ht⟩
  rw [range_domRestrict] at h2
  rw [nhdsWithin_eq_map_subtype_coe ht, map_map]
  exact h2

/-- A closed curve without double points is an embedding of the circle. -/
theorem map_nhds_of_periodic {k : ℝ → ℂ} (hk : Continuous k) (hp : Function.Periodic k 1)
    (hi : InjOn k (Ico 0 1)) (t : ℝ) : map k (𝓝 t) = 𝓝[k '' Icc 0 1] (k t) := by
  have h0 : Continuous (hp.lift : AddCircle (1 : ℝ) → ℂ) := continuous_quot_lift _ hk
  have h1 : Function.Injective (hp.lift : AddCircle (1 : ℝ) → ℂ) := fun x y h => by
    have h2 : ∀ z : AddCircle (1 : ℝ), hp.lift z = k (AddCircle.equivIco 1 0 z) := fun z => by
      conv_lhs => rw [← AddCircle.coe_equivIco (p := 1) (a := 0) (y := z)]
      rfl
    have h3 : ∀ z : AddCircle (1 : ℝ), (AddCircle.equivIco 1 0 z : ℝ) ∈ Ico (0 : ℝ) 1 := fun z => by
      simpa using (AddCircle.equivIco 1 0 z).2
    rw [h2, h2] at h
    exact (AddCircle.equivIco 1 0).injective (Subtype.ext (hi (h3 x) (h3 y) h))
  have h2 := (h0.isClosedEmbedding h1).isEmbedding.map_nhds_eq (t : AddCircle (1 : ℝ))
  have h3 : range (hp.lift : AddCircle (1 : ℝ) → ℂ) = k '' Icc 0 1 := by
    have h4 := hp.image_Icc one_pos 0
    rw [zero_add] at h4
    exact (QuotientAddGroup.mk_surjective.range_comp _).symm.trans h4.symm
  rw [h3, QuotientAddGroup.nhds_eq, map_map] at h2
  exact h2

variable (C : CurveSystem)

/-- The union of the curves of a system is compact. -/
theorem isCompact_support : IsCompact C.support :=
  isCompact_iUnion fun s => isCompact_Icc.image (C.smooth s).continuous

/-- Near a point of one of the curves no other curve passes. -/
theorem nhdsWithin_support {s : Fin C.m ⊕ Fin C.l} {z : ℂ} (hz : z ∈ C.curve s '' Icc 0 1) :
    𝓝[C.support] z = 𝓝[C.curve s '' Icc 0 1] z := by
  have h1 : ∀ᶠ w in 𝓝 z, ∀ s', s' ≠ s → w ∉ C.curve s' '' Icc 0 1 := by
    refine eventually_all.2 fun s' => eventually_imp_distrib_left.2 fun hs' => ?_
    exact (isCompact_Icc.image (C.smooth s').continuous).isClosed.isOpen_compl.mem_nhds fun h =>
      disjoint_left.1 (C.disjoint hs') h hz
  refine nhdsWithin_eq_iff_eventuallyEq.2 ?_
  filter_upwards [h1] with w hw
  refine propext ⟨fun h => ?_, fun h => mem_iUnion_of_mem s h⟩
  obtain ⟨s', hs'⟩ := mem_iUnion.1 h
  by_contra h2
  exact hw s' (fun h3 => h2 (h3 ▸ hs')) hs'

/-- The strings near a point of an arc. -/
theorem map_nhdsWithin_arc (a : Fin C.m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    map (C.curve (.inl a)) (𝓝[Icc 0 1] t) = 𝓝[C.support] (C.curve (.inl a) t) := by
  rw [map_nhdsWithin_of_injOn isCompact_Icc (C.smooth _).continuous (C.injOn_arc a) ht,
    nhdsWithin_support C (mem_image_of_mem _ ht)]

/-- Away from the end points the strings are parametrised by the curves of the system. -/
theorem map_nhds_curve {s : Fin C.m ⊕ Fin C.l} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : C.curve s t ∉ range C.endpoint) :
    map (C.curve s) (𝓝 t) = 𝓝[C.support] (C.curve s t) := by
  cases s with
  | inl a =>
    rw [← map_nhdsWithin_arc C a ht, nhdsWithin_eq_nhds.2]
    refine Icc_mem_nhds (ht.1.lt_of_ne' fun h => hz ⟨(a, false), ?_⟩)
      (ht.2.lt_of_ne fun h => hz ⟨(a, true), ?_⟩) <;> rw [h] <;> rfl
  | inr c =>
    rw [nhdsWithin_support C (mem_image_of_mem _ ht)]
    exact map_nhds_of_periodic (C.smooth _).continuous (C.periodic c) (C.injOn_loop c) t

/-- Away from the end points the strings are parametrised by one of the curves of the system. -/
theorem exists_map_nhds_support {z : ℂ} (hz : z ∈ C.support) (hz' : z ∉ range C.endpoint) :
    ∃ s, ∃ t ∈ Icc (0 : ℝ) 1, C.curve s t = z ∧ map (C.curve s) (𝓝 t) = 𝓝[C.support] z := by
  obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.1 hz
  exact ⟨s, t, ht, rfl, map_nhds_curve C ht hz'⟩

/-- **Away from the end points the strings are smooth curves.** -/
theorem isCurveAt_support {z : ℂ} (hz : z ∈ C.support) (hz' : z ∉ range C.endpoint) :
    IsCurveAt C.support z := by
  obtain ⟨s, t, -, h1, h2⟩ := exists_map_nhds_support C hz hz'
  exact ⟨_, t, C.smooth s, C.regular s t, h1, h2⟩

end StringPoints

/-! ### Sets that cross the unit circle

A set that crosses the unit circle at finitely many points, from the inside or from the outside, is
straightened near the circle: it is carried onto rays with given angles. -/

section Cross

/-- The set `K` meets the unit circle at the points with the angles in `M`. On the outside, for
`σ = 1`, or on the inside, for `σ = -1`, it consists near the circle of smooth curves through these
points, along each of which the angle is a function of the radius. -/
structure CrossesCircle (σ : ℝ) (K : Set ℂ) (M : Finset ℝ) : Prop where
  isClosed : IsClosed K
  abs_lt : ∀ a ∈ M, |a| < Real.pi
  mem : ∀ a ∈ Icc (-Real.pi) Real.pi, polar a ∈ K → a ∈ M
  graph : ∀ a ∈ M, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = a ∧
    ∀ᶠ w in 𝓝 (a : ℂ), 0 ≤ σ * w.im → (polar w ∈ K ↔ w.re = g w.im)

/-- The map from polar coordinates to the plane is continuous. -/
theorem continuous_polar : Continuous polar := by
  unfold polar
  fun_prop

variable {σ : ℝ} {K : Set ℂ} {M B : Finset ℝ}

/-- **A set that crosses the unit circle is made straight near the circle.** -/
theorem CrossesCircle.exists_straight (h : CrossesCircle σ K M) (hB : ∀ b ∈ B, |b| < Real.pi)
    (hBM : B.card = M.card) :
    ∃ P : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo P ∧ (∀ z, ‖P z‖ = ‖z‖) ∧
      P (-Complex.I) = -Complex.I ∧
      ∀ᶠ u : ℝ in 𝓝 0, 0 ≤ σ * u → ∀ x ∈ Ico (-Real.pi) Real.pi,
        (P (polar ⟨x, u⟩) ∈ K ↔ x ∈ B) := by
  obtain ⟨r, hr0, hrπ, hr⟩ : ∃ r, 0 < r ∧ r < Real.pi ∧ ∀ a ∈ B ∪ M, |a| < r := by
    have h1 : ∀ᶠ r in 𝓝[<] Real.pi, ∀ a ∈ B ∪ M, |a| < r := by
      refine (Finset.eventually_all _).2 fun a ha => nhdsWithin_le_nhds (lt_mem_nhds ?_)
      exact (Finset.mem_union.1 ha).elim (hB a) (h.abs_lt a)
    obtain ⟨r, hr, hr'⟩ := (h1.and (Ioo_mem_nhdsLT Real.pi_pos)).exists
    exact ⟨r, hr'.1, hr'.2, hr⟩
  choose! g hg hg0 hgK using h.graph
  obtain ⟨m, hm, hmB⟩ := exists_strictMonoOn_image_eq hBM
  have hmM : ∀ b ∈ B, m b ∈ M := fun b hb => Finset.mem_coe.1 (hmB ▸ mem_image_of_mem m hb)
  -- the slide that carries the rays onto the set
  set μ : ℝ → ℂ → ℝ := fun b w => w.re + (g (m b) w.im - b) with hμ
  have hμs : ∀ b ∈ B, ContDiff ℝ ∞ (μ b) := fun b hb => Complex.reCLM.contDiff.add
    (((hg _ (hmM b hb)).comp Complex.imCLM.contDiff).sub contDiff_const)
  have hμ0 : ∀ b ∈ B, μ b ⟨b, 0⟩ = m b := fun b hb => by
    simp only [hμ, hg0 _ (hmM b hb)]
    ring
  obtain ⟨F₀, hF₀, hF₀B⟩ := exists_isSlide_germs (y₀ := 0) hr0 B μ
    (fun b hb => hr b (Finset.mem_union_left _ hb)) hμs (fun b hb w => by
      have h1 := hasDerivAt_mk_left ((hμs b hb).differentiable (by simp)) w.re w.im
      have h2 : HasDerivAt (fun x : ℝ => x + (g (m b) w.im - b)) 1 w.re :=
        (hasDerivAt_id' _).add_const _
      rw [show fderiv ℝ (μ b) w 1 = 1 from h1.unique h2]
      exact one_pos)
    (fun b hb => by
      rw [hμ0 b hb]
      exact hr _ (Finset.mem_union_right _ (hmM b hb)))
    (fun b hb b' hb' hbb' => by
      simp only
      rw [hμ0 b hb, hμ0 b' hb']
      exact hm hb hb' hbb')
  set χ : ℝ → ℝ := fun y => Real.smoothTransition (y + 2) with hχ
  have hχ1 : ∀ w : ℂ, -1 ≤ w.im → mix χ (fun z => z.re) F₀ w = F₀ w := fun w hw =>
    mix_of_eq_one (Real.smoothTransition.one_of_one_le (by linarith))
  have hF := (isSlide_re r).mix hF₀ (χ := χ)
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
    (fun _ => Real.smoothTransition.nonneg _) (fun _ => Real.smoothTransition.le_one _)
  set F := mix χ (fun z => z.re) F₀
  obtain ⟨P, hP, hPn, hP0, hPF⟩ := hF.exists_polar (l := -2) hr0.le hrπ fun w hw =>
    mix_of_eq_zero (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hFπ : ∀ w : ℂ, |w.re| = |Real.pi| → F w = w.re := fun w hw => hF.eq_re w (by
    rw [hw, abs_of_pos Real.pi_pos]
    exact hrπ.le)
  refine ⟨P, hP, hPn, hP0, ?_⟩
  -- the points near the circle
  have hFc : Continuous fun w : ℂ => (⟨F w, w.im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (hF.contDiff.continuous.prodMk Complex.continuous_im)
  have hnear : ∀ x ∈ Icc (-Real.pi) Real.pi, ∀ᶠ p : ℝ × ℝ in 𝓝 (0, x), 0 ≤ σ * p.1 →
      (polar ⟨F ⟨p.2, p.1⟩, p.1⟩ ∈ K ↔ p.2 ∈ B) := by
    intro x hx
    have hc : Tendsto (fun p : ℝ × ℝ => (⟨p.2, p.1⟩ : ℂ)) (𝓝 (0, x)) (𝓝 ⟨x, 0⟩) :=
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_snd.prodMk continuous_fst)).tendsto' _ _ rfl
    have h0 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, x), p.2 ∉ B.erase x :=
      continuous_snd.continuousAt.eventually
        ((B.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
    by_cases hxB : x ∈ B
    · have h1 : Tendsto (fun w : ℂ => (⟨F w, w.im⟩ : ℂ)) (𝓝 ⟨x, 0⟩) (𝓝 (m x : ℂ)) := by
        refine hFc.tendsto' _ _ ?_
        rw [hχ1 ⟨x, 0⟩ (by norm_num), (hF₀B x hxB).self_of_nhds, hμ0 x hxB]
        rfl
      have h2 : ∀ᶠ w : ℂ in 𝓝 ⟨x, 0⟩, -1 ≤ w.im :=
        Complex.continuous_im.continuousAt.eventually (le_mem_nhds (by norm_num))
      filter_upwards [hc.eventually (h1.eventually (hgK _ (hmM x hxB))), hc.eventually h2,
        hc.eventually (hF₀B x hxB), h0] with p h4 h5 h6 h7 h8
      rw [Finset.mem_erase, not_and'] at h7
      rw [h4 h8, hχ1 ⟨p.2, p.1⟩ h5, h6]
      constructor
      · intro h9
        have h10 : p.2 = x := by
          simp only [hμ] at h9
          linarith
        rwa [h10]
      · intro h9
        rw [not_not.1 (h7 h9)]
        simp [hμ]
    · have h1 : polar ⟨F ⟨x, 0⟩, 0⟩ ∉ K := fun h1 => by
        have hFM : F ⟨x, 0⟩ ∈ M := by
          have h2 := (hF.strictMono 0).monotone hx.1
          have h3 := (hF.strictMono 0).monotone hx.2
          rw [hFπ ⟨-Real.pi, 0⟩ (abs_neg _)] at h2
          rw [hFπ ⟨Real.pi, 0⟩ rfl] at h3
          exact h.mem _ ⟨h2, h3⟩ h1
        obtain ⟨b, hb, hbx⟩ := (Set.ext_iff.1 hmB _).2 hFM
        have h2 : F ⟨b, 0⟩ = m b := by
          rw [hχ1 ⟨b, 0⟩ (by norm_num), (hF₀B b hb).self_of_nhds, hμ0 b hb]
        rw [← h2] at hbx
        exact hxB ((hF.strictMono 0).injective hbx ▸ hb)
      have h2 : ∀ᶠ w : ℂ in 𝓝 ⟨x, 0⟩, polar ⟨F w, w.im⟩ ∉ K :=
        (continuous_polar.comp hFc).continuousAt.eventually (h.isClosed.isOpen_compl.mem_nhds h1)
      filter_upwards [hc.eventually h2, h0] with p h4 h5 _
      exact iff_of_false h4 fun h6 => h5 (Finset.mem_erase.2 ⟨fun h7 => hxB (h7 ▸ h6), h6⟩)
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun u x => 0 ≤ σ * u → (polar ⟨F ⟨x, u⟩, u⟩ ∈ K ↔ x ∈ B)) hnear] with u hu hσ x hx
  rw [hPF ⟨x, u⟩ hx]
  exact hu x (Ico_subset_Icc_self hx) hσ

end Cross

/-! ### A string near its end

A string that crosses the unit circle where it ends is near this point the graph of a smooth
function, which gives the angle in terms of the radius. -/

section Leg

variable {k : ℝ → ℂ} {t₀ a σ τ : ℝ} {K : Set ℂ} {J : Set ℝ}

/-- Polar coordinates are smooth near a point off the negative imaginary axis. -/
theorem contDiffAt_angleLog {z : ℂ} (hz : -(Complex.I * z) ∈ Complex.slitPlane) :
    ContDiffAt ℂ ∞ angleLog z :=
  contDiffAt_const.mul ((Complex.contDiffAt_log hz).comp z (contDiffAt_const.mul contDiffAt_id).neg)

/-- A point of the unit circle with an angle strictly between `-π` and `π` is off the negative
imaginary axis. -/
theorem mem_slitPlane_polar (ha : |a| < Real.pi) :
    -(Complex.I * polar a) ∈ Complex.slitPlane := by
  have h1 : -(Complex.I * polar a) = Complex.exp ((-a : ℝ) * Complex.I) := by
    rw [polar, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
    congr 1
    push_cast
    ring
  rw [h1, Complex.mem_slitPlane_iff, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  by_contra h
  rw [not_or, not_not, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_lt.1 ha).2])
    (by linarith [(abs_lt.1 ha).1])] at h
  rw [h.2, Real.cos_zero] at h
  exact h.1 one_pos

/-- **A string near its end.** -/
theorem exists_graph_of_crossing (hk : ContDiff ℝ ∞ k) (ha : |a| < Real.pi)
    (hka : k t₀ = polar a) (hd : (conj (k t₀) * deriv k t₀).re ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) (hJ : ∀ᶠ t in 𝓝 t₀, t ∈ J ↔ 0 ≤ τ * (t - t₀))
    (hside : ∀ᶠ t in 𝓝[J] t₀, 0 ≤ σ * Real.log ‖k t‖) (hK : map k (𝓝[J] t₀) = 𝓝[K] (k t₀)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = a ∧
      ∀ᶠ w in 𝓝 (a : ℂ), 0 ≤ σ * w.im → (polar w ∈ K ↔ w.re = g w.im) := by
  -- the string in polar coordinates
  have hslit : ∀ᶠ t in 𝓝 t₀, -(Complex.I * k t) ∈ Complex.slitPlane := by
    have h1 : Continuous fun t => -(Complex.I * k t) := (continuous_const.mul hk.continuous).neg
    refine h1.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    change -(Complex.I * k t₀) ∈ _
    rw [hka]
    exact mem_slitPlane_polar ha
  have hL : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ (fun t => angleLog (k t)) t := hslit.mono fun t ht =>
    ((contDiffAt_angleLog ht).restrict_scalars ℝ).comp t hk.contDiffAt
  obtain ⟨x, hx, hxL⟩ := MorseLemma.exists_contDiff_eventuallyEq (hL.mono fun t ht =>
    Complex.reCLM.contDiff.contDiffAt.comp t ht)
  obtain ⟨y, hy, hyL⟩ := MorseLemma.exists_contDiff_eventuallyEq (hL.mono fun t ht =>
    Complex.imCLM.contDiff.contDiffAt.comp t ht)
  have hangle : ∀ w : ℂ, |w.re| < Real.pi → angleLog (polar w) = w := fun w hw =>
    angleLog_polar ⟨(abs_lt.1 hw).1.le, (abs_lt.1 hw).2⟩
  have hL0 : angleLog (k t₀) = a := hka ▸ hangle a ha
  have hx0 : x t₀ = a := hxL.self_of_nhds.trans (congrArg Complex.re hL0)
  have hy0 : y t₀ = 0 := hyL.self_of_nhds.trans (congrArg Complex.im hL0)
  have hy' : deriv y t₀ ≠ 0 := by
    have h1 : HasDerivAt (fun t => -(Complex.I * k t)) (-(Complex.I * deriv k t₀)) t₀ :=
      ((hk.differentiable (by simp) t₀).hasDerivAt.const_mul _).neg
    have h2 := (h1.clog_real hslit.self_of_nhds).const_mul Complex.I
    have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ h2
    rw [(hyL.hasDerivAt_iff.2 h3).deriv, neg_div_neg_eq, mul_div_mul_left _ _ Complex.I_ne_zero]
    have h4 : (Complex.I * (deriv k t₀ / k t₀)).im = (conj (k t₀) * deriv k t₀).re := by
      have h5 : Complex.normSq (k t₀) = 1 := by
        rw [hka, Complex.normSq_eq_norm_sq, norm_polar]
        simp
      rw [div_eq_inv_mul, Complex.inv_def, h5]
      simp
    rwa [← h4] at hd
  obtain ⟨g, hg, hgxy⟩ := exists_comp_eventuallyEq hy hx hy'
  refine ⟨g, hg, by rw [← hy0, ← hx0, hgxy.self_of_nhds], ?_⟩
  -- the side of the circle tells the part of the string
  have hyside : ∀ᶠ t in 𝓝 t₀, 0 ≤ σ * y t ↔ t ∈ J := by
    have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have hsign : ∀ c : ℝ, 0 < c * deriv y t₀ →
        ∀ᶠ t in 𝓝 t₀, SignType.sign (τ * (c * y t)) = SignType.sign (τ * (t - t₀)) := by
      intro c hc
      filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun t => c * y t)
        (by rwa [deriv_const_mul _ (hy.differentiable (by simp) t₀)]) (by rw [hy0, mul_zero])]
        with t ht
      rw [sign_mul, ht, ← sign_mul]
    have hc0 : σ * τ * deriv y t₀ ≠ 0 := by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simpa using hy'
    rcases hc0.lt_or_gt with hc | hc
    · have h1 : Tendsto (fun s : ℝ => t₀ + τ * s) (𝓝[>] 0) (𝓝 t₀) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      have h2 := hsign (-(σ * τ)) (by linarith)
      obtain ⟨s, ⟨hs1, hs2, hs3, hs4⟩, hs⟩ := ((h1.eventually (hJ.and
        ((eventually_nhdsWithin_iff.1 hside).and (h2.and hyL)))).and self_mem_nhdsWithin).exists
      have h3 : τ * (t₀ + τ * s - t₀) = s := by linear_combination s * hττ
      have h4 : τ * (-(σ * τ) * y (t₀ + τ * s)) = -(σ * y (t₀ + τ * s)) := by
        linear_combination -σ * y (t₀ + τ * s) * hττ
      rw [h3] at hs1 hs3
      have h5 := hs2 (hs1.2 hs.le)
      rw [h4, sign_pos hs, sign_eq_one_iff, hs4] at hs3
      rw [← angleLog_im] at h5
      exact absurd hs3 (not_lt.2 (neg_nonpos.2 h5))
    · filter_upwards [hsign _ hc, hJ] with t ht hJ
      have h4 : τ * (σ * τ * y t) = σ * y t := by linear_combination σ * y t * hττ
      rw [hJ, ← sign_nonneg_iff, ← h4, ht, sign_nonneg_iff]
  have hKJ : ∀ᶠ t in 𝓝 t₀, t ∈ J → k t ∈ K := by
    have h1 : K ∈ map k (𝓝[J] t₀) := hK ▸ self_mem_nhdsWithin
    exact eventually_nhdsWithin_iff.1 h1
  have hxy : ∀ᶠ t in 𝓝 t₀, angleLog (k t) = ⟨g (y t), y t⟩ := by
    filter_upwards [hxL, hyL, hgxy] with t h1 h2 h3
    exact Complex.ext (h1.symm.trans h3.symm) h2.symm
  have hK' : ∀ᶠ w : ℂ in 𝓝 (a : ℂ), |w.re| < Real.pi :=
    (continuous_abs.comp Complex.continuous_re).continuousAt.eventually (gt_mem_nhds ha)
  have h2 : ∀ᶠ w : ℂ in 𝓝 (a : ℂ), polar w ∈ K → w.re = g w.im := by
    have h1 := image_mem_map (m := k) (show {t | angleLog (k t) = ⟨g (y t), y t⟩} ∈ 𝓝[J] t₀
      from nhdsWithin_le_nhds hxy)
    rw [hK, hka] at h1
    filter_upwards [continuous_polar.continuousAt.eventually (eventually_nhdsWithin_iff.1 h1), hK']
      with w h2 h3 h4
    obtain ⟨t, ht, htw⟩ := h2 h4
    rw [htw, hangle w h3] at ht
    rw [ht]
  have h3 : ∀ᶠ w : ℂ in 𝓝 (a : ℂ), ∃ t, y t = w.im ∧ angleLog (k t) = ⟨g w.im, w.im⟩ ∧
      k t ≠ 0 ∧ (0 ≤ σ * y t → k t ∈ K) := by
    have h1 : map y (𝓝 t₀) = 𝓝 ((a : ℂ).im) := by
      rw [(hy.hasStrictDerivAt (by simp)).map_nhds_eq hy', hy0]
      rfl
    have h4 := image_mem_map (m := y) (hxy.and (hslit.and (hyside.and hKJ)))
    rw [h1] at h4
    filter_upwards [Complex.continuous_im.continuousAt.eventually h4] with w hw
    obtain ⟨t, ⟨ht1, ht2, ht3, ht4⟩, htw⟩ := hw
    refine ⟨t, htw, htw ▸ ht1, fun h0 => ?_, fun h5 => ht4 (ht3.1 h5)⟩
    rw [h0, mul_zero, neg_zero] at ht2
    exact Complex.zero_notMem_slitPlane ht2
  filter_upwards [h2, h3] with w h2 h3 hw
  refine ⟨h2, fun hwg => ?_⟩
  obtain ⟨t, ht, htL, ht0, htK⟩ := h3
  have h4 : angleLog (k t) = w := htL.trans (Complex.ext hwg.symm rfl)
  rw [← h4, polar_angleLog ht0]
  exact htK (ht ▸ hw)

end Leg

/-! ### The strings near the circle of a disc

Seen from a disc of a planar tangle, the strings cross the unit circle at the marked points. So
there is a chart of the disc in which they are rays near the circle. -/

section Crossing

variable (D : PlanarDiagram) {i : Fin (D.n + 1)} {c : ℂ ≃ₜ ℂ} {e : ℂ} {σ : ℝ}

/-- **The strings cross the circle of a disc at the marked points.** -/
theorem exists_crossesCircle (he : ‖e‖ = 1) (hc : ∀ z, c z = D.chart i (e * z))
    (hσ : σ = 1 ∨ σ = -1) (hside : ∀ z, c z ∈ D.curves.support → 0 ≤ σ * Real.log ‖z‖)
    (h0 : c (-Complex.I) ∉ D.marks i) :
    ∃ M : Finset ℝ, M.card = 2 * D.colour i ∧ CrossesCircle σ (c ⁻¹' D.curves.support) M := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (he ▸ one_ne_zero)
  have hsymm : ∀ p, c.symm p = e⁻¹ * (D.chart i).symm p := fun p => by
    rw [Homeomorph.symm_apply_eq, hc, mul_inv_cancel_left₀ he0, Homeomorph.apply_symm_apply]
  have hmarks : ∀ p, p ∈ D.marks i ↔ p ∈ D.curves.support ∧ ‖c.symm p‖ = 1 := fun p => by
    have h1 : p ∈ (D.marks i : Set ℂ) ↔ _ := Set.ext_iff.1 (coe_marks D i) p
    rw [Finset.mem_coe] at h1
    rw [h1, mem_inter_iff, hsymm, norm_mul, norm_inv, he, inv_one, one_mul,
      (D.chart i).image_eq_preimage_symm, mem_preimage, mem_sphere_zero_iff_norm]
  set θ : ℂ → ℝ := fun p => (angleLog (c.symm p)).re with hθ
  have hpolar : ∀ p ∈ D.marks i, polar (θ p) = c.symm p := fun p hp => by
    have h1 := ((hmarks p).1 hp).2
    have h2 : (θ p : ℂ) = angleLog (c.symm p) := Complex.ext rfl (by simp [angleLog_im, h1])
    rw [h2, polar_angleLog (norm_ne_zero_iff.1 (h1 ▸ one_ne_zero))]
  have hlt : ∀ p ∈ D.marks i, |θ p| < Real.pi := fun p hp => by
    have h1 : θ p ∈ Ico (-Real.pi) Real.pi := angleLog_re_mem (c.symm p)
    refine abs_lt.2 ⟨h1.1.lt_of_ne fun h2 => h0 ?_, h1.2⟩
    rwa [← polar_of_abs_eq_pi (a := θ p) (by rw [← h2, abs_neg, abs_of_pos Real.pi_pos]),
      hpolar p hp, c.apply_symm_apply]
  refine ⟨(D.marks i).image θ, ?_, (isCompact_support D.curves).isClosed.preimage c.continuous,
    fun a ha => ?_, fun a ha hK => ?_, fun a ha => ?_⟩
  · rw [Finset.card_image_of_injOn, D.card_marks]
    intro p hp q hq hpq
    have h1 := hpolar p hp
    rw [show θ p = θ q from hpq, hpolar q hq] at h1
    exact c.symm.injective h1.symm
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    exact hlt p hp
  · have h1 : c (polar a) ∈ D.marks i := (hmarks _).2 ⟨hK, by simp [norm_polar]⟩
    have h2 : a < Real.pi := ha.2.lt_of_ne fun h2 => h0 (by
      rwa [← polar_of_abs_eq_pi (a := a) (by rw [h2, abs_of_pos Real.pi_pos])])
    refine Finset.mem_image.2 ⟨_, h1, ?_⟩
    rw [hθ]
    simp only
    rw [c.symm_apply_apply, angleLog_polar ⟨ha.1, h2⟩]
    rfl
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨⟨s, b⟩, -, rfl⟩ := D.ends.surjOn ⟨i, hp⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = bif b then 1 else 0 := ⟨_, rfl⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [ht]
    have hend : D.curves.endpoint (s, b) = D.curves.curve (.inl s) t := by rw [ht]; rfl
    have hcs : ContDiff ℝ ∞ c.symm := by
      rw [show (c.symm : ℂ → ℂ) = fun p => e⁻¹ * (D.chart i).symm p from funext hsymm]
      exact contDiff_const.mul (D.chart_diffeo i).2.1
    refine exists_graph_of_crossing (k := fun t => c.symm (D.curves.curve (.inl s) t)) (t₀ := t)
      (τ := bif b then -1 else 1) (J := Icc 0 1) (hcs.comp (D.curves.smooth _)) (hlt _ hp) ?_ ?_ hσ
      (by cases b <;> simp) ?_ ?_ ?_
    · rw [hpolar _ hp, hend]
    · have h1 := D.transversal (s, b) i (D.marks_sub i hp)
      have h2 : HasDerivAt (fun u => c.symm (D.curves.curve (.inl s) u))
          (e⁻¹ * fderiv ℝ (D.chart i).symm (D.curves.curve (.inl s) t)
            (deriv (D.curves.curve (.inl s)) t)) t := by
        simp only [hsymm]
        exact ((((D.chart_diffeo i).2.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          ((D.curves.smooth _).differentiable (by simp) t).hasDerivAt).const_mul _)
      have h3 : conj e⁻¹ * e⁻¹ = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_inv, he]
        simp
      rw [h2.deriv, hsymm, map_mul, mul_mul_mul_comm, h3, one_mul]
      rw [hend, ← ht] at h1
      exact h1
    · cases b
      · filter_upwards [gt_mem_nhds (show t < 1 by simp [ht])] with u hu
        simp [ht, hu.le]
      · filter_upwards [lt_mem_nhds (show 0 < t by simp [ht])] with u hu
        simp [ht, hu.le]
    · refine eventually_nhdsWithin_of_forall fun u hu => hside _ ?_
      rw [c.apply_symm_apply]
      exact mem_iUnion_of_mem (.inl s) (mem_image_of_mem _ hu)
    · have h1 := congrArg (map c.symm) (map_nhdsWithin_arc D.curves s ht01)
      rw [map_map, c.symm.isEmbedding.map_nhdsWithin_eq, c.symm.image_eq_preimage_symm,
        c.symm_symm] at h1
      exact h1

/-- The strings lie in the closed unit disc. -/
theorem norm_le_one_of_mem_support {z : ℂ} (hz : z ∈ D.curves.support) : ‖z‖ ≤ 1 := by
  by_cases h : z ∈ range D.curves.endpoint
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨i, hi⟩ := D.ends.mapsTo (mem_univ x)
    have h1 := image_mono sphere_subset_closedBall (D.marks_sub i hi)
    cases i using Fin.cases with
    | zero =>
      rw [D.chart_zero] at h1
      simpa using h1
    | succ i => exact (mem_ball_zero_iff.1 (D.inside i h1)).le
  · exact (mem_ball_zero_iff.1 (D.interior ⟨hz, h⟩).1).le

/-- The strings lie outside the internal discs. -/
theorem one_le_norm_of_mem_support {i : Fin D.n} {z : ℂ}
    (hz : D.chart i.succ z ∈ D.curves.support) : 1 ≤ ‖z‖ := by
  by_contra h1
  have h2 : D.chart i.succ z ∈ D.chart i.succ '' closedBall 0 1 :=
    mem_image_of_mem _ (mem_closedBall_zero_iff.2 (not_le.1 h1).le)
  by_cases h : D.chart i.succ z ∈ range D.curves.endpoint
  · obtain ⟨x, hx⟩ := h
    obtain ⟨j, hj⟩ := D.ends.mapsTo (mem_univ x)
    rw [hx] at hj
    have h3 := D.marks_sub j hj
    cases j using Fin.cases with
    | zero =>
      rw [D.chart_zero] at h3
      obtain ⟨w, hw, hwz⟩ := h3
      have h4 := mem_ball_zero_iff.1 (D.inside i h2)
      rw [← hwz] at h4
      exact h4.ne (mem_sphere_zero_iff_norm.1 hw)
    | succ j =>
      obtain rfl | hij := eq_or_ne j i
      · obtain ⟨w, hw, hwz⟩ := h3
        rw [(D.chart j.succ).injective hwz, mem_sphere_zero_iff_norm] at hw
        exact h1 hw.ge
      · exact disjoint_left.1 (D.disjoint hij) (image_mono sphere_subset_closedBall h3) h2
  · exact (D.interior ⟨hz, h⟩).2 (mem_iUnion.2 ⟨i, h2⟩)

variable {B : Finset ℝ} {p : ℂ}

/-- **A chart of a disc in which the strings are rays near the circle.** The bottom point of the
circle is a given point that is not marked, and the rays have given angles. -/
theorem exists_rayChart (hp : p ∈ D.chart i '' sphere 0 1 \ ↑(D.marks i)) (hσ : σ = 1 ∨ σ = -1)
    (hside : ∀ z, D.chart i z ∈ D.curves.support → 0 ≤ σ * Real.log ‖z‖)
    (hB : ∀ b ∈ B, |b| < Real.pi) (hBc : B.card = 2 * D.colour i) :
    ∃ Q : ℂ ≃ₜ ℂ, IsOrientedDiffeo Q ∧ (∀ z, ‖Q z‖ = ‖z‖) ∧ D.chart i (Q (-Complex.I)) = p ∧
      ∀ᶠ u : ℝ in 𝓝 0, 0 ≤ σ * u → ∀ x ∈ Ico (-Real.pi) Real.pi,
        (D.chart i (Q (polar ⟨x, u⟩)) ∈ D.curves.support ↔ x ∈ B) := by
  obtain ⟨⟨w, hw, rfl⟩, hwM⟩ := hp
  obtain ⟨e, he, hew⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ e * -Complex.I = w := ⟨w * Complex.I, by simpa using hw,
    by rw [mul_neg, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]⟩
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (he ▸ one_ne_zero)
  have hc : ∀ z, (similarity e 0 he0).trans (D.chart i) z = D.chart i (e * z) :=
    fun z => by rw [Homeomorph.trans_apply, similarity_apply, add_zero]
  obtain ⟨M, hM, hcross⟩ := exists_crossesCircle D he hc hσ (fun z hz => by
    rw [hc] at hz
    simpa [he] using hside _ hz) (by rwa [hc, hew])
  obtain ⟨P, hP, hPn, hP0, hPB⟩ := hcross.exists_straight hB (hBc.trans hM.symm)
  refine ⟨P.trans (similarity e 0 he0), hP.trans_similarity, fun z => ?_, ?_, hPB⟩
  · rw [Homeomorph.trans_apply, similarity_apply, add_zero, norm_mul, he, one_mul, hPn]
  · rw [Homeomorph.trans_apply, hP0, similarity_apply, add_zero, hew]

end Crossing

end FurtherNotions.PlanarIsotopy
