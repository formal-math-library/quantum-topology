/-
Vectors of meromorphic functions over a closed surface whose length is invariant.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Uniqueness
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Multiplicative
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Vectors of meromorphic functions

A vector of meromorphic functions on the half-plane has an order at every point, the least order of
its entries.  If the length of the vector is invariant under a cocompact group and the orders are
not negative, they are all zero.

## Main definitions

* `LaszloRigidity.HasOrderAt`: the order of a vector of functions.
* `LaszloRigidity.IsNormInvariant`: vectors of functions of invariant length.

## Main results

* `LaszloRigidity.IsNormInvariant.exists_eq_const` and
  `LaszloRigidity.exists_eq_const_off_orbit`: the maximum principle.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {Γ J : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {m m' : ℂ → J → ℂ} {f : ℂ → ℂ} {z : ℂ}
  {n n' k : ℤ}

/-- The least order of the entries of `m` at the point `z` is `n`. -/
def HasOrderAt (m : ℂ → J → ℂ) (z : ℂ) (n : ℤ) : Prop :=
  (∀ j, (n : WithTop ℤ) ≤ meromorphicOrderAt (fun w => m w j) z) ∧
    ∃ j, meromorphicOrderAt (fun w => m w j) z = n

/-- A vector of functions that is not zero near a point has an order there. -/
theorem exists_hasOrderAt [Finite J] {j : J} (h : meromorphicOrderAt (fun w => m w j) z ≠ ⊤) :
    ∃ n, HasOrderAt m z n := by
  have : Nonempty J := ⟨j⟩
  obtain ⟨j₀, h0⟩ := Finite.exists_min fun j => meromorphicOrderAt (fun w => m w j) z
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ((h0 j).trans_lt h.lt_top).ne
  exact ⟨n, fun j => hn ▸ h0 j, j₀, hn.symm⟩

/-- The order is unique. -/
theorem HasOrderAt.unique (h : HasOrderAt m z n) (h' : HasOrderAt m z n') : n = n' := by
  obtain ⟨h1, j, h2⟩ := h
  obtain ⟨h1', j', h2'⟩ := h'
  exact le_antisymm (by exact_mod_cast h2' ▸ h1 j') (by exact_mod_cast h2 ▸ h1' j)

/-- The order of a multiple. -/
theorem HasOrderAt.smul (h : HasOrderAt m z n) (hm : ∀ j, MeromorphicAt (fun w => m w j) z)
    (hf : MeromorphicAt f z) (hk : meromorphicOrderAt f z = k)
    (he : ∀ᶠ w in 𝓝[≠] z, ∀ j, m' w j = f w * m w j) : HasOrderAt m' z (k + n) := by
  have h1 : ∀ j, meromorphicOrderAt (fun w => m' w j) z =
      k + meromorphicOrderAt (fun w => m w j) z := fun j => by
    rw [meromorphicOrderAt_congr (he.mono fun w hw => hw j), ← hk]
    exact meromorphicOrderAt_mul hf (hm j)
  obtain ⟨h2, j, h3⟩ := h
  refine ⟨fun j => ?_, j, by rw [h1, h3]; rfl⟩
  rw [h1]
  exact add_le_add_right (h2 j) _

/-- The order of a factor. -/
theorem HasOrderAt.order_eq (h : HasOrderAt m z n) (h' : HasOrderAt m' z n')
    (hm : ∀ j, MeromorphicAt (fun w => m w j) z) (hf : MeromorphicAt f z)
    (he : ∀ᶠ w in 𝓝[≠] z, ∀ j, m' w j = f w * m w j) : meromorphicOrderAt f z = (n' - n : ℤ) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (fun h0 : meromorphicOrderAt f z = ⊤ => by
    obtain ⟨j, hj⟩ := h'.2
    rw [meromorphicOrderAt_congr (he.mono fun w hw => hw j)] at hj
    refine WithTop.top_ne_coe (Eq.trans ?_ hj)
    exact ((meromorphicOrderAt_mul hf (hm j)).trans (by rw [h0, top_add])).symm)
  rw [(h.smul hm hf hk.symm he).unique h' |>.symm, add_sub_cancel_right, hk]

/-- The order in another coordinate. -/
theorem HasOrderAt.comp {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z) (hg' : deriv g z ≠ 0)
    (h : HasOrderAt m (g z) n) : HasOrderAt (fun w => m (g w)) z n := by
  have h1 : ∀ j, meromorphicOrderAt (fun w => m (g w) j) z =
      meromorphicOrderAt (fun w => m w j) (g z) := fun j =>
    meromorphicOrderAt_comp_of_deriv_ne_zero (f := fun w => m w j) hg hg'
  exact ⟨fun j => h1 j ▸ h.1 j, h.2.imp fun j hj => (h1 j).trans hj⟩

variable [Fintype J]

/-- The vectors of order zero have a limit of their length, not zero. -/
theorem hasOrderAt_zero_iff_tendsto (hm : ∀ j, MeromorphicAt (fun w => m w j) z) :
    HasOrderAt m z 0 ↔ ∃ c ≠ 0, Tendsto (fun w => ∑ j, ‖m w j‖ ^ 2) (𝓝[≠] z) (𝓝 c) := by
  constructor
  · rintro ⟨h1, j, hj⟩
    choose a ha using fun j => (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hm j)).2 (h1 j)
    refine ⟨∑ j, ‖a j‖ ^ 2, fun h0 => ?_, tendsto_finsetSum _ fun j _ => (ha j).norm.pow 2⟩
    obtain ⟨b, hb, hb'⟩ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hm j)).2 hj
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖a j‖).1 h0 j
      (Finset.mem_univ j)
    rw [tendsto_nhds_unique (ha j) hb'] at h2
    exact hb (by simpa using h2)
  · rintro ⟨c, hc, h1⟩
    have h2 : ∀ j, 0 ≤ meromorphicOrderAt (fun w => m w j) z := fun j => by
      by_contra! h0
      have h3 := tendsto_norm_cobounded_atTop.comp (tendsto_cobounded_of_meromorphicOrderAt_neg h0)
      have h4 := (tendsto_pow_atTop two_ne_zero).comp h3
      refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono (fun w => ?_) h4) c h1
      exact Finset.single_le_sum (f := fun j => ‖m w j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j)
    refine ⟨h2, ?_⟩
    by_contra! h3
    have h4 : ∀ j, Tendsto (fun w => m w j) (𝓝[≠] z) (𝓝 0) := fun j =>
      tendsto_zero_of_meromorphicOrderAt_pos ((h2 j).lt_of_ne' (h3 j))
    refine hc (tendsto_nhds_unique h1 ?_)
    simpa using tendsto_finsetSum Finset.univ fun j _ => (h4 j).norm.pow 2

/-- **The order depends on the length alone.** -/
theorem HasOrderAt.of_norm {J' : Type*} [Fintype J'] {m' : ℂ → J' → ℂ} (h : HasOrderAt m z n)
    (hm : ∀ j, MeromorphicAt (fun w => m w j) z) (hm' : ∀ j, MeromorphicAt (fun w => m' w j) z)
    (he : ∀ᶠ w in 𝓝[≠] z, ∑ j, ‖m' w j‖ ^ 2 = ∑ j, ‖m w j‖ ^ 2) : HasOrderAt m' z n := by
  have hp : ∀ k : ℤ, MeromorphicAt (fun w => (w - z) ^ k) z := fun k => by fun_prop
  have hk : ∀ k : ℤ, meromorphicOrderAt (fun w => (w - z) ^ k) z = k := fun k =>
    fun_meromorphicOrderAt_zpow_id_sub_const
  have h1 : HasOrderAt (fun w j => (w - z) ^ (-n) * m w j) z (-n + n) :=
    h.smul hm (hp _) (hk _) (Eventually.of_forall fun w j => rfl)
  rw [neg_add_cancel, hasOrderAt_zero_iff_tendsto fun j => (hp _).fun_mul (hm j)] at h1
  obtain ⟨c, hc, h1⟩ := h1
  have h2 : HasOrderAt (fun w j => (w - z) ^ (-n) * m' w j) z 0 := by
    refine (hasOrderAt_zero_iff_tendsto fun j => (hp _).fun_mul (hm' j)).2
      ⟨c, hc, h1.congr' (he.mono fun w hw => ?_)⟩
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, hw]
  rw [← add_zero n]
  refine h2.smul (fun j => (hp _).fun_mul (hm' j)) (hp n) (hk n) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw j
  rw [← mul_assoc, ← zpow_add₀ (sub_ne_zero.2 hw), add_neg_cancel, zpow_zero, one_mul]

/-- A vector of meromorphic functions on the half-plane of invariant length. -/
structure IsNormInvariant (ι : Γ →* SL(2, ℝ)) (m : ℂ → J → ℂ) : Prop where
  meromorphicOn : ∀ j, MeromorphicOn (fun w => m w j) upperHalfPlaneSet
  norm_moebius : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z,
    ∑ j, ‖m (moebius (ι γ) w) j‖ ^ 2 = ∑ j, ‖m w j‖ ^ 2

/-- **The maximum principle**: if the orders are not negative, the vector is constant. -/
theorem IsNormInvariant.exists_eq_const (h : IsNormInvariant ι m) (hι : IsProperCocompact ι)
    (h0 : ∀ z ∈ upperHalfPlaneSet, ∀ j, 0 ≤ meromorphicOrderAt (fun w => m w j) z) :
    ∃ c : J → ℂ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, m w = c := by
  set g : ℂ → EuclideanSpace ℂ J := fun z =>
    WithLp.toLp 2 fun j => toMeromorphicNFOn (fun w => m w j) upperHalfPlaneSet z with hg
  have hgm : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, ∀ j, g w j = m w j := fun z hz =>
    eventually_all.2 fun j => (h.meromorphicOn j).toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have hga : ∀ z ∈ upperHalfPlaneSet, ∀ j, AnalyticAt ℂ (fun w => g w j) z := fun z hz j =>
    ((meromorphicNFOn_toMeromorphicNFOn _ upperHalfPlaneSet
      hz).meromorphicOrderAt_nonneg_iff_analyticAt).1 (by
        rw [meromorphicOrderAt_toMeromorphicNFOn (h.meromorphicOn j) hz]
        exact h0 z hz j)
  have hgd : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℂ g z := fun z hz =>
    differentiableAt_euclidean.2 fun j => (hga z hz j).differentiableAt
  have hn : ∀ z, ‖g z‖ ^ 2 = ∑ j, ‖g z j‖ ^ 2 := fun z => EuclideanSpace.norm_sq_eq _
  have hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ‖g (moebius (ι γ) z)‖ = ‖g z‖ := fun γ z hz => by
    have h1 : ContinuousAt (fun w => ‖g (moebius (ι γ) w)‖ ^ 2 - ‖g w‖ ^ 2) z :=
      (((hgd _ (moebius_mem _ hz)).continuousAt.comp
        (analyticAt_moebius (ι γ) hz).1.continuousAt).norm.pow 2).sub
          ((hgd z hz).continuousAt.norm.pow 2)
    have h2 : ∀ᶠ w in 𝓝[≠] z, ‖g (moebius (ι γ) w)‖ ^ 2 - ‖g w‖ ^ 2 = 0 := by
      filter_upwards [(tendsto_moebius_nhdsNE (ι γ) hz).eventually (hgm _ (moebius_mem _ hz)),
        hgm z hz, h.norm_moebius γ z hz] with w h1 h2 h3
      simp only [hn, h1, h2, h3, sub_self]
    have h3 := sub_eq_zero.1 (tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h2.mono fun w hw => hw.symm)))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  obtain ⟨K, hK, hKU, hcov⟩ := hι.2
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨γ₀, hγ₀⟩ := hcov I hI
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn ⟨_, hγ₀⟩
    (fun z hz => (hgd z (hKU hz)).continuousAt.norm.continuousWithinAt)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet
    (fun z hz => (hgd z hz).differentiableWithinAt) (hKU hz₀) (fun z hz => by
      obtain ⟨γ, hγ⟩ := hcov z hz
      exact (hinv γ z hz).symm.le.trans (hmax hγ))
  refine ⟨g z₀, fun z hz => ?_⟩
  filter_upwards [hgm z hz, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw hwU
  funext j
  rw [← hw j, hconst hwU]
  rfl

/-- If the orders are not negative, they are zero. -/
theorem IsNormInvariant.hasOrderAt_zero (h : IsNormInvariant ι m) (hι : IsProperCocompact ι)
    (h0 : ∀ z ∈ upperHalfPlaneSet, ∀ j, 0 ≤ meromorphicOrderAt (fun w => m w j) z)
    (hne : ∃ z ∈ upperHalfPlaneSet, ∃ j, meromorphicOrderAt (fun w => m w j) z ≠ ⊤)
    (hz : z ∈ upperHalfPlaneSet) : HasOrderAt m z 0 := by
  obtain ⟨c, hc⟩ := h.exists_eq_const hι h0
  obtain ⟨x, hx, j, hj⟩ := hne
  have hcj : c j ≠ 0 := fun h1 => hj (meromorphicOrderAt_eq_top_iff.2
    ((hc x hx).mono fun w hw => (congrFun hw j).trans h1))
  refine ⟨h0 z hz, j, ?_⟩
  rw [meromorphicOrderAt_congr ((hc z hz).mono fun w hw => congrFun hw j),
    meromorphicOrderAt_const, if_neg hcj]
  rfl

/-- A function that is holomorphic and bounded off a point is meromorphic at the point, without a
pole. -/
theorem meromorphicAt_of_eventually_norm_le {C : ℝ} (hf : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ f w)
    (hC : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ C) : MeromorphicAt f z ∧ 0 ≤ meromorphicOrderAt f z := by
  classical
  have h1 := tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hf
    (isBoundedUnder_of_eventually_le (a := C + ‖f z‖) (hC.mono fun w hw =>
      (norm_sub_le _ _).trans (add_le_add_left hw _)))
  have h2 : MeromorphicAt f z := by
    have h3 : AnalyticAt ℂ (Function.update f z (limUnder (𝓝[≠] z) f)) z := by
      refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (continuousAt_update_same.2 h1)
      filter_upwards [hf, self_mem_nhdsWithin] with w hw hwz
      exact hw.congr_of_eventuallyEq ((eventually_ne_nhds hwz).mono fun y hy =>
        Function.update_of_ne hy _ _)
    exact h3.meromorphicAt.congr (Function.update_eventuallyEq_nhdsNE _ _ _ _)
  exact ⟨h2, (tendsto_nhds_iff_meromorphicOrderAt_nonneg h2).1 ⟨_, h1⟩⟩

/-- **The maximum principle off an orbit**: a vector of functions of invariant length that are
holomorphic off the orbit of a point, and extends over the point, is constant. -/
theorem exists_eq_const_off_orbit (hι : IsProperCocompact ι) {q : ℂ} (hq : q ∈ upperHalfPlaneSet)
    {b : ℂ → J → ℂ} (hd : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ q) →
      ∀ j, DifferentiableAt ℂ (fun w => m w j) z)
    (hn : ∀ γ, ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ q) →
      ∑ j, ‖m (moebius (ι γ) z) j‖ ^ 2 = ∑ j, ‖m z j‖ ^ 2)
    (hb : ContinuousAt b 0) (hmb : ∀ᶠ s in 𝓝[≠] (0 : ℂ), m (q + s) = b s) :
    ∃ c : J → ℂ, (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ q) → m z = c) ∧
      ∀ᶠ s in 𝓝 0, b s = c := by
  have hO : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, w ∈ upperHalfPlaneSet ∧
      ∀ γ, moebius (ι γ) w ≠ q := fun z hz => eventually_moebius_ne hι hq hz
  have hmap : map (q + ·) (𝓝[≠] 0) = 𝓝[≠] q := by rw [Filter.map_add_left_nhdsNE, add_zero]
  have hB : ∀ z ∈ upperHalfPlaneSet, ∃ C, ∀ᶠ w in 𝓝[≠] z, ∑ j, ‖m w j‖ ^ 2 ≤ C := fun z hz => by
    by_cases hz' : ∀ γ, moebius (ι γ) z ≠ q
    · have h1 : ContinuousAt (fun w => ∑ j, ‖m w j‖ ^ 2) z :=
        tendsto_finsetSum _ fun j _ => ((hd z hz hz' j).continuousAt.norm.pow 2)
      exact ⟨_, nhdsWithin_le_nhds ((h1.tendsto.eventually_lt_const (lt_add_one _)).mono
        fun w hw => hw.le)⟩
    · push Not at hz'
      obtain ⟨γ, hγ⟩ := hz'
      have h1 : ContinuousAt (fun s => ∑ j, ‖b s j‖ ^ 2) 0 :=
        tendsto_finsetSum _ fun j _ => ((continuousAt_pi.1 hb j).norm.pow 2)
      have h2 : ∀ᶠ w in 𝓝[≠] q, ∑ j, ‖m w j‖ ^ 2 ≤ ∑ j, ‖b 0 j‖ ^ 2 + 1 := by
        rw [← hmap, eventually_map]
        filter_upwards [hmb, nhdsWithin_le_nhds (h1.tendsto.eventually_lt_const
          (lt_add_one _))] with s hs hs'
        rw [hs]
        exact hs'.le
      refine ⟨∑ j, ‖b 0 j‖ ^ 2 + 1, ?_⟩
      filter_upwards [(hγ ▸ tendsto_moebius_nhdsNE (ι γ) hz).eventually h2, hO z hz] with w hw hwO
      exact (hn γ w hwO.1 hwO.2).symm.trans_le hw
  have hM := fun z hz j => meromorphicAt_of_eventually_norm_le (f := fun w => m w j) (z := z)
    ((hO z hz).mono fun w hw => hd w hw.1 hw.2 j) (C := √(hB z hz).choose)
    ((hB z hz).choose_spec.mono fun w hw => Real.le_sqrt_of_sq_le
      ((Finset.single_le_sum (f := fun j => ‖m w j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j)).trans hw))
  obtain ⟨c, hc⟩ := IsNormInvariant.exists_eq_const (ι := ι) (m := m) ⟨fun j z hz => (hM z hz j).1,
    fun γ z hz => (hO z hz).mono fun w hw => hn γ w hw.1 hw.2⟩ hι fun z hz j => (hM z hz j).2
  refine ⟨c, fun z hz hz' => funext fun j => ?_, ?_⟩
  · exact tendsto_nhds_unique ((hd z hz hz' j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ((hc z hz).mono fun w hw => (congrFun hw j).symm))
  · have h1 := hc q hq
    rw [← hmap, eventually_map] at h1
    have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), b s = c := by
      filter_upwards [h1, hmb] with s hs hs'
      exact hs'.symm.trans hs
    refine (eventually_nhdsWithin_iff.1 h2).mono fun s hs => ?_
    by_cases hs0 : s = 0
    · rw [hs0]
      exact tendsto_nhds_unique (hb.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (h2.mono fun w hw => hw.symm))
    · exact hs hs0

end LaszloRigidity

end
