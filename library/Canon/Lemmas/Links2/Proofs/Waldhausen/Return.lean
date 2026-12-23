import Canon.Bridge.Proofs.Waldhausen.Transverse
import Canon.Published2.ReturningArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Arcs that return to a rim

A closed curve on a surface may leave a rim of a system of discs and come back to it from the same
side, meeting no rim in between. The proof that Heegaard splittings of the three-sphere are standard
tells the sides of a rim apart by the sign of the height above the plane of the disc. The official
notion asks for an annulus around the rim, on the surface, with both ends of the arc in its upper
half. For curves transverse to the rims the two notions agree.

## Main definitions and results

* `Published2.Links.Waldhausen.rimIn`: a rim, as a subset of the surface.
* `Published2.Links.Waldhausen.exists_return_iff`: the notions agree for arcs shorter than a period.
* `Published2.Links.Waldhausen.exists_return_iff_of_isTransverse`: for a curve transverse to the
  rims they agree for all arcs.
-/

open Filter Metric Real Set Topology WaldhausenSphere
open Published2.ReturningArc
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Waldhausen

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ} (D : DiscSystem h)

/-- The rim of the disc `j`, as a subset of the surface `k = 0`. -/
def rimIn (k : N → ℝ) (j : Fin D.card) : Set {x // k x = 0} :=
  Subtype.val ⁻¹' D.rim j

/-- The height of a point above the plane of the disc `j`, in the chart about the disc. -/
def height (j : Fin D.card) (x : N) : ℝ :=
  ((D.chart j).symm x).2

/-- An annulus around a rim in the surface `k = 0`, whose second coordinate has the sign of the
height. -/
theorem exists_annulus (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) (j : Fin D.card) :
    ∃ A : Circle × ℝ → {x // k x = 0}, IsOpenEmbedding A ∧ A '' {p | p.2 = 0} = rimIn D k j ∧
      (∀ p, (A p : N) ∈ (D.chart j).target) ∧
      ∃ ε > 0, ∀ p, height D j (A p) = ε * arctan p.2 := by
  let e := D.chart j
  let W := interior {p | p ∈ e.source ∧ (k (e p) = 0 ↔ h (e p) = 0)}
  have hW : sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ W := by
    rintro ⟨z, s⟩ ⟨hz, rfl : s = 0⟩
    have hzs : (z, (0 : ℝ)) ∈ e.source := D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le
    refine mem_interior_iff_mem_nhds.2 ((e.open_source.eventually_mem hzs).and ?_)
    exact (e.continuousAt hzs).eventually (hkh _ (mem_iUnion.2 ⟨j, z, hz, rfl⟩))
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
    (isCompact_singleton (x := (0 : ℝ))) isOpen_interior hW
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
  -- the annulus in the chart
  let Φ (p : Circle × ℝ) : ℂ × ℝ := (p.1, δ / 2 * arctan p.2)
  have harc (s : ℝ) : |arctan s| < π / 2 := abs_lt.2 ⟨neg_pi_div_two_lt_arctan s,
    arctan_lt_pi_div_two s⟩
  have hΦW (p : Circle × ℝ) : Φ p ∈ W := by
    refine hUV ⟨hU p.1.2, hball ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hδ)]
    nlinarith [pi_lt_four, harc p.2]
  have hs (p : Circle × ℝ) : Φ p ∈ e.source := (interior_subset (hΦW p)).1
  have hk (p : Circle × ℝ) : k (e (Φ p)) = 0 := (interior_subset (hΦW p)).2.2
    (((D.isMeridianChart j).eq_zero_iff _ (hs p)).2 (Circle.norm_coe p.1))
  have hΦ : IsEmbedding Φ := by
    refine IsEmbedding.prodMap (f := ((↑) : Circle → ℂ)) (g := fun s => δ / 2 * arctan s)
      Topology.IsEmbedding.subtypeVal ?_
    refine (Homeomorph.mulLeft₀ (δ / 2) (half_pos hδ).ne').isEmbedding.comp ?_
    exact arctan_strictMono.isEmbedding_of_ordConnected
      (by rw [range_arctan]; exact ordConnected_Ioo)
  refine ⟨fun p => ⟨e (Φ p), hk p⟩, ⟨?_, ?_⟩, ?_, fun p => e.map_source (hs p), δ / 2, half_pos hδ,
    fun p => congrArg Prod.snd (e.left_inv (hs p))⟩
  · refine (IsEmbedding.subtypeVal.of_comp_iff).1 ?_
    exact e.isOpenEmbedding_restrict.isEmbedding.comp (hΦ.codRestrict e.source hs)
  · have hr : range (fun p => (⟨e (Φ p), hk p⟩ : {x // k x = 0})) =
        Subtype.val ⁻¹' (e '' (W ∩ {p | |2 / δ * p.2| < π / 2})) := by
      refine subset_antisymm (range_subset_iff.2 fun p => ⟨Φ p, ⟨hΦW p, ?_⟩, rfl⟩) ?_
      · have : 2 / δ * (δ / 2 * arctan p.2) = arctan p.2 := by field_simp
        exact (congrArg abs this).trans_lt (harc p.2)
      · rintro ⟨_, hx⟩ ⟨⟨z, s⟩, ⟨hq, hs'⟩, rfl⟩
        obtain ⟨hqs, hq0⟩ := interior_subset hq
        have hz : ‖z‖ = 1 := ((D.isMeridianChart j).eq_zero_iff _ hqs).1 (hq0.1 hx)
        refine ⟨(⟨z, mem_sphere_zero_iff_norm.2 hz⟩, tan (2 / δ * s)), Subtype.ext ?_⟩
        have : arctan (tan (2 / δ * s)) = 2 / δ * s := arctan_tan (abs_lt.1 hs').1 (abs_lt.1 hs').2
        simp [Φ, this, ← mul_assoc, hδ.ne']
    rw [hr]
    refine (e.isOpen_image_of_subset_source (isOpen_interior.inter ?_)
      fun p hp => (interior_subset hp.1).1).preimage continuous_subtype_val
    exact isOpen_lt (by fun_prop) continuous_const
  · ext ⟨x, hx⟩
    constructor
    · rintro ⟨⟨z, s⟩, rfl : s = 0, he⟩
      exact ⟨z, z.2, by simpa [Φ] using congrArg Subtype.val he⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(⟨z, hz⟩, 0), rfl, Subtype.ext (by simp [Φ, e])⟩

/-- Near a rim, the upper half of an annulus around it lies on one side of the disc. -/
theorem exists_side (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) {j : Fin D.card}
    {A : Circle × ℝ → {x // k x = 0}} (hA : IsOpenEmbedding A)
    (hAj : A '' {p | p.2 = 0} = rimIn D k j) :
    ∃ s ≠ 0, ∀ x ∈ rimIn D k j, ∀ᶠ y in 𝓝 x,
      y ∈ A '' {p | 0 < p.2} → 0 < s * height D j y := by
  obtain ⟨B, hB, hBj, hBt, ε, hε, hBh⟩ := exists_annulus D hkh j
  have h1 : (univ : Set Circle) ×ˢ {(0 : ℝ)} ⊆ A ⁻¹' range B := fun p hp =>
    image_subset_range B _ (hBj.trans hAj.symm ▸ mem_image_of_mem A hp.2)
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hB.isOpen_range.preimage hA.continuous) h1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
  let P : Set (Circle × ℝ) := univ ×ˢ Ioo 0 δ
  have hP : ∀ p ∈ P, ∃ q, B q = A p := fun p hp => hUV ⟨hU trivial, hball (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hp.2.1]
    exact hp.2.2)⟩
  have hf : ContinuousOn (fun p => height D j (A p)) P := by
    refine continuous_snd.comp_continuousOn ((D.chart j).continuousOn_symm.comp
      (continuous_subtype_val.comp hA.continuous).continuousOn fun p hp => ?_)
    obtain ⟨q, hq⟩ := hP p hp
    exact hq ▸ hBt q
  have hf0 : ∀ p ∈ P, height D j (A p) ≠ 0 := by
    intro p hp h
    obtain ⟨q, hq⟩ := hP p hp
    rw [← hq, hBh, mul_eq_zero, or_iff_right hε.ne', arctan_eq_zero_iff] at h
    have : A p ∈ A '' {p | p.2 = 0} := hAj ▸ hBj ▸ ⟨q, h, hq⟩
    exact hp.2.1.ne' (hA.injective.mem_set_image.1 this)
  have hp₀ : ((1 : Circle), δ / 2) ∈ P := ⟨trivial, half_pos hδ, half_lt_self hδ⟩
  refine ⟨height D j (A (1, δ / 2)), hf0 _ hp₀, fun x hx => ?_⟩
  obtain ⟨p, hp : p.2 = 0, rfl⟩ := hAj ▸ hx
  rw [← hA.map_nhds_eq, eventually_map]
  filter_upwards [(continuous_snd.tendsto p).eventually (gt_mem_nhds (hp ▸ hδ))] with q hq hq'
  have hqP : q ∈ P := ⟨trivial, hA.injective.mem_set_image.1 hq', hq⟩
  have h2 : SignType.sign (height D j (A (1, δ / 2))) = SignType.sign (height D j (A q)) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).constant (fun p hp =>
      (continuousAt_sign_of_ne_zero (hf0 p hp)).comp_continuousWithinAt
        (f := fun p => height D j (A p)) (hf p hp)) hp₀ hqP
  rcases (hf0 _ hp₀).lt_or_gt with h3 | h3
  · exact mul_pos_of_neg_of_neg h3 (sign_eq_neg_one_iff.1 (h2 ▸ sign_neg h3))
  · exact mul_pos h3 (sign_eq_one_iff.1 (h2 ▸ sign_pos h3))

/-- An arc of a closed curve on the surface is a return to the rim `i` exactly when it is shorter
than a period and returns to this rim in the official sense. -/
theorem exists_return_iff (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) (c : Band k)
    (i : Fin D.card) (a b : ℝ) :
    (∃ R : D.Return c, R.index = i ∧ R.first = a ∧ R.last = b) ↔
      b < a + 2 * π ∧ IsReturningArc (rimIn D k) (fun t => c.loop (Circle.exp t)) i a b := by
  have hγ : Continuous fun t => c.loop (Circle.exp t) := by fun_prop
  constructor
  · rintro ⟨R, rfl, rfl, rfl⟩
    refine ⟨R.last_lt, R.first_lt_last, hγ.continuousOn, R.first_mem, R.last_mem,
      fun t ht j hj => R.notMem_rims t ht (mem_iUnion.2 ⟨j, hj⟩), ?_⟩
    obtain ⟨B, hB, hBj, -, ε, hε, hBh⟩ := exists_annulus D hkh R.index
    let σ : Circle × ℝ ≃ₜ Circle × ℝ :=
      (Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft₀ R.side R.side_ne_zero)
    have hx (x) (hx : x ∈ rimIn D k R.index) : ∀ᶠ y : {x // k x = 0} in 𝓝 x,
        0 < R.side * height D R.index y → y ∈ B ∘ σ '' {p | 0 < p.2} := by
      filter_upwards [hB.isOpen_range.mem_nhds (image_subset_range B _ (hBj ▸ hx))]
      rintro _ ⟨q, rfl⟩ h
      obtain ⟨p, rfl⟩ := σ.surjective q
      rw [hBh, mul_left_comm, mul_pos_iff_of_pos_left hε] at h
      refine ⟨p, ?_, rfl⟩
      rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (mul_pos_iff_of_pos_left h1).1 (arctan_pos.1 h2)
      · exact pos_of_mul_neg_right (arctan_lt_zero.1 h2) h1.le
    refine ⟨B ∘ σ, hB.comp σ.isOpenEmbedding, ?_, ?_, ?_⟩
    · have : {p : Circle × ℝ | p.2 = 0} = σ ⁻¹' {p | p.2 = 0} :=
        ext fun p => by simp [σ, R.side_ne_zero]
      rw [image_comp, this, image_preimage_eq _ σ.surjective, hBj]
    · exact R.eventually_first.mp
        ((hγ.continuousAt.eventually (hx _ R.first_mem)).filter_mono nhdsWithin_le_nhds)
    · exact R.eventually_last.mp
        ((hγ.continuousAt.eventually (hx _ R.last_mem)).filter_mono nhdsWithin_le_nhds)
  · rintro ⟨hab, h1⟩
    obtain ⟨A, hA, hAi, ha, hb⟩ := h1.same_side
    obtain ⟨s, hs, hsA⟩ := exists_side D hkh hA hAi
    exact ⟨⟨i, a, b, s, h1.lt, hab, hs, h1.mem_left, h1.mem_right,
      fun t ht hr => (mem_iUnion.1 hr).elim (h1.notMem t ht),
      ha.mp ((hγ.continuousAt.eventually (hsA _ h1.mem_left)).filter_mono nhdsWithin_le_nhds),
      hb.mp ((hγ.continuousAt.eventually (hsA _ h1.mem_right)).filter_mono nhdsWithin_le_nhds)⟩,
      rfl, rfl, rfl⟩

/-- For a closed curve transverse to the rims, the returns to the rim `i` are the arcs that return
to this rim in the official sense. -/
theorem exists_return_iff_of_isTransverse
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, k y = 0 ↔ h y = 0) {c : Band k} (hc : D.IsTransverse c)
    (i : Fin D.card) (a b : ℝ) :
    (∃ R : D.Return c, R.index = i ∧ R.first = a ∧ R.last = b) ↔
      IsReturningArc (rimIn D k) (fun t => c.loop (Circle.exp t)) i a b := by
  refine (exists_return_iff D hkh c i a b).trans (and_iff_right_of_imp fun h1 => ?_)
  have hγ : Continuous fun t => c.loop (Circle.exp t) := by fun_prop
  by_contra! hab
  rcases hab.lt_or_eq with hab | rfl
  · refine h1.notMem (a + 2 * π) ⟨by linarith [pi_pos], hab⟩ i ?_
    rw [Circle.exp_add_two_pi]
    exact h1.mem_left
  obtain ⟨A, hA, hAi, ha, hb⟩ := h1.same_side
  obtain ⟨s, hs, hsA⟩ := exists_side D hkh hA hAi
  have ha' : ∀ᶠ t in 𝓝[>] a, 0 < s * D.heightAlong c i t :=
    ha.mp ((hγ.continuousAt.eventually (hsA _ h1.mem_left)).filter_mono nhdsWithin_le_nhds)
  have hb' : ∀ᶠ t in 𝓝[<] (a + 2 * π), 0 < s * D.heightAlong c i t :=
    hb.mp ((hγ.continuousAt.eventually (hsA _ h1.mem_right)).filter_mono nhdsWithin_le_nhds)
  have hτ : Tendsto (· + 2 * π) (𝓝[<] a) (𝓝[<] (a + 2 * π)) :=
    (continuous_add_const _).continuousWithinAt.tendsto_nhdsWithin fun t ht => by simpa using ht
  have hne : ∀ᶠ t in 𝓝[≠] a, 0 < s * D.heightAlong c i t := by
    refine nhdsLT_sup_nhdsGT a ▸ eventually_sup.2 ⟨(hτ.eventually hb').mono fun t ht => ?_, ha'⟩
    rwa [DiscSystem.heightAlong, c.curve_add_two_pi] at ht
  have h0 : D.heightAlong c i a = 0 := D.height_eq_zero h1.mem_left
  obtain ⟨d, hd0, hd⟩ := hc.exists_deriv a i h1.mem_left
  refine mul_ne_zero hs hd0 (IsLocalMin.hasDerivAt_eq_zero ?_ (hd.const_mul s))
  filter_upwards [eventually_nhdsWithin_iff.1 hne] with t ht
  rcases eq_or_ne t a with rfl | hta
  exacts [le_rfl, (mul_eq_zero_of_right s h0).trans_le (ht hta).le]

end Published2.Links.Waldhausen

end
