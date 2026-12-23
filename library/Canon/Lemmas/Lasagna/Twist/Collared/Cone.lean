/-
A surface outside the unit ball which lies in a cone near the sphere fills it.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.UnitBall.StraightenLocal

/-!
# Cones outside the unit ball

A surface outside the open unit ball meets the unit sphere in a link in its boundary.  If near
the sphere it lies in the cone over the link, then it contains a whole collar of the cone: in
coordinates on the surface given by the direction of the link and the norm, the side of the edge
with norm above `1` is connected and so it belongs to the surface.

## Main results

* `Lasagna.Surface.eventually_mem_cone`: the cone near a point of the link.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinate plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- **A surface in a cone fills it near the link.** -/
theorem Surface.eventually_mem_cone {T : SphereLink} (M : Surface (𝓡 4) E4)
    (hX : M.Crosses Ball.standard T) (hTb : Subtype.val '' T.carrier ⊆ M.boundary) {q : E4}
    (hq : q ∈ Subtype.val '' T.carrier)
    (hnear : ∀ᶠ x in 𝓝 q, x ∈ M.boundary → x ∈ Subtype.val '' T.carrier)
    (hout : ∀ x ∈ M.carrier, 1 ≤ ‖x‖) {a₀ : ℝ} (ha₀ : 1 < a₀)
    (hcone : ∀ x ∈ M.carrier, ‖x‖ ≤ a₀ → ∃ p ∈ T.carrier, x = ‖x‖ • (p : E4)) :
    ∀ᶠ x in 𝓝 q, 1 ≤ ‖x‖ → (∃ p ∈ T.carrier, x = ‖x‖ • (p : E4)) → x ∈ M.carrier := by
  obtain ⟨g, n, Γ, τ, A, a, haΓ, hga, hg, -, hΓs, hΓ, -, -, ⟨ha0, hline⟩, hcar, -⟩ :=
    M.exists_collarCoordinates hX hTb hq hnear
  have hq1 : ‖q‖ = 1 := by
    obtain ⟨p, -, rfl⟩ := hq
    exact mem_sphere_zero_iff_norm.1 p.2
  obtain ⟨B, hB, hBo, hqB⟩ := _root_.eventually_nhds_iff.1 hcar
  let coord : E4 → ℝ × ℝ := fun x => (⟪τ, x⟫, ‖x‖ ^ 2)
  have hcoord : Continuous coord :=
    ((innerSL ℝ τ).continuous).prodMk (continuous_norm.pow 2)
  have hc : coord q = Γ a := by rw [hΓ a haΓ, hga]
  have hct : coord q ∈ Γ.target := hc ▸ Γ.map_source haΓ
  have hsym : Γ.symm (coord q) = a := by rw [hc, Γ.left_inv haΓ]
  -- a ball in the coordinates
  have hev : ∀ᶠ z in 𝓝 (coord q), z ∈ Γ.target ∧
      (0 ≤ Γ.symm z 0 → g (Γ.symm z) ∈ M.carrier) ∧ (Γ.symm z 0 = 0 → ‖g (Γ.symm z)‖ = 1) := by
    refine Filter.Eventually.and (Γ.open_target.mem_nhds hct) ?_
    have h := (Γ.continuousAt_symm hct).tendsto
    rw [hsym] at h
    exact h.eventually hline
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let P : Set (ℝ × ℝ) := Metric.ball (coord q) δ ∩ {z | 1 < z.2}
  have hconv : Convex ℝ P :=
    (convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 1)
  have hnorm : ∀ z ∈ Metric.ball (coord q) δ, ‖g (Γ.symm z)‖ ^ 2 = z.2 := fun z hz => by
    have ht := (hδP z hz).1
    have h := hΓ _ (Γ.map_target ht)
    rw [Γ.right_inv ht] at h
    exact (congrArg Prod.snd h).symm
  have hne0 : ∀ z ∈ P, Γ.symm z 0 ≠ 0 := fun z hz h => by
    have h1 := (hδP z hz.1).2.2 h
    have h2 := hnorm z hz.1
    rw [h1, one_pow] at h2
    exact (hz.2.trans_eq h2.symm).false
  -- the side above `1` has points of the surface
  obtain ⟨z₀, hz₀, hz₀pos⟩ : ∃ z ∈ P, 0 < Γ.symm z 0 := by
    let W : Set E2 := Γ.source ∩ Γ ⁻¹' Metric.ball (coord q) δ
    have hW : IsOpen W := Γ.isOpen_inter_preimage isOpen_ball
    have haW : a ∈ W := ⟨haΓ, by rw [mem_preimage, ← hc]; exact mem_ball_self hδ⟩
    let W' : Set E2 := W ∩ {u | 0 < u 0}
    have hW' : IsOpen W' := hW.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous)
    have hne : W'.Nonempty := by
      have h : Tendsto (fun s : ℝ => a + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (𝓝[>] 0) (𝓝 a) := by
        have h' : Continuous fun s : ℝ => a + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          fun_prop
        have := h'.tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨s, hs, hs0⟩ := ((h.eventually (hW.mem_nhds haW)).and self_mem_nhdsWithin).exists
      exact ⟨_, hs, by simpa [ha0] using mem_Ioi.1 hs0⟩
    obtain ⟨u, hu⟩ := hne
    have hI : IsOpen (Γ '' W') := Γ.isOpen_image_of_subset_source hW' fun u hu => hu.1.1
    have hge : ∀ z ∈ Γ '' W', 1 ≤ z.2 ∧ z ∈ Metric.ball (coord q) δ ∧ 0 < Γ.symm z 0 := by
      rintro _ ⟨w, ⟨⟨hwΓ, hwb⟩, hw0⟩, rfl⟩
      have hsymw : 0 < Γ.symm (Γ w) 0 := by rwa [Γ.left_inv hwΓ]
      refine ⟨?_, hwb, hsymw⟩
      rw [← hnorm _ hwb]
      exact one_le_pow₀ (hout _ ((hδP _ hwb).2.1 hsymw.le))
    obtain ⟨η, hη, hηI⟩ := Metric.isOpen_iff.1 hI _ (mem_image_of_mem Γ hu)
    have hz : ((Γ u).1, (Γ u).2 + η / 2) ∈ Γ '' W' := hηI (by
      rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (half_pos hη), max_eq_right (half_pos hη).le]
      exact half_lt_self hη)
    obtain ⟨-, h2, h3⟩ := hge _ hz
    refine ⟨_, ⟨h2, ?_⟩, h3⟩
    show (1 : ℝ) < (Γ u).2 + η / 2
    linarith [(hge _ (mem_image_of_mem Γ hu)).1]
  have hside : ∀ z ∈ P, g (Γ.symm z) ∈ M.carrier := by
    intro z hz
    refine (hδP z hz.1).2.1 (le_of_lt (lt_of_not_ge fun hle => ?_))
    obtain ⟨w, hw, hw0⟩ := hconv.isPreconnected.intermediate_value hz hz₀
      (f := fun z => Γ.symm z 0)
      ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp_continuousOn
        (Γ.continuousOn_symm.mono fun z hz => (hδP z hz.1).1))
      (show (0 : ℝ) ∈ Icc (Γ.symm z 0) (Γ.symm z₀ 0) from ⟨hle, hz₀pos.le⟩)
    exact hne0 w hw hw0
  -- the points of the cone near `q`
  let hat : E4 → E4 := fun x => ‖x‖⁻¹ • x
  have hhat : ∀ {y : E4}, ‖y‖ = 1 → ContinuousAt hat y := fun {y} hy =>
    (continuous_norm.continuousAt.inv₀ (by rw [hy]; exact one_ne_zero)).smul continuousAt_id
  have hhq : hat q = q := by simp [hat, hq1]
  have hΦ : ContinuousAt (fun x => g (Γ.symm (coord x))) q :=
    ContinuousAt.comp (g := g) (by
      rw [hsym]; exact hg.continuousOn.continuousAt (Γ.open_source.mem_nhds haΓ))
      (ContinuousAt.comp (g := Γ.symm) (Γ.continuousAt_symm hct) hcoord.continuousAt)
  have hΦq : g (Γ.symm (coord q)) = q := by rw [hsym, hga]
  filter_upwards [hcoord.continuousAt.preimage_mem_nhds (ball_mem_nhds (coord q) hδ),
    (hhat hq1).preimage_mem_nhds (by rw [hhq]; exact hBo.mem_nhds hqB),
    hΦ.preimage_mem_nhds (continuous_norm.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ‖g (Γ.symm (coord q))‖ < a₀ by rw [hΦq, hq1]; exact ha₀))),
    (ContinuousAt.comp (g := hat) (by rw [hΦq]; exact hhat hq1) hΦ).preimage_mem_nhds
      (by rw [comp_apply, hΦq, hhq]; exact hBo.mem_nhds hqB)]
    with x hxδ hxB hxa hxB' hx1 hxp
  obtain ⟨p, hp, hxe⟩ := hxp
  have hTM : ∀ p ∈ T.carrier, ((p : sphere (0 : E4) 1) : E4) ∈ M.carrier := fun p hp =>
    (hX.1.symm.subset ⟨p, hp, rfl⟩).1
  rcases hx1.eq_or_lt with h1 | h1
  · rw [hxe, ← h1, one_smul]
    exact hTM p hp
  have hz : coord x ∈ P := ⟨hxδ, show (1 : ℝ) < ‖x‖ ^ 2 by nlinarith⟩
  have hy := hside _ hz
  set y := g (Γ.symm (coord x))
  have hyn : ‖y‖ = ‖x‖ := by
    have h := hnorm _ hz.1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  obtain ⟨p', hp', hye⟩ := hcone y hy (le_of_lt hxa)
  rw [hyn] at hye
  have hx0 : ‖x‖ ≠ 0 := (zero_lt_one.trans h1).ne'
  have hpx : hat x = (p : E4) := by
    show ‖x‖⁻¹ • x = _
    conv_lhs => arg 2; rw [hxe]
    rw [inv_smul_smul₀ hx0]
  have hpy : hat y = (p' : E4) := by
    show ‖y‖⁻¹ • y = _
    rw [hyn, hye, inv_smul_smul₀ hx0]
  have hττ : ⟪τ, (p' : E4)⟫ = ⟪τ, (p : E4)⟫ := by
    have h := hΓ _ (Γ.map_target (hδP _ hz.1).1)
    rw [Γ.right_inv (hδP _ hz.1).1] at h
    have h' : ⟪τ, x⟫ = ⟪τ, y⟫ := congrArg Prod.fst h
    rw [hxe, hye, real_inner_smul_right, real_inner_smul_right] at h'
    exact (mul_left_cancel₀ hx0 h').symm
  obtain ⟨u, hu, -, hgu, -⟩ := hB _ (hpx ▸ hxB : (p : E4) ∈ B) (hTM p hp)
  obtain ⟨u', hu', -, hgu', -⟩ := hB _ (hpy ▸ hxB' : (p' : E4) ∈ B) (hTM p' hp')
  have huu : u' = u := Γ.injOn hu' hu (by
    rw [hΓ _ hu', hΓ _ hu, hgu, hgu', hττ, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere])
  rw [huu, hgu] at hgu'
  rw [hxe, hgu', ← hye]
  exact hy

end Lasagna

end
