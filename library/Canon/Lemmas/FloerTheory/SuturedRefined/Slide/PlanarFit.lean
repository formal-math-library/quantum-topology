/-
Coordinates of the plane fitted to an off-centred disc, and isotopies pushed by embeddings.
-/
import Canon.Lemmas.FloerAnalysis.BP.PlaneSeparable
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.RadialStretch
import Canon.Lemmas.Sutured.Slides.Realise.SlideChart

/-!
# Planar fitting

For a round disc inside another there are coordinates of the plane in which both are discs about
the origin, with the inner one of radius a quarter and an arbitrarily thin collar up to radius a
half.  An isotopy of the plane with compact support in an open set on which a map embeds acts on
the image of that map.

## Main results

* `FarFloer.Sutured.exists_concentricCoordinates`: the coordinates.
* `FarFloer.Sutured.exists_imageIsotopy`: the pushed isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric FloerAnalysis

noncomputable section

namespace FarFloer.Sutured

/-- A homeomorphism of the plane that fixes a point far out and carries a round circle to a round
circle carries the disc to the disc. -/
theorem image_closedBall_of_image_sphere (e : ℂ ≃ₜ ℂ) {o c z₀ : ℂ} {r ρ : ℝ}
    (hρ : 0 < ρ) (hS : e '' sphere o r = sphere c ρ) (h₀ : e z₀ = z₀) (ho : r < ‖z₀ - o‖)
    (hc : ρ < ‖z₀ - c‖) : e '' closedBall o r = closedBall c ρ := by
  have hout : e '' (closedBall o r)ᶜ ⊆ (closedBall c ρ)ᶜ := by
    refine ((Jordan.isPreconnected_compl_closedBall o r).image e
      e.continuous.continuousOn).subset_left_of_subset_union isClosed_closedBall.isOpen_compl
      isOpen_ball (disjoint_compl_left_iff_subset.2 ball_subset_closedBall) ?_
      ⟨z₀, ⟨z₀, by simpa [dist_eq_norm] using ho, h₀⟩, by simpa [dist_eq_norm] using hc⟩
    rintro _ ⟨z, hz, rfl⟩
    by_cases hb : e z ∈ closedBall c ρ
    · rcases (ball_union_sphere (x := c) (ε := ρ)).superset hb with h | h
      · exact Or.inr h
      · obtain ⟨y, hy, hyz⟩ := hS.superset h
        exact absurd (sphere_subset_closedBall (e.injective hyz ▸ hy)) hz
    · exact Or.inl hb
  have hinner : e '' ball o r ⊆ closedBall c ρ := by
    have h : e '' ball o r ⊆ ball c ρ ∨ e '' ball o r ⊆ (closedBall c ρ)ᶜ := by
      refine ((convex_ball o r).isPreconnected.image e
        e.continuous.continuousOn).subset_or_subset isOpen_ball
        isClosed_closedBall.isOpen_compl
        (disjoint_compl_right_iff_subset.2 ball_subset_closedBall) ?_
      rintro _ ⟨z, hz, rfl⟩
      by_cases hb : e z ∈ closedBall c ρ
      · rcases (ball_union_sphere (x := c) (ε := ρ)).superset hb with h | h
        · exact Or.inl h
        · obtain ⟨y, hy, hyz⟩ := hS.superset h
          rw [mem_ball] at hz
          exact absurd ((mem_sphere.1 (e.injective hyz ▸ hy) : dist z o = r)) hz.ne
      · exact Or.inr hb
    refine h.elim (fun h => h.trans ball_subset_closedBall) fun h => ?_
    obtain ⟨y, hy⟩ := e.surjective c
    exfalso
    by_cases hyo : y ∈ closedBall o r
    · rcases (ball_union_sphere (x := o) (ε := r)).superset hyo with h' | h'
      · exact h (mem_image_of_mem e h') (hy ▸ mem_closedBall_self hρ.le)
      · have := mem_sphere.1 (hS.subset (mem_image_of_mem e h'))
        rw [hy, dist_self] at this
        exact hρ.ne this
    · exact hout (mem_image_of_mem e hyo) (hy ▸ mem_closedBall_self hρ.le)
  refine Subset.antisymm ?_ fun w hw => ?_
  · rw [← ball_union_sphere, image_union, hS]
    exact union_subset hinner sphere_subset_closedBall
  · obtain ⟨y, rfl⟩ := e.surjective w
    exact mem_image_of_mem e (by_contra fun hy => hout (mem_image_of_mem e hy) hw)

/-- **Concentric coordinates.**  A round disc inside another, and a neighbourhood of it, are read
in coordinates of the plane as the disc of radius a quarter inside a disc about the origin, with
the disc of radius a half inside the neighbourhood. -/
theorem exists_concentricCoordinates {o c : ℂ} {R ρ : ℝ} (hρ : 0 < ρ) (hin : ‖c - o‖ + ρ < R)
    {N : Set ℂ} (hN : IsOpen N) (hcN : closedBall c ρ ⊆ N) :
    ∃ (F : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (R' : ℝ), 1 / 2 < R' ∧
      F '' sphere 0 (1 / 4) = sphere c ρ ∧ F '' closedBall 0 (1 / 4) = closedBall c ρ ∧
      F '' closedBall 0 (1 / 2) ⊆ N ∧ F '' closedBall 0 R' = closedBall o R := by
  obtain ⟨R₁, hR₁, hR₁R⟩ := exists_between hin
  have hR₁0 : 0 < R₁ := by linarith [norm_nonneg (c - o)]
  -- the inner disc made concentric
  obtain ⟨L, hL, hLR, Φ, hΦ⟩ := _root_.Sutured.Slides.exists_nestedIsotopy (X := ℂ) (Q := id)
    isOpen_univ (injOn_id _) contMDiffOn_id (fun z _ => by rw [mfderiv_id]; exact fun _ _ h => h)
    (o := o) (w := c) hρ hR₁ (subset_univ _) (isOpen_ball (x := o) (ε := R))
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_ball_iff_norm.2 (hz.1.trans_lt hR₁R))
  simp only [image_id] at hΦ
  have hfix : ∀ z, z ∉ ball o R → Φ.map 1 z = z := fun z hz =>
    Φ.map_eq_self 1 z fun h => hz (hLR h)
  have hΦball : Φ.map 1 '' closedBall o R₁ = closedBall c ρ := by
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, ‖z₀ - o‖ = R + ‖c - o‖ + 1 :=
      ⟨o + ((R + ‖c - o‖ + 1 : ℝ) : ℂ), by
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg]
        linarith [norm_nonneg (c - o)]⟩
    refine image_closedBall_of_image_sphere (Φ.map 1).toHomeomorph hρ hΦ
      (z₀ := z₀) (hfix z₀ fun h => ?_) ?_ ?_
    · rw [mem_ball_iff_norm] at h
      linarith [norm_nonneg (c - o)]
    · linarith [norm_nonneg (c - o)]
    · linarith [norm_sub_le_norm_sub_add_norm_sub z₀ c o, norm_nonneg (c - o)]
  -- a thin collar of the disc inside the neighbourhood
  obtain ⟨δ, hδ, hδN⟩ : ∃ δ > 0, cthickening δ (closedBall o R₁) ⊆ Φ.map 1 ⁻¹' N :=
    (isCompact_closedBall o R₁).exists_cthickening_subset_open
      (hN.preimage (Φ.map 1).continuous)
      (image_subset_iff.1 (hΦball.subset.trans hcN))
  rw [cthickening_closedBall hδ.le hR₁0.le] at hδN
  obtain ⟨m, hm, hm1, hmδ, hmR⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ R₁ * m ≤ δ ∧ R₁ + R₁ * m < R := by
    refine ⟨min 1 (min (δ / R₁) ((R - R₁) / (2 * R₁))), lt_min one_pos (lt_min (div_pos hδ hR₁0)
      (div_pos (by linarith) (by linarith))), min_le_left _ _, ?_, ?_⟩
    · calc R₁ * _ ≤ R₁ * (δ / R₁) := by
            gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = δ := by field_simp
    · calc R₁ + R₁ * _ ≤ R₁ + R₁ * ((R - R₁) / (2 * R₁)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ < R := by
            have : R₁ * ((R - R₁) / (2 * R₁)) = (R - R₁) / 2 := by field_simp
            linarith
  -- the radial profile
  obtain ⟨σ, hσ, hσ', hσa, hσfix⟩ := BP.exists_increasing_fix (lo := 1 / 8) (hi := 1)
    (a := 1 / 4) (b := 1 / 2) (d := (1 - m) / 4) hm (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσ'
  have hσ0 : σ 0 = 0 := hσfix 0 fun h => by norm_num at h
  obtain ⟨Θ, hΘ, hΘpres, hΘ1, -⟩ := Manifold.exists_supportedFamily_stretch hσ hσ' (s₀ := 1 / 8)
    (by norm_num) (fun s hs => hσfix s fun h => h.1.not_ge hs) (L := 1) one_lt_two
    (fun s hs => hσfix s fun h => h.2.not_ge hs) (R := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Θ', hΘ's, hΘ'⟩ := hΘ.exists_inverse
  have hsnd : ∀ z : ℂ, (Θ' 1 (z, 0)).2 = 0 := fun z => by
    rw [← (hΘpres 1 (Θ' 1 (z, 0))).1, (hΘ' 1 (z, 0)).2]
  have hf : ∀ z : ℂ, Θ 1 (z, 0) = (((σ ‖z‖ / ‖z‖ : ℝ) : ℂ) * z, 0) := fun z =>
    hΘ1 (z, 0) (by norm_num)
  let f : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun z => (Θ 1 (z, 0)).1
      invFun := fun z => (Θ' 1 (z, 0)).1
      left_inv := fun z => by
        show (Θ' 1 ((Θ 1 (z, 0)).1, 0)).1 = z
        have h0 : Θ 1 (z, 0) = ((Θ 1 (z, 0)).1, 0) := Prod.ext rfl (hΘpres 1 (z, 0)).1
        rw [← h0, (hΘ' 1 (z, 0)).1]
      right_inv := fun z => by
        show (Θ 1 ((Θ' 1 (z, 0)).1, 0)).1 = z
        have h0 : Θ' 1 (z, 0) = ((Θ' 1 (z, 0)).1, 0) := Prod.ext rfl (hsnd z)
        rw [← h0, (hΘ' 1 (z, 0)).2]
      contMDiff_toFun := (contDiff_fst.comp ((hΘ.contDiff 1).comp
        (contDiff_id.prodMk contDiff_const))).contMDiff
      contMDiff_invFun := (contDiff_fst.comp ((hΘ's.contDiff 1).comp
        (contDiff_id.prodMk contDiff_const))).contMDiff }
  have hfball : ∀ s, 0 ≤ s → f '' closedBall 0 s = closedBall 0 (σ s) := fun s hs => by
    rw [← Manifold.image_closedBall_stretch hσ.continuous hσm hσ0 hs]
    exact image_congr fun z _ => congrArg Prod.fst (hf z)
  have hfsphere : f '' sphere 0 (1 / 4) = sphere 0 (σ (1 / 4)) := by
    have hn : ∀ z, ‖f z‖ = σ ‖z‖ := fun z => by
      show ‖(Θ 1 (z, 0)).1‖ = _
      rw [hf]
      rcases eq_or_ne z 0 with rfl | hz
      · simp [hσ0]
      have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg (hσ0 ▸ (hσm hp).le) hp.le), div_mul_cancel₀ _ hp.ne']
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      exact (hn z).trans (congrArg σ hz)
    · obtain ⟨z, rfl⟩ := f.surjective w
      rw [mem_sphere_zero_iff_norm] at hw
      exact ⟨z, mem_sphere_zero_iff_norm.2 (hσm.injective ((hn z).symm.trans hw)), rfl⟩
  -- the affine scale
  have h4 : (4 * R₁ : ℝ) ≠ 0 := by positivity
  let A : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun z => o + (4 * R₁) • z
      invFun := fun z => (4 * R₁)⁻¹ • (z - o)
      left_inv := fun z => by
        show (4 * R₁)⁻¹ • (o + (4 * R₁) • z - o) = z
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h4, one_smul]
      right_inv := fun z => by
        show o + (4 * R₁) • ((4 * R₁)⁻¹ • (z - o)) = z
        rw [smul_smul, mul_inv_cancel₀ h4, one_smul, add_sub_cancel]
      contMDiff_toFun := (contDiff_const.add (contDiff_id.const_smul _)).contMDiff
      contMDiff_invFun := (show ContDiff ℝ ∞ (fun z : ℂ => (4 * R₁)⁻¹ • (z - o)) from
        (contDiff_id.sub contDiff_const).const_smul _).contMDiff }
  have hAnorm : ∀ z, ‖A z - o‖ = 4 * R₁ * ‖z‖ := fun z => by
    show ‖o + (4 * R₁) • z - o‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hAball : ∀ s, A '' closedBall 0 s = closedBall o (4 * R₁ * s) := fun s => by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall_iff_norm, hAnorm]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (by linarith)
    · obtain ⟨z, rfl⟩ : ∃ z, A z = w := A.surjective w
      rw [mem_closedBall_iff_norm, hAnorm] at hw
      exact ⟨z, mem_closedBall_zero_iff.2 (le_of_mul_le_mul_left hw (by linarith)), rfl⟩
  have hAsphere : A '' sphere 0 (1 / 4) = sphere o R₁ := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_iff_norm, hAnorm, mem_sphere_zero_iff_norm.1 hz]
      ring
    · obtain ⟨z, rfl⟩ : ∃ z, A z = w := A.surjective w
      rw [mem_sphere_iff_norm, hAnorm] at hw
      exact ⟨z, mem_sphere_zero_iff_norm.2
        (mul_left_cancel₀ h4 (hw.trans (by ring))), rfl⟩
  have hq : σ (1 / 4) = 1 / 4 := by rw [hσa _ ⟨le_rfl, by norm_num⟩]; ring
  have hh : σ (1 / 2) = (1 + m) / 4 := by rw [hσa _ ⟨by norm_num, le_rfl⟩]; ring
  -- the outer radius
  obtain ⟨R', hR', hR'e⟩ : ∃ R', 1 / 2 < R' ∧ σ R' = R / (4 * R₁) := by
    have hlt : σ (1 / 2) < R / (4 * R₁) := by
      rw [hh, lt_div_iff₀ (by linarith)]
      linarith
    have h1 : (1 / 2 : ℝ) ≤ max 1 (R / (4 * R₁)) := le_trans (by norm_num) (le_max_left _ _)
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h1 hσ.continuous.continuousOn
      (show R / (4 * R₁) ∈ Icc (σ (1 / 2)) (σ (max 1 (R / (4 * R₁)))) from ⟨hlt.le, by
        rw [hσfix _ fun h => h.2.not_ge (le_max_left _ _)]
        exact le_max_right _ _⟩)
    exact ⟨t, lt_of_le_of_ne ht.1 fun e => hlt.ne (by rw [e, hte]), hte⟩
  refine ⟨(f.trans A).trans (Φ.map 1), R', hR', ?_, ?_, ?_, ?_⟩ <;>
    simp only [Diffeomorph.coe_trans, image_comp]
  · rw [hfsphere, hq, hAsphere, hΦ]
  · rw [hfball _ (by norm_num), hq, hAball, show 4 * R₁ * (1 / 4) = R₁ by ring, hΦball]
  · rw [hfball _ (by norm_num), hh, hAball, image_subset_iff]
    exact (closedBall_subset_closedBall (by nlinarith)).trans hδN
  · rw [hfball _ (by linarith), hR'e, hAball, show 4 * R₁ * (R / (4 * R₁)) = R by field_simp]
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      by_contra hn
      have he := hfix _ fun h => hn (ball_subset_closedBall h)
      exact hn (((Φ.map 1).injective he).symm ▸ hz)
    · obtain ⟨z, rfl⟩ := (Φ.map 1).surjective w
      exact mem_image_of_mem _ (by_contra fun hn => hn
        (hfix z (fun h => hn (ball_subset_closedBall h)) ▸ hw))

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℝ, ℂ) ∞ X]

/-- **A pushed isotopy.**  An isotopy of the plane with compact support in an open set embedded by
a map acts on the image of the map. -/
theorem exists_imageIsotopy {Q : ℂ → X} {V : Set ℂ} (hV : IsOpen V) (hQi : InjOn Q V)
    (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q V)
    (hQd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z)) {S₀ : Set ℂ} (hS₀ : IsCompact S₀)
    (hS₀V : S₀ ⊆ V) (G : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) S₀ᶜ) :
    ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (Q '' S₀)ᶜ,
      ∀ t, ∀ z ∈ V, A.map t (Q z) = Q (G.map t z) := by
  classical
  obtain ⟨e, hes, het, heQ, hec, hec'⟩ :=
    Manifold.exists_openPartialHomeomorph_of_injOn (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (n := ∞) hV hQi
      fun z hz => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (hV.mem_nhds hz) fun y hy => hQ.contMDiffAt (hV.mem_nhds hy))
        (by
          let T : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z
          exact ⟨hQd z hz, LinearMap.surjective_of_injective (f := T.toLinearMap) (hQd z hz)⟩)
  have hK : IsClosed (Q '' S₀) :=
    (hS₀.image_of_continuousOn (hQ.continuousOn.mono hS₀V)).isClosed
  let g : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) S₀ᶜ → ℝ → X → X := fun B t y =>
    if y ∈ e.target then Q (B.map t (e.symm y)) else y
  have hmaps : ∀ (B : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) S₀ᶜ) t z, z ∈ V → B.map t z ∈ V :=
    fun B t z hz => by
      by_contra hn
      have h := B.map_eq_self t _ fun h => hn (hS₀V h)
      exact hn (((B.map t).injective h).symm ▸ hz)
  have hsymm : ∀ y ∈ e.target, e.symm y ∈ V ∧ Q (e.symm y) = y := fun y hy =>
    ⟨hes ▸ e.map_target hy, by rw [← heQ]; exact e.right_inv hy⟩
  have hgQ : ∀ B t, ∀ z ∈ V, g B t (Q z) = Q (B.map t z) := fun B t z hz => by
    have hzt : Q z ∈ e.target := het ▸ mem_image_of_mem Q hz
    simp only [g, if_pos hzt]
    rw [show e.symm (Q z) = z from by rw [← heQ]; exact e.left_inv (hes ▸ hz)]
  have hfixed : ∀ B t, ∀ y ∉ Q '' S₀, g B t y = y := fun B t y hy => by
    by_cases h : y ∈ e.target
    · obtain ⟨hzV, hzy⟩ := hsymm y h
      have hne : e.symm y ∉ S₀ := fun hS => hy ⟨_, hS, hzy⟩
      simp only [g, if_pos h]
      rw [B.map_eq_self t _ hne, hzy]
    · simp only [g, if_neg h]
  have hinv : ∀ B B' : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) S₀ᶜ,
      (∀ t z, B.map t (B'.map t z) = z) → ∀ t y, g B t (g B' t y) = y := fun B B' h t y => by
    by_cases hy : y ∈ e.target
    · obtain ⟨hzV, hzy⟩ := hsymm y hy
      have e1 : g B' t y = Q (B'.map t (e.symm y)) := if_pos hy
      rw [e1, hgQ B t _ (hmaps B' t _ hzV), h, hzy]
    · rw [show g B' t y = y from if_neg hy]
      exact if_neg hy
  have hsm : ∀ B, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × X => g B p.1 p.2 := fun B => by
    rintro ⟨t, y⟩
    by_cases hy : y ∈ e.target
    · obtain ⟨hzV, -⟩ := hsymm y hy
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun p : ℝ × X => Q (B.map p.1 (e.symm p.2))) (t, y) :=
        (hQ.contMDiffAt (hV.mem_nhds (hmaps B t _ hzV))).comp (t, y)
          (f := fun p : ℝ × X => B.map p.1 (e.symm p.2))
          ((B.contMDiff_map _).comp (t, y) (f := fun p : ℝ × X => (p.1, e.symm p.2))
            (contMDiffAt_fst.prodMk
              ((hec'.contMDiffAt (e.open_target.mem_nhds hy)).comp (t, y) contMDiffAt_snd)))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (t, y)).eventually (e.open_target.mem_nhds hy)]
        with p hp
      exact if_pos hp
    · have hyK : y ∉ Q '' S₀ := fun h => hy (het ▸ image_mono hS₀V h)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (t, y)).eventually (hK.isOpen_compl.mem_nhds hyK)]
        with p hp
      exact hfixed B p.1 p.2 hp
  refine ⟨{
    map := fun t =>
      { toFun := g G t
        invFun := g G.inv t
        left_inv := hinv G.inv G (fun t z => G.inv_map t z) t
        right_inv := hinv G G.inv (fun t z => (G.map t).apply_symm_apply z) t
        contMDiff_toFun := (hsm G).comp (f := fun y : X => (t, y))
          (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := (hsm G.inv).comp (f := fun y : X => (t, y))
          (contMDiff_const.prodMk contMDiff_id) }
    contMDiff_map := hsm G
    contMDiff_symm := hsm G.inv
    map_zero := fun y => ?_
    map_eq_self := fun t y hy => hfixed G t y hy }, fun t z hz => hgQ G t z hz⟩
  show g G 0 y = y
  by_cases hy : y ∈ e.target
  · rw [show g G 0 y = Q (G.map 0 (e.symm y)) from if_pos hy, G.map_zero, (hsymm y hy).2]
  · exact if_neg hy

end FarFloer.Sutured

end
