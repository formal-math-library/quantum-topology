/-
Disc levels are smooth discs horizontal near the side.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.DiscShape
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.DiscFlatten
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.PlaneSetFlatten

/-!
# Disc levels as level discs

In coordinates that carry the open cylinder onto space a disc level is a plane given by an
equation that is the height outside a disc, so it is the image of the horizontal disc under a
diffeomorphism supported in the open cylinder.

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsDiscLevels.exists_isLevelDisc`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

/-- A horizontal disc is a level disc. -/
theorem isLevelDisc_horizontal (h : ℝ) : IsLevelDisc h fun z : ℂ => (z, h) where
  contDiff := contDiff_id.prodMk contDiff_const
  injOn := fun _ _ _ _ he => congrArg Prod.fst he
  immersed z _ := by
    have hd : HasFDerivAt (fun z : ℂ => (z, h))
        ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ)) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const h z)
    rw [hd.fderiv]
    exact fun u v he => congrArg Prod.fst he
  mapsTo _ hz := mem_ball_zero_iff.1 hz
  wall := ⟨0, one_pos, fun _ _ => rfl⟩

namespace LiftedExterior

namespace IsDiscLevels

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {X : LiftedExterior N n} {k : ℕ} {G : ℂ × ℝ → ℝ} {A : ℤ → Set (ℂ × ℝ)}
  (hA : X.IsDiscLevels k G A) (hk : 0 < k)
include hA hk

/-- **A disc level is a level disc**: the part of it in the open cylinder is the image of the open
disc under a smooth disc horizontal near the side, at evenly spaced heights. -/
theorem exists_isLevelDisc : ∃ c : ℝ, ∃ D : ℤ → ℂ → ℂ × ℝ, ∀ m : ℤ,
    IsLevelDisc (((m : ℝ) - c) / (2 * k)) (D m) ∧
      D m '' ball 0 1 = A m ∩ {p | ‖p.1‖ < 1} := by
  obtain ⟨r, hr, c, -, hlin, hring⟩ := hA.ring
  have hk' : (0 : ℝ) < 2 * k := by positivity
  refine ⟨c, ?_⟩
  suffices key : ∀ m : ℤ, ∃ D, IsLevelDisc (((m : ℝ) - c) / (2 * k)) D ∧
      D '' ball 0 1 = A m ∩ {p | ‖p.1‖ < 1} by
    choose D hD using key
    exact ⟨D, hD⟩
  intro m
  set h := ((m : ℝ) - c) / (2 * k)
  -- coordinates of the open cylinder
  set U : Set (ℂ × ℝ) := ball (0 : ℂ) 1 ×ˢ univ
  set e : ℂ × ℝ → ℂ × ℝ := fun y => (discMap y.1, y.2 + h)
  set e' : ℂ × ℝ → ℂ × ℝ := fun p => (discMapInv p.1, p.2 - h)
  have hU : IsOpen U := isOpen_ball.prod isOpen_univ
  have he : ContDiff ℝ ∞ e :=
    (contDiff_discMap.comp contDiff_fst).prodMk (contDiff_snd.add contDiff_const)
  have he' : ContDiffOn ℝ ∞ e' U := (contDiffOn_discMapInv.comp contDiff_fst.contDiffOn
    fun p hp => hp.1).prodMk (contDiff_snd.sub contDiff_const).contDiffOn
  have hmem : ∀ y, e y ∈ U := fun y => ⟨discMap_mem y.1, mem_univ _⟩
  have hl : ∀ y, e' (e y) = y := fun y => by simp [e, e', discMapInv_discMap]
  have hrev : ∀ p ∈ U, e (e' p) = p := fun p hp => by simp [e, e', discMap_discMapInv hp.1]
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ w : ℂ, R₀ < ‖w‖ → r ≤ ‖discMap w‖ := by
    obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      (contDiffOn_discMapInv.continuousOn.mono (closedBall_subset_ball hr))).isBounded.exists_norm_le
    refine ⟨R, fun w hw => le_of_not_gt fun hlt => hw.not_ge ?_⟩
    exact hR w ⟨discMap w, mem_closedBall_zero_iff.2 hlt.le, discMapInv_discMap w⟩
  obtain ⟨W, hW, hAW⟩ := hA.exists_isOpen m
  obtain ⟨T, hT⟩ := (hA.isCompact m).exists_bound_of_continuousOn continuous_snd.continuousOn
  -- the equation of the disc in the coordinates
  set g : ℂ × ℝ → ℝ := fun y => (2 * (k : ℝ))⁻¹ * (G (e y) - m)
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_const.mul ((hA.contDiff.comp he).sub contDiff_const)
  have houter : ∀ y : ℂ × ℝ, R₀ < ‖y.1‖ → g y = y.2 ∧ (G (e y) = m → e y ∈ A m) :=
    fun y hy => by
      refine ⟨?_, hring m (e y) (hR₀ _ hy) (mem_ball_zero_iff.1 (discMap_mem y.1)).le⟩
      show (2 * (k : ℝ))⁻¹ * (G (discMap y.1, y.2 + h) - m) = y.2
      rw [hlin _ _ (hR₀ _ hy)]
      simp only [h]
      field_simp
      ring
  obtain ⟨f, hf, hfi, hfA, hfS⟩ := hA.exists_disc_map hk m
  have hfU : ∀ v ∈ ball (0 : ℂ) 1, f v ∈ U := fun v hv => by
    have hvA := hfA.subset (mem_image_of_mem f (ball_subset_closedBall hv))
    refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (hA.subset m hvA).1 fun h1 => ?_), mem_univ _⟩
    obtain ⟨v', hv', hve⟩ := hfS.superset ⟨hvA, h1⟩
    rw [hfi (sphere_subset_closedBall hv') (ball_subset_closedBall hv) hve] at hv'
    exact (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 hv')
  set cP : ℂ → ℂ × ℝ := fun w => e' (f (discMap w))
  have hcP : ∀ w, e (cP w) = f (discMap w) := fun w => hrev _ (hfU _ (discMap_mem w))
  have hflat : IsFlatPlane (e ⁻¹' A m) (e ⁻¹' W ∪ {y | R₀ < ‖y.1‖}) g cP
      (max (R₀ + 1) (|T| + |h|)) := by
    refine ⟨(hW.preimage he.continuous).union (isOpen_lt continuous_const continuous_fst.norm),
      fun y hy => Or.inl (hAW.subset hy).2, hgs.contDiffOn, fun y hy => ?_, fun y hy hd => ?_,
      fun y hy => ?_, fun y hy _ => ?_, ?_, ?_, ?_, ?_⟩
    · rw [mul_eq_zero, or_iff_right (inv_ne_zero hk'.ne'), sub_eq_zero]
      refine ⟨fun hyA => (hA.subset m hyA).2, fun hyG => ?_⟩
      rcases hy with hy | hy
      · exact hAW.superset ⟨⟨(mem_ball_zero_iff.1 (discMap_mem y.1)).le, hyG⟩, hy⟩
      · exact (houter y hy).2 hyG
    · refine hA.fderiv_ne_zero m _ hy ?_
      have hGe : DifferentiableAt ℝ (fun z => G (e z)) y :=
        (hA.contDiff.comp he).differentiable (by simp) y
      rw [fderiv_const_mul (hGe.sub_const _), smul_eq_zero, or_iff_right (inv_ne_zero hk'.ne'),
        fderiv_sub_const] at hd
      have heq : G =ᶠ[𝓝 (e y)] (fun z => G (e z)) ∘ e' := by
        filter_upwards [hU.mem_nhds (hmem y)] with p hp
        show G p = G (e (e' p))
        rw [hrev p hp]
      rw [heq.fderiv_eq, fderiv_comp _ (by rw [hl]; exact hGe)
        ((he'.contDiffAt (hU.mem_nhds (hmem y))).differentiableAt (by simp)), hl, hd,
        ContinuousLinearMap.zero_comp]
    · have h1 : R₀ < ‖y.1‖ := by linarith [le_max_left (R₀ + 1) (|T| + |h|)]
      exact ⟨Or.inr h1, (houter y h1).1⟩
    · have h1 : |y.2 + h| ≤ |T| := (hT (e y) hy).trans (le_abs_self T)
      have h2 : |y.2| ≤ |y.2 + h| + |h| := by
        have := abs_sub (y.2 + h) h
        rwa [add_sub_cancel_right] at this
      linarith [le_max_right (R₀ + 1) (|T| + |h|)]
    · exact he'.continuousOn.comp_continuous
        (hf.comp_continuous contDiff_discMap.continuous fun w =>
          ball_subset_closedBall (discMap_mem w)) fun w => hfU _ (discMap_mem w)
    · intro w w' hw
      have h1 := congrArg e hw
      rw [hcP, hcP] at h1
      have h2 := congrArg discMapInv (hfi (ball_subset_closedBall (discMap_mem w))
        (ball_subset_closedBall (discMap_mem w')) h1)
      rwa [discMapInv_discMap, discMapInv_discMap] at h2
    · refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨w, rfl⟩
        show e (cP w) ∈ A m
        rw [hcP]
        exact hfA.subset (mem_image_of_mem f (ball_subset_closedBall (discMap_mem w)))
      · obtain ⟨v, hv, hve⟩ := hfA.superset hy
        have hv1 : v ∈ ball (0 : ℂ) 1 := by
          refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hv) fun h1 => ?_)
          have h2 := (hfS.subset (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 h1))).2
          rw [hve] at h2
          exact (mem_ball_zero_iff.1 (discMap_mem y.1)).ne h2
        refine ⟨discMapInv v, ?_⟩
        show e' (f (discMap (discMapInv v))) = y
        rw [discMap_discMapInv hv1, hve, hl]
    · refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
      set S := closedBall (0 : ℂ) 1 ∩ f ⁻¹' (e '' K)
      have hSc : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset
        (hf.preimage_isClosed_of_isClosed isClosed_closedBall
          (hK.image he.continuous).isClosed) inter_subset_left
      have hSb : S ⊆ ball 0 1 := fun v hv => by
        refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hv.1) fun h1 => ?_)
        obtain ⟨y, -, hye⟩ := hv.2
        have h2 := (hfS.subset (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 h1))).2
        rw [← hye] at h2
        exact (mem_ball_zero_iff.1 (discMap_mem y.1)).ne h2
      refine (hasBasis_cocompact.mem_iff).2 ⟨_,
        hSc.image_of_continuousOn (contDiffOn_discMapInv.continuousOn.mono hSb),
        fun w hw hwK => hw ⟨discMap w, ⟨ball_subset_closedBall (discMap_mem w), cP w, hwK, hcP w⟩,
          discMapInv_discMap w⟩⟩
  obtain ⟨G₀, hG₀, K, hK, hfix⟩ := hflat.exists_diffeomorph
  obtain ⟨Φ, hΦ, hΦfix⟩ := exists_diffeomorph_transport hU he he' hmem hl hrev G₀ hK hfix
  refine ⟨fun z => Φ (z, h), (isLevelDisc_horizontal h).comp_diffeomorph
    (hK.image he.continuous) (fun p ⟨y, _, hy⟩ => hy ▸ hmem y) hΦfix, ?_⟩
  have hplane : (fun z : ℂ => ((z, h) : ℂ × ℝ)) '' ball 0 1 = e '' (univ ×ˢ {(0 : ℝ)}) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(discMapInv z, 0), ⟨mem_univ _, rfl⟩, by simp [e, discMap_discMapInv hz]⟩
    · rintro _ ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨discMap w, discMap_mem w, by simp [e, show t = 0 from ht]⟩
  rw [show (fun z => Φ (z, h)) = Φ ∘ fun z : ℂ => ((z, h) : ℂ × ℝ) from rfl, image_comp, hplane,
    image_image, image_congr fun y _ => hΦ y, ← image_image, hG₀]
  ext p
  refine ⟨fun ⟨y, hy, hye⟩ => hye ▸ ⟨hy, mem_ball_zero_iff.1 (discMap_mem y.1)⟩,
    fun ⟨hp, hp1⟩ => ⟨e' p, ?_, hrev p ⟨mem_ball_zero_iff.2 hp1, mem_univ _⟩⟩⟩
  show e (e' p) ∈ A m
  rwa [hrev p ⟨mem_ball_zero_iff.2 hp1, mem_univ _⟩]

end IsDiscLevels

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
