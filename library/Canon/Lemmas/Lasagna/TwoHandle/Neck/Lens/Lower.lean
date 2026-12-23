/-
Standard fillings moved to smaller radii.
-/
import Canon.Lemmas.Lasagna.CoreFilling.Radius
import Canon.Lemmas.Lasagna.TwoHandle.CoreStretch
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CocoreMove
import Canon.Lemmas.Lasagna.TwoHandle.Positions

/-!
# Lowering the radius

A radial shrinking of the 0-handle fixes all cocores and stretches the flat discs along their
rays, so it carries a standard filling, through transverse fillings, to the standard filling of a
smaller radius with the same diagram.

## Main results

* `Lasagna.HandleChart.IsStandard.exists_lower`: the smaller radius.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {ι : Type} [Fintype ι] {Ls : ι → SphereLink}
  {D : Diagram Ls (cable T k)} {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- **The radius lowered**: a standard filling is transversely isotopic, by an isotopy with
compact support in the interior, to the standard filling of a smaller radius with the same
diagram. -/
theorem IsStandard.exists_lower {r r' : ℝ} (hm : IsHandleMaps o T g η)
    (hF : H.IsStandard r D F) (hr' : 0 < r') (hle : r' ≤ r) :
    ∃ G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls,
      H.SupportedIsotopic F G ∧ H.IsStandard r' D G := by
  obtain ⟨⟨hr0, hr1⟩, hball, hc, hf, hn⟩ := id hF
  obtain ⟨Θ, κ, hΘ, hκ, hκr, hΘ1, hκ1⟩ := exists_supportedFamily_shrink hr' hle hr1
  have hq : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ g p :=
    fun p hp => hm.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp)
  have hinj : InjOn g (ball 0 1) := hm.injOn_ball.mono ball_subset_closedBall
  obtain ⟨ψ, hψ, hψ0, hψb, ⟨C, hC, hCO, -, hfix⟩, happ, -⟩ :=
    exists_isotopy_implant isOpen_ball hq hinj Subset.rfl hΘ
  have hout : ∀ u, ∀ x ∉ g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1, ψ u x = x := fun u x hx =>
    hfix u x fun h => hx (image_mono hCO h)
  obtain ⟨G, hG, hGball, -⟩ := F.exists_isIsotopyTo hψ hψ0 hψb
  obtain ⟨-, -, -, -, hGc, hGf, hGn⟩ := id hG
  -- the profile of the cores
  let h : ℝ → ℝ := fun s => 2 - κ (2 - s) * (2 - s)
  have hh : ContDiff ℝ ∞ h :=
    contDiff_const.sub ((hκ.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      (contDiff_const.sub contDiff_id))
  have hd : ∀ s, 0 < deriv h s := fun s => by
    have hP : HasDerivAt h (κ (2 - s) + deriv κ (2 - s) * (2 - s)) s := by
      have h1 : HasDerivAt (fun s : ℝ => 2 - s) (-1) s := (hasDerivAt_id s).const_sub 2
      refine ((((hκ.contDiff.differentiable (by simp)) (2 - s)).hasDerivAt.comp s h1).mul h1
        |>.const_sub 2).congr_deriv ?_
      simp only [comp_apply]
      ring
    rw [hP.deriv]
    rcases lt_or_ge (2 - s) 0 with hneg | hpos
    · rw [hκ.eq_zero _ (hneg.le.trans hκ.pos.le), hκ.deriv_eq_zero (hneg.le.trans hκ.pos.le),
        zero_mul, add_zero]
      exact hκ.factor_pos 0 (left_mem_Icc.2 zero_le_one)
    rcases le_or_gt (2 - s) 1 with hle1 | hgt
    · exact hκ.deriv_pos _ ⟨hpos, hle1⟩
    · have he : κ =ᶠ[𝓝 (2 - s)] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht using hκ1 t ht.le
      rw [he.deriv_eq, deriv_const, zero_mul, add_zero, hκ1 _ hgt.le]
      exact one_pos
  have hid : ∀ s ≤ 1, h s = s := fun s hs => by simp [h, hκ1 (2 - s) (by linarith)]
  have h0 : h 0 = 0 := hid 0 zero_le_one
  have hlin : ∃ c, ∀ᶠ s in 𝓝 0, h s = c * s :=
    ⟨1, by filter_upwards [Iio_mem_nhds one_pos] with s hs; rw [one_mul, hid s hs.le]⟩
  have hκr' : κ 0 * r = r' := by rw [← hκ.eq_zero r le_rfl]; exact hκr
  have hform : ∀ i (w x : ℂ), ‖w‖ < 2 → ‖x‖ < 1 → ‖x‖ < 1 →
      ψ 1 (H i (w, x)) = H i (stretch h w, x) := fun i w x hw hx _ => by
    rcases le_or_gt ‖w‖ 1 with hw1 | hw1
    · rw [hout 1 _ (H.notMem_ball' i w x hw1 hx)]
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [stretch]
      · simp [stretch, hid _ hw1, norm_ne_zero_iff.2 hw0]
    set t := 2 - ‖w‖ with ht
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 := by linarith
    have hP : 0 ≤ κ t * t := mul_nonneg (hκ.factor_pos t ⟨ht0.le, ht1.le⟩).le ht0.le
    have hP1 : κ t * t < 1 := by
      have := hκ.strictMonoOn_profile ⟨ht0.le, ht1.le⟩ (right_mem_Icc.2 zero_le_one) ht1
      simpa [hκ.map_one] using this
    have hT : ‖(T i (Complex.arg w, x) : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere _
    have hw0 : 0 < ‖w‖ := by linarith
    have hn' : ‖stretch h w‖ = 2 - κ t * t := by
      show ‖((h ‖w‖ / ‖w‖ : ℝ) : ℂ) * w‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg
        (by show 0 ≤ 2 - κ t * t; linarith) hw0.le), div_mul_cancel₀ _ hw0.ne']
    have harg : Complex.arg (stretch h w) = Complex.arg w :=
      Complex.arg_real_mul w (div_pos (by show 0 < 2 - κ t * t; linarith) hw0)
    rw [H.eq_radial' i w x hw1.le hw hx, happ 1 _ (mem_ball_zero_iff.2 (by
        rw [norm_smul, hT, mul_one, Real.norm_of_nonneg ht0.le]; exact ht1)), hΘ1,
      RadialProfile.radialMap_smul ht0.le hT,
      H.eq_radial' i (stretch h w) x (by rw [hn']; linarith)
        (by
          rw [hn']
          have := mul_pos (hκ.factor_pos t ⟨ht0.le, ht1.le⟩) ht0
          linarith) hx, hn', harg, sub_sub_cancel]
  obtain ⟨hcc, hcf, hcn⟩ := image_cores_stretch (k := k) hh hd h0 hlin (ψ 1)
    (by simp [h]) hr0 (by linarith)
    (show 2 - κ (2 - (2 - r)) * (2 - (2 - r)) = 2 - r' by rw [sub_sub_cancel, hκr]) hform
    fun a => a.norm_point_lt
  -- inside the ball
  obtain ⟨b, hb⟩ := hm.exists_innerBall ⟨hr0, hr1⟩
  obtain ⟨b', hb'⟩ := hm.exists_innerBall ⟨hr', hle.trans_lt hr1⟩
  have hin : EqOn (ψ 1 ∘ b.toFun) b'.toFun (closedBall 0 1) := fun p hp => by
    have hp1 : ‖r • p‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 hp)
    rw [comp_apply, hb, hb']
    simp only [happ 1 _ (mem_ball_zero_iff.2 (hp1.trans_lt hr1)), hΘ1, hκ.radialMap_of_le hp1,
      smul_smul, hκr']
  have htan : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun v) =
        tangentMap (𝓡 4) (𝓡∂ 4) b'.toFun v := fun v hv => by
    rw [← tangentMap_comp_at v ((ψ 1).mdifferentiable (by simp) _) (b.mdifferentiableAt_toFun hv)]
    exact tangentMap_eq_of_eqOn_closedBall hin hv
      (((ψ 1).mdifferentiable (by simp) _).comp _ (b.mdifferentiableAt_toFun hv))
      (b'.mdifferentiableAt_toFun hv)
  rw [← hb] at hc hf hn
  refine ⟨G, ⟨ψ, hG, fun u _ => hF.isTransverse.map
      (fun p hp => F.surface.proj_eq_of_mem_frames hp) (ψ u) (fun i x => ?_),
      g '' C, hC.image_of_continuousOn (fun p hp =>
        (hq p (hCO hp)).contMDiffAt.continuousAt.continuousWithinAt), ?_, hfix⟩,
    ⟨hr', hle.trans_lt hr1⟩, fun j p hp => ?_, ?_, ?_, ?_⟩
  · have hco : ∀ z : ℂ, ‖z‖ < 1 → ψ u (H i (0, z)) = H i (0, z) := fun z hz =>
      hout u _ (H.notMem_ball' i 0 z (by simp) hz)
    exact ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, (ψ u).injective (e.trans (hco z hz).symm)⟩,
      fun ⟨z, hz, e⟩ => ⟨z, hz, e ▸ hco z hz⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ((hq p (hCO hp)).contMDiffAt.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      ?_ BoundarylessManifold.isInteriorPoint
    rw [← (hq p (hCO hp)).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hq p (hCO hp)).mfderivToContinuousLinearEquiv (by simp)).surjective
  · have hp' : (D.ball j).toFun p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ball_subset_closedBall (D.image_subset' j (mem_image_of_mem _ hp))
    have := hin hp'
    rw [comp_apply, hb, hb'] at this
    rw [hGball, hball j p hp]
    exact this
  · rw [← hGc, hc, image_union, hcc, image_image, ← hb']
    exact congrArg _ (image_congr fun p hp => hin (D.carrier_subset' hp))
  · rw [← hGf, hf, image_union, hcf, image_image, ← hb']
    exact congrArg _ (image_congr fun q hq' => Prod.ext
      (htan _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq').1))
      (htan _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq').2)))
  · rw [← hGn, hn, image_union, hcn, image_image, ← hb']
    exact congrArg _ (image_congr fun v hv =>
      htan _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv)))

end Lasagna.HandleChart

end
