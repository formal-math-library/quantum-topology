/-
Germs which keep the three sectors are isotopic to the identity.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Linear

/-!
# Germs that keep the sectors

The differential at the origin of a map which keeps the three sectors near the origin is a block
map with positive scalar.  Dividing by it leaves a map with differential the identity, and cutting
off its displacement gives an isotopy.  So every orientation-preserving germ that keeps the
sectors is, near the origin, the end of an isotopy with small support which keeps them.

## Main results

* `HandleCalculus.exists_blockMap_of_hasFDerivAt`: the shape of the differential.
* `HandleCalculus.exists_sectorFamily_germ`: the isotopy.
-/

open Set Function Metric Filter Manifold Trisection Trisection.SphereTrisection
open scoped NNReal Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem rayDir_zero_apply :
    rayDir 0 0 = 1 ∧ rayDir 0 1 = 0 ∧ rayDir 1 0 = -(1 / 2) ∧ rayDir 1 1 = √3 / 2 ∧
      rayDir 2 0 = -(1 / 2) ∧ rayDir 2 1 = -(√3 / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := sin_cos_third
  have e2 : startAngle 2 = 4 * Real.pi / 3 := by simp [startAngle]; ring
  have e1 : startAngle 1 = 2 * Real.pi / 3 := by simp [startAngle]
  simp [rayDir, polar, e1, e2, h1, h2, h3, h4, show startAngle 0 = 0 by simp [startAngle]]

/-- A linear map of the plane which carries every ray into its line by a nonnegative factor is a
nonnegative multiple of the identity. -/
theorem exists_eq_smul_id_of_rayDir
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : ∀ c, D (rayDir c) ∈ ray c) : ∃ s : ℝ, 0 ≤ s ∧ ∀ w, D w = s • w := by
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := rayDir_zero_apply
  obtain ⟨a, ha, ea⟩ := mem_ray.1 (h 0)
  obtain ⟨b, -, eb⟩ := mem_ray.1 (h 1)
  obtain ⟨c, -, ec⟩ := mem_ray.1 (h 2)
  have h3 : (0 : ℝ) < √3 := by positivity
  have hsum : rayDir 0 + rayDir 1 + rayDir 2 = 0 := PiLp.ext fun i => by
    fin_cases i <;> simp [h00, h01, h10, h11, h20, h21]
    norm_num
  have h0 : a • rayDir 0 + b • rayDir 1 + c • rayDir 2 = 0 := by
    rw [← ea, ← eb, ← ec, ← map_add, ← map_add, hsum, map_zero]
  have q0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
  have q1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
  simp [h00, h01, h10, h11, h20, h21] at q0 q1
  have hbc : b = c := by
    have h2 : (b - c) * (√3 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h2 | h2 <;> linarith
  have hab : a = b := by linarith
  refine ⟨a, ha, fun w => ?_⟩
  have hw : w = (w 0 + w 1 / √3) • rayDir 0 + (2 * w 1 / √3) • rayDir 1 := PiLp.ext fun i => by
    fin_cases i <;> simp [h00, h01, h10, h11] <;> field_simp <;> ring
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  rw [map_add, map_smul, map_smul, ea, eb, ← hab]
  module

/-- A closed cone which receives a half line under `f` receives its image under the differential. -/
theorem hasFDerivAt_apply_mem_of_cone {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F}
    (hL : HasFDerivAt f L 0) (h0 : f 0 = 0) {S : Set F} (hS : IsClosed S)
    (hcone : ∀ t : ℝ, 0 < t → ∀ y ∈ S, t • y ∈ S) (v : E)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (t • v) ∈ S) : L v ∈ S := by
  have h1 : Tendsto (fun t : ℝ => t⁻¹ • f (t • v)) (𝓝[>] 0) (𝓝 (L v)) := by
    have hd := (hL.hasLineDerivAt v).tendsto_slope_zero
    have hd' := hd.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) fun t ht =>
      ((show (0 : ℝ) < t from ht).ne' : t ≠ 0))
    simpa [h0] using hd'
  refine hS.mem_of_tendsto h1 ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
  exact hcone _ (inv_pos.2 (show (0 : ℝ) < t from ht0)) _ ht

omit [FiniteDimensional ℝ V] in
/-- **The differential.**  The differential at the origin of a map keeping the sectors near the
origin is a block map with nonnegative scalar. -/
theorem exists_blockMap_of_hasFDerivAt {f : V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2)}
    {L : V × EuclideanSpace ℝ (Fin 2) →L[ℝ] V × EuclideanSpace ℝ (Fin 2)}
    (hL : HasFDerivAt f L 0) (h0 : f 0 = 0)
    (hsec : ∀ᶠ p in 𝓝 0, ∀ c, (f p).2 ∈ sector c ↔ p.2 ∈ sector c) :
    ∃ (A : V →L[ℝ] V) (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] V) (s : ℝ),
      0 ≤ s ∧ L = blockMap A B s := by
  have hline : ∀ v : V × EuclideanSpace ℝ (Fin 2),
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c, (f (t • v)).2 ∈ sector c ↔ (t • v).2 ∈ sector c := fun v =>
    ((continuous_id.smul (continuous_const (y := v))).tendsto' (0 : ℝ) 0 (zero_smul ℝ v)
      |>.mono_left nhdsWithin_le_nhds).eventually hsec
  have hray : ∀ (v : V × EuclideanSpace ℝ (Fin 2)) c, v.2 ∈ ray c → (L v).2 ∈ ray c := by
    intro v c hv
    have hcl : ∀ d : Fin 3, IsClosed (sector d) := fun d => by
      rw [show sector d = {w | 0 ≤ side d w ∧ side (d + 1) w ≤ 0} from
        Set.ext fun w => mem_sector_iff d w]
      exact (isClosed_le continuous_const (continuous_side d)).inter
        (isClosed_le (continuous_side (d + 1)) continuous_const)
    refine hasFDerivAt_apply_mem_of_cone hL h0
      (((hcl _).inter (hcl _)).preimage continuous_snd) (fun t ht y hy => smul_mem_ray ht.le hy) v ?_
    filter_upwards [hline v, self_mem_nhdsWithin] with t ht ht0
    have h2 : (t • v).2 ∈ ray c := smul_mem_ray (le_of_lt (show (0 : ℝ) < t from ht0)) hv
    exact ⟨(ht _).2 h2.1, (ht _).2 h2.2⟩
  have hV : ∀ x : V, (L (x, 0)).2 = 0 := fun x =>
    (mem_sector_inter_iff _).1 ⟨(hray (x, 0) 0 (zero_mem_ray 0)).2,
      (hray (x, 0) 1 (zero_mem_ray 1)).2, (hray (x, 0) 2 (zero_mem_ray 2)).2⟩
  obtain ⟨s, hs, hD⟩ := exists_eq_smul_id_of_rayDir
    (D := (ContinuousLinearMap.snd ℝ V _).comp (L.comp (ContinuousLinearMap.inr ℝ V _))) fun c =>
      hray (0, rayDir c) c (by simpa using smul_rayDir_mem_ray c zero_le_one)
  refine ⟨(ContinuousLinearMap.fst ℝ V _).comp (L.comp (ContinuousLinearMap.inl ℝ V _)),
    (ContinuousLinearMap.fst ℝ V _).comp (L.comp (ContinuousLinearMap.inr ℝ V _)), s, hs,
    ContinuousLinearMap.ext fun p => ?_⟩
  have e : L p = L (p.1, 0) + L (0, p.2) := by rw [← map_add]; simp
  refine Prod.ext ?_ ?_
  · rw [e]; simp
  · rw [e, Prod.snd_add, hV, zero_add]
    exact hD p.2

/-- **Germs that keep the sectors are isotopic to the identity.**  Let `f` be smooth near the
origin, fix it, keep the three sectors near it and have positive Jacobian there.  Then `f` is near
the origin the end of an isotopy which keeps the sectors and is supported in a given ball. -/
theorem exists_sectorFamily_germ {f : V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2)}
    {W : Set (V × EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hW0 : (0 : _ × _) ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) (h0 : f 0 = 0)
    (hsec : ∀ p ∈ W, ∀ c, (f p).2 ∈ sector c ↔ p.2 ∈ sector c)
    (hdet : 0 < (fderiv ℝ f 0).det) {R : ℝ} (hR : 0 < R) :
    ∃ Θ, IsSectorFamily (ball 0 R) Θ ∧ Θ 1 =ᶠ[𝓝 0] f := by
  have hfd : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    ((hf.contDiffAt (hW.mem_nhds hW0)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨A, B, s, hs, hL⟩ := exists_blockMap_of_hasFDerivAt hfd h0
    (Filter.eventually_of_mem (hW.mem_nhds hW0) hsec)
  have hdet' : 0 < LinearMap.det (A : V →ₗ[ℝ] V) * s ^ 2 := by
    rw [← det_blockMap A B s, ← hL]; exact hdet
  have hs0 : 0 < s := hs.lt_of_ne fun h => by rw [← h] at hdet'; simp at hdet'
  have hA : 0 < LinearMap.det (A : V →ₗ[ℝ] V) :=
    pos_of_mul_pos_left hdet' (sq_nonneg s)
  let L : (V × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (V × EuclideanSpace ℝ (Fin 2)) :=
    (LinearEquiv.ofBijective (blockMap A B s).toLinearMap (bijective_blockMap B
      (A.toContinuousLinearEquivOfDetNeZero hA.ne').injective hs0.ne')).toContinuousLinearEquiv
  have hLe : ∀ p, L p = blockMap A B s p := fun p => rfl
  have hLsnd : ∀ p, (L.symm p).2 = s⁻¹ • p.2 := fun p => by
    conv_rhs => rw [← L.apply_symm_apply p, hLe, blockMap_apply]
    rw [inv_smul_smul₀ hs0.ne']
  let g : V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2) := fun p => L.symm (f p) - p
  have hg : ContDiffOn ℝ ∞ g W := (L.symm.contDiff.comp_contDiffOn hf).sub contDiffOn_id
  obtain ⟨η, hη, hcut⟩ := exists_sectorFamily_of_small (V := V)
  have hg0 : fderiv ℝ g 0 = 0 := by
    have h : HasFDerivAt g ((L.symm : (V × EuclideanSpace ℝ (Fin 2)) →L[ℝ] _).comp (fderiv ℝ f 0) -
        .id ℝ _) 0 :=
      (L.symm.hasFDerivAt.comp 0 hfd).sub (hasFDerivAt_id 0)
    rw [h.fderiv, hL, sub_eq_zero]
    exact ContinuousLinearMap.ext fun p => L.symm_apply_apply p
  have hev : ∀ᶠ p in 𝓝 (0 : V × EuclideanSpace ℝ (Fin 2)), p ∈ W ∧ ‖fderiv ℝ g p‖ ≤ η := by
    refine Filter.Eventually.and (hW.mem_nhds hW0) ?_
    have hc : ContinuousAt (fun p => ‖fderiv ℝ g p‖) 0 :=
      ((hg.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds hW0)).norm
    exact hc.eventually (eventually_le_nhds (by simp only [hg0, norm_zero]; exact hη))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨Θ, hΘ, e⟩ := hcut (min r R) W g (lt_min hr hR) hW
    (fun p hp => (hball p (ball_subset_ball (min_le_left r R) hp)).1) hg (by simp [g, h0])
    (fun p hp => (hball p (ball_subset_ball (min_le_left r R) hp)).2)
    fun p hp c hc => by
      obtain ⟨a, ha, ea⟩ := mem_ray.1
        (show (f p).2 ∈ ray c from ⟨(hsec p hp _).2 hc.1, (hsec p hp _).2 hc.2⟩)
      obtain ⟨b, hb, eb⟩ := mem_ray.1 (show p.2 ∈ ray c from hc)
      rcases eq_or_ne b 0 with rfl | hb0
      · have h2 : (f p).2 = 0 := (mem_sector_inter_iff _).1
          ⟨(hsec p hp 0).2 ?_, (hsec p hp 1).2 ?_, (hsec p hp 2).2 ?_⟩
        · refine ⟨0, ?_⟩
          simp [g, hLsnd, h2, show p.2 = 0 by rw [eb, zero_smul]]
        all_goals rw [eb, zero_smul]; exact (zero_mem_ray _).2
      · refine ⟨s⁻¹ * a / b - 1, ?_⟩
        simp only [g, Prod.snd_sub, hLsnd, ea, eb, smul_smul]
        rw [← sub_smul]
        congr 1
        field_simp
  obtain ⟨Φ, hΦ, eΦ⟩ := exists_sectorFamily_blockMap B hA hs0 R hR
  refine ⟨_, hΦ.comp (hΘ.mono (ball_subset_ball (min_le_right r R))), ?_⟩
  have ht : Tendsto (Θ 1) (𝓝 0) (𝓝 0) := by
    have h := (hΘ.1.contDiff 1).continuous.tendsto 0
    rwa [show Θ 1 0 = 0 by rw [e.self_of_nhds]; simp [g, h0]] at h
  filter_upwards [e, ht.eventually eΦ] with p hp hp'
  rw [hp', hp]
  simp [g, ← hLe]

end HandleCalculus
