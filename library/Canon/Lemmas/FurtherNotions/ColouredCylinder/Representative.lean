/-
Representatives of mapping classes that permute discs round the marked points.
-/
import Canon.Lemmas.Bordism.SlabChartTransition
import Canon.Lemmas.FurtherNotions.ColouredCylinder.PlaneFamily
import Canon.Lemmas.FurtherNotions.ColouredCylinder.PlaneHeight
import Canon.Lemmas.FurtherProofs.BorderedInvariance.RadialScale
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Germ

/-!
# Adapted representatives of mapping classes

Every mapping class of a closed surface with finitely many marked points has a representative which
permutes given discs round the marked points by the identity of the discs.

## Main results

* `FurtherNotions.ColouredCylinder.PlaneSystem.exists_isAdapted`
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold Set Filter Metric

noncomputable section

namespace FurtherNotions.ColouredCylinder.PlaneSystem

variable {S : ClosedOrientedManifold 2} {M : Set S.carrier} (D : PlaneSystem S M)

/-- The planes at a marked point and at its image are compared by a supported family. -/
theorem exists_germ {f : S.carrier ≃ₜ S.carrier} (hf : f ∈ Surface.diffeoGroup S.orientation M)
    {p : S.carrier} (hp : p ∈ M) :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsSupportedFamily (ball 0 1) Θ ∧ (∀ t, Θ t 0 = 0) ∧
        ∀ᶠ v in 𝓝 0, f (D.disc p (Θ 1 v)) = D.disc (f p) v := by
  have hfp : f p ∈ M := hf.2.le (mem_image_of_mem f hp)
  let F : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier := ⟨f.toEquiv, hf.1.1.1, hf.1.1.2.1⟩
  have hd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun v => F (D.disc p v)) 0 :=
    IsLocalDiffeomorphAt.comp (𝓡 2) S.carrier (D.isLocalDiffeomorph_disc p 0)
      (F.isLocalDiffeomorph _)
  have h0 : D.disc (f p) 0 = F (D.disc p 0) := by
    rw [D.disc_zero hfp, D.disc_zero hp]
    rfl
  have hdm : ∀ q, ContMDiff (𝓡 2) (𝓡 2) ∞ (D.disc q) := fun q =>
    (D.isLocalDiffeomorph_disc q).contMDiff
  -- the change of parameters
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := hd.localInverse ∘ D.disc (f p)
  let W : Set (EuclideanSpace ℝ (Fin 2)) := D.disc (f p) ⁻¹' hd.localInverse.source
  have hW : IsOpen W := hd.localInverse_open_source.preimage (hdm _).continuous
  have h0W : 0 ∈ W := by
    change D.disc (f p) 0 ∈ hd.localInverse.source
    rw [h0]
    exact hd.localInverse_mem_source
  have hTW : ContDiffOn ℝ ∞ T W :=
    (hd.localInverse_contMDiffOn.comp (hdm _).contMDiffOn fun v hv => hv).contDiffOn
  have hT0 : T 0 = 0 := by
    change hd.localInverse (D.disc (f p) 0) = 0
    rw [h0]
    exact hd.localInverse_left_inv hd.localInverse_mem_target
  have hTf : ∀ᶠ v in 𝓝 0, F (D.disc p (T v)) = D.disc (f p) v := by
    filter_upwards [hW.mem_nhds h0W] with v hv
    exact hd.localInverse_right_inv hv
  -- it keeps the orientation
  have hFm : ∀ x, MDifferentiableAt (𝓡 2) (𝓡 2) F x := F.contMDiff.mdifferentiable (by simp)
  have hdet : 0 < (fderiv ℝ T 0).det :=
    Manifold.Orientation.det_fderiv_pos_of_preservesAt_comp D.orient (o := S.orientation)
      (Ψ' := fun v => F (D.disc p v)) (D.preserves_disc (f p) 0)
      ((hf.1.1.2.2 _).comp (D.preserves_disc p _) (hFm _) ((hdm p).mdifferentiable (by simp) _))
      ((hFm _).comp _ ((hdm p).mdifferentiable (by simp) _))
      ((hTW.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)) hTf
  obtain ⟨Θ, hΘ, hΘ0, hΘT⟩ := exists_supportedFamily_germ hW h0W hTW hT0 hdet one_pos
  refine ⟨Θ, hΘ, hΘ0, ?_⟩
  filter_upwards [hΘT, hTf] with v h1 h2
  rw [h1]
  exact h2

/-- **Adapted representatives.**  Every mapping class has a representative which permutes the discs
of radius `2` round the marked points by the identity of the planes. -/
theorem exists_isAdapted (hM : M.Finite) (φ : Surface.Mod S.orientation M) :
    ∃ f : Surface.diffeoGroup S.orientation M,
      (QuotientGroup.mk f : Surface.Mod S.orientation M) = φ ∧ D.IsAdapted f.1 := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  have hfM : ∀ p ∈ M, f.1 p ∈ M := fun p hp => f.2.2.le (mem_image_of_mem _ hp)
  have hex : ∀ p : S.carrier, ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      p ∈ M → IsSupportedFamily (ball 0 1) Θ ∧ (∀ t, Θ t 0 = 0) ∧
        ∀ᶠ v in 𝓝 0, f.1 (D.disc p (Θ 1 v)) = D.disc (f.1 p) v := fun p => by
    by_cases hp : p ∈ M
    · obtain ⟨Θ, h⟩ := D.exists_germ f.2 hp
      exact ⟨Θ, fun _ => h⟩
    · exact ⟨fun _ v => v, fun h => absurd h hp⟩
  choose Θ hΘ using hex
  obtain ⟨P, hP, hPs, hP0, hPd⟩ := D.exists_planeFamily hM (fun p hp => (hΘ p hp).1)
    fun p hp => (hΘ p hp).2.1
  -- the discs in which the straightened map is the identity of the planes
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_all_finite hM).2 fun p hp => (hΘ p hp).2.2)
  let s : ℝ := min 1 (ε / 4)
  have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  obtain ⟨Z, hZ, hZr, hZs⟩ := FurtherProofs.BorderedGlue.exists_supportedFamily_scale
    (E := EuclideanSpace ℝ (Fin 2)) hs (zero_le_two (α := ℝ)) (by norm_num : (2 : ℝ) < 3)
  obtain ⟨Q, hQ, hQs, hQ0, hQd⟩ := D.exists_planeFamily hM (fun p _ => hZ) fun p _ t => by
    obtain ⟨c, -, h⟩ := hZr t 0
    rw [h, smul_zero]
  let P' : Surface.diffeoGroup S.orientation M := ⟨P 1, hP 1⟩
  let Q' : Surface.diffeoGroup S.orientation M := ⟨Q 1, hQ 1⟩
  have hP1 : (P' : Surface.diffeoGroup S.orientation M ⧸
      Surface.smoothIsotopicToOne S.orientation M) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Surface.SmoothIsotopicThrough.symm ⟨P, hP, hPs, hP0, rfl⟩)
  have hQ1 : (Q' : Surface.diffeoGroup S.orientation M ⧸
      Surface.smoothIsotopicToOne S.orientation M) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Surface.SmoothIsotopicThrough.symm ⟨Q, hQ, hQs, hQ0, rfl⟩)
  let h := Q'⁻¹ * (f * P') * Q'
  have key : ∀ p ∈ M, ∀ v, ‖v‖ ≤ 2 → h.1 (D.disc p v) = D.disc (f.1 p) v := fun p hp v hv => by
    change (Q 1).symm (f.1 (P 1 (Q 1 (D.disc p v)))) = _
    rw [Homeomorph.symm_apply_eq, hQd p hp, hQd _ (hfM p hp), hPd p hp, hZs v hv]
    refine hεf _ ?_ p hp
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
    have h1 : s ≤ ε / 4 := min_le_right _ _
    nlinarith [norm_nonneg v, hs.1]
  refine ⟨h, ?_, h.1.injective, h.2.2, fun p hp v hv => ?_⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      hP1, hQ1, inv_one, one_mul, mul_one, mul_one]
  · have h1 := key p hp 0 (by simp)
    rw [D.disc_zero hp, D.disc_zero (hfM p hp)] at h1
    rw [key p hp v hv, h1]

end FurtherNotions.ColouredCylinder.PlaneSystem
