/-
Framed Heegaard diagrams in another chart around the singular point.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.HalfBall
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Shrink

/-!
# Other charts around the singular point

Two charts which straighten a surface near the same point and preserve orientation agree on a small
ball after an isotopy which keeps the surface and fixes the points outside a given ball. So the
chart around the singular point of a framed Heegaard diagram does not matter, up to a homotopy of
the framing.

## Main results

* `exists_isotopy_of_germ`, `exists_isotopy_of_surfaceCharts`: the isotopy.
* `IsLooseElement.exists_chart`: the chart may be replaced by a small ball of another one.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {χ χ' : EuclideanSpace ℝ (Fin 3) → M}

/-- **A germ of a chart** which straightens the surface agrees with a chart of this kind near its
centre after an isotopy which keeps the two sides and fixes the centre and the points off the unit
ball of the chart. -/
theorem exists_isotopy_of_germ (hχ : IsSurfaceChart o h χ) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hU0 : 0 ∈ U) (hs' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ' U)
    (ho' : (Orientation.euclidean 3).PreservesAt o χ' 0)
    (hh' : ∀ v ∈ U, SignType.sign (h (χ' v)) = SignType.sign (v 2)) (h0 : χ' 0 = χ 0) :
    ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧ (∀ p, Ψ 0 p = p) ∧
        (∀ t, Ψ t (χ 0) = χ 0) ∧ (∀ t, ∀ p ∉ χ '' ball 0 1, Ψ t p = p) ∧
        (∀ t p, SignType.sign (h (Ψ t p)) = SignType.sign (h p)) ∧
        ∀ᶠ v in 𝓝 0, χ' v = Ψ 1 (χ v) := by
  obtain ⟨hs, hi, ho, hh⟩ := hχ
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := ho.isLocalDiffeomorph hs
  have hinv := Function.leftInverse_invFun hi
  have hW : IsOpen (U ∩ χ' ⁻¹' range χ) :=
    hs'.continuousOn.isOpen_inter_preimage hU hloc.isOpen_range
  have hW0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U ∩ χ' ⁻¹' range χ := ⟨hU0, 0, h0.symm⟩
  set f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => Function.invFun χ (χ' v)
  have hf : ∀ v ∈ U ∩ χ' ⁻¹' range χ, χ (f v) = χ' v := fun v hv => Function.invFun_eq hv.2
  have hf0 : f 0 = 0 := by
    simp only [f, h0]
    exact hinv 0
  have hfs : ∀ v ∈ U ∩ χ' ⁻¹' range χ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f v := fun v hv =>
    (contMDiffAt_invFun_of_isLocalDiffeomorph hloc hi hv.2).comp v
      (hs'.contMDiffAt (hU.mem_nhds hv.1))
  have hsign : ∀ v ∈ U ∩ χ' ⁻¹' range χ, SignType.sign (f v 2) = SignType.sign (v 2) :=
    fun v hv => by rw [← hh, hf v hv, hh' v hv.1]
  have hdet : 0 < (fderiv ℝ f 0).det := by
    refine Orientation.det_pos_of_preservesAt_euclidean (Orientation.PreservesAt.of_comp_left
      (ho (f 0)) (ho'.congr_of_eventuallyEq ?_) (hs.mdifferentiableAt (by simp))
      ((hfs 0 hW0).mdifferentiableAt (by simp)))
    filter_upwards [hW.mem_nhds hW0] with v hv
    exact (hf v hv).symm
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hℓ : ‖ℓ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact PiLp.norm_apply_le v 2
  obtain ⟨Θ, ⟨hΘ, hΘ0, ⟨Θ', hΘ', hΘΘ'⟩, C, hC, hCO, hfix⟩, hside, hΘz, hΘf⟩ :=
    HandleCalculus.exists_halfFamily_germ (ℓ := ℓ) (e := EuclideanSpace.single 2 1)
      (by simp [ℓ]) (by simpa using hℓ) hW hW0
      (fun v hv => (hfs v hv).contDiffAt.contDiffWithinAt) hf0 (fun v hv => by
        rw [← sign_nonneg_iff, ← sign_nonneg_iff (a := ℓ v)]
        exact iff_of_eq (congrArg _ (hsign v hv))) hdet one_pos
  have hm : ∀ {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ (Function.uncurry Θ) → ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2 := fun hΘ => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΘ.contMDiff
  obtain ⟨Ψ, hΨ, hΨ0, hΨχ, hΨfix⟩ := exists_diffeomorph_family_implant hi hloc hC (hm hΘ) (hm hΘ')
    (fun t v => (hΘΘ' t v).2) (fun t v => (hΘΘ' t v).1) hΘ0 hfix
  refine ⟨Ψ, hΨ, hΨ0, fun t => (hΨχ t 0).trans (congrArg χ (hΘz t)),
    fun t p hp => hΨfix t p fun h => hp (image_mono hCO h), fun t p => ?_, ?_⟩
  · by_cases hp : p ∈ χ '' C
    · obtain ⟨v, -, rfl⟩ := hp
      rw [hΨχ, hh, hh]
      simpa [ℓ] using hside t v
    · rw [hΨfix t p hp]
  · filter_upwards [hΘf, hW.mem_nhds hW0] with v hv hvW
    rw [hΨχ, hv, hf v hvW]

/-- Two charts which straighten the surface near the same point agree near this point after an
isotopy which keeps the two sides and fixes the point and the points off the unit ball of the first
chart. -/
theorem exists_isotopy_of_surfaceCharts (hχ : IsSurfaceChart o h χ) (hχ' : IsSurfaceChart o h χ')
    (h0 : χ' 0 = χ 0) : ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧ (∀ p, Ψ 0 p = p) ∧
        (∀ t, Ψ t (χ 0) = χ 0) ∧ (∀ t, ∀ p ∉ χ '' ball 0 1, Ψ t p = p) ∧
        (∀ t p, SignType.sign (h (Ψ t p)) = SignType.sign (h p)) ∧
        ∀ᶠ v in 𝓝 0, χ' v = Ψ 1 (χ v) :=
  exists_isotopy_of_germ hχ isOpen_univ (mem_univ 0) hχ'.1.contMDiffOn (hχ'.2.2.1 0)
    (fun v _ => hχ'.2.2.2 v) h0

variable {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {g : ℕ}
  {α β : Fin g → Circle → M} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L}
  {z : End (𝟙_ C)}

/-- **The chart around the singular point does not matter.** A homotopic framing is presented by the
same diagram in a small ball of any chart which straightens the surface near this point, with the
same scalar. -/
theorem IsLooseElement.exists_chart (hF : IsLooseElement P o F h α β χ z)
    (hχ' : IsSurfaceChart o h χ') (h0 : χ' 0 = χ 0) :
    ∃ r > (0 : ℝ), r ≤ 1 ∧ ∃ G, FramingHomotopic o F G ∧
      IsLooseElement P o G h α β (fun v => χ' (r • v)) z := by
  obtain ⟨Ψ, hΨ, hΨ0, -, hfix, hside, he⟩ := exists_isotopy_of_surfaceCharts hF.1.chart hχ' h0
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 he
  have hr : 0 < min 1 (R / 2) := lt_min one_pos (half_pos hR)
  obtain ⟨G, hFG, hG⟩ := hF.exists_shrink hr (min_le_left _ _)
  obtain ⟨G', hGG', hG'⟩ := hG.exists_isotopy hΨ hΨ0 (fun i z =>
    ⟨hfix 1 _ fun ⟨v, hv, e⟩ => (hF.1.off v (mem_ball_zero_iff.1 hv).le i z).1 e,
      hfix 1 _ fun ⟨v, hv, e⟩ => (hF.1.off v (mem_ball_zero_iff.1 hv).le i z).2 e⟩) (hside 1)
    (isSurfaceChart_comp_smul hχ' hr) (by
      filter_upwards [isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball one_lt_two)] with v hv
      refine hball _ (mem_ball_zero_iff.2 ?_)
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      have := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hr
      linarith [min_le_right 1 (R / 2)])
  exact ⟨_, hr, min_le_left _ _, G', hFG.trans hGG', hG'⟩

end FurtherProofs.KuperbergFramed
