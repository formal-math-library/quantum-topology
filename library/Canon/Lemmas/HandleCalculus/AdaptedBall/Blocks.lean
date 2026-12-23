/-
Isotopies of four-space which keep the three sector blocks.
-/
import Canon.HandleCalculus.Trisection
import Canon.Lemmas.HandleCalculus.AdaptedBall.Germ
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Isotopies of `ℝ⁴` that keep the sector blocks

The results on `V × ℝ²` for `V = ℝ²`, read in `ℝ⁴` through the splitting into the first two and
the last two coordinates.

## Main results

* `HandleCalculus.IsBlockFamily`: compactly supported isotopies that keep every block.
* `HandleCalculus.exists_blockFamily_germ`: orientation-preserving germs that keep the blocks.
* `HandleCalculus.exists_blockFamily_translate`: small moves of the origin along the plane.
* `HandleCalculus.exists_blockFamily_smul`: squeezing a ball of any radius by any factor.
-/

open Set Function Metric Filter Manifold Module
open scoped Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

/-- `ℝ⁴` as the product of the plane of the first two and that of the last two coordinates. -/
def splitPlane : EuclideanSpace ℝ (Fin 4) ≃L[ℝ]
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (!₂[x 0, x 1], !₂[x 2, x 3])
      invFun := fun p => !₂[p.1 0, p.1 1, p.2 0, p.2 1]
      map_add' := fun x y => Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp)
        (PiLp.ext fun i => by fin_cases i <;> simp)
      map_smul' := fun r x => Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp)
        (PiLp.ext fun i => by fin_cases i <;> simp)
      left_inv := fun x => PiLp.ext fun i => by fin_cases i <;> simp
      right_inv := fun p => Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp)
        (PiLp.ext fun i => by fin_cases i <;> simp) }

theorem mem_sectorBlock_iff {c : Fin 3} {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ sectorBlock c ↔ (splitPlane x).2 ∈ Trisection.sector c := Iff.rfl

theorem smul_mem_sectorBlock_iff {t : ℝ} (ht : 0 < t) {c : Fin 3}
    {x : EuclideanSpace ℝ (Fin 4)} : t • x ∈ sectorBlock c ↔ x ∈ sectorBlock c := by
  rw [mem_sectorBlock_iff, mem_sectorBlock_iff, map_smul, Prod.smul_snd]
  exact Trisection.SphereTrisection.smul_mem_sector ht c _

/-- A point lies in all three blocks exactly when its last two coordinates vanish. -/
theorem forall_mem_sectorBlock_iff {x : EuclideanSpace ℝ (Fin 4)} :
    (∀ c, x ∈ sectorBlock c) ↔ (splitPlane x).2 = 0 := by
  rw [← Trisection.SphereTrisection.mem_sector_inter_iff]
  exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h c => by
    fin_cases c
    exacts [h.1, h.2.1, h.2.2]⟩

theorem zero_mem_sectorBlock (c : Fin 3) : (0 : EuclideanSpace ℝ (Fin 4)) ∈ sectorBlock c :=
  forall_mem_sectorBlock_iff.2 (by simp) c

theorem cornerMap_zero (c : Fin 3) : cornerMap c 0 = 0 := by
  refine PiLp.ext fun i => ?_
  have h : (⟨0, 0⟩ : ℂ) = 0 := rfl
  fin_cases i <;> simp [cornerMap, h]

/-- A compactly supported isotopy of `ℝ⁴` all whose stages keep the three blocks. -/
def IsBlockFamily (O : Set (EuclideanSpace ℝ (Fin 4)))
    (Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsSupportedFamily O Θ ∧ ∀ t c x, Θ t x ∈ sectorBlock c ↔ x ∈ sectorBlock c

/-- A sector family read in `ℝ⁴`. -/
theorem IsSectorFamily.toBlockFamily
    {O : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (h : IsSectorFamily O Θ) :
    IsBlockFamily (splitPlane.symm '' O) fun t x => splitPlane.symm (Θ t (splitPlane x)) := by
  obtain ⟨⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCO, hid⟩, hk⟩ := h
  have hcd : ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ (uncurry Ψ) →
      ContDiff ℝ ∞ (uncurry fun t x => splitPlane.symm (Ψ t (splitPlane x))) := fun Ψ hΨ =>
    splitPlane.symm.contDiff.comp
      (hΨ.comp (contDiff_fst.prodMk (splitPlane.contDiff.comp contDiff_snd)))
  refine ⟨⟨hcd Θ h1, fun x => by simp [h2], ⟨fun t x => splitPlane.symm (Θ' t (splitPlane x)),
      hcd Θ' h3, fun t x => ⟨by simp [(h4 t _).1], by simp [(h4 t _).2]⟩⟩,
    splitPlane.symm '' C, hC.image splitPlane.symm.continuous, image_mono hCO, fun t x hx => ?_⟩,
    fun t c x => ?_⟩
  · simp [hid t (splitPlane x) fun h => hx ⟨_, h, splitPlane.symm_apply_apply x⟩]
  · rw [mem_sectorBlock_iff, mem_sectorBlock_iff, splitPlane.apply_symm_apply]
    exact hk t c _

/-- Conjugating a block family by a dilation gives a block family. -/
theorem IsBlockFamily.dilate {O : Set (EuclideanSpace ℝ (Fin 4))}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (h : IsBlockFamily O Θ)
    {r : ℝ} (hr : 0 < r) : IsBlockFamily univ fun t x => r • Θ t (r⁻¹ • x) := by
  obtain ⟨⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, -, hid⟩, hk⟩ := h
  have hcd : ∀ Ψ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ (uncurry Ψ) → ContDiff ℝ ∞ (uncurry fun t x => r • Ψ t (r⁻¹ • x)) :=
    fun Ψ hΨ => (hΨ.comp (contDiff_fst.prodMk (contDiff_snd.const_smul r⁻¹))).const_smul r
  refine ⟨⟨hcd Θ h1, fun x => by simp only [h2, smul_inv_smul₀ hr.ne'],
    ⟨fun t x => r • Θ' t (r⁻¹ • x), hcd Θ' h3, fun t x => ?_⟩, (fun x => r • x) '' C,
    hC.image (by fun_prop), subset_univ _, fun t x hx => ?_⟩, fun t c x => ?_⟩
  · simp [inv_smul_smul₀ hr.ne', (h4 t _).1, (h4 t _).2, smul_inv_smul₀ hr.ne']
  · simp only [hid t (r⁻¹ • x) fun h => hx ⟨_, h, smul_inv_smul₀ hr.ne' x⟩,
      smul_inv_smul₀ hr.ne']
  · rw [smul_mem_sectorBlock_iff hr, hk, smul_mem_sectorBlock_iff (inv_pos.2 hr)]

/-- **Orientation-preserving germs that keep the blocks** are ends of block families with small
support. -/
theorem exists_blockFamily_germ {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {W : Set (EuclideanSpace ℝ (Fin 4))} (hW : IsOpen W) (hW0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) (h0 : f 0 = 0)
    (hblock : ∀ x ∈ W, ∀ c, f x ∈ sectorBlock c ↔ x ∈ sectorBlock c)
    (hdet : 0 < (fderiv ℝ f 0).det) :
    ∃ Θ, IsBlockFamily univ Θ ∧ Θ 1 =ᶠ[𝓝 0] f := by
  let g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun p => splitPlane (f (splitPlane.symm p))
  have hfd : HasFDerivAt f (fderiv ℝ f 0) (splitPlane.symm 0) := by
    rw [map_zero]
    exact ((hf.contDiffAt (hW.mem_nhds hW0)).differentiableAt (by simp)).hasFDerivAt
  have hgd : 0 < (fderiv ℝ g 0).det := by
    have h : HasFDerivAt g ((splitPlane : EuclideanSpace ℝ (Fin 4) →L[ℝ] _).comp
        ((fderiv ℝ f 0).comp (splitPlane.symm :
          (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] _))) 0 :=
      splitPlane.hasFDerivAt.comp 0 (hfd.comp 0 splitPlane.symm.hasFDerivAt)
    rw [h.fderiv]
    show 0 < LinearMap.det ((splitPlane.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) ∘ₗ
      (fderiv ℝ f 0).toLinearMap ∘ₗ (splitPlane.toLinearEquiv.symm :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _))
    rw [LinearMap.det_conj]
    exact hdet
  obtain ⟨Θ, hΘ, e⟩ := exists_sectorFamily_germ (f := g) (W := splitPlane.symm ⁻¹' W)
    (hW.preimage splitPlane.symm.continuous) (by simpa using hW0)
    (splitPlane.contDiff.comp_contDiffOn
      (hf.comp splitPlane.symm.contDiff.contDiffOn fun p hp => hp))
    (by simp [g, h0]) (fun p hp c => by
      have := hblock _ hp c
      rw [mem_sectorBlock_iff, mem_sectorBlock_iff, splitPlane.apply_symm_apply] at this
      exact this) hgd one_pos
  refine ⟨_, ⟨hΘ.toBlockFamily.1.mono (subset_univ _), hΘ.toBlockFamily.2⟩, ?_⟩
  filter_upwards [(splitPlane.continuous.tendsto' 0 0 (map_zero _)).eventually e] with x hx
  simp [g, hx]

/-- Small moves of the origin along the plane of the first two coordinates. -/
theorem exists_blockFamily_translate : ∃ δ > 0, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ δ →
    ∃ Θ, IsBlockFamily univ Θ ∧ Θ 1 0 = splitPlane.symm (v, 0) := by
  obtain ⟨δ, hδ, h⟩ := exists_sectorFamily_translation (V := EuclideanSpace ℝ (Fin 2)) one_pos
  refine ⟨δ, hδ, fun v hv => ?_⟩
  obtain ⟨Θ, hΘ, e⟩ := h v hv
  exact ⟨_, ⟨hΘ.toBlockFamily.1.mono (subset_univ _), hΘ.toBlockFamily.2⟩, by simp [e]⟩

/-- **Squeezing.**  A ball of any radius is squeezed by any positive factor. -/
theorem exists_blockFamily_smul (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Θ, IsBlockFamily univ Θ ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) a, Θ 1 x = ε • x := by
  obtain ⟨Θ, hΘ, e⟩ := exists_blockFamily_germ
    (f := fun x : EuclideanSpace ℝ (Fin 4) => ε • x) isOpen_univ (mem_univ _)
    (contDiff_id.const_smul ε).contDiffOn (smul_zero ε)
    (fun x _ c => smul_mem_sectorBlock_iff hε) <| by
      have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => ε • x)
          (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) 0 :=
        (hasFDerivAt_id _).const_smul ε
      rw [h.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
      simp [hε]
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 e
  let r : ℝ := (|a| + 1) / ρ
  have hr : 0 < r := by positivity
  refine ⟨_, hΘ.dilate hr, fun x hx => ?_⟩
  show r • Θ 1 (r⁻¹ • x) = ε • x
  rw [hball, smul_comm, smul_inv_smul₀ hr.ne']
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr]
  simp only [r]
  rw [div_mul_cancel₀ _ hρ.ne']
  linarith [mem_closedBall_zero_iff.1 hx, le_abs_self a]

/-- A map of Euclidean space preserving a constant orientation at a point has positive Jacobian. -/
theorem det_pos_of_preservesAt_ofModel
    {oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {x : EuclideanSpace ℝ (Fin 4)}
    (h : (Manifold.Orientation.ofModel (𝓡 4) oE).PreservesAt
      (Manifold.Orientation.ofModel (𝓡 4) oE) f x) :
    0 < (fderiv ℝ f x).det := by
  obtain ⟨B₀, hB, hBo⟩ := h
  let B : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := B₀
  have hB' : (B : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      (fderiv ℝ f x).toLinearMap := by
    ext v : 1
    exact (hB v).trans (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x)) v :)
  show 0 < LinearMap.det (fderiv ℝ f x).toLinearMap
  rw [← hB']
  exact (_root_.Orientation.map_eq_iff_det_pos oE B (Fintype.card_fin _)).1
    ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hBo)

end HandleCalculus
