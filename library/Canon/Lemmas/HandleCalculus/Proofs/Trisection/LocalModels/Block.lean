/-
Model walls which are trisections of genus one on the sphere give stabilisations in charts.
-/
import Canon.Lemmas.HandleCalculus.Corner.FunctionTube
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.Replace
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.ImageTrisection
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.SphereWalls

/-!
# Blocks from model walls

Let the walls on the four-sphere extended from model walls be a trisection of genus one, with a
function `D`, and the same for the reflection of `D` in the first coordinate.  A chart in which the
pieces are those of the linear walls of the same slope becomes, with the pieces of the model walls
in their place, a stabilisation, whatever the orientation of the chart.

## Main definitions and results

* `HandleCalculus.Trisect.sectorTurn`: the sectors as linear walls of slope `1 / √3`.
* `HandleCalculus.Trisect.isRegular_modelWalls_scale`: rescaled model walls stay regular.
* `HandleCalculus.Trisect.isStabilisation_localReplace_modelWalls_of_pair`,
  `HandleCalculus.Trisect.isStabilisation_localReplace_modelWalls`: the stabilisation.
-/

noncomputable section

open Set Filter Metric Topology Trisection.SphereTrisection HandleCalculus.SphereExample
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

/-- The linear isometry which makes the sectors the pieces of linear walls of slope `1 / √3`. -/
def sectorTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let L : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun x => !₂[x 0, x 1, -x 2 / 2 - √3 / 2 * x 3, √3 / 2 * x 2 - x 3 / 2]
      invFun := fun x => !₂[x 0, x 1, -x 2 / 2 + √3 / 2 * x 3, -(√3 / 2) * x 2 - x 3 / 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        ext i; fin_cases i <;> simp
        · linear_combination (x 2 / 4) * hs
        · linear_combination (x 3 / 4) * hs
      right_inv := fun x => by
        have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        ext i; fin_cases i <;> simp
        · linear_combination (x 2 / 4) * hs
        · linear_combination (x 3 / 4) * hs }
  { L with
    norm_map' := fun x => by
      have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp [L, Fin.sum_univ_four]
      linear_combination ((x 2 ^ 2 + x 3 ^ 2) / 4) * hs }

theorem sectorTurn_apply (x : EuclideanSpace ℝ (Fin 4)) :
    sectorTurn x = !₂[x 0, x 1, -x 2 / 2 - √3 / 2 * x 3, √3 / 2 * x 2 - x 3 / 2] := rfl

/-- The linear walls of slope `1 / √3` are the sectors. -/
theorem sectorTurn_preimage (c : Fin 3) :
    sectorTurn ⁻¹' (modelWalls (√3)⁻¹ fun _ => 0).piece c = sectorBlock c := by
  ext x
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (0 : ℝ) < √3 := by positivity
  obtain ⟨s0, s1, s2⟩ := sectorForm_eq !₂[x 2, x 3]
  have hl : (modelWalls (√3)⁻¹ fun _ => 0).left (sectorTurn x) = pairEquiv !₂[x 2, x 3] 0 := by
    simp [modelWalls, pairWalls, sectorTurn_apply, pairEquiv_apply]
    field_simp
    linear_combination (-(x 3)) * hs
  have hr : (modelWalls (√3)⁻¹ fun _ => 0).right (sectorTurn x) = pairEquiv !₂[x 2, x 3] 1 := by
    simp [modelWalls, pairWalls, sectorTurn_apply, pairEquiv_apply]
    field_simp
    linear_combination (-(x 3)) * hs
  have ht := pairWalls_top_eq (b := (√3)⁻¹)
    (F := fun y : EuclideanSpace ℝ (Fin 4) => y 2 + (fun _ => (0 : ℝ)) y) (H := fun y => y 3)
    (sectorTurn x)
  change (modelWalls (√3)⁻¹ fun _ => 0).top (sectorTurn x) =
    (modelWalls (√3)⁻¹ fun _ => 0).left _ - (modelWalls (√3)⁻¹ fun _ => 0).right _ at ht
  rw [hl, hr] at ht
  show sectorTurn x ∈ (modelWalls (√3)⁻¹ fun _ => 0).piece c ↔ !₂[x 2, x 3] ∈ Trisection.sector c
  rw [mem_sector_iff]
  fin_cases c
  · simp [s0, WallTriple.piece, hl, hr]
  · simp [s1, WallTriple.piece, hr, ht]
  · simp [s2, WallTriple.piece, hl, ht, and_comm]

theorem sectorTurn_reflect (x : EuclideanSpace ℝ (Fin 4)) :
    sectorTurn (reflect x) = reflect (sectorTurn x) := by
  ext i
  fin_cases i <;> simp [sectorTurn_apply, reflect_apply]

/-- The rescaling of the first three and of the last coordinate. -/
def rescale (k l : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[k * x 0, k * x 1, k * x 2, l * x 3]

theorem contDiff_rescale (k l : ℝ) : ContDiff ℝ ∞ (rescale k l) :=
  contDiff_piLp' 2 fun i => by fin_cases i <;> simp [rescale] <;> fun_prop

theorem rescale_rescale_inv {k l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (x : EuclideanSpace ℝ (Fin 4)) :
    rescale k l (rescale k⁻¹ l⁻¹ x) = x ∧ rescale k⁻¹ l⁻¹ (rescale k l x) = x := by
  constructor <;> ext i <;> fin_cases i <;> simp [rescale, hk, hl]

/-- The rescaling as a diffeomorphism. -/
def rescaleDiffeo {k l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0) :
    EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) where
  toFun := rescale k l
  invFun := rescale k⁻¹ l⁻¹
  left_inv x := (rescale_rescale_inv hk hl x).2
  right_inv x := (rescale_rescale_inv hk hl x).1
  contMDiff_toFun := (contDiff_rescale k l).contMDiff
  contMDiff_invFun := (contDiff_rescale _ _).contMDiff

/-- The rescaled walls in the rescaled coordinates. -/
theorem modelWalls_rescale {k r : ℝ} (hk : 0 < k) (b : ℝ) (D : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    let W := modelWalls (b * r) fun x => D (rescale k (k * r) x) / k
    W.left x = k⁻¹ * (modelWalls b D).left (rescale k (k * r) x) ∧
      W.right x = k⁻¹ * (modelWalls b D).right (rescale k (k * r) x) ∧
      W.top x = k⁻¹ * (modelWalls b D).top (rescale k (k * r) x) := by
  simp only [modelWalls, pairWalls, rescale]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> field_simp

/-- Rescaled regular model walls are regular. -/
theorem isRegular_modelWalls_scale {b : ℝ} {D : EuclideanSpace ℝ (Fin 4) → ℝ} {k r : ℝ}
    (hk : 0 < k) (hr : 0 < r) (hD : ContDiff ℝ ∞ D) (h : (modelWalls b D).IsRegular) :
    (modelWalls (b * r) fun x => D (rescale k (k * r) x) / k).IsRegular := by
  set W := modelWalls (b * r) fun x => D (rescale k (k * r) x) / k
  have hkr : k * r ≠ 0 := (mul_pos hk hr).ne'
  obtain ⟨h₁, h₂, h₃⟩ := contMDiff_pairWalls (b := b * r)
    (((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.add
      ((hD.comp (contDiff_rescale k (k * r))).div_const k)).contMDiff)
    (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contMDiff
  refine WallTriple.isRegular_of_forall_exists_chart h₁ h₂ h₃ fun p =>
    ⟨rescale k⁻¹ (k * r)⁻¹, rescale k (k * r) p, _, fun _ => k⁻¹,
      (rescaleDiffeo hk.ne' hkr).symm.isLocalDiffeomorph _,
      (rescale_rescale_inv hk.ne' hkr p).2, h, inv_pos.2 hk, contDiffAt_const,
      Eventually.of_forall fun z => ?_⟩
  obtain ⟨a, b', c⟩ := modelWalls_rescale (r := r) hk b D (rescale k⁻¹ (k * r)⁻¹ z)
  rw [(rescale_rescale_inv hk.ne' hkr z).1] at a b' c
  exact ⟨a, b', c⟩

theorem reflect_reflect (x : EuclideanSpace ℝ (Fin 4)) : reflect (reflect x) = x :=
  Submodule.reflection_reflection _ x

/-- The reflection carries model walls to those of the reflected defect. -/
theorem modelWalls_reflect (b : ℝ) (D : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (modelWalls b (D ∘ reflect)).left x = (modelWalls b D).left (reflect x) ∧
      (modelWalls b (D ∘ reflect)).right x = (modelWalls b D).right (reflect x) ∧
      (modelWalls b (D ∘ reflect)).top x = (modelWalls b D).top (reflect x) := by
  simp [modelWalls, pairWalls]
  simp [reflect_apply]

theorem modelWalls_reflect_mem_iff (b : ℝ) (D : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (c : Fin 3) :
    reflect x ∈ (modelWalls b (D ∘ reflect)).piece c ↔ x ∈ (modelWalls b D).piece c := by
  obtain ⟨h₁, h₂, h₃⟩ := modelWalls_reflect b D (reflect x)
  rw [reflect_reflect] at h₁ h₂ h₃
  fin_cases c <;> simp [WallTriple.piece, h₁, h₂, h₃]

/-- Reflected regular model walls are regular. -/
theorem isRegular_modelWalls_reflect {b : ℝ} {D : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hD : ContDiff ℝ ∞ D) (h : (modelWalls b D).IsRegular) :
    (modelWalls b (D ∘ reflect)).IsRegular := by
  obtain ⟨h₁, h₂, h₃⟩ := contMDiff_pairWalls (b := b)
    (((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.add
      (hD.comp reflect.contDiff)).contMDiff)
    (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contMDiff
  refine WallTriple.isRegular_of_forall_exists_chart h₁ h₂ h₃ fun p =>
    ⟨reflect, reflect p, _, fun _ => 1,
      reflect.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _, reflect_reflect p, h,
      one_pos, contDiffAt_const, Eventually.of_forall fun z => ?_⟩
  obtain ⟨a, b', c⟩ := modelWalls_reflect b D (reflect z)
  rw [reflect_reflect] at a b' c
  simpa only [one_mul] using ⟨a, b', c⟩

/-- Rescaling contracts a bounded support. -/
theorem eq_zero_of_rescale {D : EuclideanSpace ℝ (Fin 4) → ℝ} {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → D x = 0) {k l m : ℝ} (hm : 0 < m) (hk : m ≤ k) (hl : m ≤ l)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : R / m < ‖x‖) : D (rescale k l x) = 0 := by
  refine hR _ (lt_of_lt_of_le (by rwa [div_lt_iff₀ hm, mul_comm] at hx) ?_)
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hk2 : m ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hm.le hk 2
  have hl2 : m ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hm.le hl 2
  simp [Fin.sum_univ_four, rescale, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right hk2 (sq_nonneg (x 0)),
    mul_le_mul_of_nonneg_right hk2 (sq_nonneg (x 1)),
    mul_le_mul_of_nonneg_right hk2 (sq_nonneg (x 2)),
    mul_le_mul_of_nonneg_right hl2 (sq_nonneg (x 3))]

/-- Walls of slope `1 / √3` supported near the origin which are a trisection of genus one on the
sphere are a stabilisation block in the coordinates of the sectors. -/
theorem isStabilisationBlock_sectorTurn {D : EuclideanSpace ℝ (Fin 4) → ℝ} {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → D x = 0) (hR0 : 0 ≤ R) (hR2 : R ≤ 1 / 2) {i : Fin 3}
    (hT : IsTrisection 1 (Pi.single i 1) (sphereWalls (√3)⁻¹ D).piece)
    (hT' : IsTrisection 1 (Pi.single i 1) (sphereWalls (√3)⁻¹ (D ∘ reflect)).piece) :
    IsStabilisationBlock fun c => sectorTurn ⁻¹' (modelWalls (√3)⁻¹ D).piece c := by
  set Θ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun x => softShrink 2 ((2 : ℝ)⁻¹ • x)
  have hΘd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ Θ := fun x => IsLocalDiffeomorphAt.comp _ _
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 4))
      (Units.mk0 (2 : ℝ)⁻¹ (by norm_num))).toDiffeomorph.isLocalDiffeomorph x)
    (isLocalDiffeomorph_softShrink two_pos _)
  have hΘi : Function.Injective Θ := fun x y h =>
    smul_right_injective _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) (softShrink_injective two_pos h)
  have hΘn : ∀ x, ‖Θ x‖ < 2 := fun x => norm_softShrink_lt two_pos _
  have hΘid : ∀ x, ‖x‖ ≤ 1 → Θ x = x := fun x hx => by
    have hsmall : ‖(2 : ℝ)⁻¹ • x‖ ≤ 1 / 2 := by
      rw [norm_smul, norm_inv, Real.norm_ofNat]; linarith
    simp [Θ, softShrink, softFactor_eq 2 hsmall, smul_smul]
  have hΘblock : ∀ x c, Θ x ∈ sectorBlock c ↔ x ∈ sectorBlock c := fun x c => by
    simp only [Θ, softShrink, smul_smul]
    exact smul_mem_sectorBlock_iff (mul_pos (softFactor_pos two_pos _) (by norm_num))
  -- the chart at the point missed by the first one
  set ψ : EuclideanSpace ℝ (Fin 4) → S4 := fun x => pole (-1) (by norm_num) (sectorTurn (Θ x))
  set K : EuclideanSpace ℝ (Fin 4) → S4 := fun x => pole 1 (one_pow 2) (sectorTurn x)
  have hψd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ψ := fun x => IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ (hΘd x)
      (sectorTurn.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _))
    (isLocalDiffeomorph_pole _ _)
  have hψi : Function.Injective ψ := fun x y h =>
    hΘi (sectorTurn.injective (injective_pole _ h))
  have hψe : IsOpenEmbedding ψ :=
    hψd.isLocalHomeomorph.isOpenEmbedding_of_injective hψi
  have hψT : ∀ E : EuclideanSpace ℝ (Fin 4) → ℝ, (∀ x, R < ‖x‖ → E x = 0) →
      IsTrisectionChart (sphereWalls (√3)⁻¹ E).piece ψ := fun E hE => by
    refine ⟨hψe, hψd, fun c => ?_⟩
    ext x
    rw [← hΘblock x c, ← sectorTurn_preimage c]
    set y := sectorTurn (Θ x) with hy
    have hn : ‖y‖ < 2 := by rw [hy, LinearIsometryEquiv.norm_map]; exact hΘn x
    have h0 : sphereLift E (pole (-1) (by norm_num) y) = 0 := by
      refine sphereLift_eq_zero hE ?_
      have e : 1 + (pole (-1) (by norm_num) y : EuclideanSpace ℝ (Fin 5)) 0 =
          2 * ‖y‖ ^ 2 / capDen y := by
        have := capDen_pos y
        simp [pole, poleVal, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
        field_simp
        unfold capDen
        ring
      rw [e, capDen_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : ‖y‖ ^ 2 * R ^ 2 < 1 := by
        rw [← mul_pow, sq_lt_one_iff₀ (by positivity)]
        nlinarith [norm_nonneg y]
      nlinarith
    have hc : 0 < 2 / capDen y := div_pos two_pos (capDen_pos y)
    have h3 : (pole (-1) (by norm_num) y : EuclideanSpace ℝ (Fin 5)) 3 = 2 / capDen y * y 2 := by
      simp [pole, poleVal]; ring
    have h4 : (pole (-1) (by norm_num) y : EuclideanSpace ℝ (Fin 5)) 4 = 2 / capDen y * y 3 := by
      simp [pole, poleVal]; ring
    set W := modelWalls (√3)⁻¹ fun _ => 0
    have e₁ : (sphereWalls (√3)⁻¹ E).left (pole (-1) (by norm_num) y) =
        2 / capDen y * W.left y := by
      simp only [W, sphereWalls, modelWalls, pairWalls, h0, h3, h4]; ring
    have e₂ : (sphereWalls (√3)⁻¹ E).right (pole (-1) (by norm_num) y) =
        2 / capDen y * W.right y := by
      simp only [W, sphereWalls, modelWalls, pairWalls, h0, h3, h4]; ring
    have e₃ : (sphereWalls (√3)⁻¹ E).top (pole (-1) (by norm_num) y) =
        2 / capDen y * W.top y := by
      simp only [W, sphereWalls, modelWalls, pairWalls, h4]; ring
    show pole (-1) _ y ∈ (sphereWalls (√3)⁻¹ E).piece c ↔ y ∈ W.piece c
    fin_cases c <;>
      simp [WallTriple.piece, e₁, e₂, e₃, mul_nonneg_iff_of_pos_left hc,
        mul_nonpos_iff_pos_imp_nonpos, hc, hc.le]
  have hKd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ K := fun x => IsLocalDiffeomorphAt.comp _ _
    (sectorTurn.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x)
    (isLocalDiffeomorph_pole _ _)
  have hKi : Function.Injective K := fun x y h => sectorTurn.injective (injective_pole _ h)
  have hψ0 : ψ 0 = pole (-1) (by norm_num) 0 := by
    simp [ψ, hΘid 0 (by simp)]
  have hKr : range K = {ψ 0}ᶜ := by
    rw [hψ0, show K = pole 1 (one_pow 2) ∘ sectorTurn from rfl, range_comp,
      sectorTurn.surjective.range_eq, image_univ, range_pole]
  have hKψ : ∀ z, 1 < ‖z‖ → K z = ψ (inv₄ z) := fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hz)
    simp only [K, ψ]
    rw [hΘid _ (by rw [norm_inv₄, div_le_one (zero_lt_one.trans hz)]; exact hz.le),
      pole_one_eq_inversion (fun e => hz0 (sectorTurn.injective (by simpa using e)))]
    congr 1
    show inv₄ (sectorTurn z) = _
    rw [inv₄_eq_smul, inv₄_eq_smul, LinearIsometryEquiv.norm_map, map_smul]
  have hKQ : ∀ E c, sectorTurn ⁻¹' (modelWalls (√3)⁻¹ E).piece c =
      K ⁻¹' (sphereWalls (√3)⁻¹ E).piece c := fun E c => by
    rw [← pole_preimage_sphereWalls]; rfl
  obtain ⟨oE, h⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hψd
    (-Manifold.sphereOrientation 4)
  rcases _root_.Orientation.eq_or_eq_neg stdOrientation oE (Fintype.card_fin _) with e | e
  · exact ⟨i, _, ψ, K, hT, hψT D hR, e ▸ h, hKd, hKi, hKr, hKψ, hKQ D⟩
  refine ⟨i, _, ψ ∘ reflect, K ∘ reflect, hT',
    (hψT _ fun x hx => hR _ (by rwa [LinearIsometryEquiv.norm_map])).comp_reflect,
    e ▸ preserves_comp_reflect hψd h, fun x => IsLocalDiffeomorphAt.comp _ _
      (reflect.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x) (hKd _),
    hKi.comp reflect.injective, ?_, fun z hz => ?_, fun c => ?_⟩
  · rw [range_comp, reflect.surjective.range_eq, image_univ, hKr, Function.comp_apply, map_zero]
  · rw [Function.comp_apply, Function.comp_apply, ← inv₄_reflect]
    exact hKψ _ (by rwa [LinearIsometryEquiv.norm_map])
  · rw [preimage_comp, ← hKQ _ c]
    ext x
    simp only [mem_preimage, sectorTurn_reflect]
    exact (modelWalls_reflect_mem_iff _ D _ c).symm

/-- Replacing along a chart composed with a bijection. -/
theorem localReplace_comp {M : Type*} (T : Fin 3 → Set M)
    (φ : EuclideanSpace ℝ (Fin 4) → M) {e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (he : Function.Surjective e) (Q : Fin 3 → Set (EuclideanSpace ℝ (Fin 4))) :
    localReplace T (φ ∘ e) (fun c => e ⁻¹' Q c) = localReplace T φ Q := by
  funext c
  rw [localReplace, localReplace, he.range_comp, image_comp, image_preimage_eq _ he]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M}

/-- **Stabilisations from model walls.**  In a chart in which the pieces are those of linear walls,
putting model walls of the same slope in their place is a stabilisation if they are regular and,
on the sphere, they and their reflections are trisections of genus one. -/
theorem isStabilisation_localReplace_modelWalls_of_pair {b : ℝ} (hb : 0 < b)
    {D : EuclideanSpace ℝ (Fin 4) → ℝ} (hD : ContDiff ℝ ∞ D) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → D x = 0) (hreg : (modelWalls b D).IsRegular) {i : Fin 3}
    (hT0 : IsTrisection 1 (Pi.single i 1) (sphereWalls b D).piece)
    (hT1 : IsTrisection 1 (Pi.single i 1) (sphereWalls b (D ∘ reflect)).piece) {T : Fin 3 → Set M}
    {φ : EuclideanSpace ℝ (Fin 4) → M} (hφe : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ)
    (hφT : ∀ c, φ ⁻¹' T c = (modelWalls b fun _ => 0).piece c) :
    IsStabilisation o T (localReplace T φ fun c => (modelWalls b D).piece c) := by
  set a : ℝ := (√3)⁻¹
  have ha : 0 < a := inv_pos.2 (by positivity)
  set s : ℝ := a / b
  have hs : 0 < s := div_pos ha hb
  have hba : b * s = a := mul_div_cancel₀ _ hb.ne'
  set R₁ := max R 0
  set k : ℝ := (2 * R₁ + 1) / min 1 s with hkdef
  have hm : 0 < min 1 s := lt_min one_pos hs
  have hk : 0 < k := div_pos (by positivity) hm
  have hkm : 2 * R₁ + 1 = k * min 1 s := (div_mul_cancel₀ _ hm.ne').symm
  -- the family of rescalings
  set τ := Real.smoothTransition
  set κ : ℝ → ℝ := fun u => 1 + τ u * (k - 1)
  set ρ : ℝ → ℝ := fun u => 1 + τ u * (s - 1)
  have hτ : ∀ u, 0 ≤ τ u ∧ τ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hκ : ∀ u, min 1 k ≤ κ u := fun u => by
    simp only [κ]
    nlinarith [(hτ u).1, (hτ u).2, min_le_left 1 k, min_le_right 1 k]
  have hρ : ∀ u, min 1 s ≤ ρ u := fun u => by
    simp only [ρ]
    nlinarith [(hτ u).1, (hτ u).2, min_le_left 1 s, min_le_right 1 s]
  have hκ0 : ∀ u, 0 < κ u := fun u => lt_of_lt_of_le (lt_min one_pos hk) (hκ u)
  have hρ0 : ∀ u, 0 < ρ u := fun u => lt_of_lt_of_le hm (hρ u)
  set m := min 1 k * min 1 s
  have hm0 : 0 < m := mul_pos (lt_min one_pos hk) hm
  have hmκ : ∀ u, m ≤ κ u ∧ m ≤ κ u * ρ u := fun u =>
    ⟨(mul_le_of_le_one_right (lt_min one_pos hk).le (min_le_left _ _)).trans (hκ u),
      mul_le_mul (hκ u) (hρ u) hm.le (hκ0 u).le⟩
  have hκd : ContDiff ℝ ∞ κ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hρd : ContDiff ℝ ∞ ρ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hcarried : ∀ E : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ ∞ E →
      (∀ x, R < ‖x‖ → E x = 0) → (modelWalls b E).IsRegular →
      IsTrisection 1 (Pi.single i 1) (sphereWalls b E).piece →
      IsTrisection 1 (Pi.single i 1)
        (sphereWalls a fun x => E (rescale k (k * s) x) / k).piece := fun E hEd hE hEreg hET => by
    have hDs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
        E (rescale (κ q.1) (κ q.1 * ρ q.1) q.2) / κ q.1 := by
      refine (hEd.comp ?_).div (hκd.comp contDiff_fst) fun q => (hκ0 q.1).ne'
      have hκ' := hκd.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 4)))
      have hl' :=
          (hκd.mul hρd).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 4)))
      have hp : ∀ j : Fin 4, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => q.2 j := fun j =>
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp contDiff_snd
      refine contDiff_piLp' 2 fun j => ?_
      fin_cases j <;> simp [rescale]
      exacts [hκ'.mul (hp 0), hκ'.mul (hp 1), hκ'.mul (hp 2), hl'.mul (hp 3)]
    have hcar := isCarried_sphereWalls (b := fun u => b * ρ u)
      (D := fun u x => E (rescale (κ u) (κ u * ρ u) x) / κ u) (contDiff_const.mul hρd) hDs
      (R := R / m)
      (fun u x hx => by rw [eq_zero_of_rescale hE hm0 (hmκ u).1 (hmκ u).2 hx, zero_div])
      (fun u _ => mul_pos hb (hρ0 u))
      (fun u _ => isRegular_modelWalls_scale (hκ0 u) (hρ0 u) hEd hEreg)
      (Manifold.sphereOrientation 4)
    have h00 : τ 0 = 0 := Real.smoothTransition.zero
    have h11 : τ 1 = 1 := Real.smoothTransition.one
    have hid : ∀ x, rescale 1 1 x = x := fun x => by ext j; fin_cases j <;> simp [rescale]
    simp only [κ, ρ, h00, h11, zero_mul, add_zero, mul_one, one_mul, div_one, hid,
      add_sub_cancel, hba] at hcar
    exact hcar.isTrisection hET
  set D' : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => D (rescale k (k * s) x) / k
  have hD' : ∀ x, R₁ / (2 * R₁ + 1) < ‖x‖ → D' x = 0 := fun x hx => by
    have hle : 2 * R₁ + 1 ≤ k ∧ 2 * R₁ + 1 ≤ k * s := by
      rw [hkm]
      exact ⟨mul_le_of_le_one_right hk.le (min_le_left _ _),
        mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le⟩
    show D _ / k = 0
    rw [eq_zero_of_rescale (fun y hy => hR y (lt_of_le_of_lt (le_max_left R 0) hy))
      (by positivity) hle.1 hle.2 hx, zero_div]
  have hDr : D' ∘ reflect = fun x => (D ∘ reflect) (rescale k (k * s) x) / k := by
    funext x
    have e : rescale k (k * s) (reflect x) = reflect (rescale k (k * s) x) := by
      ext j; fin_cases j <;> simp [rescale, reflect_apply]
      ring
    simp only [D', Function.comp_apply, e]
  have hT1' := hcarried _ (hD.comp reflect.contDiff)
    (fun x hx => hR _ (by rwa [LinearIsometryEquiv.norm_map]))
    (isRegular_modelWalls_reflect hD hreg) hT1
  rw [← hDr] at hT1'
  have hT0' := hcarried D hD hR hreg hT0
  have hblock : ∀ E, E = D' ∨ E = D' ∘ reflect →
      IsStabilisationBlock fun c => sectorTurn ⁻¹' (modelWalls a E).piece c := by
    have hRR : R₁ / (2 * R₁ + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [le_max_right R 0]
    rintro E (rfl | rfl)
    · exact isStabilisationBlock_sectorTurn hD' (by positivity) hRR hT0' hT1'
    · refine isStabilisationBlock_sectorTurn
        (fun x hx => hD' _ (by rwa [LinearIsometryEquiv.norm_map])) (by positivity) hRR hT1' ?_
      rwa [Function.comp_assoc, show (reflect : EuclideanSpace ℝ (Fin 4) → _) ∘ reflect = id from
        funext reflect_reflect, Function.comp_id]
  -- the chart
  set Λ := rescale k (k * s)
  have hks : k * s ≠ 0 := (mul_pos hk hs).ne'
  have hΛ : ∀ (E : EuclideanSpace ℝ (Fin 4) → ℝ) (c : Fin 3),
      Λ ⁻¹' (modelWalls b E).piece c = (modelWalls a fun x => E (Λ x) / k).piece c := fun E c => by
    ext x
    obtain ⟨e₁, e₂, e₃⟩ := modelWalls_rescale (r := s) hk b E x
    rw [hba] at e₁ e₂ e₃
    have hk' : 0 < k⁻¹ := inv_pos.2 hk
    fin_cases c <;>
      simp [WallTriple.piece, Λ, e₁, e₂, e₃, mul_nonneg_iff_of_pos_left hk',
        mul_nonpos_iff_pos_imp_nonpos, hk', hk'.le]
  set e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := Λ ∘ sectorTurn
  have hsurj : Function.Surjective e :=
    (rescaleDiffeo hk.ne' hks).surjective.comp sectorTurn.surjective
  set φ' := φ ∘ e
  have hφ'd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ' := fun x => IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _
      (sectorTurn.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x)
      ((rescaleDiffeo hk.ne' hks).isLocalDiffeomorph _)) (hφd _)
  have hφ' : IsTrisectionChart T φ' := by
    refine ⟨hφe.comp ((rescaleDiffeo hk.ne' hks).toHomeomorph.isOpenEmbedding.comp
      sectorTurn.toHomeomorph.isOpenEmbedding), hφ'd, fun c => ?_⟩
    rw [preimage_comp, hφT, preimage_comp, hΛ, ← sectorTurn_preimage]
    simp [a]
  have hrepl : localReplace T φ (fun c => (modelWalls b D).piece c) =
      localReplace T φ' fun c => sectorTurn ⁻¹' (modelWalls a D').piece c := by
    rw [← localReplace_comp T φ hsurj]
    congr 1
    funext c
    rw [preimage_comp, hΛ]
  rw [hrepl]
  obtain ⟨oE, h⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hφ'd o
  rcases _root_.Orientation.eq_or_eq_neg stdOrientation oE (Fintype.card_fin _) with e' | e'
  · exact (hblock _ (.inl rfl)).isStabilisation hφ' (e' ▸ h)
  have hQ : ∀ c, reflect ⁻¹' (sectorTurn ⁻¹' (modelWalls a D').piece c) =
      sectorTurn ⁻¹' (modelWalls a (D' ∘ reflect)).piece c := fun c => by
    ext x
    simp only [mem_preimage, sectorTurn_reflect]
    rw [← modelWalls_reflect_mem_iff a D' (reflect (sectorTurn x)) c, reflect_reflect]
  rw [← localReplace_comp T φ' reflect.surjective]
  simp only [hQ]
  exact (hblock _ (.inr rfl)).isStabilisation hφ'.comp_reflect
    (e' ▸ preserves_comp_reflect hφ'd h)

/-- Stabilisations from model walls whose defect does not see the reflection. -/
theorem isStabilisation_localReplace_modelWalls {b : ℝ} (hb : 0 < b)
    {D : EuclideanSpace ℝ (Fin 4) → ℝ} (hD : ContDiff ℝ ∞ D) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → D x = 0) (hinv : ∀ x, D (reflect x) = D x)
    (hreg : (modelWalls b D).IsRegular) {i : Fin 3}
    (hT0 : IsTrisection 1 (Pi.single i 1) (sphereWalls b D).piece) {T : Fin 3 → Set M}
    {φ : EuclideanSpace ℝ (Fin 4) → M} (hφe : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ)
    (hφT : ∀ c, φ ⁻¹' T c = (modelWalls b fun _ => 0).piece c) :
    IsStabilisation o T (localReplace T φ fun c => (modelWalls b D).piece c) :=
  isStabilisation_localReplace_modelWalls_of_pair hb hD hR hreg hT0
    (by rwa [show D ∘ reflect = D from funext hinv]) hφe hφd hφT

end HandleCalculus.Trisect

end
