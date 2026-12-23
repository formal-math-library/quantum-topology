/-
Extending diffeomorphisms of the unit ball of three-space to the 4-sphere.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Toroidal
import Canon.Lemmas.Trisection.SphereTrisection

/-!
# The 4-sphere over the 3-ball

A point of the 4-sphere of `ℂ × ℂ × ℝ` is a pair `(z, x)` with `x = (u, h)`.  A diffeomorphism of
open parts of the space of `x` that is the identity where `1/2 < |x|²` extends by scaling `z`.

* `HandleCalculus.Stabilising.sliceExtension`: the extension, a partial diffeomorphism.
-/

open Set Metric Filter
open scoped Real ContDiff Manifold Topology
open Trisection.SphereTrisection (S4 norm_eq_one mk_mem_sphere)

noncomputable section

namespace HandleCalculus.Stabilising

/-- The five-dimensional space. -/
abbrev E5 : Type := EuclideanSpace ℝ (Fin 5)

/-- The first complex coordinate. -/
def zCoord (v : E5) : ℂ := ⟨v 0, v 1⟩

/-- The last three coordinates. -/
def spaceCoord (v : E5) : ℂ × ℝ := (⟨v 2, v 3⟩, v 4)

/-- The vector with the two parts given. -/
def assemble (z : ℂ) (x : ℂ × ℝ) : E5 := !₂[z.re, z.im, x.1.re, x.1.im, x.2]

theorem zCoord_assemble (z : ℂ) (x : ℂ × ℝ) : zCoord (assemble z x) = z := by
  simp [zCoord, assemble]

theorem spaceCoord_assemble (z : ℂ) (x : ℂ × ℝ) : spaceCoord (assemble z x) = x := by
  simp [spaceCoord, assemble]

theorem assemble_eta (v : E5) : assemble (zCoord v) (spaceCoord v) = v := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [zCoord, spaceCoord, assemble]

theorem norm_assemble_sq (z : ℂ) (x : ℂ × ℝ) :
    ‖assemble z x‖ ^ 2 = ‖z‖ ^ 2 + heightSq x := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, heightSq, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [assemble]
  ring

theorem norm_zCoord_sq (p : S4) :
    ‖zCoord (p : E5)‖ ^ 2 = 1 - heightSq (spaceCoord (p : E5)) := by
  have h := norm_assemble_sq (zCoord (p : E5)) (spaceCoord (p : E5))
  rw [assemble_eta, norm_eq_of_mem_sphere p, one_pow] at h
  linarith

theorem heightSq_spaceCoord_le_one (p : S4) : heightSq (spaceCoord (p : E5)) ≤ 1 := by
  nlinarith [norm_zCoord_sq p, sq_nonneg ‖zCoord (p : E5)‖]

theorem contDiff_zCoord : ContDiff ℝ ∞ zCoord := by
  have e : zCoord = fun v : E5 => (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
    funext v; refine Complex.ext ?_ ?_ <;> simp [zCoord]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (by fun_prop)).add
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const)

theorem contDiff_spaceCoord : ContDiff ℝ ∞ spaceCoord := by
  have e : spaceCoord = fun v : E5 => ((v 2 : ℂ) + (v 3 : ℂ) * Complex.I, v 4) := by
    funext v; refine Prod.ext ?_ rfl; refine Complex.ext ?_ ?_ <;> simp [spaceCoord]
  rw [e]
  exact ((Complex.ofRealCLM.contDiff.comp (by fun_prop)).add
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const)).prodMk (by fun_prop)

theorem contDiff_assemble : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℝ => assemble q.1 q.2 := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  · exact Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  · exact contDiff_snd.comp contDiff_snd

/-- A map of space followed by the scaling of `z` that keeps the unit sphere. -/
def sliceVal (F : ℂ × ℝ → ℂ × ℝ) (v : E5) : E5 :=
  if heightSq (spaceCoord v) < 1 then
    assemble (√((1 - heightSq (F (spaceCoord v))) / (1 - heightSq (spaceCoord v))) • zCoord v)
      (F (spaceCoord v))
  else v

/-- The map of the 4-sphere over a map of space. -/
def sliceMap (F : ℂ × ℝ → ℂ × ℝ) (p : S4) : S4 :=
  Schoenflies.sphereRetraction 4 (sliceVal F p)

/-- A partial diffeomorphism of space is the identity off the ball of radius `1/√2`. -/
def IsFixedOutside (F : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞) : Prop :=
  (∀ x ∈ F.source, 1 / 2 < heightSq x → F x = x) ∧
    ∀ x ∈ F.target, 1 / 2 < heightSq x → F.symm x = x

variable {F : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞}

theorem IsFixedOutside.symm (hF : IsFixedOutside F) : IsFixedOutside F.symm := ⟨hF.2, hF.1⟩

theorem IsFixedOutside.heightSq_lt (hF : IsFixedOutside F) {x : ℂ × ℝ} (hx : x ∈ F.source)
    (h : heightSq x < 1) : heightSq (F x) < 1 := by
  by_contra! h'
  have he := hF.2 (F x) (F.map_source hx) (by linarith)
  have hl : F.symm (F x) = x := F.left_inv hx
  rw [hl] at he
  rw [← he] at h'
  linarith

theorem IsFixedOutside.sliceVal_eq_self (hF : IsFixedOutside F) {v : E5}
    (hx : spaceCoord v ∈ F.source) (h : 1 / 2 < heightSq (spaceCoord v)) : sliceVal F v = v := by
  unfold sliceVal
  split_ifs with h1
  · rw [hF.1 _ hx h, div_self (by linarith), Real.sqrt_one, one_smul, assemble_eta]
  · rfl

theorem IsFixedOutside.norm_sliceVal (hF : IsFixedOutside F) {p : S4}
    (hx : spaceCoord (p : E5) ∈ F.source) : ‖sliceVal F p‖ = 1 := by
  by_cases h : 1 / 2 < heightSq (spaceCoord (p : E5))
  · rw [hF.sliceVal_eq_self hx h, norm_eq_of_mem_sphere p]
  · have h1 : heightSq (spaceCoord (p : E5)) < 1 := by linarith
    have h2 := hF.heightSq_lt hx h1
    rw [sliceVal, if_pos h1, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_assemble_sq,
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), norm_zCoord_sq,
      div_mul_cancel₀ _ (by linarith)]
    ring

theorem IsFixedOutside.coe_sliceMap (hF : IsFixedOutside F) {p : S4}
    (hx : spaceCoord (p : E5) ∈ F.source) : (sliceMap F p : E5) = sliceVal F p := by
  have hn := hF.norm_sliceVal hx
  have h0 : sliceVal F p ≠ 0 := fun h => by simp [h] at hn
  rw [sliceMap, Schoenflies.coe_sphereRetraction h0, hn, inv_one, one_smul]

theorem IsFixedOutside.spaceCoord_sliceMap (hF : IsFixedOutside F) {p : S4}
    (hx : spaceCoord (p : E5) ∈ F.source) :
    spaceCoord (sliceMap F p : E5) = F (spaceCoord (p : E5)) := by
  rw [hF.coe_sliceMap hx, sliceVal]
  split_ifs with h
  · rw [spaceCoord_assemble]
  · rw [hF.1 _ hx (by linarith)]

theorem IsFixedOutside.sliceMap_sliceMap (hF : IsFixedOutside F) {p : S4}
    (hx : spaceCoord (p : E5) ∈ F.source) : sliceMap F.symm (sliceMap F p) = p := by
  have hs := hF.spaceCoord_sliceMap hx
  have hy : spaceCoord (sliceMap F p : E5) ∈ F.symm.source := hs ▸ F.map_source hx
  refine Subtype.ext ?_
  rw [hF.symm.coe_sliceMap hy, hF.coe_sliceMap hx]
  by_cases h : 1 / 2 < heightSq (spaceCoord (p : E5))
  · rw [hF.sliceVal_eq_self hx h]
    exact hF.symm.sliceVal_eq_self (by rw [← hF.1 _ hx h]; exact F.map_source hx) h
  · have h1 : heightSq (spaceCoord (p : E5)) < 1 := by linarith
    have h2 := hF.heightSq_lt hx h1
    have hl : F.symm (F (spaceCoord (p : E5))) = spaceCoord (p : E5) := F.left_inv hx
    conv_lhs => rw [sliceVal, sliceVal, if_pos h1, spaceCoord_assemble, zCoord_assemble, if_pos h2]
    rw [hl, smul_smul, ← Real.sqrt_mul (div_nonneg (by linarith) (by linarith)),
      div_mul_div_cancel₀ (by linarith), div_self (by linarith), Real.sqrt_one, one_smul,
      assemble_eta]

theorem IsFixedOutside.contDiffAt_sliceVal (hF : IsFixedOutside F) {v : E5}
    (hx : spaceCoord v ∈ F.source) : ContDiffAt ℝ ∞ (sliceVal F) v := by
  by_cases h : 1 / 2 < heightSq (spaceCoord v)
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ w in 𝓝 v, spaceCoord w ∈ F.source :=
      (contDiff_spaceCoord.continuous.continuousAt).preimage_mem_nhds (F.open_source.mem_nhds hx)
    have h2 : ∀ᶠ w in 𝓝 v, 1 / 2 < heightSq (spaceCoord w) :=
      ((contDiff_heightSq.comp contDiff_spaceCoord).continuous.continuousAt).preimage_mem_nhds
        (Ioi_mem_nhds h)
    filter_upwards [h1, h2] with w hw hw' using hF.sliceVal_eq_self hw hw'
  · have h1 : heightSq (spaceCoord v) < 1 := by linarith
    have h2 := hF.heightSq_lt hx h1
    have hev : sliceVal F =ᶠ[𝓝 v] fun w => assemble
        (√((1 - heightSq (F (spaceCoord w))) / (1 - heightSq (spaceCoord w))) • zCoord w)
        (F (spaceCoord w)) := by
      have : ∀ᶠ w in 𝓝 v, heightSq (spaceCoord w) < 1 :=
        ((contDiff_heightSq.comp contDiff_spaceCoord).continuous.continuousAt).preimage_mem_nhds
          (Iio_mem_nhds h1)
      filter_upwards [this] with w hw
      rw [sliceVal, if_pos hw]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hF' : ContDiffAt ℝ ∞ (fun w => F (spaceCoord w)) v :=
      (contMDiffAt_iff_contDiffAt.1 (F.contMDiffOn.contMDiffAt (F.open_source.mem_nhds hx))).comp
        v contDiff_spaceCoord.contDiffAt
    refine contDiff_assemble.contDiffAt.comp v (ContDiffAt.prodMk ?_ hF')
    refine ContDiffAt.smul (ContDiffAt.sqrt ?_ ?_) contDiff_zCoord.contDiffAt
    · exact (contDiffAt_const.sub (contDiff_heightSq.contDiffAt.comp v hF')).div
        (contDiffAt_const.sub (contDiff_heightSq.comp contDiff_spaceCoord).contDiffAt)
        (by linarith)
    · exact (div_pos (by linarith) (by linarith)).ne'

theorem IsFixedOutside.contMDiffAt_sliceMap (hF : IsFixedOutside F) {p : S4}
    (hx : spaceCoord (p : E5) ∈ F.source) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (sliceMap F) p := by
  have hn := hF.norm_sliceVal hx
  have h0 : sliceVal F p ≠ 0 := fun h => by simp [h] at hn
  exact (Manifold.contMDiffAt_sphereRetraction h0).comp p
    ((hF.contDiffAt_sliceVal hx).contMDiffAt.comp p (contMDiff_coe_sphere p))

/-- The extension to the 4-sphere of a diffeomorphism fixed outside. -/
def sliceExtension (F : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞)
    (hF : IsFixedOutside F) : PartialDiffeomorph (𝓡 4) (𝓡 4) S4 S4 ∞ where
  toFun := sliceMap F
  invFun := sliceMap F.symm
  source := {p | spaceCoord (p : E5) ∈ F.source}
  target := {p | spaceCoord (p : E5) ∈ F.target}
  map_source' p hp := by
    rw [mem_ofPred_eq, hF.spaceCoord_sliceMap hp]
    exact F.map_source hp
  map_target' p hp := by
    rw [mem_ofPred_eq, hF.symm.spaceCoord_sliceMap hp]
    exact F.map_target hp
  left_inv' _ hp := hF.sliceMap_sliceMap hp
  right_inv' _ hp := hF.symm.sliceMap_sliceMap hp
  open_source := F.open_source.preimage
    (contDiff_spaceCoord.continuous.comp continuous_subtype_val)
  open_target := F.open_target.preimage
    (contDiff_spaceCoord.continuous.comp continuous_subtype_val)
  contMDiffOn_toFun _ hp := (hF.contMDiffAt_sliceMap hp).contMDiffWithinAt
  contMDiffOn_invFun _ hp := (hF.symm.contMDiffAt_sliceMap hp).contMDiffWithinAt

end HandleCalculus.Stabilising

end
