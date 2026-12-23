/-
Discs of the symplectisation over discs in the cotangent bundle of the sphere.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Ends
import Canon.Lemmas.KnotContact.SphereDisc.Lift
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invariant

/-!
# Discs over a disc

Over every disc in the cotangent bundle of the sphere there is a disc of the symplectisation.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open Complex (I)

noncomputable section

namespace KnotContact

open Compactness

/-- The point of the symplectisation with the height `h` over the line `l`. -/
def heightPoint (l : Phase) (h : ℂ) : Phase :=
  scaleFibre (Real.exp h.re) (reebFlow h.im l)

variable {l : Phase} {h : ℂ}

theorem heightPoint_snd_ne_zero (hl : l ∈ cotangentSphere) (h : ℂ) : (heightPoint l h).2 ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 (by simp [reebFlow, hl.1]))

theorem norm_heightPoint_snd (hl : l ∈ cotangentSphere) (h : ℂ) :
    ‖(heightPoint l h).2‖ = Real.exp h.re := by
  rw [heightPoint, scaleFibre, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, reebFlow, hl.1,
    mul_one]

theorem orientedLine_heightPoint (hl : l ∈ cotangentSphere) (h : ℂ) :
    orientedLine (heightPoint l h) = l := by
  rw [heightPoint, orientedLine_scaleFibre (Real.exp_pos _), orientedLine_reebFlow hl.1,
    orientedLine_eq_self hl]

theorem direction_heightPoint (hl : l ∈ cotangentSphere) (h : ℂ) :
    direction (heightPoint l h) = l.2 :=
  congrArg Prod.snd (orientedLine_heightPoint hl h)

variable {u : ℂ → Phase} {H : ℂ → ℂ} {z : ℂ}

/-- The velocities of the points over a map. -/
theorem heightForm_fderivWithin (hz : z ∈ upperHalf) (hl : u z ∈ cotangentSphere)
    (hu : DifferentiableWithinAt ℝ u upperHalf z) (hH : DifferentiableWithinAt ℝ H upperHalf z)
    {ζ : ℂ} (hζ : fderivWithin ℝ u upperHalf z ζ ∈ lineTangent (u z)) :
    heightForm (heightPoint (u z) (H z))
        (fderivWithin ℝ (fun z => heightPoint (u z) (H z)) upperHalf z ζ) =
      fderivWithin ℝ H upperHalf z ζ + I * ⟪(u z).2, (fderivWithin ℝ u upperHalf z ζ).1⟫ := by
  have h1 : HasFDerivWithinAt (fun z => (H z).im) _ upperHalf z :=
    Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt z hH.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun z => Real.exp (H z).re) _ upperHalf z :=
    (Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt z hH.hasFDerivWithinAt).exp
  have h3 : HasFDerivWithinAt (fun z => heightPoint (u z) (H z)) _ upperHalf z :=
    (hu.hasFDerivWithinAt.fst.add (h1.smul hu.hasFDerivWithinAt.snd)).prodMk
      (h2.smul hu.hasFDerivWithinAt.snd)
  have h4 : ⟪(u z).2, (fderivWithin ℝ u upperHalf z ζ).2⟫ = 0 := hζ.1
  rw [h3.fderivWithin (uniqueDiffOn_upperHalf z hz), heightForm_apply, direction_heightPoint hl,
    norm_heightPoint_snd hl]
  simp [heightPoint, scaleFibre, reebFlow, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h4, hl.1]
  field_simp
  linear_combination Complex.re_add_im (fderivWithin ℝ H upperHalf z ζ)

theorem heightPoint_orientedLine {y : Phase} (hy : ‖y.2‖ = 1) (hh : h.im = level y) :
    heightPoint (orientedLine y) h = scaleFibre (Real.exp h.re) y := by
  have h1 : direction y = y.2 := by rw [direction, hy]; simp
  have h2 : reebFlow (level y) (orientedLine y) = y := by
    show (y.1 - level y • direction y + level y • direction y, direction y) = y
    rw [sub_add_cancel, h1]
  rw [heightPoint, hh, h2]

namespace IsSphereDisc

variable {J : Phase → Phase →L[ℝ] Phase} {B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} {Λ : Set Phase}
  {k : ℕ} {x : Fin k → ℝ} {lift : ℝ → Phase} {b : Option (Fin k) → Phase} {ℓ : Option (Fin k) → ℝ}
  (D : IsSphereDisc Λ (sphereStructure J) x u lift b ℓ) (hΛ : IsConormalFrame B Λ)

include D

theorem isAsymptoticToCylinder (hH : ContDiffOn ℝ ∞ H (puncturedHalf x)) {e : Option (Fin k)}
    (hn : ‖(b e).2‖ = 1) {ρ : ℝ} (hρ : IsExpDecaying (endSign e) fun w =>
      H (endPoint x e w) - ((ℓ e / Real.pi : ℝ) * w + level (b e) * I + ρ)) :
    IsAsymptoticToCylinder (fun z => heightPoint (u z) (H z)) (e.elim 0 x) (endSign e)
      (flowCylinder (b e) (ℓ e)) := by
  have hd := D.decay e
  set c := b e
  obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint D.contDiffOn e
  obtain ⟨R', hR'⟩ := exists_contDiffOn_comp_endPoint hH e
  let G : ℝ × Phase × ℂ → Phase := fun q =>
    ((orientedLine c + q.2.1).1 + (ℓ e / Real.pi * q.1 + level c + q.2.2.im) •
      (orientedLine c + q.2.1).2, Real.exp (ρ + q.2.2.re) • (orientedLine c + q.2.1).2)
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × Phase × ℂ => orientedLine c + q.2.1 :=
      contDiff_const.add contDiff_snd.fst
    exact (h1.fst.add ((((contDiff_const.mul contDiff_fst).add contDiff_const).add
      (Complex.imCLM.contDiff.comp contDiff_snd.snd)).smul h1.snd)).prodMk
        ((Real.contDiff_exp.comp (contDiff_const.add
          (Complex.reCLM.contDiff.comp contDiff_snd.snd))).smul h1.snd)
  have h1 : ContDiffOn ℝ ∞ (fun w => u (endPoint x e w) - orientedLine c)
      {w ∈ endStrip | max R R' ≤ endSign e * w.re} :=
    (hR.sub contDiffOn_const).mono fun w hw => ⟨hw.1, (le_max_left _ _).trans hw.2⟩
  have h2 : ContDiffOn ℝ ∞ (fun w => H (endPoint x e w) -
      ((ℓ e / Real.pi : ℝ) * w + level c * I + ρ))
        {w ∈ endStrip | max R R' ≤ endSign e * w.re} :=
    (hR'.sub (ContDiff.contDiffOn (by fun_prop))).mono
      fun w hw => ⟨hw.1, (le_max_right _ _).trans hw.2⟩
  refine ⟨Real.exp ρ, Real.exp_pos ρ, ((hd.prodMk hρ h1 h2).comp_sub (endSign_eq e) (h1.prodMk h2)
    isOpen_univ hG.contDiffOn fun _ _ => mem_univ _).congr (R := 0) fun w hw _ => ?_⟩
  have h3 : orientedLine c = (c.1 - level c • c.2, c.2) := by
    rw [level, direction, orientedLine, hn, inv_one, one_smul]
  have h5 (v : Phase) (h : ℂ) : G (w.im, v - orientedLine c,
      h - ((ℓ e / Real.pi : ℝ) * w + level c * I + ρ)) = (v.1 + h.im • v.2,
        (Real.exp (ℓ e / Real.pi * w.re))⁻¹ • Real.exp h.re • v.2) := by
    have h6 : (h - ((ℓ e / Real.pi : ℝ) * w + level c * I + ρ)).im =
      h.im - (ℓ e / Real.pi * w.im + level c) := by simp
    have h7 : ρ + (h - ((ℓ e / Real.pi : ℝ) * w + level c * I + ρ)).re =
        -(ℓ e / Real.pi * w.re) + h.re := by
      simp
      ring
    simp only [G, add_sub_cancel, h6, h7]
    rw [Real.exp_add, Real.exp_neg, mul_smul]
  have h6 : G (w.im, 0) = (c.1 + (w.im / Real.pi * ℓ e) • c.2, Real.exp ρ • c.2) := by
    simp only [G, Prod.fst_zero, Prod.snd_zero, add_zero, h3, Complex.zero_im, Complex.zero_re]
    refine Prod.ext ?_ rfl
    module
  have h7 : ‖(flowCylinder c (ℓ e) w).2‖ = Real.exp (ℓ e / Real.pi * w.re) := by
    rw [flowCylinder, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hn, mul_one]
  refine Eq.trans ?_ (congrArg₂ (· - ·) (h5 _ _) h6).symm
  rw [h7]
  refine Prod.ext ?_ ?_
  · rfl
  · simp only [flowCylinder, heightPoint, scaleFibre, reebFlow, smul_sub, Prod.snd_sub]
    rw [smul_comm (Real.exp ρ), inv_smul_smul₀ (Real.exp_ne_zero _)]
    rfl

include hΛ in
/-- **A disc of the symplectisation** over the disc. -/
theorem exists_isConicalDisc (hJ : IsCylindrical J) (hl : IsLifted J) : ∃ U : ℂ → Phase,
    IsConicalDisc J B x U b ℓ ∧ (∀ z ∈ puncturedHalf x, u z = orientedLine (U z)) ∧
      ∀ s : ℝ, (∀ i, s ≠ x i) → ∃ c > 0, U s = scaleFibre c (lift s) := by
  obtain ⟨H, hH, hHl, hHe, hHd⟩ := D.exists_height hΛ
  have hU : ContDiffOn ℝ ∞ (fun z => heightPoint (u z) (H z)) (puncturedHalf x) :=
    (D.contDiffOn.fst.add ((Complex.imCLM.contDiff.comp_contDiffOn hH).smul
      D.contDiffOn.snd)).prodMk ((Real.contDiff_exp.comp_contDiffOn
        (Complex.reCLM.contDiff.comp_contDiffOn hH)).smul D.contDiffOn.snd)
  have hn (e) := hΛ.norm_snd (D.start_mem e)
  have hs (s : ℝ) (hs : ∀ i, s ≠ x i) :
      heightPoint (u s) (H s) = scaleFibre (Real.exp (H s).re) (lift s) := by
    rw [← D.orientedLine_lift s hs, heightPoint_orientedLine (hΛ.norm_snd (D.lift_mem s hs))
      (hHl s hs)]
  have has (e) := (hHd e).elim fun _ => D.isAsymptoticToCylinder hH (hn e)
  refine ⟨fun z => heightPoint (u z) (H z), ⟨hJ, ⟨D.strictMono, hU,
    fun z hz => heightPoint_snd_ne_zero (D.mem z hz) _, fun z hz => ?_, fun s hs => ?_,
      has none, fun i => has (some i)⟩, fun s hs' => ?_, hn, D.length_pos⟩,
        fun z hz => (orientedLine_heightPoint (D.mem z hz) _).symm,
          fun s hs' => ⟨_, Real.exp_pos _, hs s hs'⟩⟩
  · have hl0 := D.mem z hz
    have h0 := heightPoint_snd_ne_zero hl0 (H z)
    have h1 (ζ : ℂ) : fderiv ℝ orientedLine (heightPoint (u z) (H z))
        (fderivWithin ℝ (fun z => heightPoint (u z) (H z)) upperHalf z ζ) =
          fderivWithin ℝ u upperHalf z ζ :=
      (DFunLike.congr_fun (fderivWithin_orientedLine hz (differentiableWithinAt_half hU hz) h0
        fun z hz => (orientedLine_heightPoint (D.mem z hz) _).symm) ζ).symm
    have h2 (ζ : ℂ) := heightForm_fderivWithin hz.1 hl0
      (differentiableWithinAt_half D.contDiffOn hz) (differentiableWithinAt_half hH hz)
      (fderivWithin_mem_lineTangent D.contDiffOn D.mem hz ζ)
    refine (eq_heightVector h0 ?_).trans ?_
    · rw [map_add, hJ.fderiv_orientedLine_map hl h0, h1, h1, orientedLine_heightPoint hl0]
      exact D.holomorphic z hz
    · rw [map_add, hJ.heightForm_map h0, h2, h2]
      refine (congrArg _ ?_).trans (map_zero _)
      linear_combination hHe z hz
  · exact heightPoint_snd_ne_zero
      (D.mem _ ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩) _
  · obtain ⟨K, hK, hK'⟩ := hΛ _ (D.lift_mem s hs')
    have h1 : ∀ᶠ t in 𝓝 s, ∀ i, t ≠ x i := eventually_all.2 fun i => isOpen_ne.mem_nhds (hs' i)
    have h2 : Tendsto lift (𝓝 s) (𝓝[Λ] lift s) :=
      tendsto_nhdsWithin_iff.2 ⟨D.continuousAt_lift s hs', h1.mono D.lift_mem⟩
    refine ⟨K, ?_, ?_⟩
    · rw [hs s hs']
      exact hK _ (Real.exp_pos _)
    · filter_upwards [h1, h2.eventually hK'] with t ht ht'
      rw [hs t ht]
      exact scaleFibre_mem_conormalCone ht' (Real.exp_pos _)

end IsSphereDisc

end KnotContact

end
