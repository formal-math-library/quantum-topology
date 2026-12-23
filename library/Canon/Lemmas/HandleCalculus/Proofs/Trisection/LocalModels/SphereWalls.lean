/-
Model walls on four-space and their extensions to the four-sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Carried
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.PairWalls
import Canon.Lemmas.HandleCalculus.Trisection.SpherePoles

/-!
# Model walls

For a slope `b` and a function `D` of compact support the model walls on four-space are the pair
walls of `x₂ + D` and `x₃`.  The stereographic chart at `(1, 0, 0, 0, 0)` extends them to pair
walls of the four-sphere, which are regular as soon as the model walls are; so regular families
of model walls give carried pieces of the sphere.

## Main definitions and results

* `HandleCalculus.Trisect.modelWalls`, `HandleCalculus.Trisect.sphereWalls`.
* `HandleCalculus.Trisect.isRegular_sphereWalls`: regularity on the sphere.
* `HandleCalculus.Trisect.isCarried_sphereWalls`: families give carried pieces.
-/

noncomputable section

open Set Filter Metric Canon Trisection.SphereTrisection HandleCalculus.SphereExample
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- The walls `x₂ + D ± b x₃`, `2 b x₃` of four-space. -/
def modelWalls (b : ℝ) (D : EuclideanSpace ℝ (Fin 4) → ℝ) :
    WallTriple (EuclideanSpace ℝ (Fin 4)) :=
  pairWalls b (fun x => x 2 + D x) fun x => x 3

/-- A function of four-space as a function of the sphere, times the conformal factor. -/
def sphereLift (D : EuclideanSpace ℝ (Fin 4) → ℝ) (p : S4) : ℝ :=
  (1 + (p : EuclideanSpace ℝ (Fin 5)) 0) * D (poleInv 1 p)

/-- The extension of the model walls to the sphere. -/
def sphereWalls (b : ℝ) (D : EuclideanSpace ℝ (Fin 4) → ℝ) : WallTriple S4 :=
  pairWalls b (fun p => (p : EuclideanSpace ℝ (Fin 5)) 3 + sphereLift D p)
    fun p => (p : EuclideanSpace ℝ (Fin 5)) 4

theorem capDen_eq (x : EuclideanSpace ℝ (Fin 4)) : capDen x = 1 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, capDen]; ring

theorem sphereLift_pole (D : EuclideanSpace ℝ (Fin 4) → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    sphereLift D (pole 1 (one_pow 2) x) = 2 / capDen x * D x := by
  rw [sphereLift, poleInv_pole]
  have := one_add_pole (one_pow 2) x
  rw [one_mul] at this
  rw [this]

/-- In the chart the walls are the model walls times the conformal factor. -/
theorem sphereWalls_pole (b : ℝ) (D : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (sphereWalls b D).left (pole 1 (one_pow 2) x) = 2 / capDen x * (modelWalls b D).left x ∧
      (sphereWalls b D).right (pole 1 (one_pow 2) x) = 2 / capDen x * (modelWalls b D).right x ∧
      (sphereWalls b D).top (pole 1 (one_pow 2) x) = 2 / capDen x * (modelWalls b D).top x := by
  have h3 : (pole 1 (one_pow 2) x : EuclideanSpace ℝ (Fin 5)) 3 = 2 / capDen x * x 2 := by
    simp [pole, poleVal]; ring
  have h4 : (pole 1 (one_pow 2) x : EuclideanSpace ℝ (Fin 5)) 4 = 2 / capDen x * x 3 := by
    simp [pole, poleVal]; ring
  simp only [sphereWalls, modelWalls, pairWalls, sphereLift_pole, h3, h4]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem pole_preimage_sphereWalls (b : ℝ) (D : EuclideanSpace ℝ (Fin 4) → ℝ) (c : Fin 3) :
    pole 1 (one_pow 2) ⁻¹' (sphereWalls b D).piece c = (modelWalls b D).piece c := by
  ext x
  obtain ⟨h₁, h₂, h₃⟩ := sphereWalls_pole b D x
  have hc : 0 < 2 / capDen x := div_pos two_pos (capDen_pos x)
  fin_cases c <;>
    simp [WallTriple.piece, h₁, h₂, h₃, mul_nonneg_iff_of_pos_left hc,
      mul_nonpos_iff_pos_imp_nonpos, hc, hc.le]

/-- A function which vanishes outside a ball lifts to zero near the point missed by the chart. -/
theorem sphereLift_eq_zero {D : EuclideanSpace ℝ (Fin 4) → ℝ} {R : ℝ}
    (hD : ∀ x, R < ‖x‖ → D x = 0) {p : S4}
    (hp : 1 + (p : EuclideanSpace ℝ (Fin 5)) 0 < 2 / (1 + R ^ 2)) : sphereLift D p = 0 := by
  by_cases h0 : 0 < 1 + 1 * (p : EuclideanSpace ℝ (Fin 5)) 0
  · obtain ⟨x, rfl⟩ : ∃ x, pole 1 (one_pow 2) x = p := ⟨_, pole_poleInv (one_pow 2) h0⟩
    have he := one_add_pole (one_pow 2) x
    rw [one_mul] at he
    rw [he, capDen_eq, div_lt_div_iff₀ (by positivity) (by positivity)] at hp
    rw [sphereLift_pole, hD x (by nlinarith [norm_nonneg x]), mul_zero]
  · have h1 : -1 ≤ (p : EuclideanSpace ℝ (Fin 5)) 0 := by
      nlinarith [norm_eq_one p, sq_nonneg (1 + (p : EuclideanSpace ℝ (Fin 5)) 0),
        sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 1), sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 2),
        sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 3), sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 4)]
    rw [sphereLift,
        le_antisymm (by linarith) (by linarith : 0 ≤ 1 + (p : EuclideanSpace ℝ (Fin 5)) 0),
      zero_mul]

/-- A family of functions of uniformly bounded support lifts smoothly. -/
theorem contMDiff_sphereLift {D : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ}
    (hD : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => D q.1 q.2) {R : ℝ}
    (hR : ∀ u x, R < ‖x‖ → D u x = 0) :
    ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × S4 => sphereLift (D q.1) q.2 := by
  have hc : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S4 => (q.2 : EuclideanSpace ℝ (Fin 5)) i := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_coe_sphere).comp contMDiff_snd
  intro q
  by_cases h0 : 0 < 1 + 1 * (q.2 : EuclideanSpace ℝ (Fin 5)) 0
  · have hi : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun q : ℝ × S4 => poleInv 1 q.2) q :=
      ((poleDiffeo 1 (one_pow 2)).contMDiffOn_invFun.contMDiffAt
        ((poleDiffeo 1 (one_pow 2)).open_target.mem_nhds h0)).comp q contMDiffAt_snd
    exact (contMDiffAt_const.add (hc 0 q)).mul
      (hD.contMDiff.contMDiffAt.comp q (contMDiffAt_fst.prodMk_space hi))
  · have hev : (fun q : ℝ × S4 => sphereLift (D q.1) q.2) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [((continuous_const.add (hc 0).continuous).tendsto q).eventually
        (eventually_lt_nhds (show 1 + (q.2 : EuclideanSpace ℝ (Fin 5)) 0 < 2 / (1 + R ^ 2) from
          (by linarith : _ ≤ (0 : ℝ)).trans_lt (by positivity)))] with y hy
      exact sphereLift_eq_zero (hR y.1) hy
    exact contMDiffAt_const.congr_of_eventuallyEq hev

theorem contMDiff_sphereLift_const {D : EuclideanSpace ℝ (Fin 4) → ℝ} (hD : ContDiff ℝ ∞ D)
    {R : ℝ} (hR : ∀ x, R < ‖x‖ → D x = 0) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (sphereLift D) :=
  (contMDiff_sphereLift (D := fun _ => D) (hD.comp contDiff_snd) fun _ => hR).comp
    (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)

/-- Regularity of model walls from the derivatives. -/
theorem isRegular_modelWalls {b : ℝ} {D : EuclideanSpace ℝ (Fin 4) → ℝ} (hb : 0 < b)
    (hD : ContDiff ℝ ∞ D)
    (hleft : ∀ x, x 2 + D x + b * x 3 = 0 → 0 ≤ x 3 →
      ∃ v, v 2 + fderiv ℝ D x v + b * v 3 ≠ 0)
    (hright : ∀ x, x 2 + D x - b * x 3 = 0 → x 3 ≤ 0 →
      ∃ v, v 2 + fderiv ℝ D x v - b * v 3 ≠ 0)
    (hsurface : ∀ x, x 2 + D x = 0 → x 3 = 0 → ∃ v, v 3 = 0 ∧ v 2 + fderiv ℝ D x v ≠ 0) :
    (modelWalls b D).IsRegular := by
  set P : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hF : ∀ x, differential (𝓡 4) 𝓘(ℝ, ℝ) (fun x => x 2 + D x) x = P 2 + fderiv ℝ D x :=
    fun x => mfderiv_eq_fderiv.trans
      ((P 2).hasFDerivAt.add (hD.differentiable (by simp) x).hasFDerivAt).fderiv
  have hH : ∀ x, differential (𝓡 4) 𝓘(ℝ, ℝ) (fun x : EuclideanSpace ℝ (Fin 4) => x 3) x = P 3 :=
    fun x => mfderiv_eq_fderiv.trans (P 3).fderiv
  refine isRegular_pairWalls ((P 2).contDiff.add hD).contMDiff (P 3).contDiff.contMDiff hb
    (fun x h h' e => ?_) (fun x h h' e => ?_) (fun x _ _ e => ?_) fun x h h' => ?_
  · obtain ⟨v, hv⟩ := hleft x h h'
    rw [hF, hH] at e
    exact hv (by simpa [P] using DFunLike.congr_fun e v)
  · obtain ⟨v, hv⟩ := hright x h h'
    rw [hF, hH] at e
    exact hv (by simpa [P] using DFunLike.congr_fun e v)
  · rw [hH] at e
    simpa [P] using DFunLike.congr_fun e (EuclideanSpace.single 3 1)
  · obtain ⟨v, hv3, hv⟩ := hsurface x h h'
    rw [hF, hH, LinearIndependent.pair_iff]
    intro s t hst
    have hs : s * (v 2 + fderiv ℝ D x v) = 0 := by
      simpa [P, hv3, mul_add] using DFunLike.congr_fun hst v
    obtain rfl := (mul_eq_zero.1 hs).resolve_right hv
    exact ⟨rfl, by simpa [P] using DFunLike.congr_fun hst (EuclideanSpace.single 3 1)⟩

/-- The linear walls are regular. -/
theorem isRegular_modelWalls_zero {b : ℝ} (hb : 0 < b) :
    (modelWalls b fun _ => 0).IsRegular :=
  isRegular_modelWalls hb contDiff_const (fun x _ _ => ⟨EuclideanSpace.single 2 1, by simp⟩)
    (fun x _ _ => ⟨EuclideanSpace.single 2 1, by simp⟩)
    fun x _ _ => ⟨EuclideanSpace.single 2 1, by simp, by simp⟩

/-- Near the point missed by the chart the walls are linear in the opposite chart. -/
theorem sphereWalls_pole_neg {b : ℝ} {D : EuclideanSpace ℝ (Fin 4) → ℝ} {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → D x = 0) : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)),
    let p := pole (-1) (by norm_num) z
    (sphereWalls b D).left p = 2 / capDen z * (modelWalls b fun _ => 0).left z ∧
      (sphereWalls b D).right p = 2 / capDen z * (modelWalls b fun _ => 0).right z ∧
      (sphereWalls b D).top p = 2 / capDen z * (modelWalls b fun _ => 0).top z := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin 4) =>
      1 + (pole (-1) (by norm_num) z : EuclideanSpace ℝ (Fin 5)) 0 :=
    continuous_const.add ((EuclideanSpace.proj 0).continuous.comp
      (continuous_subtype_val.comp (contMDiff_pole (s := -1) (by norm_num)).continuous))
  filter_upwards [(hc.tendsto 0).eventually (eventually_lt_nhds (show _ < 2 / (1 + R ^ 2) from
    (by simp [pole, poleVal, capDen] : _ = (0 : ℝ)).trans_lt (by positivity)))] with z hz
  have h0 := sphereLift_eq_zero hR hz
  have h3 : (pole (-1) (by norm_num) z : EuclideanSpace ℝ (Fin 5)) 3 = 2 / capDen z * z 2 := by
    simp [pole, poleVal]; ring
  have h4 : (pole (-1) (by norm_num) z : EuclideanSpace ℝ (Fin 5)) 4 = 2 / capDen z * z 3 := by
    simp [pole, poleVal]; ring
  simp only [sphereWalls, modelWalls, pairWalls, h0, h3, h4, add_zero]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem contMDiff_sphere_proj (i : Fin 5) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun p : S4 => (p : EuclideanSpace ℝ (Fin 5)) i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.contMDiff.comp
    contMDiff_coe_sphere

/-- The extended walls are regular if the model walls are. -/
theorem isRegular_sphereWalls {b : ℝ} {D : EuclideanSpace ℝ (Fin 4) → ℝ} (hb : 0 < b)
    (hD : ContDiff ℝ ∞ D) {R : ℝ} (hR : ∀ x, R < ‖x‖ → D x = 0)
    (h : (modelWalls b D).IsRegular) : (sphereWalls b D).IsRegular := by
  obtain ⟨h₁, h₂, h₃⟩ := contMDiff_pairWalls (b := b)
    ((contMDiff_sphere_proj 3).add (contMDiff_sphereLift_const hD hR)) (contMDiff_sphere_proj 4)
  refine WallTriple.isRegular_of_forall_exists_chart h₁ h₂ h₃ fun p => ?_
  have hc : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => 2 / capDen z := by
    refine contDiff_const.div ?_ fun z => (capDen_pos z).ne'
    unfold capDen; fun_prop
  by_cases hp : p ∈ range (pole 1 (one_pow 2))
  · obtain ⟨x, rfl⟩ := hp
    exact ⟨_, x, _, _, isLocalDiffeomorph_pole _ x, rfl, h, div_pos two_pos (capDen_pos x),
      hc.contDiffAt, Eventually.of_forall (sphereWalls_pole b D)⟩
  · rw [range_pole, notMem_compl_iff, mem_singleton_iff] at hp
    exact ⟨_, 0, _, _, isLocalDiffeomorph_pole _ 0, hp.symm, isRegular_modelWalls_zero hb,
      div_pos two_pos (capDen_pos 0), hc.contDiffAt, sphereWalls_pole_neg hR⟩

/-- A regular family of model walls of uniformly bounded support carries the pieces on the
sphere. -/
theorem isCarried_sphereWalls {b : ℝ → ℝ} {D : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ}
    (hb : ContDiff ℝ ∞ b) (hD : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => D q.1 q.2)
    {R : ℝ} (hR : ∀ u x, R < ‖x‖ → D u x = 0) (hb0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < b u)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, (modelWalls (b u) (D u)).IsRegular)
    (o : Manifold.Orientation (𝓡 4) S4) :
    IsCarried o (sphereWalls (b 0) (D 0)).piece (sphereWalls (b 1) (D 1)).piece := by
  have hb' : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × S4 => b q.1 :=
    hb.contMDiff.comp contMDiff_fst
  have hF := ((contMDiff_sphere_proj 3).comp
    (contMDiff_snd (I := 𝓘(ℝ)) (M := ℝ))).add (contMDiff_sphereLift hD hR)
  have hH := hb'.mul ((contMDiff_sphere_proj 4).comp (contMDiff_snd (I := 𝓘(ℝ)) (M := ℝ)))
  refine WallTriple.IsSmoothFamily.isCarried (W := fun u => sphereWalls (b u) (D u))
    ⟨hF.add hH, hF.sub hH, (contMDiff_const.mul hb').mul
      ((contMDiff_sphere_proj 4).comp contMDiff_snd)⟩ (fun u hu => ?_) o
  exact isRegular_sphereWalls (hb0 u hu) (hD.comp (contDiff_const.prodMk contDiff_id)) (hR u)
    (hreg u hu)

end HandleCalculus.Trisect

end
