/-
The curves of a handle slide are smoothly embedded circles.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.SlideSheet
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Surface.StandardSmooth
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smoothness of the curves of a handle slide

`pantsSheet` is a diffeomorphism of the part of the plane over which the profile is positive onto
the upper sheet of the standard surface, with inverse `unPants` of the two first coordinates.  So
it is a local diffeomorphism on the disc with two holes, and the circles of the slide go to
smoothly embedded circles.

## Main results

* `HandleCalculus.DiagramModels.isLocalDiffeomorphOn_pantsSheet`.
* `HandleCalculus.DiagramModels.isSmoothEmbedding_slide`: the curves are smoothly embedded.
-/

open Set Function Topology
open Surface.StandardModel
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

open Surface (standard)

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Under a point of positive profile lies a point of the open unit disc. -/
theorem normSq_lt_one_of_profile_pos {w : ℂ} (h : 0 < profile 2 w.re w.im) :
    Complex.normSq w < 1 := by
  rw [Complex.normSq_apply]
  by_contra hc
  exact h.ne' (profile_eq_zero_iff.2 (Or.inl (by
    linarith [(profile_two_nonneg_iff.1 h.le).1])))

/-- The part of the plane that `pantsSheet` carries onto the open upper sheet. -/
def pantsDomain : TopologicalSpace.Opens ℂ :=
  ⟨{v | 0 < profile 2 (pantsPoint v).re (pantsPoint v).im}, by
    refine isOpen_lt continuous_const ?_
    simp only [profile_two_eq]
    have := continuous_pantsPoint
    fun_prop⟩

/-- The map to the disc is smooth. -/
theorem contDiff_pantsPoint : ContDiff ℝ ∞ pantsPoint := by
  have e : pantsPoint = fun v : ℂ => (13 / 10 : ℂ) * (v - 1 / 2) *
      Complex.ofRealCLM (√(1 + 169 / 100 * ((v.re - 1 / 2) ^ 2 + v.im ^ 2)))⁻¹ := by
    funext v
    rw [Complex.ofRealCLM_apply, Complex.ofReal_inv, ← div_eq_mul_inv, pantsPoint]
    congr 3
    simp [Complex.normSq_apply]
    ring
  rw [e]
  have hre : ContDiff ℝ ∞ fun v : ℂ => v.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun v : ℂ => v.im := Complex.imCLM.contDiff
  have hs : ContDiff ℝ ∞ fun v : ℂ =>
      (√(1 + 169 / 100 * ((v.re - 1 / 2) ^ 2 + v.im ^ 2)))⁻¹ :=
    ((contDiff_const.add (contDiff_const.mul (((hre.sub contDiff_const).pow 2).add
      (him.pow 2)))).sqrt fun v => by positivity).inv fun v => by positivity
  exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).mul
    (Complex.ofRealCLM.contDiff.comp hs)

/-- The upper sheet is smooth where the profile is positive. -/
theorem contDiffAt_sheet_pantsPoint {v : ℂ} (hv : v ∈ pantsDomain) :
    ContDiffAt ℝ ∞ (fun v => sheet 2 1 (pantsPoint v)) v := by
  have hp := contDiff_pantsPoint.contDiffAt (x := v)
  have hre : ContDiffAt ℝ ∞ (fun v => (pantsPoint v).re) v :=
    Complex.reCLM.contDiff.contDiffAt.comp v hp
  have him : ContDiffAt ℝ ∞ (fun v => (pantsPoint v).im) v :=
    Complex.imCLM.contDiff.contDiffAt.comp v hp
  rw [contDiffAt_piLp 2]
  intro l
  fin_cases l
  · simpa [sheet] using hre
  · simpa [sheet] using him
  · simp only [sheet, one_mul, profile_two_eq]
    refine ContDiffAt.sqrt ?_ ?_
    · fun_prop
    · rw [← profile_two_eq]
      exact ne_of_gt hv

/-- `pantsSheet` is smooth where the profile is positive. -/
theorem contMDiffAt_pantsSheet {v : ℂ} (hv : v ∈ pantsDomain) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ pantsSheet v := by
  refine (contMDiffAt_subtype_iff (U := pantsDomain) (x := ⟨v, hv⟩)).1 ?_
  refine Surface.contMDiff_standard_of_comp_val 2 (fun x => ?_) _
  rw [show (fun y : pantsDomain => (pantsSheet y : E3)) = fun y : pantsDomain =>
    sheet 2 1 (pantsPoint y) from funext fun y => pantsSheet_val (le_of_lt y.2)]
  exact contMDiffAt_subtype_iff.2 (contDiffAt_sheet_pantsPoint x.2).contMDiffAt

/-- The inverse of `pantsSheet` on the upper sheet. -/
def pantsInv (q : standard 2) : ℂ :=
  unPants ⟨(q : E3) 0, (q : E3) 1⟩

/-- The inverse is smooth on the open upper sheet. -/
theorem contMDiffAt_pantsInv {q : standard 2} (hq : 0 < (q : E3) 2) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ pantsInv q := by
  have hn : Complex.normSq ⟨(q : E3) 0, (q : E3) 1⟩ < 1 := normSq_lt_one_of_profile_pos (by
    show 0 < profile 2 ((q : E3) 0) ((q : E3) 1)
    rw [← show (q : E3) 2 ^ 2 = profile 2 ((q : E3) 0) ((q : E3) 1) from q.2]
    exact pow_pos hq 2)
  rw [Complex.normSq_apply] at hn
  have h0 : ContDiff ℝ ∞ fun x : E3 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ fun x : E3 => x 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have e : pantsInv = (fun x : E3 => (1 / 2 : ℂ) + (10 / 13 : ℂ) *
      (Complex.ofRealCLM (x 0) + Complex.ofRealCLM (x 1) * Complex.I) *
        Complex.ofRealCLM (√(1 - (x 0 ^ 2 + x 1 ^ 2)))⁻¹) ∘ Subtype.val := by
    funext p
    simp only [comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_inv, pantsInv, unPants,
      Complex.mk_eq_add_mul_I, Complex.normSq_add_mul_I, div_eq_mul_inv]
  rw [e]
  refine ContMDiffAt.comp q ?_ (Surface.contMDiff_standard_val 2 q)
  refine ContDiffAt.contMDiffAt ?_
  have hs : ContDiffAt ℝ ∞ (fun x : E3 => (√(1 - (x 0 ^ 2 + x 1 ^ 2)))⁻¹) (q : E3) :=
    (ContDiffAt.sqrt (by fun_prop) (by nlinarith)).inv
      (Real.sqrt_pos.2 (by nlinarith)).ne'
  exact contDiffAt_const.add ((contDiffAt_const.mul
    ((Complex.ofRealCLM.contDiff.comp h0).add
      ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)).contDiffAt).mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hs))

/-- The inverse undoes `pantsSheet`. -/
theorem pantsInv_pantsSheet {v : ℂ} (hv : v ∈ pantsDomain) : pantsInv (pantsSheet v) = v := by
  rw [pantsInv, pantsSheet_val (le_of_lt hv)]
  simp [sheet, unPants_pantsPoint]

/-- `pantsSheet` as a diffeomorphism between open sets. -/
def pantsDiffeomorph : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ (standard 2) ∞ where
  toFun := pantsSheet
  invFun := pantsInv
  source := pantsDomain
  target := {q | 0 < (q : E3) 2}
  map_source' v hv := by
    show 0 < (pantsSheet v : E3) 2
    rw [pantsSheet_val (le_of_lt hv)]
    simpa [sheet] using (show 0 < profile 2 (pantsPoint v).re (pantsPoint v).im from hv)
  map_target' q hq := by
    have hq2 : (q : E3) 2 ^ 2 = profile 2 ((q : E3) 0) ((q : E3) 1) := q.2
    have hP : 0 < profile 2 ((q : E3) 0) ((q : E3) 1) := hq2 ▸ pow_pos hq 2
    show 0 < profile 2 (pantsPoint (pantsInv q)).re (pantsPoint (pantsInv q)).im
    rw [pantsInv, pantsPoint_unPants (normSq_lt_one_of_profile_pos hP)]
    exact hP
  left_inv' v hv := pantsInv_pantsSheet hv
  right_inv' q hq := by
    have hq2 : (q : E3) 2 ^ 2 = profile 2 ((q : E3) 0) ((q : E3) 1) := q.2
    have hP : 0 < profile 2 ((q : E3) 0) ((q : E3) 1) := hq2 ▸ pow_pos hq 2
    have hp := pantsPoint_unPants (normSq_lt_one_of_profile_pos
      (w := ⟨(q : E3) 0, (q : E3) 1⟩) hP)
    refine Subtype.ext ?_
    rw [pantsSheet_val (by rw [pantsInv, hp]; exact hP.le), pantsInv, hp]
    have hq' : (0 : ℝ) < (q : E3) 2 := hq
    ext l
    fin_cases l <;> simp [sheet, ← hq2, Real.sqrt_sq hq'.le]
  open_source := pantsDomain.isOpen
  open_target := isOpen_lt continuous_const (by fun_prop)
  contMDiffOn_toFun _ hv := (contMDiffAt_pantsSheet hv).contMDiffWithinAt
  contMDiffOn_invFun _ hq := (contMDiffAt_pantsInv hq).contMDiffWithinAt

/-- **`pantsSheet` is a local diffeomorphism on the disc with two holes.** -/
theorem isLocalDiffeomorphOn_pantsSheet :
    IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ pantsSheet (Manifold3.discWithHoles 2) := fun v =>
  ⟨pantsDiffeomorph, profile_pos_of_mem_discWithHoles v.2, fun _ _ => rfl⟩

/-- **Every curve of either system is a smoothly embedded circle.** -/
theorem isSmoothEmbedding_slide {γ : Fin 3 → Fin 2 → Circle → standard 2}
    (hγ : γ = slideCurve ∨ γ = slidCurve) (c : Fin 3) (i : Fin 2) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (γ c i) := by
  obtain ⟨k, r, hr, e⟩ := exists_slide_circle hγ c i
  have hr0 : 0 < r := by rcases hr with h | ⟨-, rfl⟩ <;> [linarith [h.1]; norm_num]
  have hmem : ∀ u : Circle, ((k : ℕ) : ℂ) + (r : ℂ) * u ∈ pantsDomain := fun u =>
    profile_pos_of_mem_discWithHoles (circle_mem_discWithHoles hr u)
  have haff : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle => ((k : ℕ) : ℂ) + (r : ℂ) * u :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp
      Manifold.contMDiff_circle_coe
  have hsm : ContMDiff (𝓡 1) (𝓡 2) ∞ (γ c i) := by
    rw [e]
    exact fun u => (contMDiffAt_pantsSheet (hmem u)).comp u (haff u)
  let L : standard 2 → ℂ := (fun w : ℂ => (w - ((k : ℕ) : ℂ)) * ((r : ℂ))⁻¹) ∘ pantsInv
  have hL : L ∘ γ c i = fun z : Circle => (z : ℂ) := by
    funext u
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    simp only [L, comp_apply, e, pantsInv_pantsSheet (hmem u)]
    field_simp
    ring
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm ?_ fun u => ?_
  · exact Injective.of_comp (f := L) (hL ▸ fun _ _ h => Circle.ext h)
  · have hinv : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) L (γ c i u) := by
      refine ((ContDiffAt.contMDiffAt (n := ∞) (by fun_prop)).comp _ ?_).mdifferentiableAt (by simp)
      refine contMDiffAt_pantsInv ?_
      rw [e, pantsSheet_val (le_of_lt (hmem u))]
      simpa [sheet, pantsDomain] using hmem u
    have h := mfderiv_comp u hinv ((hsm u).mdifferentiableAt (by simp))
    rw [hL] at h
    have := finrank_real_complex_fact'
    have hc : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) u) := by
      convert! injective_mvfderiv_subtypeVal_sphere (n := 1) (E := ℂ) u
    rw [h] at hc
    exact Injective.of_comp (f := (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) L (γ c i u))) hc

end HandleCalculus.DiagramModels

end
