/-
The bend as a model of a stabilisation.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.Block
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.SphereBend
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.SpunTrisection

/-!
# Models of stabilisations

Model walls which stay regular for all larger slopes and whose defect is the bend on the slice
`x₃ = 0` are a trisection of genus one on the four-sphere.  The bend, cut off in the last
coordinate, is such a defect for all large slopes.

## Main definitions and results

* `HandleCalculus.Trisect.isTrisection_sphereWalls`: the criterion.
* `HandleCalculus.Trisect.bendDefect`, `HandleCalculus.Trisect.exists_bend_block`: the bend.
-/

noncomputable section

open Set Filter Trisection.SphereTrisection HandleCalculus.SphereExample
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open private spaceSplit in fderiv_bendBump_ne_zero

/-- Model walls regular for all larger slopes which on the slice `x₃ = 0` cut out a bend of the
half space are a trisection of genus one. -/
theorem isTrisection_sphereWalls_of_isBend {b : ℝ} (hb : 0 < b)
    {D : EuclideanSpace ℝ (Fin 4) → ℝ} (hD : ContDiff ℝ ∞ D) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → D x = 0) {G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hslice : ∀ q, q 2 + D (spaceSplit.symm (q, 0)) = G q)
    (hG : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0)
    (hbend : Bridge.Stable.IsBend {q : EuclideanSpace ℝ (Fin 3) | q 2 < 0} {q | G q < 0})
    (hreg : ∀ b', b ≤ b' → (modelWalls b' D).IsRegular) :
    IsTrisection 1 (Pi.single 0 1) (sphereWalls b D).piece := by
  have hA := contMDiff_equatorFun hD hR
  have hreg' := mfderiv_equatorFun_ne_zero hD hR hslice hG
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      fun p : S4 => (p : EuclideanSpace ℝ (Fin 5)) 3 + sphereLift D p :=
    (contMDiff_sphere_proj 3).add (contMDiff_sphereLift_const hD hR)
  obtain ⟨h₁, h₂⟩ := isSmoothHandlebody_equatorFun hD hR hslice hG hbend
  obtain ⟨b₁, -, hT⟩ := exists_isTrisection_spun hA hreg' h₁ h₂
  obtain ⟨b₂, -, hC⟩ := exists_isCarried_spun hF (fun _ => rfl) hreg'
  set o := Manifold.sphereOrientation 4
  set b' := max b (max b₁ b₂)
  obtain ⟨-, -, hc⟩ := hC b' ((le_max_right _ _).trans (le_max_right _ _)) o
  have hτ : ∀ u, b ≤ b + Real.smoothTransition u * (b' - b) := fun u =>
    le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg u)
      (sub_nonneg.2 (le_max_left _ _)))
  have hs := isCarried_sphereWalls (b := fun u => b + Real.smoothTransition u * (b' - b))
    (D := fun _ => D) (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const))
    (hD.comp contDiff_snd) (fun _ => hR) (fun u _ => hb.trans_le (hτ u))
    (fun u _ => hreg _ (hτ u)) o
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel] at hs
  exact (hs.trans hc).symm.isTrisection (hT b' ((le_max_left _ _).trans (le_max_right _ _)))

/-- Model walls regular for all larger slopes with the bend as defect on the slice `x₃ = 0` are a
trisection of genus one. -/
theorem isTrisection_sphereWalls {b : ℝ} (hb : 0 < b) {D : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hD : ContDiff ℝ ∞ D) {R : ℝ} (hR : ∀ x, R < ‖x‖ → D x = 0)
    (hslice : ∀ x, x 3 = 0 → D x = bendBump x)
    (hreg : ∀ b', b ≤ b' → (modelWalls b' D).IsRegular) :
    IsTrisection 1 (Pi.single 0 1) (sphereWalls b D).piece :=
  isTrisection_sphereWalls_of_isBend hb hD hR
    (fun q => by
      rw [hslice _ (by
        first
        | rfl
        | simp [spaceSplit]
        | exact congrArg Prod.snd (spaceSplit.apply_symm_apply (q, 0)))])
    fderiv_bendBump_ne_zero isBend_bendBump hreg

/-- The bend cut off in the last coordinate. -/
def bendDefect (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  bendBump x * Real.smoothTransition (2 - x 3 ^ 2)

theorem contDiff_bendDefect : ContDiff ℝ ∞ bendDefect :=
  contDiff_bendBump.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.pow 2)))

theorem bendDefect_eq_bendBump {x : EuclideanSpace ℝ (Fin 4)} (hx : |x 3| ≤ 1) :
    bendDefect x = bendBump x := by
  rw [bendDefect, Real.smoothTransition.one_of_one_le ?_, mul_one]
  nlinarith [sq_abs (x 3), abs_nonneg (x 3)]

/-- The bend vanishes outside a box. -/
theorem bendDefect_eq_zero {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 46 < |x 0| ∨ 46 < |x 1| ∨ 40000 < |x 2| ∨ 2 ≤ |x 3|) : bendDefect x = 0 := by
  rcases hx with h | h | h | h
  · rw [bendDefect, bendBump_eq_zero (.inl h), zero_mul]
  · rw [bendDefect, bendBump_eq_zero (.inr (.inl h)), zero_mul]
  · rw [bendDefect, bendBump_eq_zero (.inr (.inr h)), zero_mul]
  · rw [bendDefect, Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs (x 3)]), mul_zero]

theorem bendDefect_eq_zero_of_lt {x : EuclideanSpace ℝ (Fin 4)} (hx : 50000 < ‖x‖) :
    bendDefect x = 0 := by
  refine bendDefect_eq_zero ?_
  by_contra! h
  have h2 : ‖x‖ ^ 2 ≤ 46 ^ 2 + 46 ^ 2 + 40000 ^ 2 + 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    nlinarith [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2), sq_abs (x 3), abs_nonneg (x 0),
      abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
  nlinarith [norm_nonneg x]

theorem bendDefect_reflect (x : EuclideanSpace ℝ (Fin 4)) :
    bendDefect (reflect x) = bendDefect x := by
  rw [bendDefect, bendDefect, bendBump_reflect (x := x) (by simp [reflect_apply]; ring)
    (by simp [reflect_apply]) (by simp [reflect_apply])]
  simp [reflect_apply]

/-- **The bend is a block**: for all large slopes its model walls are regular and on the sphere a
trisection of genus one. -/
theorem exists_bend_block : ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b, b₀ ≤ b →
    (modelWalls b bendDefect).IsRegular ∧
      IsTrisection 1 (Pi.single 0 1) (sphereWalls b bendDefect).piece := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |bendDefect x| ≤ C := by
    refine (contDiff_bendDefect.continuous.bounded_above_of_compact_support
      (HasCompactSupport.intro (isCompact_closedBall 0 50000) fun x hx =>
        bendDefect_eq_zero_of_lt ?_)).imp fun C h x => h x
    simpa using hx
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨40001 + C, by linarith, fun b hb => ?_⟩
  have key : ∀ b', 40001 + C ≤ b' → (modelWalls b' bendDefect).IsRegular := fun b' hb' => by
    have hd := contDiff_bendDefect.differentiable (by simp)
    have hb0 : 0 < b' := by linarith
    -- a direction along the last two coordinates
    have hside : ∀ (x : EuclideanSpace ℝ (Fin 4)) (t : ℝ), |t| = b' →
        x 2 + bendDefect x + t * x 3 = 0 →
        ∃ v, v 2 + fderiv ℝ bendDefect x v + t * v 3 ≠ 0 := fun x t ht h => by
      have hline : ∀ i : Fin 4, HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i 1) 0 := fun i => by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add x
      have hzero : ∀ i : Fin 4, (∀ᶠ s in 𝓝 (0 : ℝ),
          bendDefect (x + s • EuclideanSpace.single i (1 : ℝ)) = bendDefect x) →
          fderiv ℝ bendDefect x (EuclideanSpace.single i 1) = 0 := fun i hev =>
        ((hd x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline i) (by simp)).unique
          ((hasDerivAt_const (0 : ℝ) (bendDefect x)).congr_of_eventuallyEq hev)
      rcases le_or_gt |x 2| 40000 with h2 | h2
      · refine ⟨EuclideanSpace.single 3 1, ?_⟩
        rw [hzero 3 ?_]
        · simp
          exact fun e => by simp [e] at ht; linarith
        have hx3 : |x 3| < 1 := by
          have h3 : |t| * |x 3| ≤ 40000 + C := by
            rw [← abs_mul, show t * x 3 = -(x 2 + bendDefect x) by linarith, abs_neg]
            exact (abs_add_le _ _).trans (add_le_add h2 (hC x))
          rw [ht] at h3
          by_contra! hc
          nlinarith
        have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |x 3 + s| ≤ 1 :=
          ((continuous_const.add continuous_id).abs.tendsto' (0 : ℝ) _ (by simp)).eventually
            (eventually_le_nhds hx3)
        filter_upwards [hev] with s hs
        rw [bendDefect_eq_bendBump (by simpa using hs), bendDefect_eq_bendBump hx3.le]
        exact bendBump_reflect (by simp) (by simp) (by simp)
      · refine ⟨EuclideanSpace.single 2 1, ?_⟩
        rw [hzero 2 ?_]
        · simp
        have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 40000 < |x 2 + s| :=
          ((continuous_const.add continuous_id).abs.tendsto' (0 : ℝ) _ (by simp)).eventually
            (eventually_gt_nhds h2)
        filter_upwards [hev] with s hs
        rw [bendDefect_eq_zero (.inr (.inr (.inl h2))),
          bendDefect_eq_zero (.inr (.inr (.inl (by simpa using hs))))]
    refine isRegular_modelWalls hb0 contDiff_bendDefect
      (fun x h _ => hside x b' (abs_of_pos hb0) h) (fun x h _ => ?_) fun x h h3 => ?_
    · obtain ⟨v, hv⟩ := hside x (-b') (by rw [abs_neg, abs_of_pos hb0]) (by linarith)
      exact ⟨v, fun e => hv (by linarith)⟩
    · set p := bendPoint x
      have hslice : ContDiff ℝ ∞ slicePoint := by
        refine contDiff_piLp' 2 fun i => ?_
        have := Canon.BirthModel.contDiff_flat (1 : ℝ) (-1)
        fin_cases i <;> simp [slicePoint] <;> fun_prop
      have hx : slicePoint p = x := slicePoint_bendPoint h3
      have heq : (fun y => y 2 + bendDefect y) ∘ slicePoint =
          Canon.BirthModel.height 1 (-1) 0 := funext fun q => by
        have h3' : slicePoint q 3 = 0 := by simp [slicePoint]
        rw [Function.comp_apply, bendDefect_eq_bendBump (by simp [h3']), bendBump,
          bendPoint_slicePoint]
        ring
      have hp : Canon.BirthModel.height 1 (-1) 0 p = 0 := by
        rw [← heq, Function.comp_apply, hx]; exact h
      obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ (Canon.BirthModel.height 1 (-1) 0) p w ≠ 0 :=
        not_forall.1 fun hall => Bridge.Stable.fderiv_height_ne_zero hp
          (ContinuousLinearMap.ext hall)
      have h3d := (((EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt).comp p
        ((hslice.differentiable (by simp)) p).hasFDerivAt).unique
        ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
          (Eventually.of_forall fun q => by simp [slicePoint]))
      refine ⟨fderiv ℝ slicePoint p w, by simpa using DFunLike.congr_fun h3d w, ?_⟩
      have hg : HasFDerivAt (⇑(EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) +
          bendDefect) ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) +
            fderiv ℝ bendDefect x) (slicePoint p) := by
        rw [hx]
        exact (ContinuousLinearMap.hasFDerivAt _).add (hd x).hasFDerivAt
      have hch := hg.comp p ((hslice.differentiable (by simp)) p).hasFDerivAt
      rw [show ((⇑(EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) + bendDefect) ∘
        slicePoint) = Canon.BirthModel.height 1 (-1) 0 from heq] at hch
      simpa [hch.fderiv] using hw
  exact ⟨key b hb, isTrisection_sphereWalls (by linarith) contDiff_bendDefect
    (fun x hx => bendDefect_eq_zero_of_lt hx)
    (fun x h3 => bendDefect_eq_bendBump (by simp [h3])) fun b' h' => key b' (hb.trans h')⟩

end HandleCalculus.Trisect

end
