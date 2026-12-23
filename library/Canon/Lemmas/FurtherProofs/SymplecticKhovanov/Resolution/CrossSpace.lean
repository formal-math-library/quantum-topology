/-
The resolution of a crossing: a handle over a submanifold is a submanifold.
-/
import Canon.Lemmas.Bordism.Higher.DefiningSubmersion
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Handle
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Handles over submanifolds

A handle over a submanifold is given by the equation of the sphere and one more equation, which is
regular on it.  So the handle is a submanifold.  The sphere and the plane have dimension five
together with the radius, so a frame of the sum of the tangent spaces below with a plane gives one
above.

## Main results

* `SymplecticKhovanov.isSubmanifold_crossSpace`: the handle is a submanifold, with its tangent
  vectors.
* `SymplecticKhovanov.exists_frame_crossSpace`: it has a stable frame if the base has one.
-/

open Set Module HigherBord
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

variable {cap rise : ℝ → ℝ} {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ν : F → EuclideanSpace ℝ (Fin 3)} {V : Set F}

/-- The second equation of the handle. -/
def crossHeight (cap rise : ℝ → ℝ) (ν : F → EuclideanSpace ℝ (Fin 3))
    (x : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) : ℝ :=
  x.2.2.2 ^ 2 + 1 - (cap ⟪ν x.1, x.2.1⟫_ℝ + rise x.2.2.1)

/-- The derivative of the second equation. -/
def crossForm (cap rise : ℝ → ℝ) (ν : F → EuclideanSpace ℝ (Fin 3))
    (x w : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) : ℝ :=
  2 * x.2.2.2 * w.2.2.2 - (deriv cap ⟪ν x.1, x.2.1⟫_ℝ *
    (⟪fderiv ℝ ν x.1 w.1, x.2.1⟫_ℝ + ⟪ν x.1, w.2.1⟫_ℝ) + deriv rise x.2.2.1 * w.2.2.1)

/-- The directions of the sphere and of the plane in which the second equation increases. -/
def crossGradient (cap rise : ℝ → ℝ) (ν : F → EuclideanSpace ℝ (Fin 3))
    (x : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ :=
  (0, deriv cap ⟪ν x.1, x.2.1⟫_ℝ • (⟪ν x.1, x.2.1⟫_ℝ • x.2.1 - ν x.1), -deriv rise x.2.2.1,
    2 * x.2.2.2)

theorem IsCross.contDiff_crossHeight (h : IsCross cap rise) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (crossHeight cap rise ν) := by
  have h1 : ContDiff ℝ ∞ fun x : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => ⟪ν x.1, x.2.1⟫_ℝ :=
    (hν.comp contDiff_fst).inner ℝ contDiff_snd.fst
  exact ((contDiff_snd.snd.snd.pow 2).add contDiff_const).sub
    ((h.contDiff_cap.comp h1).add (h.contDiff_rise.comp contDiff_snd.snd.fst))

theorem IsCross.contDiff_crossGradient (h : IsCross cap rise) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (crossGradient cap rise ν) := by
  have h1 : ContDiff ℝ ∞ fun x : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => ⟪ν x.1, x.2.1⟫_ℝ :=
    (hν.comp contDiff_fst).inner ℝ contDiff_snd.fst
  have h2 := (contDiff_infty_iff_deriv.1 h.contDiff_cap).2.comp h1
  have h3 := (contDiff_infty_iff_deriv.1 h.contDiff_rise).2.comp
    (contDiff_snd.snd.fst : ContDiff ℝ ∞ fun x : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => x.2.2.1)
  exact contDiff_const.prodMk ((h2.smul ((h1.smul contDiff_snd.fst).sub
    (hν.comp contDiff_fst))).prodMk (h3.neg.prodMk (contDiff_const.mul contDiff_snd.snd.snd)))

theorem IsCross.fderiv_crossHeight (h : IsCross cap rise) (hν : ContDiff ℝ ∞ ν)
    (x w : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) :
    fderiv ℝ (crossHeight cap rise ν) x w = crossForm cap rise ν x w := by
  have h1 : HasFDerivAt (fun x : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => ν x.1)
      ((fderiv ℝ ν x.1).comp (.fst ℝ _ _)) x :=
    (hν.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
  have h2 := h1.inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst
  have h3 := (h.contDiff_cap.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x h2
  have h4 := (h.contDiff_rise.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd.fst
  have h5 := (((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd.snd.pow 2).add_const 1).sub (h3.add h4)
  refine (DFunLike.congr_fun h5.fderiv w).trans ?_
  simp [crossForm, -mul_eq_mul_left_iff]
  ring

/-- On the handle the second equation is regular. -/
theorem IsCross.crossForm_crossGradient_pos (h : IsCross cap rise)
    {x : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ} (hν : ‖ν x.1‖ = 1)
    (hx : x ∈ crossSpace cap rise ν V) :
    0 < crossForm cap rise ν x (crossGradient cap rise ν x) := by
  obtain ⟨-, hv, hx⟩ := hx
  set u := ⟪ν x.1, x.2.1⟫_ℝ with hu
  have h1 : crossForm cap rise ν x (crossGradient cap rise ν x) =
      (2 * x.2.2.2) ^ 2 + deriv cap u ^ 2 * (1 - u ^ 2) + deriv rise x.2.2.1 ^ 2 := by
    simp only [crossForm, crossGradient, ← hu, map_zero, inner_zero_left, inner_smul_right,
      inner_sub_right, real_inner_self_eq_norm_sq, hν]
    ring
  have h2 : |u| ≤ 1 := (abs_real_inner_le_norm _ _).trans_eq (by rw [hν, hv, one_mul])
  have h3 : 0 ≤ 1 - u ^ 2 := by nlinarith [abs_le.1 h2]
  rw [h1]
  by_contra h4
  have h5 := sq_nonneg (2 * x.2.2.2)
  have h6 := mul_nonneg (sq_nonneg (deriv cap u)) h3
  have h7 := sq_nonneg (deriv rise x.2.2.1)
  have h8 : x.2.2.2 = 0 := by nlinarith
  have h9 : deriv rise x.2.2.1 = 0 := by nlinarith
  have h10 : rise x.2.2.1 = 0 := by_contra fun h' => h.deriv_rise_ne_zero _ h' h9
  rw [h8, h10] at hx
  have h11 := h.deriv_cap_pos u (abs_le.1 h2)
  have h12 : 1 - u ^ 2 = 0 := by
    have : deriv cap u ^ 2 * (1 - u ^ 2) = 0 := by nlinarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have h13 : (u - 1) * (u + 1) = 0 := by linarith [sub_eq_zero.1 h12]
  rcases mul_eq_zero.1 h13 with h14 | h14
  · rw [sub_eq_zero.1 h14] at hx
    linarith [h.two_le_cap_one]
  · rw [eq_neg_of_add_eq_zero_left h14, h.cap_neg_one] at hx
    norm_num at hx

/-- Near each point the handle is given by a submersion. -/
theorem IsCross.exists_isLocalDefiningSubmersion (h : IsCross cap rise) (hν : ContDiff ℝ ∞ ν)
    {x : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ} (hν1 : ‖ν x.1‖ = 1)
    (hx : x ∈ crossSpace cap rise ν V) {c : ℕ} {f : F → Fin c → ℝ} (hf : IsLocalEquation V x.1 f) :
    ∃ G : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → (Fin c → ℝ) × ℝ × ℝ,
      IsLocalDefiningSubmersion (crossSpace cap rise ν V) x G ∧
        (∀ w, fderiv ℝ G x w = (fderiv ℝ f x.1 w.1, 2 * ⟪x.2.1, w.2.1⟫_ℝ,
          crossForm cap rise ν x w)) ∧ Function.Surjective (fderiv ℝ G x) := by
  obtain ⟨hf, hs, U, hU, hxU, hVU⟩ := hf
  let G : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → (Fin c → ℝ) × ℝ × ℝ := fun y =>
    (f y.1, ‖y.2.1‖ ^ 2 - 1, crossHeight cap rise ν y)
  have hG : ContDiff ℝ ∞ G := (hf.comp contDiff_fst).prodMk
    (((contDiff_snd.fst.norm_sq ℝ).sub contDiff_const).prodMk (h.contDiff_crossHeight hν))
  have hd : ∀ w, fderiv ℝ G x w = (fderiv ℝ f x.1 w.1, 2 * ⟪x.2.1, w.2.1⟫_ℝ,
      crossForm cap rise ν x w) := fun w => by
    have h1 : HasFDerivAt (fun y : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ => f y.1)
        ((fderiv ℝ f x.1).comp (.fst ℝ _ _)) x :=
      (hf.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst.norm_sq).sub_const 1
    have h3 := ((h.contDiff_crossHeight hν).differentiable (by simp) x).hasFDerivAt
    refine (DFunLike.congr_fun (h1.prodMk (h2.prodMk h3)).fderiv w).trans ?_
    exact Prod.ext rfl (Prod.ext (by simp) (h.fderiv_crossHeight hν x w))
  have hs' : Function.Surjective (fderiv ℝ G x) := fun ⟨y, α, β⟩ => by
    obtain ⟨e, rfl⟩ := hs y
    have hv : ‖x.2.1‖ = 1 := hx.2.1
    have h0 := h.crossForm_crossGradient_pos hν1 hx
    have h1 : fderiv ℝ G x (e, (α / 2) • x.2.1, 0, 0) = (fderiv ℝ f x.1 e, α,
        crossForm cap rise ν x (e, (α / 2) • x.2.1, 0, 0)) := by
      rw [hd]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      simp [inner_smul_right, hv, mul_div_cancel₀]
    have h2 : fderiv ℝ G x (crossGradient cap rise ν x) =
        (0, 0, crossForm cap rise ν x (crossGradient cap rise ν x)) := by
      rw [hd]
      refine Prod.ext (map_zero _) (Prod.ext ?_ rfl)
      simp [crossGradient, inner_smul_right, inner_sub_right, hv, real_inner_comm]
    refine ⟨(e, (α / 2) • x.2.1, 0, 0) + ((β - crossForm cap rise ν x (e, (α / 2) • x.2.1, 0, 0)) /
      crossForm cap rise ν x (crossGradient cap rise ν x)) • crossGradient cap rise ν x, ?_⟩
    rw [map_add, map_smul, h1, h2]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp [div_mul_cancel₀ _ h0.ne']
  refine ⟨G, ⟨Prod.fst ⁻¹' U, hU.preimage continuous_fst, hxU, hG.contDiffOn, ?_,
    (fderiv ℝ G x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs')⟩, hd, hs'⟩
  ext y
  have h1 : y.1 ∈ V ∧ y.1 ∈ U ↔ f y.1 = 0 ∧ y.1 ∈ U := Set.ext_iff.1 hVU y.1
  have h2 : ‖y.2.1‖ = 1 ↔ ‖y.2.1‖ ^ 2 - 1 = 0 := by
    rw [sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  have h3 : y ∈ G ⁻¹' {0} ↔ f y.1 = 0 ∧ ‖y.2.1‖ ^ 2 - 1 = 0 ∧ crossHeight cap rise ν y = 0 :=
    Prod.ext_iff.trans (and_congr_right' Prod.ext_iff)
  have h4 : y ∈ crossSpace cap rise ν V ↔ y.1 ∈ V ∧ ‖y.2.1‖ ^ 2 - 1 = 0 ∧
      crossHeight cap rise ν y = 0 := and_congr_right' (and_congr h2 sub_eq_zero.symm)
  rw [mem_inter_iff, mem_inter_iff, h3, h4, mem_preimage]
  tauto

variable [FiniteDimensional ℝ F]

/-- **The handle over a submanifold is a submanifold**, with these tangent vectors. -/
theorem isSubmanifold_crossSpace (h : IsCross cap rise) (hV : HigherBord.IsSubmanifold m V)
    (hν : ContDiff ℝ ∞ ν) (hν1 : ∀ p ∈ V, ‖ν p‖ = 1) :
    HigherBord.IsSubmanifold (m + 3) (crossSpace cap rise ν V) ∧
      ∀ x ∈ crossSpace cap rise ν V, ∀ w,
        w ∈ Submodule.span ℝ (tangentConeAt ℝ (crossSpace cap rise ν V) x) ↔
          w.1 ∈ Submodule.span ℝ (tangentConeAt ℝ V x.1) ∧ ⟪x.2.1, w.2.1⟫_ℝ = 0 ∧
            2 * x.2.2.2 * w.2.2.2 = deriv cap ⟪ν x.1, x.2.1⟫_ℝ *
              (⟪fderiv ℝ ν x.1 w.1, x.2.1⟫_ℝ + ⟪ν x.1, w.2.1⟫_ℝ) +
                deriv rise x.2.2.1 * w.2.2.1 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have key : ∀ x ∈ crossSpace cap rise ν V, ∃ (c : ℕ) (g : _ → Fin c → ℝ),
      c + (m + 3) = finrank ℝ (F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) ∧
        IsLocalEquation (crossSpace cap rise ν V) x g ∧ ∀ w, fderiv ℝ g x w = 0 ↔
          w.1 ∈ Submodule.span ℝ (tangentConeAt ℝ V x.1) ∧ ⟪x.2.1, w.2.1⟫_ℝ = 0 ∧
            crossForm cap rise ν x w = 0 := fun x hx => by
    obtain ⟨c, f, hc, hf⟩ := hV x.1 hx.1
    obtain ⟨G, hG, hd, hs⟩ := h.exists_isLocalDefiningSubmersion hν (hν1 _ hx.1) hx hf
    obtain ⟨c', g, hg, hk⟩ := hG.exists_isLocalEquation
    refine ⟨c', g, ?_, hg, fun w => ?_⟩
    · have h1 := hg.finrank_ker_add
      have h2 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ G x).toLinearMap
      rw [hk] at h1
      rw [LinearMap.range_eq_top.2 hs, finrank_top] at h2
      simp at h1 h2 ⊢
      omega
    · have h1 : fderiv ℝ g x w = 0 ↔ fderiv ℝ G x w = 0 := SetLike.ext_iff.1 hk w
      rw [h1, hd, hf.tangentConeAt_eq hx.1, Submodule.span_eq]
      simp [Prod.ext_iff]
  refine ⟨fun x hx => ?_, fun x hx w => ?_⟩
  · obtain ⟨c, g, hc, hg, -⟩ := key x hx
    exact ⟨c, g, hc, hg⟩
  · obtain ⟨c, g, -, hg, hk⟩ := key x hx
    rw [hg.tangentConeAt_eq hx, Submodule.span_eq]
    exact (hk w).trans (and_congr_right' (and_congr_right' sub_eq_zero))

/-- **The handle over a submanifold with a stable frame has a stable frame.** -/
theorem exists_frame_crossSpace (h : IsCross cap rise) (hV : HigherBord.IsSubmanifold m V)
    (hν : ContDiff ℝ ∞ ν) (hν1 : ∀ p ∈ V, ‖ν p‖ = 1)
    {f : F → (Fin (m + 2) → ℝ) →L[ℝ] F × (Fin 2 → ℝ)} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ y ∈ V, BijOn (f y) univ {v | v.1 ∈ Submodule.span ℝ (tangentConeAt ℝ V y)}) :
    ∃ f' : F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → (Fin (m + 3 + 2) → ℝ) →L[ℝ]
        (F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) × (Fin 2 → ℝ), ContDiff ℝ ∞ f' ∧
      ∀ x ∈ crossSpace cap rise ν V, BijOn (f' x) univ
        {w | w.1 ∈ Submodule.span ℝ (tangentConeAt ℝ (crossSpace cap rise ν V) x)} := by
  let E := F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ
  let e : (Fin (m + 3 + 2) → ℝ) ≃L[ℝ] (Fin (m + 2) → ℝ) × EuclideanSpace ℝ (Fin 3) :=
    .ofFinrankEq (by simp)
  let J : (F × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (.fst ℝ _ _)).prod ((ContinuousLinearMap.snd ℝ _ _).prod
      (((ContinuousLinearMap.proj 0).comp ((ContinuousLinearMap.snd ℝ _ _).comp (.fst ℝ _ _))).prod
        ((ContinuousLinearMap.proj 1).comp ((ContinuousLinearMap.snd ℝ _ _).comp (.fst ℝ _ _)))))
  let D (x : E) : E →L[ℝ] ℝ := fderiv ℝ (crossHeight cap rise ν) x
  let g := crossGradient cap rise ν
  let a (x : E) : E →L[ℝ] ℝ :=
    (innerSL ℝ x.2.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _))
  let P (x : E) : E →L[ℝ] E := .id ℝ E - (a x).smulRight (0, x.2.1, 0, 0)
  let f' (x : E) : (Fin (m + 3 + 2) → ℝ) →L[ℝ] E × (Fin 2 → ℝ) :=
    ((D x (g x) • P x - ((D x).comp (P x)).smulRight (g x)).prod
      (ContinuousLinearMap.pi ![a x, (D x).comp (P x)])).comp
        (J.comp (((f x.1).prodMap (.id ℝ _)).comp e.toContinuousLinearMap))
  let W (x : E) (z : Fin (m + 3 + 2) → ℝ) : E := J (f x.1 (e z).1, (e z).2)
  have hD : ContDiff ℝ ∞ D := (h.contDiff_crossHeight hν).fderiv_right (by simp)
  have hg : ContDiff ℝ ∞ g := h.contDiff_crossGradient hν
  have hf0 : ∀ x z, f' x z = (D x (g x) • P x (W x z) - D x (P x (W x z)) • g x,
      ![a x (W x z), D x (P x (W x z))]) := fun x z =>
    Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  refine ⟨f', contDiff_clm_apply_iff.2 fun z => ?_, fun x hx => ?_⟩
  · have hW : ContDiff ℝ ∞ fun x => W x z :=
      J.contDiff.comp (((hf.comp contDiff_fst).clm_apply contDiff_const).prodMk contDiff_const)
    have ha : ContDiff ℝ ∞ fun x => a x (W x z) := contDiff_snd.fst.inner ℝ hW.snd.fst
    have hP : ContDiff ℝ ∞ fun x => P x (W x z) := hW.sub (ha.smul
      (contDiff_const.prodMk (contDiff_snd.fst.prodMk contDiff_const)))
    have hDP := hD.clm_apply hP
    simp only [hf0]
    refine (((hD.clm_apply hg).smul hP).sub (hDP.smul hg)).prodMk (contDiff_pi.2 ?_)
    exact Fin.forall_fin_two.2 ⟨ha, hDP⟩
  have hv : ‖x.2.1‖ = 1 := hx.2.1
  have hN : 0 < D x (g x) := (h.crossForm_crossGradient_pos (hν1 _ hx.1) hx).trans_eq
    (h.fderiv_crossHeight hν x _).symm
  have ht : ∀ w, w ∈ Submodule.span ℝ (tangentConeAt ℝ (crossSpace cap rise ν V) x) ↔
      w.1 ∈ Submodule.span ℝ (tangentConeAt ℝ V x.1) ∧ a x w = 0 ∧ D x w = 0 := fun w =>
    ((isSubmanifold_crossSpace h hV hν hν1).2 x hx w).trans (and_congr_right' (and_congr_right'
      (sub_eq_zero.symm.trans (by rw [← crossForm, ← h.fderiv_crossHeight hν x w]))))
  have hag : a x (g x) = 0 := by
    change ⟪x.2.1, deriv cap ⟪ν x.1, x.2.1⟫_ℝ • (⟪ν x.1, x.2.1⟫_ℝ • x.2.1 - ν x.1)⟫_ℝ = 0
    simp [inner_smul_right, inner_sub_right, hv, real_inner_comm]
  have hav : a x (0, x.2.1, 0, 0) = 1 := by
    change ⟪x.2.1, x.2.1⟫_ℝ = 1
    simp [hv]
  have hPw : ∀ w, P x w = w - a x w • (0, x.2.1, 0, 0) := fun w => rfl
  have haP : ∀ w, a x (P x w) = 0 := fun w => by
    rw [hPw, map_sub, map_smul, hav, smul_eq_mul, mul_one, sub_self]
  have hfst : ∀ (c : ℝ) w, (D x (g x) • P x w - c • g x).1 = D x (g x) • w.1 := fun c w => by
    change D x (g x) • (w.1 - a x w • (0 : F)) - c • (0 : F) = _
    rw [smul_zero, smul_zero, sub_zero, sub_zero]
  refine ⟨fun z _ => (ht _).2 ?_, ?_, fun w hw => ?_⟩
  · have h1 : (W x z).1 ∈ Submodule.span ℝ (tangentConeAt ℝ V x.1) :=
      (hf' x.1 hx.1).mapsTo (mem_univ (e z).1)
    rw [hf0]
    refine ⟨?_, ?_, ?_⟩
    · exact hfst _ _ ▸ Submodule.smul_mem _ _ h1
    · rw [map_sub, map_smul, map_smul, haP, hag, smul_zero, smul_zero, sub_zero]
    · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  · refine ((injective_iff_map_eq_zero (f' x)).2 fun z hz => ?_).injOn
    rw [hf0] at hz
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
    have h3 : a x (W x z) = 0 := congrFun h2 0
    have h4 : D x (P x (W x z)) = 0 := congrFun h2 1
    have h5 : P x (W x z) = 0 := by
      refine (smul_eq_zero.1 (Eq.trans ?_ h1)).resolve_left hN.ne'
      rw [h4, zero_smul, sub_zero]
    rw [hPw, h3, zero_smul, sub_zero] at h5
    obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
    obtain ⟨h8, h9⟩ := Prod.ext_iff.1 h7
    obtain ⟨h10, h11⟩ := Prod.ext_iff.1 h9
    have h12 : f x.1 (e z).1 = 0 := Prod.ext h6 (funext (Fin.forall_fin_two.2 ⟨h10, h11⟩))
    have h13 : (e z).1 = 0 :=
      (hf' x.1 hx.1).injOn (mem_univ _) (mem_univ _) (h12.trans (map_zero _).symm)
    exact (map_eq_zero_iff e e.injective).1 (Prod.ext h13 h8)
  · obtain ⟨hw1, hw2, hw3⟩ := (ht w.1).1 hw
    let w₀ : E := (D x (g x))⁻¹ • (w.1 + w.2 1 • g x) + w.2 0 • (0, x.2.1, 0, 0)
    have hw₀ : w₀.1 = (D x (g x))⁻¹ • w.1.1 := by
      change (D x (g x))⁻¹ • (w.1.1 + w.2 1 • (0 : F)) + w.2 0 • (0 : F) = _
      rw [smul_zero, smul_zero, add_zero, add_zero]
    have ha₀ : a x w₀ = w.2 0 := by
      rw [map_add, map_smul, map_smul, map_add, map_smul, hw2, hag, hav]
      simp
    have hP₀ : P x w₀ = (D x (g x))⁻¹ • (w.1 + w.2 1 • g x) := by
      rw [hPw, ha₀, add_sub_cancel_right]
    have hD₀ : D x (P x w₀) = w.2 1 := by
      rw [hP₀, map_smul, map_add, map_smul, hw3, zero_add, smul_eq_mul, smul_eq_mul, mul_comm,
        mul_inv_cancel_right₀ hN.ne']
    obtain ⟨ζ, -, hζ⟩ := (hf' x.1 hx.1).surjOn
      (show (w₀.1, ![w₀.2.2.1, w₀.2.2.2]) ∈ _ from hw₀ ▸ Submodule.smul_mem _ _ hw1)
    have hW : W x (e.symm (ζ, w₀.2.1)) = w₀ := by
      change J (f x.1 (e (e.symm (ζ, w₀.2.1))).1, (e (e.symm (ζ, w₀.2.1))).2) = w₀
      rw [e.apply_symm_apply, hζ]
      rfl
    refine ⟨e.symm (ζ, w₀.2.1), mem_univ _, ?_⟩
    rw [hf0, hW, ha₀, hD₀, hP₀, smul_inv_smul₀ hN.ne', add_sub_cancel_right]
    exact Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

end SymplecticKhovanov
