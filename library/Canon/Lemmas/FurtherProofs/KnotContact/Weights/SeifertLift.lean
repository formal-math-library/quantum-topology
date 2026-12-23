/-
Diffeomorphisms near the identity carry Seifert normal fields to Seifert normal fields.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Lift
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertNormal

/-!
# Seifert normal fields and cotangent lifts

A diffeomorphism of space near the identity carries one knot to another.  Its cotangent lift carries
Seifert normal fields of the one to Seifert normal fields of the other, because the framed knots are
isotopic through the segment from the identity to the diffeomorphism.

## Main result

* `KnotContact.IsSeifertNormal.cotangentLift`
-/

open Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K₀ K₁ : SpaceKnot} {φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}

/-- The cotangent lift of the inverse moves covectors by the transpose of the derivative. -/
theorem cotangentLift_symm_apply (q p : Space) : cotangentLift φ.symm (φ q, p) =
    (q, ContinuousLinearMap.adjoint (fderiv ℝ φ q) p) := by
  refine Prod.ext (φ.symm_apply_apply q) ?_
  have h1 := adjoint_fderiv_comp φ.symm (φ q)
  rw [φ.symm_apply_apply] at h1
  obtain ⟨e, he⟩ := isInvertible_adjoint_fderiv φ.symm (φ q)
  show (ContinuousLinearMap.adjoint (fderiv ℝ φ.symm (φ q))).inverse p = _
  rw [← he] at h1 ⊢
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_eq.2 (DFunLike.congr_fun h1 p).symm

/-- Near the identity the cotangent lift carries Seifert normal fields to Seifert normal fields. -/
theorem IsSeifertNormal.cotangentLift {N : ℝ → Space} (hN : IsSeifertNormal K₁ N)
    (hK : ∀ s, φ (K₀ 0 s) = K₁ 0 s)
    (hφ : ∀ q, ‖fderiv ℝ φ q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4) :
    IsSeifertNormal K₀ fun s => direction (cotangentLift φ.symm (K₁ 0 s, N s)) := by
  let A : ℝ → Space := fun s => ContinuousLinearMap.adjoint (fderiv ℝ φ (K₀ 0 s)) (N s)
  have hA : ∀ s, KnotContact.cotangentLift φ.symm (K₁ 0 s, N s) = (K₀ 0 s, A s) := fun s => by
    rw [← hK, cotangentLift_symm_apply]
  have hA0 : ∀ s, A s ≠ 0 := fun s => by
    have h := cotangentLift_snd_ne_zero φ.symm (x := (K₁ 0 s, N s)) fun h0 => by
      have := hN.norm_eq_one s
      rw [show N s = 0 from h0, norm_zero] at this
      exact zero_ne_one this
    rwa [hA] at h
  have hdir : (fun s => direction (KnotContact.cotangentLift φ.symm (K₁ 0 s, N s))) =
      fun s => ‖A s‖⁻¹ • A s := funext fun s => by rw [hA]; rfl
  have hφc := contDiff_diffeomorph φ
  have hKc : ∀ K : SpaceKnot, ContDiff ℝ ∞ (K 0) := fun K =>
    contMDiff_iff_contDiff.1 (K.contMDiff 0)
  have hAc : ContDiff ℝ ∞ A := by
    have h1 : ContDiff ℝ ∞ fun s => KnotContact.cotangentLift φ.symm (K₁ 0 s, N s) :=
      (contDiff_cotangentLift φ.symm).comp ((hKc K₁).prodMk hN.contDiff)
    simp only [hA] at h1
    exact h1.snd
  have hderiv : ∀ s, deriv (K₁ 0) s = fderiv ℝ φ (K₀ 0 s) (deriv (K₀ 0) s) := fun s => by
    rw [show K₁ 0 = φ ∘ K₀ 0 from funext fun s => (hK s).symm]
    exact fderiv_comp_deriv s (hφc.differentiable (by simp) _) ((hKc K₀).differentiable (by simp) s)
  rw [hdir]
  have hc : ContDiff ℝ ∞ fun s => ‖A s‖⁻¹ • A s :=
    ((hAc.norm ℝ hA0).inv fun s => norm_ne_zero_iff.2 (hA0 s)).smul hAc
  have hp : Function.Periodic (fun s => ‖A s‖⁻¹ • A s) (2 * Real.pi) := fun s => by
    have : A (s + 2 * Real.pi) = A s := by
      simp only [A, hN.periodic s, K₀.periodic 0 s]
    simp only [this]
  have h1 : ∀ s, ‖‖A s‖⁻¹ • A s‖ = 1 := fun s => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hA0 s))]
  have h0 : ∀ s, ⟪‖A s‖⁻¹ • A s, deriv (K₀ 0) s⟫ = 0 := fun s => by
    rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, ← hderiv, hN.inner_deriv,
      mul_zero]
  -- the maps between the identity and `φ`
  have hinj : ∀ q x : Space, ∀ u ∈ Icc (0 : ℝ) 1, x + u • (fderiv ℝ φ q x - x) = 0 → x = 0 :=
    fun q x u hu h => by
      have h2 : ‖fderiv ℝ φ q x - x‖ ≤ 1 / 4 * ‖x‖ :=
        (fderiv ℝ φ q - ContinuousLinearMap.id ℝ Space).le_of_opNorm_le (hφ q) x
      have h3 := congrArg norm (eq_neg_of_add_eq_zero_left h)
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hu.1] at h3
      have h4 := mul_le_mul hu.2 h2 (norm_nonneg _) zero_le_one
      exact norm_le_zero_iff.1 (by linarith [norm_nonneg x])
  have hlip : ∀ x y : Space, ‖(φ x - x) - (φ y - y)‖ ≤ 1 / 4 * ‖x - y‖ := fun x y => by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x => φ x - x)
      (fun z _ => (hφc.differentiable (by simp) z).sub differentiableAt_id) (fun z _ => ?_)
      (mem_univ y) (mem_univ x)
    rw [fderiv_fun_sub (hφc.differentiable (by simp) z) differentiableAt_fun_id, fderiv_fun_id]
    exact hφ z
  let G₀ : Knot.FramedLink Space 1 := Knot.FramedLink.withFraming K₀ (fun _ s => ‖A s‖⁻¹ • A s)
    (fun _ => hc) (fun _ => hp) fun i t c => by
      obtain rfl := Subsingleton.elim 0 i
      exact ne_smul_deriv (h1 t) (h0 t) c
  let W : ℝ → Space := fun s => fderiv ℝ φ (K₀ 0 s) (‖A s‖⁻¹ • A s)
  have hWN : ∀ s, 0 < ⟪W s, N s⟫ := fun s => by
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_smul_left]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hA0 s))) (real_inner_self_pos.2 (hA0 s))
  have hKN : ∀ s, ⟪deriv (K₁ 0) s, N s⟫ = 0 := fun s => real_inner_comm (N s) _ ▸ hN.inner_deriv s
  let G₁ : Knot.FramedLink Space 1 := Knot.FramedLink.withFraming K₁ (fun _ => W)
    (fun _ => (((hφc.fderiv_right (by simp)).comp (hKc K₀)).clm_apply hc))
    (fun _ s => by
      have := hp s
      simp only [W, K₀.periodic 0 s] at this ⊢
      rw [this]) fun i t c h => by
      obtain rfl := Subsingleton.elim 0 i
      have h2 := hWN t
      rw [h, real_inner_smul_left, hKN, mul_zero] at h2
      exact lt_irrefl _ h2
  have hΓ : ∀ u t : ℝ, HasDerivAt (fun t => K₀ 0 t + u • (φ (K₀ 0 t) - K₀ 0 t))
      (deriv (K₀ 0) t + u • (fderiv ℝ φ (K₀ 0 t) (deriv (K₀ 0) t) - deriv (K₀ 0) t)) t :=
    fun u t => by
      have h2 := ((hKc K₀).differentiable (by simp) t).hasDerivAt
      exact h2.add ((((hφc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h2).sub
        h2).const_smul u)
  have hend₀ : ∀ x y : Space, x + (0 : ℝ) • y = x := fun x y => by rw [zero_smul, add_zero]
  have hend₁ : ∀ x y : Space, x + (1 : ℝ) • (y - x) = y := fun x y => by
    rw [one_smul, add_sub_cancel]
  have hiso : G₀.IsotopicB G₁ := Knot.FramedLink.isotopic_of_family G₀ G₁
    (fun u _ t => K₀ 0 t + u • (φ (K₀ 0 t) - K₀ 0 t))
    (fun u _ t => ‖A t‖⁻¹ • A t + u • (W t - ‖A t‖⁻¹ • A t))
    (fun _ => by
      have h2 := (hKc K₀).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      exact h2.add (contDiff_fst.smul ((hφc.comp h2).sub h2)))
    (fun _ => by
      have h2 := hc.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      exact h2.add (contDiff_fst.smul (((G₁.contDiff_framing 0).comp contDiff_snd).sub h2)))
    (fun u _ _ s => by simp only [K₀.periodic 0 s])
    (fun u hu _ t h => K₀.deriv_ne_zero 0 t (hinj _ _ u hu ((hΓ u t).deriv.symm.trans h)))
    (fun u hu i j s t h => by
      obtain rfl := Subsingleton.elim 0 i
      obtain rfl := Subsingleton.elim 0 j
      refine K₀.injective (sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
      have h2 : K₀ 0 s - K₀ 0 t = -(u • ((φ (K₀ 0 s) - K₀ 0 s) - (φ (K₀ 0 t) - K₀ 0 t))) := by
        rw [smul_sub, neg_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
      have h3 := congrArg norm h2
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hu.1] at h3
      have h4 := mul_le_mul hu.2 (hlip (K₀ 0 s) (K₀ 0 t)) (norm_nonneg _) zero_le_one
      linarith [norm_nonneg (K₀ 0 s - K₀ 0 t)])
    (fun u _ _ s => congrArg₂ (fun x y => x + u • (y - x)) (hp s) (G₁.periodic_framing 0 s))
    (fun u hu i t c h => by
      obtain rfl := Subsingleton.elim 0 i
      refine G₀.not_tangent 0 t c (sub_eq_zero.1 (hinj (K₀ 0 t) _ u hu ?_))
      rw [(hΓ u t).deriv] at h
      rw [map_sub, map_smul, ← sub_eq_zero.2 h]
      change ‖A t‖⁻¹ • A t - c • deriv (K₀ 0) t + u • (W t - c • fderiv ℝ φ (K₀ 0 t)
        (deriv (K₀ 0) t) - (‖A t‖⁻¹ • A t - c • deriv (K₀ 0) t)) = _
      module)
    (fun i t => by
      obtain rfl := Subsingleton.elim 0 i
      exact hend₀ _ _) (fun i t => by
      obtain rfl := Subsingleton.elim 0 i
      exact hend₀ _ _) (fun i t => by
      obtain rfl := Subsingleton.elim 0 i
      exact (hend₁ _ _).trans (hK t)) fun i t => by
      obtain rfl := Subsingleton.elim 0 i
      exact hend₁ _ _
  have hiso' : G₁.IsotopicB hN.framed := by
    refine Knot.FramedLink.isotopic_of_framing_segment G₁ hN.framed (fun _ _ => rfl)
      fun u hu i t c h => ?_
    obtain rfl := Subsingleton.elim 0 i
    have h2 : ⟪(1 - u) • W t + u • N t, N t⟫ = 0 := by
      rw [show (1 - u) • W t + u • N t = c • deriv (K₁ 0) t from h, real_inner_smul_left, hKN,
        mul_zero]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hN.norm_eq_one] at h2
    have h3 := mul_nonneg (sub_nonneg.2 hu.2) (hWN t).le
    have h4 : u = 0 := by linarith [hu.1]
    rw [h4] at h2
    linarith [hWN t]
  obtain ⟨ε₁, hε₁, h2⟩ := (hiso.trans hiso').exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, h3⟩ := hN.exists_linkingIntegral_eq_zero
  refine ⟨hc, hp, h1, h0, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε =>
    lk_eq_of_linkingIntegral_eq (m := 0) ?_⟩
  rw [Int.cast_zero, mul_zero]
  exact (h2 ε hε.1 (hε.2.le.trans (min_le_left _ _)) 0).trans
    (h3 ε hε.1 (hε.2.le.trans (min_le_right _ _)))

end KnotContact
