/-
The linking of the closed components in an oriented closure of a tangle of two circles.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.ClosureLink
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.TangleSkeleton.Reparam
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Oriented closures of two circles keep the linking

A tangle of two circles has the same Gauss linking integral as each of its oriented closures:
an isotopy of the cylinder carries the closed circles through disjoint curves, and a link that
runs along two circles in their directions consists of changes of parameter of them.

## Main results

* `FurtherTheory.TangleClosure.exists_reparam_component`: a closed circle is a component.
* `FurtherTheory.TangleClosure.linkingIntegral_eq_of_isOrientedClosure`: the invariance.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot FloerLinks.GrigsbyNi

variable {n c : ℕ}

/-- A closed curve of period `2π` as a map of the circle. -/
def onCircle (f : ℝ → EuclideanSpace ℝ (Fin 3)) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  f (Complex.arg (z : ℂ))

/-- A closed curve on the circle, read in the angle, is that curve. -/
theorem onCircle_exp {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : Function.Periodic f (2 * Real.pi)) :
    (fun t => onCircle f (Circle.exp t)) = f := by
  funext t
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  rw [onCircle, hm]
  exact hf.int_mul m t

/-- A curve that meets itself only a period apart is injective on the circle. -/
theorem onCircle_injective {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hi : ∀ a b, f a = f b → ∃ k : ℤ, a - b = k * (2 * Real.pi)) :
    Function.Injective (onCircle f) := fun z w h => by
  obtain ⟨k, hk⟩ := hi _ _ h
  rw [← Circle.exp_arg z, ← Circle.exp_arg w]
  exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩

/-- The closed circle of a tangle has period `2π`. -/
theorem periodic_closedCircle (T : BalancedTangle n c) (j : Fin c) :
    Function.Periodic (closedCircle T.circle j) (2 * Real.pi) := fun t => by
  simp only [closedCircle, mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne', T.circle_periodic j _]

/-- The closed circle of a tangle is smooth. -/
theorem contDiff_closedCircle (T : BalancedTangle n c) (j : Fin c) :
    ContDiff ℝ ∞ (closedCircle T.circle j) :=
  contDiff_closureMap.comp ((T.circle_contDiff j).comp (contDiff_const.mul contDiff_id))

/-- **A circle that a link runs along is one of its components, up to a change of parameter of
degree one.** -/
theorem exists_reparam_component (T : BalancedTangle n c) {m : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (j : Fin c)
    (hsub : ∀ t, closureMap (T.circle j t) ∈ L.carrier)
    (hrun : BalancedTangle.RunsAlong L (closureMap ∘ T.circle j) univ) :
    ∃ b, ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      ∀ t, closedCircle T.circle j t = L b (θ t) := by
  set C := closedCircle T.circle j with hC
  have hex : ∀ t, ∃ b, C t ∈ range (L b) := fun t => mem_iUnion.1 (hsub _)
  obtain ⟨b, hb⟩ := hex 0
  have hcl : ∀ b, IsClosed {t | C t ∈ range (L b)} := fun b => by
    rw [← (L.periodic b).image_Icc Real.two_pi_pos 0]
    exact ((isCompact_Icc.image (L.contDiff b).continuous).isClosed).preimage
      (contDiff_closedCircle T j).continuous
  have huniv : {t | C t ∈ range (L b)} = univ := by
    refine IsClopen.eq_univ ⟨hcl b, ?_⟩ ⟨0, hb⟩
    have hc : {t | C t ∈ range (L b)}ᶜ = ⋃ b' ∈ {b' | b' ≠ b}, {t | C t ∈ range (L b')} := by
      ext t
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
      refine ⟨fun h => ?_, fun ⟨b', hb', s, hs⟩ ⟨s', hs'⟩ =>
        hb' (L.injective (hs.trans hs'.symm)).1⟩
      obtain ⟨b', hb'⟩ := hex t
      exact ⟨b', fun e => h (e ▸ hb'), hb'⟩
    rw [← isClosed_compl_iff, hc]
    exact (toFinite _).isClosed_biUnion fun b' _ => hcl b'
  have hne : ∀ t, deriv C t ≠ 0 := fun t => by
    refine deriv_closureMap_comp_ne_zero
      (e := fun t => T.circle j ((2 * Real.pi)⁻¹ * t))
      (((T.circle_contDiff j).comp (contDiff_const.mul contDiff_id)).differentiable (by simp) t)
      (mem_ball_zero_iff.1 (T.circle_mem_openCylinder j _).1) ?_
    rw [deriv_comp_mul_left]
    exact smul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') (T.circle_deriv_ne_zero j _)
  have hinj : ∀ a a', C a = C a' → ∃ k : ℤ, a - a' = k * (2 * Real.pi) := fun a a' h => by
    obtain ⟨-, k, hk⟩ := circle_eq_of_closureMap_eq T h
    refine ⟨k, ?_⟩
    field_simp at hk
    linarith
  obtain ⟨θ, hθ, hθp, hθe⟩ := CurveReparam.exists_reparam (C := onCircle C) (D := onCircle (L b))
    (by rw [onCircle_exp (periodic_closedCircle T j)]; exact contDiff_closedCircle T j)
    (by rw [onCircle_exp (L.periodic b)]; exact L.contDiff b)
    (by rw [onCircle_exp (L.periodic b)]; exact L.deriv_ne_zero b)
    (onCircle_injective hinj) (onCircle_injective fun a a' h => (L.injective h).2)
    fun t => by
      have ht : t ∈ {t | C t ∈ range (L b)} := huniv ▸ mem_univ t
      obtain ⟨u, hu⟩ := ht
      refine ⟨u, ?_⟩
      rw [onCircle_exp (periodic_closedCircle T j), onCircle_exp (L.periodic b)]
      have hray := hrun ((2 * Real.pi)⁻¹ * t) (mem_univ _) b u hu
      have hd : deriv C t = (2 * Real.pi)⁻¹ •
          deriv (closureMap ∘ T.circle j) ((2 * Real.pi)⁻¹ * t) :=
        deriv_comp_mul_left _ (closureMap ∘ T.circle j) t
      have hsr : SameRay ℝ (deriv (L b) u) (deriv C t) :=
        hd ▸ hray.trans (SameRay.sameRay_pos_smul_right _ (inv_pos.2 Real.two_pi_pos))
          (fun h => absurd (by rw [hd, h, smul_zero]) (hne t))
      exact Prod.ext hu.symm (hsr.inv_norm_smul_eq (L.deriv_ne_zero b u) (hne t)).symm
  refine ⟨b, θ, hθ, hθp, fun t => ?_⟩
  have := hθe t
  rwa [congrFun (onCircle_exp (periodic_closedCircle T j)) t,
    congrFun (onCircle_exp (L.periodic b)) (θ t)] at this

/-- **An oriented closure of two circles has their linking.** -/
theorem linkingIntegral_eq_of_isOrientedClosure {T : BalancedTangle 0 2}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (h : T.IsOrientedClosure L) :
    linkingIntegral (L 0) (L 1) =
      linkingIntegral (closedCircle T.circle 0) (closedCircle T.circle 1) := by
  obtain ⟨T', ⟨H, ⟨hH, hdiff, h0, hfix⟩, -, hcirc⟩, hcar, -, hrun⟩ := h
  set φ := Real.smoothTransition with hφ
  have hφI : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hopen : ∀ j t, T.circle j t ∈ cylinder := fun j t =>
    ⟨Metric.ball_subset_closedBall (T.circle_mem_openCylinder j t).1,
      Ioo_subset_Icc_self (T.circle_mem_openCylinder j t).2⟩
  have hmove : ∀ u j t, H (T.circle j t, φ u) ∈ openCylinder := fun u j t => by
    obtain ⟨-, hmaps, g, -, -, hinv⟩ := hdiff _ (hφI u)
    by_contra hno
    have hy : H (T.circle j t, φ u) ∈ cylinder \ openCylinder := ⟨hmaps (hopen j t), hno⟩
    have he := hinv.1.injOn (hopen j t) hy.1 (hfix _ (hφI u) _ hy).symm
    exact hno (he ▸ T.circle_mem_openCylinder j t)
  set G : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun j u s =>
    closureMap (H (T.circle j ((2 * Real.pi)⁻¹ * s), φ u)) with hG
  have hsm : ∀ j, ContDiff ℝ 2 fun p : ℝ × ℝ => G j p.1 p.2 := fun j => by
    have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T.circle j ((2 * Real.pi)⁻¹ * p.2), φ p.1) :=
      ((T.circle_contDiff j).comp (contDiff_const.mul contDiff_snd)).prodMk
        (Real.smoothTransition.contDiff.comp contDiff_fst)
    exact (contDiff_closureMap.comp (hH.comp_contDiff hin fun p =>
      mk_mem_prod (hopen j _) (hφI _))).of_le (by norm_cast)
  have hper : ∀ j u, Function.Periodic (G j u) (2 * Real.pi) := fun j u s => by
    simp only [hG, mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne', T.circle_periodic j _]
  have hne : ∀ u s t, G 0 u s ≠ G 1 u t := fun u s t he => by
    obtain ⟨-, -, g, -, -, hinv⟩ := hdiff _ (hφI u)
    have h' := hinv.1.injOn (hopen _ _) (hopen _ _) (eq_of_closureMap_eq
      (mem_ball_zero_iff.1 (hmove u 0 _).1) (mem_ball_zero_iff.1 (hmove u 1 _).1)
      (Ioo_subset_Ico_self (hmove u 0 _).2) (Ioo_subset_Ico_self (hmove u 1 _).2) he)
    exact absurd (circle_eq_of_closureMap_eq T (congrArg closureMap h')).1 (by decide)
  have hG0 : ∀ j, G j 0 = closedCircle T.circle j := fun j => funext fun s => by
    simp only [hG, hφ, Real.smoothTransition.zero, closedCircle, h0 _ (hopen j _)]
  have hG1 : ∀ j, G j 1 = closedCircle T'.circle j := fun j => funext fun s => by
    simp only [hG, hφ, Real.smoothTransition.one, closedCircle, hcirc]
  rw [← hG0 0, ← hG0 1,
    linkingIntegral_eq_of_contDiff_family (hsm 0) (hsm 1) (hper 0) (hper 1) hne 0 1, hG1, hG1]
  have hsub : ∀ j t, closureMap (T'.circle j t) ∈ L.carrier := fun j t =>
    hcar ▸ mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))
  obtain ⟨b₀, θ₀, hθ₀, hp₀, he₀⟩ := exists_reparam_component T' L 0 (hsub 0) (hrun 0)
  obtain ⟨b₁, θ₁, hθ₁, hp₁, he₁⟩ := exists_reparam_component T' L 1 (hsub 1) (hrun 1)
  have hb : b₀ ≠ b₁ := by
    rintro rfl
    obtain ⟨y, hy, hLy⟩ := (L.periodic b₀).exists_mem_Ico Real.two_pi_pos (θ₁ 0) (θ₀ 0)
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc Real.two_pi_pos.le hθ₀.continuous.continuousOn
      (show y ∈ Icc (θ₀ 0) (θ₀ (2 * Real.pi)) by
        have := hp₀ 0
        rw [zero_add] at this
        exact ⟨hy.1, this ▸ hy.2.le⟩)
    have he : closedCircle T'.circle 0 x = closedCircle T'.circle 1 0 := by
      rw [he₀, he₁, hx, hLy]
    exact absurd (circle_eq_of_closureMap_eq T' he).1 (by decide)
  have hLne : ∀ i i' : Fin 2, i ≠ i' → ∀ s t, L i s ≠ L i' t := fun i i' hi s t e =>
    hi (L.injective e).1
  have hsmL : ∀ i, ContDiff ℝ 2 (L i) := fun i => (L.contDiff i).of_le (by norm_cast)
  rw [show closedCircle T'.circle 0 = fun t => L b₀ (θ₀ t) from funext he₀,
    show closedCircle T'.circle 1 = fun t => L b₁ (θ₁ t) from funext he₁,
    linkingIntegral_comp_comp (hsmL b₀) (hsmL b₁) (L.periodic b₀) (L.periodic b₁)
      (hLne _ _ hb) (hθ₀.of_le (by norm_cast)) (hθ₁.of_le (by norm_cast)) hp₀ hp₁]
  fin_cases b₀ <;> fin_cases b₁
  · exact absurd rfl hb
  · rfl
  · exact linkingIntegral_symm ((L.contDiff 0).of_le (by norm_cast))
      ((L.contDiff 1).of_le (by norm_cast)) (hLne 0 1 (by decide))
  · exact absurd rfl hb

end TangleClosure

end FurtherTheory

end
