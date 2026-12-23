/-
A diffeomorphism of the ends of the conifold transition that is not close to symplectic.
-/
import Canon.Lemmas.Geometry.Conifold.Transition

/-!
# The conifold transition cannot be arbitrary

The opposite covectors of the three-sphere, carried over by the conifold transition, are a second
diffeomorphism of the complements of the zero sections that matches the radial flows.  It reverses
the canonical form, and so it is not close to symplectic, however far out.

## Main results

* `FurtherProofs.exists_transition_not_close`
-/

open ConifoldTransition Real Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs

/-- **The transition cannot be arbitrary.**  There is a diffeomorphism `Ψ` of the complements of the
zero sections that matches the radial flows but is close to symplectic for no form `η` that is
asymptotic to the form of the cone: the difference of `Ψ^*η` from the canonical form `ω₀`, moved by
the Liouville flow from the level `e^s` to the unit cosphere bundle, is at least `e^s` on some
tangent vectors of norm at most one, for all large `s`. -/
theorem exists_transition_not_close :
    let E₀ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      {x | x ∈ cotangentSphere ∧ x.2 ≠ 0}
    ∃ Ψ : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
      ContDiffOn ℝ ∞ Ψ E₀ ∧ BijOn Ψ E₀ (resolvedConifold \ zeroSection) ∧
      (∃ Φ, ContDiffOn ℝ ∞ Φ (resolvedConifold \ zeroSection) ∧
        InvOn Φ Ψ E₀ (resolvedConifold \ zeroSection)) ∧
      (∀ s, ∀ x ∈ E₀, Ψ (liouvilleFlow s x) = conifoldFlow s (Ψ x)) ∧
      ∀ η, IsAsymptoticToConeForm η → ∃ s₀, ∀ s ≥ s₀, ∀ a ∈ cotangentSphere, ‖a.2‖ = 1 →
        ∃ u ∈ cotangentSphereTangent a, ∃ v ∈ cotangentSphereTangent a, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧
          exp s ≤ |pullbackTwoForm (liouvilleFlow s)
            (fun x => pullbackTwoForm Ψ η x - canonicalForm x) a ![u, v]| := by
  intro E₀
  let N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (-ContinuousLinearMap.snd ℝ _ _)
  have hN : ∀ x, N x = (x.1, -x.2) := fun x => rfl
  have hNN : ∀ x, N (N x) = x := fun x => by simp [hN]
  have hNE : ∀ x ∈ E₀, N x ∈ E₀ := fun x hx =>
    ⟨⟨hx.1.1, by simp [hN, inner_neg_right, hx.1.2]⟩, neg_ne_zero.2 hx.2⟩
  have hinv : InvOn (fun y => N (conifoldInverse y)) (fun x => conifoldMap (N x)) E₀
      (resolvedConifold \ zeroSection) :=
    ⟨fun x hx => by
      simp only [conifoldInverse_conifoldMap (hNE x hx).1 (hNE x hx).2, hNN],
      fun y hy => by
        simp only [hNN]
        exact (conifoldMap_conifoldInverse hy).2.2⟩
  have hΨ : ∀ x ∈ E₀, HasFDerivAt (fun x => conifoldMap (N x))
      ((fderiv ℝ conifoldMap (N x)).comp N) x := fun x hx =>
    ((contDiffAt_conifoldMap (hNE x hx).1 (hNE x hx).2).differentiableAt
      (by simp)).hasFDerivAt.comp x N.hasFDerivAt
  refine ⟨fun x => conifoldMap (N x), fun x hx => ((contDiffAt_conifoldMap (hNE x hx).1
    (hNE x hx).2).comp x N.contDiff.contDiffAt).contDiffWithinAt, hinv.bijOn
      (fun x hx => conifoldMap_mem (hNE x hx).1 (hNE x hx).2)
      fun y hy => hNE _ ⟨(conifoldMap_conifoldInverse hy).1, (conifoldMap_conifoldInverse hy).2.1⟩,
    ⟨_, fun y hy => (N.contDiff.contDiffAt.comp y (contDiffAt_conifoldInverse fun e => hy.2
      ⟨hy.1, e⟩)).contDiffWithinAt, hinv⟩, fun s x _ => ?_, ?_⟩
  · rw [← conifoldMap_liouvilleFlow]
    exact congrArg conifoldMap (by simp [hN, liouvilleFlow])
  rintro η ⟨ε, hε, h⟩
  obtain ⟨C, hC⟩ := h 0
  refine ⟨max 0 (C / ε), fun s hs a ha hp => ?_⟩
  have hs0 : 0 ≤ s := (le_max_left _ _).trans hs
  have hCs : C ≤ exp (ε * s) := by
    have h1 := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hs)
    linarith [add_one_le_exp (ε * s)]
  have ha' : a ∈ E₀ := ⟨ha, fun h => by simp [h] at hp⟩
  let L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (exp s • ContinuousLinearMap.snd ℝ _ _)
  have hL : ∀ x, HasFDerivAt (liouvilleFlow s) L x := fun x => L.hasFDerivAt
  have hLN : ∀ x, L (N x) = N (L x) := fun x => by simp [L, hN]
  have hLE : L a ∈ E₀ := ⟨⟨ha.1, by simp [L, real_inner_smul_right, ha.2]⟩,
    smul_ne_zero (exp_pos s).ne' ha'.2⟩
  have hpp : ⟪a.2, a.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : ⟪a.1, a.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha.1, one_pow]
  have hu : (0, a.2) ∈ cotangentSphereTangent a := ⟨by simp, by simp [ha.2]⟩
  have hv : (a.2, -a.1) ∈ cotangentSphereTangent a :=
    ⟨ha.2, by simp [inner_neg_right, hp, ha.1]⟩
  refine ⟨(0, a.2), hu, (a.2, -a.1), hv, by simp [hp], by simp [hp, ha.1], ?_⟩
  have hT : ∀ w ∈ cotangentSphereTangent a, N (L w) ∈ cotangentSphereTangent (N (L a)) :=
    fun w hw => ⟨hw.1, by
      have h1 := hw.2
      simp only [hN, L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        smul_apply, ContinuousLinearMap.coe_snd', inner_neg_right,
        real_inner_smul_right]
      linear_combination -exp s * h1⟩
  have h1 := conifoldDiscrepancy_tangent η (hNE _ hLE).1 (hNE _ hLE).2 (hT _ hu) (hT _ hv)
  have h2 : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η) (N a) ![N (0, a.2),
      N (a.2, -a.1)] = conifoldDiscrepancy η (N (L a)) ![N (L (0, a.2)), N (L (a.2, -a.1))] := by
    rw [pullbackTwoForm_apply, (hL _).fderiv, hLN, hLN, ← hLN a]
    rfl
  have h3 : |pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η) (N a) ![N (0, a.2),
      N (a.2, -a.1)]| ≤ exp s := by
    have h4 := hC s hs0 (N a) (hNE a ha').1 (by simp [hN, hp])
    rw [norm_iteratedFDeriv_zero] at h4
    refine ((pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η) (N a)).le_opNorm _).trans ?_
    rw [Fin.prod_univ_two]
    have h5 : ‖N (0, a.2)‖ = 1 := by simp [hN, hp]
    have h6 : ‖N (a.2, -a.1)‖ = 1 := by simp [hN, hp, ha.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h5, h6, mul_one]
    refine h4.trans ((mul_le_mul_of_nonneg_right hCs (exp_pos _).le).trans_eq ?_)
    rw [← exp_add]
    congr 1
    ring
  rw [h2, h1] at h3
  rw [pullbackTwoForm_apply, (hL a).fderiv, ContinuousAlternatingMap.sub_apply,
    pullbackTwoForm_apply, show liouvilleFlow s a = L a from rfl, (hΨ _ hLE).fderiv]
  simp only [canonicalForm_apply, ContinuousLinearMap.comp_apply] at h3 ⊢
  have h7 : ⟪(L (0, a.2)).2, (L (a.2, -a.1)).1⟫ - ⟪(L (a.2, -a.1)).2, (L (0, a.2)).1⟫ = exp s := by
    simp [L, real_inner_smul_left, hp]
  have h8 : ⟪(N (L (0, a.2))).2, (N (L (a.2, -a.1))).1⟫ -
      ⟪(N (L (a.2, -a.1))).2, (N (L (0, a.2))).1⟫ = -exp s := by
    rw [← h7]
    simp only [hN, inner_neg_left]
    ring
  rw [h8] at h3
  rw [h7]
  have h9 := (abs_le.1 h3).2
  rw [le_abs]
  right
  linarith

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
