/-
The canonical form and the discrepancy of a Kähler form in the chart at the ends of a conormal.
-/
import Canon.Lemmas.Analysis.AlternatingBilinear
import Canon.Lemmas.Analysis.DerivBound
import Canon.Lemmas.Geometry.Conifold.Chart
import Canon.Lemmas.Geometry.Conifold.Transition

/-!
# Two-forms in the chart at the ends of a conormal

The canonical form and the pullback of a Kähler form by the transition, read in the chart, are
fields of bilinear maps `Ω₀` and `Ω₀ + β`.  Both are closed and periodic.  In the coordinate `s`
the field `exp (-s) Ω₀` is invariant, hence bounded with all derivatives and uniformly
nondegenerate over compact cross-sections, and for an asymptotically conical form all derivatives
of `β` are `O (exp ((1 - ε) s))`.

## Main definitions

* `ConifoldTransition.pullbackBilinear`: a two-form pulled back by a linear map, as a bilinear map.
* `ConifoldTransition.chartRadial`: the coordinate `s`.

## Main results

* `ConifoldTransition.exists_chartForms`: the two fields and their properties.
-/

open scoped RealInnerProductSpace ContDiff Topology Nat
open Real Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace ConifoldTransition

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A two-form pulled back by a linear map, as a bilinear map. -/
def pullbackBilinear (L : X →L[ℝ] V) : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ X (V →L[ℝ] ℝ) (X →L[ℝ] ℝ)
      ((ContinuousLinearMap.compL ℝ X V ℝ).flip L)).comp
    (((ContinuousLinearMap.compL ℝ X V (V →L[ℝ] ℝ)).flip L).comp
      ((ContinuousLinearMap.compL ℝ V (V [⋀^Fin 1]→L[ℝ] ℝ) (V →L[ℝ] ℝ)
          (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
            (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap))

theorem pullbackBilinear_apply (L : X →L[ℝ] V) (ξ : V [⋀^Fin 2]→L[ℝ] ℝ) (a b : X) :
    pullbackBilinear L ξ a b = ξ ![L a, L b] := by
  simp [pullbackBilinear, ContinuousAlternatingMap.ofSubsingletonLIE]
  exact congrArg ξ (funext fun i => by fin_cases i <;> rfl)

theorem pullbackBilinear_antisymm (L : X →L[ℝ] V) (ξ : V [⋀^Fin 2]→L[ℝ] ℝ) (a b : X) :
    pullbackBilinear L ξ b a = -pullbackBilinear L ξ a b := by
  rw [pullbackBilinear_apply, pullbackBilinear_apply]
  refine Eq.trans (congrArg ξ (funext fun i => by fin_cases i <;> rfl))
    (ξ.toAlternatingMap.map_swap ![L a, L b] (i := 0) (j := 1) (by decide))

theorem contDiff_pullbackBilinear :
    ContDiff ℝ ∞ fun L : X →L[ℝ] V => pullbackBilinear L := by
  unfold pullbackBilinear
  refine ContDiff.clm_comp ?_ (ContDiff.clm_comp ?_ contDiff_const)
  · exact (ContinuousLinearMap.compL ℝ X (V →L[ℝ] ℝ) (X →L[ℝ] ℝ)).contDiff.comp
      (ContinuousLinearMap.compL ℝ X V ℝ).flip.contDiff
  · exact (ContinuousLinearMap.compL ℝ X V (V →L[ℝ] ℝ)).flip.contDiff

/-- The bilinear map of a pullback gives back the form. -/
theorem toTwoForm_pullbackBilinear (L : X →L[ℝ] V) (ξ : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ContinuousLinearMap.toTwoForm (pullbackBilinear L ξ) = ξ.compContinuousLinearMap L := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl,
    ContinuousLinearMap.toTwoForm_apply (pullbackBilinear_antisymm L ξ), pullbackBilinear_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg ξ (funext fun i => by fin_cases i <;> rfl)

variable {f : X → V} {η : V → V [⋀^Fin 2]→L[ℝ] ℝ}

/-- A smooth form pulled back by a smooth map is smooth. -/
theorem contDiffAt_pullbackBilinear {a : X} (hη : ContDiffAt ℝ ∞ η (f a))
    (hf : ContDiffAt ℝ ∞ f a) :
    ContDiffAt ℝ ∞ (fun y => pullbackBilinear (fderiv ℝ f y) (η (f y))) a :=
  ((contDiff_pullbackBilinear (V := V) (X := X)).contDiffAt.comp a
    (hf.fderiv_right (by simp))).clm_apply
    (hη.comp a hf)

/-- A smooth form pulled back by a smooth map is a smooth form. -/
theorem contDiffAt_pullbackTwoForm {a : X} (hη : ContDiffAt ℝ ∞ η (f a))
    (hf : ContDiffAt ℝ ∞ f a) : ContDiffAt ℝ ∞ (pullbackTwoForm f η) a := by
  rw [show pullbackTwoForm f η = fun y => ContinuousLinearMap.toTwoForm
      (pullbackBilinear (fderiv ℝ f y) (η (f y))) from
    funext fun y => (toTwoForm_pullbackBilinear _ _).symm]
  exact ContinuousLinearMap.toTwoForm.contDiff.contDiffAt.comp a
    (contDiffAt_pullbackBilinear hη hf)

/-- A pullback is closed where the form is closed on the image of the differential. -/
theorem fderiv_pullbackBilinear_cyclic {x : X} (hη : ContDiff ℝ ∞ η) (hf : ContDiff ℝ ∞ f)
    (hcl : ∀ a b c,
      extDeriv η (f x) ![fderiv ℝ f x a, fderiv ℝ f x b, fderiv ℝ f x c] = 0) (a b c : X) :
    fderiv ℝ (fun y => pullbackBilinear (fderiv ℝ f y) (η (f y))) x a b c +
      fderiv ℝ (fun y => pullbackBilinear (fderiv ℝ f y) (η (f y))) x b c a +
      fderiv ℝ (fun y => pullbackBilinear (fderiv ℝ f y) (η (f y))) x c a b = 0 := by
  rw [← ContinuousLinearMap.extDeriv_toTwoForm
    ((contDiffAt_pullbackBilinear hη.contDiffAt hf.contDiffAt).differentiableAt (by simp))
    (fun y u v => pullbackBilinear_antisymm _ _ u v), Manifold.extDeriv_self]
  simp only [toTwoForm_pullbackBilinear]
  refine (DFunLike.congr_fun
      (extDeriv_pullback (hη.differentiable (by simp) _) hf.contDiffAt minSmoothness_two_le)
      ![a, b, c]).trans ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (congrArg _ (funext fun i => by fin_cases i <;> rfl)).trans (hcl a b c)

end Linear

section Family

universe u

variable {X V F G : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Bounds on the derivatives of a family of functions, uniform in the parameter, pass to its
composition with a fixed map followed by a fixed field of linear maps. -/
theorem exists_norm_iteratedFDeriv_apply_comp_le {W : X → F →L[ℝ] G} {Γ : X → V}
    {P : ℝ → V → F} {O : Set V} {S : Set X} {w : ℝ → ℝ} (hO : IsOpen O) (hW : ContDiff ℝ ∞ W)
    (hΓ : ContDiff ℝ ∞ Γ) (hΓO : ∀ x, Γ x ∈ O) (hP : ∀ σ, ContDiffOn ℝ ∞ (P σ) O)
    (hw : ∀ σ, 0 ≤ w σ) {k : ℕ} (hWb : DerivBoundOn k (fun _ => 1) W S)
    (hΓb : DerivBoundOn k (fun _ => 1) (fderiv ℝ Γ) S)
    (hPb : ∀ i, ∃ C, ∀ σ, 0 ≤ σ → ∀ y ∈ S, ‖iteratedFDeriv ℝ i (P σ) (Γ y)‖ ≤ C * w σ) :
    ∃ C, ∀ σ, 0 ≤ σ → ∀ y ∈ S,
      ‖iteratedFDeriv ℝ k (fun x => W x (P σ (Γ x))) y‖ ≤ C * w σ := by
  obtain ⟨A, hA0, hA⟩ := hWb.exists_le fun _ _ => zero_le_one
  obtain ⟨D, hD0, hD⟩ := hΓb.exists_le fun _ _ => zero_le_one
  choose C hC using hPb
  set C' := ∑ i ∈ Finset.range (k + 1), |C i| with hC'
  refine ⟨∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * A * ((k - i)! * C' * (D + 1) ^ (k - i)), fun σ hσ y hy => ?_⟩
  have hcomp : ContDiff ℝ ∞ fun x => P σ (Γ x) :=
    (hP σ).comp_contDiff hΓ fun x => hΓO x
  refine (norm_iteratedFDeriv_clm_apply hW hcomp y (mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : ‖iteratedFDeriv ℝ i W y‖ ≤ A := by simpa using hA i hik y hy
  have h2 : ‖iteratedFDeriv ℝ (k - i) (fun x => P σ (Γ x)) y‖ ≤
      (k - i)! * (C' * w σ) * (D + 1) ^ (k - i) := by
    refine norm_iteratedFDeriv_comp_le' (N := ∞) (Set.range_subset_iff.2 hΓO) hO.uniqueDiffOn
      (hP σ) hΓ (WithTop.coe_le_coe.2 le_top) y (fun j hj => ?_) fun j hj hjk => ?_
    · rw [iteratedFDerivWithin_of_isOpen j hO (hΓO y)]
      refine (hC j σ hσ y hy).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (hw σ))
      exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      refine ((hD l (by omega) y hy).trans ?_).trans (le_self_pow₀ (by linarith) (by omega))
      linarith
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i W y‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun x => P σ (Γ x)) y‖
      ≤ (k.choose i : ℝ) * A * ((k - i)! * (C' * w σ) * (D + 1) ^ (k - i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
          (by positivity)
    _ = (k.choose i : ℝ) * A * ((k - i)! * C' * (D + 1) ^ (k - i)) * w σ := by ring

end Family

/-! ### The cotangent bundle -/

/-- The canonical form is nondegenerate on the tangent spaces of `T^*S³`. -/
theorem eq_zero_of_canonicalForm_eq_zero
    {a w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a ∈ cotangentSphere)
    (hw : w ∈ cotangentSphereTangent a)
    (h : ∀ w' ∈ cotangentSphereTangent a, canonicalForm a ![w, w'] = 0) : w = 0 := by
  have hu : w.1 = 0 := by
    have := h (0, w.1) ⟨inner_zero_right _, by simp [hw.1]⟩
    simpa [canonicalForm_apply] using this
  have hq : ⟪a.1, w.2⟫ = 0 := by simpa [hu] using hw.2
  refine Prod.ext hu ?_
  have := h (w.2, (-⟪w.2, a.2⟫) • a.1) ⟨hq, by
    simp [inner_smul_right, ha.1]⟩
  simpa [canonicalForm_apply, hu] using this

/-- An injective linear map from a six-dimensional space into a tangent space of `T^*S³` is onto
it. -/
theorem exists_eq_of_injective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hX : Module.finrank ℝ X = 6)
    {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a ∈ cotangentSphere)
    {L : X →L[ℝ] EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hL : Function.Injective L) (hmem : ∀ v, L v ∈ cotangentSphereTangent a)
    {w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hw : w ∈ cotangentSphereTangent a) : ∃ v, L v = w := by
  set Q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ × ℝ :=
    ((innerₛₗ ℝ a.1).comp (LinearMap.fst ℝ _ _)).prod
      ((innerₛₗ ℝ a.2).comp (LinearMap.fst ℝ _ _) + (innerₛₗ ℝ a.1).comp (LinearMap.snd ℝ _ _))
    with hQdef
  have hQ : ∀ v, Q v = (⟪a.1, v.1⟫, ⟪v.1, a.2⟫ + ⟪a.1, v.2⟫) := fun v => by
    simp [hQdef, real_inner_comm v.1 a.2]
  have hker : ∀ v, v ∈ LinearMap.ker Q ↔ v ∈ cotangentSphereTangent a := fun v => by
    rw [LinearMap.mem_ker, hQ]
    simp [cotangentSphereTangent]
  have hsurj : Function.Surjective Q := fun p => ⟨(p.1 • a.1, p.2 • a.1), by
    rw [hQ]
    simp [inner_smul_left, inner_smul_right, ha.1, ha.2]⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker Q
  rw [LinearMap.range_eq_top.2 hsurj] at hdim
  simp at hdim
  have heq : LinearMap.range L.toLinearMap = LinearMap.ker Q :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact (hker _).2 (hmem v))
      (by rw [LinearMap.finrank_range_of_inj hL, hX]; omega)
  exact LinearMap.mem_range.1 (heq ▸ (hker w).2 hw : w ∈ LinearMap.range L.toLinearMap)

/-- The Liouville flow commutes with the retraction onto `T^*S³` in the covector. -/
theorem cotangentRetraction_liouvilleFlow_snd (σ : ℝ)
    (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    (cotangentRetraction (liouvilleFlow σ b)).2 = exp σ • (cotangentRetraction b).2 := by
  simp only [cotangentRetraction, liouvilleFlow, inner_smul_right, smul_sub, smul_smul]
  congr 2
  ring

/-- The discrepancy is smooth where the retraction reaches a nonzero covector. -/
theorem contDiffAt_conifoldDiscrepancy
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η)
    {b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hb : b.1 ≠ 0)
    (hp : (cotangentRetraction b).2 ≠ 0) : ContDiffAt ℝ ∞ (conifoldDiscrepancy η) b := by
  have hc : ContDiff ℝ ∞ canonicalForm := by
    rw [canonicalForm_eq_const]
    exact contDiff_const
  exact (contDiffAt_pullbackTwoForm hη.contDiffAt
      ((contDiffAt_conifoldMap (cotangentRetraction_mem hb) hp).comp b
        (contDiffAt_cotangentRetraction hb))).sub
    (contDiffAt_pullbackTwoForm hc.contDiffAt (contDiffAt_cotangentRetraction hb))

/-- The coordinate `s` of the chart. -/
def chartRadial : ℝ × ℂ × ℝ × ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).comp
    ((ContinuousLinearMap.snd ℝ ℂ (ℝ × ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ × ℂ)))

@[simp] theorem chartRadial_apply (x : ℝ × ℂ × ℝ × ℂ) : chartRadial x = x.2.2.1 := rfl

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)}

/-- Full turns do not change the chart. -/
theorem IsKnotFrame.chartMap_add_int_mul (hF : IsKnotFrame γ T e₁ e₂) (x : ℝ × ℂ × ℝ × ℂ)
    (k : ℤ) : chartMap γ T e₁ e₂ (x + (k * (2 * π), 0, 0, 0)) = chartMap γ T e₁ e₂ x := by
  simp only [chartMap, chartVector, chartBase, normalPoint, stereoVector, Prod.fst_add,
    Prod.snd_add, add_zero, hF.periodic_curve.int_mul k x.1, hF.periodic_tangent.int_mul k x.1,
    hF.periodic_normal₁.int_mul k x.1, hF.periodic_normal₂.int_mul k x.1]

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
  ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The forms in the chart.** -/
theorem exists_chartForms (hη : IsKahlerForm η) (hinf : IsAsymptoticToConeForm η)
    (hF : IsKnotFrame γ T e₁ e₂) :
    ∃ (r ε : ℝ)
      (Ω₀ β : ℝ × ℂ × ℝ × ℂ → (ℝ × ℂ × ℝ × ℂ) →L[ℝ] (ℝ × ℂ × ℝ × ℂ) →L[ℝ] ℝ),
      0 < r ∧ r ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
      (∀ x : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ < r →
        Function.Injective (fderiv ℝ (chartMap γ T e₁ e₂) x)) ∧
      (∀ x x' : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ < r → ‖x'.2.1‖ < r →
        chartMap γ T e₁ e₂ x = chartMap γ T e₁ e₂ x' →
          x.2 = x'.2 ∧ ∃ k : ℤ, x.1 - x'.1 = k * (2 * π)) ∧
      (ContDiff ℝ ∞ Ω₀ ∧ (∀ x a b, Ω₀ x b a = -Ω₀ x a b) ∧
        (∀ x a b c, fderiv ℝ Ω₀ x a b c + fderiv ℝ Ω₀ x b c a + fderiv ℝ Ω₀ x c a b = 0) ∧
        ∀ x, Ω₀ (x + (2 * π, 0, 0, 0)) = Ω₀ x) ∧
      (ContDiff ℝ ∞ β ∧ (∀ x a b, β x b a = -β x a b) ∧
        (∀ x a b c, fderiv ℝ β x a b c + fderiv ℝ β x b c a + fderiv ℝ β x c a b = 0) ∧
        ∀ x, β (x + (2 * π, 0, 0, 0)) = β x) ∧
      (∀ x a b, Ω₀ x a b = canonicalForm (chartMap γ T e₁ e₂ x)
        ![fderiv ℝ (chartMap γ T e₁ e₂) x a, fderiv ℝ (chartMap γ T e₁ e₂) x b]) ∧
      (∀ x a b, Ω₀ x a b + β x a b = η (conifoldMap (chartMap γ T e₁ e₂ x))
        ![fderiv ℝ (fun y => conifoldMap (chartMap γ T e₁ e₂ y)) x a,
          fderiv ℝ (fun y => conifoldMap (chartMap γ T e₁ e₂ y)) x b]) ∧
      (∀ N, DerivBoundOn N (fun _ => 1) (fun x => exp (-x.2.2.1) • Ω₀ x)
        {x | 0 ≤ x.2.2.1 ∧ ‖x.2.1‖ ≤ r / 2 ∧ ‖x.2.2.2‖ ≤ 2}) ∧
      (∃ c > 0, ∀ x ∈ {x : ℝ × ℂ × ℝ × ℂ | 0 ≤ x.2.2.1 ∧ ‖x.2.1‖ ≤ r / 2 ∧ ‖x.2.2.2‖ ≤ 2},
        ∀ u, c * ‖u‖ ≤ ‖exp (-x.2.2.1) • Ω₀ x u‖) ∧
      ∀ N, DerivBoundOn N (fun x => exp ((1 - ε) * chartRadial x)) β
        {x | 0 ≤ x.2.2.1 ∧ ‖x.2.1‖ ≤ r / 2 ∧ ‖x.2.2.2‖ ≤ 2} := by
  obtain ⟨r, hr, hr1, himm, hinj⟩ := hF.exists_chart_radius
  obtain ⟨ε₀, hε₀, hdec⟩ := hinf
  set Γ := chartMap γ T e₁ e₂ with hΓdef
  set H := fun y => conifoldMap (Γ y) with hHdef
  set Ω₀ := fun x => pullbackBilinear (fderiv ℝ Γ x) (canonicalForm (Γ x)) with hΩdef
  set Ξ := fun x => pullbackBilinear (fderiv ℝ H x) (η (H x)) with hΞdef
  set K : Set (ℝ × ℂ × ℝ × ℂ) := Set.Icc 0 (2 * π) ×ˢ
    Metric.closedBall (0 : ℂ) (r / 2) ×ˢ ({0} : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 2 with hKdef
  set S₀ : Set (ℝ × ℂ × ℝ × ℂ) :=
    {x | x.2.2.1 = 0 ∧ ‖x.2.1‖ ≤ r / 2 ∧ ‖x.2.2.2‖ ≤ 2} with hS₀def
  -- the maps
  have hΓ : ContDiff ℝ ∞ Γ := hF.contDiff_chartMap
  have hΓd : Differentiable ℝ Γ := hΓ.differentiable (by simp)
  have hp : ∀ x, (Γ x).2 ≠ 0 := hF.chartMap_snd_ne_zero
  have hcs : ∀ x, Γ x ∈ cotangentSphere := fun x => (hF.chartMap_mem x).1
  have htan : ∀ x a, fderiv ℝ Γ x a ∈ cotangentSphereTangent (Γ x) := fun x a =>
    fderiv_mem_cotangentSphereTangent (hΓd x) (Eventually.of_forall hcs) a
  have hH : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.2 fun x =>
    (contDiffAt_conifoldMap (hcs x) (hp x)).comp x hΓ.contDiffAt
  have hdH : ∀ x a, fderiv ℝ H x a = fderiv ℝ conifoldMap (Γ x) (fderiv ℝ Γ x a) := fun x a => by
    rw [hHdef, fderiv_fun_comp x
      ((contDiffAt_conifoldMap (hcs x) (hp x)).differentiableAt (by simp)) (hΓd x)]
    rfl
  have hcan : ContDiff ℝ ∞ canonicalForm := by
    rw [canonicalForm_eq_const]
    exact contDiff_const
  have hΩs : ContDiff ℝ ∞ Ω₀ := contDiff_iff_contDiffAt.2 fun x =>
    contDiffAt_pullbackBilinear hcan.contDiffAt hΓ.contDiffAt
  have hΞs : ContDiff ℝ ∞ Ξ := contDiff_iff_contDiffAt.2 fun x =>
    contDiffAt_pullbackBilinear hη.1.contDiffAt hH.contDiffAt
  have hΩcl : ∀ x a b c,
      fderiv ℝ Ω₀ x a b c + fderiv ℝ Ω₀ x b c a + fderiv ℝ Ω₀ x c a b = 0 := fun x a b c =>
    fderiv_pullbackBilinear_cyclic hcan hΓ (fun u v w => by
      rw [canonicalForm_eq_const]
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]) a b c
  have hΞcl : ∀ x a b c, fderiv ℝ Ξ x a b c + fderiv ℝ Ξ x b c a + fderiv ℝ Ξ x c a b = 0 :=
    fun x a b c => fderiv_pullbackBilinear_cyclic hη.1 hH (fun u v w => by
      have hmem : ∀ u, fderiv ℝ H x u ∈ resolvedConifoldTangent (H x) := fun u => by
        rw [hdH]
        exact fderiv_conifoldMap_mem (hcs x) (hp x) (htan x u)
      exact (hη.2 (H x) (conifoldMap_mem (hcs x) (hp x)).1).1 _ (hmem u) _ (hmem v) _ (hmem w))
      a b c
  -- full turns
  have hturn : ∀ (k : ℤ) x, Γ (x + (k * (2 * π), 0, 0, 0)) = Γ x :=
    fun k x => hF.chartMap_add_int_mul x k
  have hdturn : ∀ (k : ℤ) x,
      fderiv ℝ Γ (x + (k * (2 * π), 0, 0, 0)) = fderiv ℝ Γ x := fun k x => by
    rw [← fderiv_comp_add_right, show (fun y => Γ (y + (k * (2 * π), 0, 0, 0))) = Γ from
      funext (hturn k)]
  have hΩturn : ∀ (k : ℤ) x, Ω₀ (x + (k * (2 * π), 0, 0, 0)) = Ω₀ x := fun k x => by
    simp only [hΩdef, hturn, hdturn]
  have hone : ((2 * π, 0, 0, 0) : ℝ × ℂ × ℝ × ℂ) = (((1 : ℤ) : ℝ) * (2 * π), 0, 0, 0) := by simp
  have hΞturn : ∀ x, Ξ (x + (2 * π, 0, 0, 0)) = Ξ x := fun x => by
    rw [hone]
    simp only [hΞdef, hHdef, hturn]
    rw [← fderiv_comp_add_right]
    simp only [hturn]
  -- translations of `s`
  have hrad : ∀ (σ : ℝ) x, Γ (x + (0, 0, σ, 0)) = liouvilleFlow σ (Γ x) := fun σ x =>
    chartMap_add_radial γ T e₁ e₂ x σ
  have hflow : ∀ σ, ∃ L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4), liouvilleFlow σ = L := fun σ =>
    ⟨(ContinuousLinearMap.fst ℝ _ _).prod (exp σ • ContinuousLinearMap.snd ℝ _ _), rfl⟩
  have hdrad : ∀ (σ : ℝ) x a, fderiv ℝ Γ (x + (0, 0, σ, 0)) a =
      fderiv ℝ (liouvilleFlow σ) (Γ x) (fderiv ℝ Γ x a) := fun σ x a => by
    obtain ⟨L, hL⟩ := hflow σ
    rw [← fderiv_comp_add_right, show (fun y => Γ (y + (0, 0, σ, 0))) = fun y => L (Γ y) from
      funext fun y => by rw [hrad, hL], hL, fderiv_fun_comp x L.differentiableAt (hΓd x)]
    rfl
  have hflowapp : ∀ σ a w, fderiv ℝ (liouvilleFlow σ) a w = (w.1, exp σ • w.2) := fun σ a w => by
    obtain ⟨L, hL⟩ := hflow σ
    rw [hL, L.fderiv, ← hL]
    rfl
  have hΩrad : ∀ (σ : ℝ) x, Ω₀ (x + (0, 0, σ, 0)) = exp σ • Ω₀ x := fun σ x => by
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    simp only [hΩdef, pullbackBilinear_apply, smul_apply, smul_eq_mul,
      hdrad, hflowapp, canonicalForm_apply, real_inner_smul_left]
    ring
  set Ω' := fun x : ℝ × ℂ × ℝ × ℂ => exp (-x.2.2.1) • Ω₀ x with hΩ'def
  have hΩ's : ContDiff ℝ ∞ Ω' :=
    (contDiff_exp.comp contDiff_snd.snd.fst.neg).smul hΩs
  have hinv : ∀ (k : ℤ) (σ : ℝ) x, Ω' (x + (k * (2 * π), 0, σ, 0)) = Ω' x := fun k σ x => by
    rw [hΩ'def, show x + ((k * (2 * π), 0, σ, 0) : ℝ × ℂ × ℝ × ℂ) =
      x + (0, 0, σ, 0) + (k * (2 * π), 0, 0, 0) by simp [add_assoc]]
    simp only [hΩturn, hΩrad, Prod.fst_add, Prod.snd_add, add_zero, smul_smul, ← exp_add]
    ring_nf
  have hcover : ∀ x : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ ≤ r / 2 → ‖x.2.2.2‖ ≤ 2 →
      x - (⌊x.1 / (2 * π)⌋ * (2 * π), 0, x.2.2.1, 0) ∈ K := fun x hy hz => by
    have h1 := Int.floor_le (x.1 / (2 * π))
    have h2 := Int.lt_floor_add_one (x.1 / (2 * π))
    rw [le_div_iff₀ two_pi_pos] at h1
    rw [div_lt_iff₀ two_pi_pos] at h2
    simp only [hKdef, Set.mem_prod, Set.mem_Icc, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self,
      Set.mem_singleton_iff, mem_closedBall_zero_iff, hy, hz, and_true]
    constructor <;> linarith
  have hK : IsCompact K := isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_singleton.prod (isCompact_closedBall _ _)))
  -- nondegeneracy
  have hnd : ∀ x ∈ K, ∀ u, Ω' x u = 0 → u = 0 := fun x hx u hu => by
    have hy : ‖x.2.1‖ < r := (mem_closedBall_zero_iff.1 hx.2.1).trans_lt (half_lt_self hr)
    refine himm x hy (?_ : fderiv ℝ Γ x u = fderiv ℝ Γ x 0)
    rw [map_zero]
    refine eq_zero_of_canonicalForm_eq_zero (hcs x) (htan x u) fun w hw => ?_
    obtain ⟨b, rfl⟩ := exists_eq_of_injective (by simp [Complex.finrank_real_complex]) (hcs x)
      (himm x hy) (htan x) hw
    simpa [hΩ'def, hΩdef, pullbackBilinear_apply] using DFunLike.congr_fun hu b
  have hcoer : ∃ c > 0, ∀ x ∈ K, ∀ u, c * ‖u‖ ≤ ‖Ω' x u‖ := by
    obtain ⟨c, hc, hle⟩ := (hK.prod (isCompact_sphere (0 : ℝ × ℂ × ℝ × ℂ) 1)).exists_forall_le'
      (a := (0 : ℝ)) (f := fun p : (ℝ × ℂ × ℝ × ℂ) × (ℝ × ℂ × ℝ × ℂ) => ‖Ω' p.1 p.2‖)
      ((hΩ's.continuous.comp continuous_fst).clm_apply continuous_snd).norm.continuousOn
      fun p hp' => norm_pos_iff.2 fun h0 =>
        Metric.ne_of_mem_sphere hp'.2 one_ne_zero (hnd _ hp'.1 _ h0)
    refine ⟨c, hc, fun x hx u => ?_⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have := hle (x, ‖u‖⁻¹ • u) ⟨hx, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hu)⟩
      simp only [map_smul, norm_smul, norm_inv, norm_norm] at this
      rwa [← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.2 hu)] at this
  -- decay
  set O : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
    {b | b.1 ≠ 0} ∩ cotangentRetraction ⁻¹' {b | b.2 ≠ 0} with hOdef
  have hO : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage (fun b hb =>
      (contDiffAt_cotangentRetraction hb).continuousAt.continuousWithinAt)
      (isOpen_ne_fun continuous_fst continuous_const)
      (isOpen_ne_fun continuous_snd continuous_const)
  set P := fun σ => pullbackTwoForm (liouvilleFlow σ) (conifoldDiscrepancy η) with hPdef
  have hP : ∀ σ, ContDiffOn ℝ ∞ (P σ) O := fun σ b hb => by
    obtain ⟨L, hL⟩ := hflow σ
    refine (contDiffAt_pullbackTwoForm (contDiffAt_conifoldDiscrepancy hη.1 ?_ ?_) (by
      rw [hL]
      exact L.contDiff.contDiffAt)).contDiffWithinAt
    · exact hb.1
    · rw [cotangentRetraction_liouvilleFlow_snd]
      exact smul_ne_zero (exp_pos σ).ne' hb.2
  have hΓO : ∀ x, Γ x ∈ O := fun x =>
    ⟨fst_ne_zero (hcs x), by
      rw [Set.mem_preimage, cotangentRetraction_eq (hcs x)]
      exact hp x⟩
  have hshift : ∀ (σ : ℝ) x, Ξ (x + (0, 0, σ, 0)) - Ω₀ (x + (0, 0, σ, 0)) =
      pullbackBilinear (fderiv ℝ Γ x) (P σ (Γ x)) := fun σ x => by
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    simp only [hΞdef, hΩdef, sub_apply, pullbackBilinear_apply, hdH, hPdef,
      pullbackTwoForm_apply, ← hdrad, ← hrad]
    exact (conifoldDiscrepancy_tangent η (hcs _) (hp _) (htan _ a) (htan _ b)).symm
  set ε := min ε₀ (1 / 2) with hεdef
  set w := fun σ : ℝ => exp ((1 - ε) * σ) with hwdef
  have hS₀K : ∀ x ∈ S₀, ∃ k : ℤ, x - ((k * (2 * π), 0, 0, 0) : ℝ × ℂ × ℝ × ℂ) ∈ K :=
    fun x hx => ⟨⌊x.1 / (2 * π)⌋, by simpa [hx.1] using hcover x hx.2.1 hx.2.2⟩
  have hdΓ : ContDiff ℝ ∞ (fderiv ℝ Γ) := hΓ.fderiv_right (by simp)
  have hPb : ∀ i, ∃ C, ∀ σ, 0 ≤ σ → ∀ y ∈ S₀, ‖iteratedFDeriv ℝ i (P σ) (Γ y)‖ ≤ C * w σ :=
    fun i => by
    obtain ⟨C, hC⟩ := hdec i
    refine ⟨|C|, fun σ hσ y hy => (hC σ hσ _ (hcs y) ?_).trans ?_⟩
    · rw [(hF.chartMap_mem y).2, hy.1, exp_zero]
    · refine (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (abs_nonneg C))
      nlinarith [min_le_left ε₀ (1 / 2 : ℝ)]
  refine ⟨r, ε, Ω₀, Ξ - Ω₀, hr, hr1, lt_min hε₀ one_half_pos, min_le_right _ _, himm, hinj,
    ⟨hΩs, fun x a b => pullbackBilinear_antisymm _ _ a b, hΩcl,
      fun x => by rw [hone]; exact hΩturn 1 x⟩,
    ⟨hΞs.sub hΩs, fun x a b => ?_, fun x a b c => ?_, fun x => ?_⟩,
    fun x a b => pullbackBilinear_apply _ _ a b, fun x a b => ?_, fun N => ?_, ?_, fun N => ?_⟩
  · simp only [Pi.sub_apply, sub_apply]
    rw [show Ξ x b a = -Ξ x a b from pullbackBilinear_antisymm _ _ a b,
      show Ω₀ x b a = -Ω₀ x a b from pullbackBilinear_antisymm _ _ a b]
    ring
  · rw [fderiv_sub (hΞs.differentiable (by simp) x) (hΩs.differentiable (by simp) x)]
    simp only [sub_apply]
    linear_combination hΞcl x a b c - hΩcl x a b c
  · simp only [Pi.sub_apply, hΞturn]
    rw [hone, hΩturn]
  · simp only [Pi.sub_apply, sub_apply]
    rw [add_sub_cancel]
    exact pullbackBilinear_apply _ _ a b
  · refine DerivBoundOn.of_invariant isOpen_univ hΩ's.contDiffOn hK (Set.subset_univ _)
      fun x hx => ⟨_, hcover x hx.2.1 hx.2.2, fun y => hinv _ _ y⟩
  · obtain ⟨c, hc, hle⟩ := hcoer
    refine ⟨c, hc, fun x hx u => ?_⟩
    have := hle _ (hcover x hx.2.1 hx.2.2) u
    rwa [← hinv ⌊x.1 / (2 * π)⌋ x.2.2.1 (x - _), sub_add_cancel] at this
  · rw [DerivBoundOn.iff_forall]
    intro k _
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_apply_comp_le
      (W := fun x => pullbackBilinear (fderiv ℝ Γ x)) (P := P) (w := w) (S := S₀) hO
      (contDiff_pullbackBilinear.comp hdΓ) hΓ hΓO hP (fun σ => (exp_pos _).le) (k := k)
      (DerivBoundOn.of_invariant isOpen_univ (contDiff_pullbackBilinear.comp hdΓ).contDiffOn hK
        (Set.subset_univ _) fun x hx => by
          obtain ⟨j, hj⟩ := hS₀K x hx
          exact ⟨_, hj, fun y => by simp only [hdturn]⟩)
      (DerivBoundOn.of_invariant isOpen_univ hdΓ.contDiffOn hK (Set.subset_univ _) fun x hx => by
          obtain ⟨j, hj⟩ := hS₀K x hx
          exact ⟨_, hj, hdturn j⟩) hPb
    refine ⟨C, fun x hx => ?_⟩
    have hy : x - ((0, 0, x.2.2.1, 0) : ℝ × ℂ × ℝ × ℂ) ∈ S₀ := by
      simp [hS₀def, hx.2.1, hx.2.2]
    have := hC x.2.2.1 hx.1 _ hy
    rw [show (fun y => pullbackBilinear (fderiv ℝ Γ y) (P x.2.2.1 (Γ y))) =
      fun y => (Ξ - Ω₀) (y + (0, 0, x.2.2.1, 0)) from
        funext fun y => (hshift x.2.2.1 y).symm, iteratedFDeriv_comp_add_right,
      sub_add_cancel] at this
    simpa [hwdef] using this

end ConifoldTransition

end
