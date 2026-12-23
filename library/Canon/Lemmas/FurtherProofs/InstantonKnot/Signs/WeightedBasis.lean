/-
Signs of borders which are positive on the solutions, for operators with a small weight.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SeveralEquations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSpaces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PositiveBorder
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Positive borders and small weights

Let an operator over a cylinder be onto.  After a small exponential weight its solutions are
solutions of an operator near by.  A border of this operator which is positive on the solutions has
the sign of the operator without a weight.

## Main result

* `FurtherProofs.InstantonKnot.OrientsMoving.eventually_hasSign_of_isPositiveOn`: the sign.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open SingularInstanton (Border)
open MonopoleFloer (IsPositiveOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Weight

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable (G) in
/-- The product with `exp (-t²)`. -/
private def damp : Lp G 2 (volume : Measure ℝ) →L[ℝ] Lp G 2 (volume : Measure ℝ) :=
  FloerAnalysis.fibreMul volume 2 (.ofNormedAddCommGroup
    (fun t : ℝ => Real.exp (-t ^ 2) • ContinuousLinearMap.id ℝ G) (by fun_prop) 1 fun t => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_one₀ (Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg t))) (norm_nonneg _)
        ContinuousLinearMap.norm_id_le)

private theorem coeFn_damp (f : Lp G 2 (volume : Measure ℝ)) :
    damp G f =ᵐ[volume] fun t => Real.exp (-t ^ 2) • f t :=
  FloerAnalysis.coeFn_fibreMul _ f

private theorem injective_damp : Function.Injective (damp G) := fun f g h => Lp.ext <| by
  filter_upwards [(coeFn_damp f).symm.trans (h ▸ coeFn_damp g)] with t ht
  exact smul_right_injective G (Real.exp_ne_zero (-t ^ 2)) ht

/-- **Independent square integrable functions** of the time are independent on fixed functions, also
after a small exponential weight. -/
private theorem exists_det_inner_pos {k : ℕ} {g : Fin k → Lp G 2 (volume : Measure ℝ)}
    (hg : LinearIndependent ℝ g) : ∃ ψ : Fin k → Lp G 2 (volume : Measure ℝ), ∀ᶠ δ in 𝓝 (0 : ℝ),
      ∀ f : Fin k → Lp G 2 (volume : Measure ℝ), (∀ j, f j =ᵐ[volume] fun t =>
        Real.exp (δ * t) • g j t) → 0 < (Matrix.of fun i j => ⟪ψ i, f j⟫).det := by
  have h1 : 0 < (Matrix.gram ℝ fun j => damp G (g j)).det :=
    (Matrix.posDef_gram_of_linearIndependent
      (hg.map' (damp G).toLinearMap (LinearMap.ker_eq_bot.2 injective_damp))).det_pos
  have h2 (i j : Fin k) : ContinuousAt (fun δ : ℝ => ∫ t, Real.exp (δ * t - 2 * t ^ 2) *
      ⟪g i t, g j t⟫) 0 := by
    refine continuousAt_of_dominated (bound := fun t => Real.exp 1 * ‖⟪g i t, g j t⟫‖) ?_ ?_
      ((L2.integrable_inner (𝕜 := ℝ) (g i) (g j)).norm.const_mul _)
        (.of_forall fun t => by fun_prop)
    · exact .of_forall fun δ => (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (L2.integrable_inner (𝕜 := ℝ) (g i) (g j)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with δ hδ
      refine .of_forall fun t => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr
      have h3 := abs_lt.1 (mem_ball_zero_iff.1 hδ)
      nlinarith [sq_nonneg (δ - t), sq_nonneg t]
  refine ⟨fun i => damp G (damp G (g i)), ?_⟩
  have h3 (δ : ℝ) (i j : Fin k) {f₁ f₂ : Lp G 2 (volume : Measure ℝ)} {a b : ℝ → ℝ}
      (h₁ : f₁ =ᵐ[volume] fun t => a t • g i t) (h₂ : f₂ =ᵐ[volume] fun t => b t • g j t)
      (hab : ∀ t, a t * b t = Real.exp (δ * t - 2 * t ^ 2)) :
      ⟪f₁, f₂⟫ = ∫ t, Real.exp (δ * t - 2 * t ^ 2) * ⟪g i t, g j t⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁, h₂] with t h4 h5
    rw [h4, h5, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hab]
  have h4 : Tendsto (fun δ : ℝ => (Matrix.of fun i j => ∫ t, Real.exp (δ * t - 2 * t ^ 2) *
      ⟪g i t, g j t⟫).det) (𝓝 0) (𝓝 (Matrix.gram ℝ fun j => damp G (g j)).det) := by
    refine (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun i =>
      tendsto_pi_nhds.2 fun j => ?_)
    have h5 := (h2 i j).tendsto
    rwa [← h3 0 i j (coeFn_damp (g i)) (coeFn_damp (g j)) fun t => by
      rw [← Real.exp_add]; congr 1; ring] at h5
  filter_upwards [h4.eventually (lt_mem_nhds h1)] with δ hδ f hf
  refine hδ.trans_eq (congrArg Matrix.det (Matrix.ext fun i j => (h3 δ i j
    (a := fun t => Real.exp (-t ^ 2) * Real.exp (-t ^ 2)) ?_ (hf j) fun t => ?_).symm))
  · filter_upwards [coeFn_damp (damp G (g i)), coeFn_damp (g i)] with t h5 h6
    rw [h5, h6, smul_smul]
  · rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

end Weight

section Equations

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ} {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} {x : Fin k → E}

/-- The operator `L` with the equations `ℓ`. -/
private def withEquations (L : E →L[ℝ] F) (ℓ : E →L[ℝ] Fin k → ℝ) :
    E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ) :=
  (L.prod ℓ) ∘L .fst ℝ E (Fin 0 → ℝ)

/-- Equations which are independent on the solutions `x` make an operator invertible. -/
private theorem isInvertible_withEquations (hS : S.IsInvertible) (hx : ∀ j, (S (x j, 0)).1 = 0)
    {ℓ : E →L[ℝ] Fin k → ℝ} (hℓ : (Matrix.of fun i j => ℓ (x j) i).det ≠ 0) :
    (withEquations (corner S) ℓ).IsInvertible := by
  let R : F × (Fin k → ℝ) →L[ℝ] Fin k → ℝ := ℓ ∘L .fst ℝ E (Fin 0 → ℝ) ∘L S.inverse
  have hR (x : E × (Fin 0 → ℝ)) : R (S x) = ℓ x.1 :=
    congrArg (fun x => ℓ x.1) (hS.inverse_apply_self x)
  let C : (Fin k → ℝ) →L[ℝ] Fin k → ℝ := R ∘L .inr ℝ F (Fin k → ℝ)
  have hC : C.det ≠ 0 := by
    have h1 : (Matrix.of fun i j => ℓ (x j) i) =
        LinearMap.toMatrix' (C : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) *
          Matrix.of fun i j => (S (x j, 0)).2 i := by
      ext i j
      have h2 : C (S (x j, 0)).2 = ℓ (x j) := (congrArg R (Prod.ext (hx j).symm rfl :
        (0, (S (x j, 0)).2) = S (x j, 0))).trans (hR _)
      exact (congrFun h2 i).symm.trans
        (congrFun (LinearMap.toMatrix'_mulVec (C : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) _) i).symm
    rw [h1, Matrix.det_mul, LinearMap.det_toMatrix'] at hℓ
    exact left_ne_zero_of_mul hℓ
  have h1 : withEquations (corner S) ℓ = ((ContinuousLinearEquiv.refl ℝ F).skewProd
      (C.toContinuousLinearEquivOfDetNeZero hC) (R ∘L .inl ℝ F (Fin k → ℝ)) :
        F × (Fin k → ℝ) →L[ℝ] F × (Fin k → ℝ)) ∘L S := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_
    · exact congrArg (fun y => (S (x.1, y)).1) (Subsingleton.elim 0 x.2)
    · have h2 : R (0, (S x).2) + R ((S x).1, 0) = ℓ x.1 := by
        rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
        exact hR x
      exact h2.symm
  exact h1 ▸ .comp ⟨_, rfl⟩ hS

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **Operators with a small weight** have equations which are positive on the solutions with a
weight. -/
theorem OrientsMoving.eventually_exists_equations [CompleteSpace E] [CompleteSpace F]
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {L : Icc 0 δ₀ → E →L[ℝ] F} {𝒟 : Icc 0 δ₀ → Set (E →L[ℝ] F)}
    {σ : Icc 0 δ₀ → BorderFunction E F} (hσ : OrientsMoving L 𝒟 σ)
    (hSL : corner S = L ⟨0, left_mem_Icc.2 hδ₀.le⟩)
    (hS𝒟 : corner S ∈ 𝒟 ⟨0, left_mem_Icc.2 hδ₀.le⟩) (hS : S.IsInvertible)
    (hx : ∀ j, (S (x j, 0)).1 = 0) (hdet : 0 < (Matrix.of fun i j => (S (x j, 0)).2 i).det)
    {i : E →L[ℝ] F} (hi : Function.Injective i) (e : F ≃ₗᵢ[ℝ] Lp G 2 (volume : Measure ℝ)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : δ ∈ Icc 0 δ₀,
      ∃ S' : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ), corner S' = L ⟨δ, hδ⟩ ∧ S'.IsInvertible ∧
        σ ⟨δ, hδ⟩ S' = σ ⟨0, left_mem_Icc.2 hδ₀.le⟩ S ∧ ∀ y : Fin k → E,
          (∀ j, e (i (y j)) =ᵐ[volume] fun t => Real.exp (δ * t) • e (i (x j)) t) →
            0 < (Matrix.of fun i j => (S' (y j, 0)).2 i).det := by
  set z₀ : Icc 0 δ₀ := ⟨0, left_mem_Icc.2 hδ₀.le⟩
  have hJi : LinearIndependent ℝ x := by
    refine .of_comp ((ContinuousLinearMap.snd ℝ _ _ ∘L S ∘L .inl ℝ _ _).toLinearMap) ?_
    exact Matrix.linearIndependent_cols_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 hdet.ne'.isUnit)
  obtain ⟨ψ, hψ⟩ := exists_det_inner_pos (hJi.map' (e.toLinearEquiv.toLinearMap ∘ₗ i.toLinearMap)
    (LinearMap.ker_eq_bot.2 (e.injective.comp hi)))
  let ℓ : E →L[ℝ] Fin k → ℝ :=
    .pi fun j => innerSL ℝ (ψ j) ∘L e.toContinuousLinearEquiv.toContinuousLinearMap ∘L i
  have h0 : 0 < (Matrix.of fun i j => ℓ (x j) i).det :=
    hψ.self_of_nhds (fun j => e (i (x j))) fun j => .of_forall fun t => by simp
  have hℓ := isInvertible_withEquations hS hx h0.ne'
  have hc : corner (withEquations (corner S) ℓ) = corner S := rfl
  have hs : σ z₀ (withEquations (corner S) ℓ) = σ z₀ S :=
    (hσ.orientation.sign_eq_sign_det_mul (z := ⟨(z₀, corner S), hS𝒟⟩) rfl rfl rfl hS hc hℓ hx
      hdet).trans (by
        have h1 : 0 < (Matrix.of fun i j => (withEquations (corner S) ℓ (x j, 0)).2
          (Fin.cast rfl i)).det := h0
        rw [sign_pos h1]
        exact one_mul _)
  have h1 := ((tendsto_moved hσ.continuous z₀ _).eventually hℓ.eventually_nhds).and
    (hσ.eventually_eq (hc ▸ hS𝒟) hℓ)
  rw [nhds_subtype, eventually_comap] at h1
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds hψ] with δ h2 h3 hδ
  obtain ⟨h4, h5⟩ := h2 ⟨δ, hδ⟩ rfl
  refine ⟨moved L z₀ ⟨δ, hδ⟩ (withEquations (corner S) ℓ), ?_, h4, h5.trans hs, fun y hy => ?_⟩
  · rw [corner_moved, hc, hSL, add_sub_cancel]
  · exact (h3 (fun j => e (i (y j))) hy).trans_eq
      (congrArg Matrix.det (Matrix.ext fun i j => (add_zero _).symm))

end Equations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **The sign of a border which is positive on the solutions** is that of the operator without a
weight, if the weight is small. -/
theorem OrientsMoving.eventually_hasSign_of_isPositiveOn {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {L : Icc 0 δ₀ → F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume}
    {𝒟 : Icc 0 δ₀ → Set (F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume)}
    {σ : Icc 0 δ₀ → BorderFunction F.cylinder.jets (Lp V 2 T.cylinder.volume)}
    (hσ : OrientsMoving L 𝒟 σ) {k : ℕ}
    {S : F.cylinder.jets × (Fin 0 → ℝ) →L[ℝ] Lp V 2 T.cylinder.volume × (Fin k → ℝ)}
    (hS : corner S = L ⟨0, left_mem_Icc.2 hδ₀.le⟩) (hS𝒟 : corner S ∈ 𝒟 ⟨0, left_mem_Icc.2 hδ₀.le⟩)
    (hS' : S.IsInvertible) {J : Fin k → F.cylinder.jets} (hJ : ∀ j, (S (J j, 0)).1 = 0)
    (hdet : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det) {v : Fin k → X}
    {p : Fin k → ℝ → SmoothSection F}
    (hp : ∀ j, F.sliceEquiv (F.cylinder.jetValue (J j)) =ᵐ[volume] fun t =>
      (p j t : Completion (SmoothSection F))) {D : X → X} :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : δ ∈ Icc 0 δ₀) {U : Submodule ℝ X}
      {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} (h : IsSquareSpace Φ fun t => δ * t)
      (hφ : ContDiff ℝ ∞ fun t => δ * t), (h.weakSpaces hφ).Realises D (L ⟨δ, hδ⟩) →
      (∀ j, ∃ w : U, w = v j ∧ Φ w = p j ∧ D w = 0) → ∀ {Q₀ : Set (X → ℝ)} {b : Border X X},
        b.IsFraming D U U Q₀ → b.m = 0 → IsPositiveOn b v →
          (h.weakSpaces hφ).HasSign (L ⟨δ, hδ⟩) (σ ⟨δ, hδ⟩) b (σ ⟨0, left_mem_Icc.2 hδ₀.le⟩ S) := by
  filter_upwards [hσ.eventually_exists_equations hδ₀ hS hS𝒟 hS' hJ hdet
    F.cylinder.injective_jetValue F.sliceEquiv] with δ h1 hδ U Φ h hφ hr hv Q₀ b hb hm hbv
  obtain ⟨S', h2, h3, h4, h5⟩ := h1 hδ
  choose w hw hwp hDw using hv
  choose x hx hx0 using fun j => hr.exists_weak (w j) 0 (hDw j)
  rw [← h2] at hr hx0 ⊢
  rw [← h4]
  refine MonopoleKnot.hasSign_of_isPositiveOn hr h3 hb hm (w := w) ?_ hx
    (fun j => (hx0 j).trans (map_zero _)) (h5 x fun j => ?_) _
  · rwa [show (fun j => (w j : X)) = v from funext hw]
  · filter_upwards [h.coeFn_sliceEquiv_value hφ (w j), hp j] with t h6 h7
    exact (congrArg (fun f => F.sliceEquiv f t) (hx j)).trans (h6.trans
      (congrArg (Real.exp (δ * t) • ·) ((congrArg _ (congrFun (hwp j) t)).trans h7.symm)))

end FurtherProofs.InstantonKnot
