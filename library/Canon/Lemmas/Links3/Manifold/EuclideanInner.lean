import Canon.Lemmas.Checks.HodgeStar
import Canon.Lemmas.Manifold.Integral.ModelSpace
import Canon.Lemmas.Riemannian.Warped
import Canon.Manifold.Integral
import Canon.Manifold.Orientation.Euclidean

/-!
# The inner product of forms on Euclidean space

* `Published3.EuclideanInner.integral_wedgeForms_hodgeStar`: the integral of `α ∧ ⋆β`.
* `Published3.EuclideanInner.exists_integral_pos`: a one-form with a positive square.
-/

open Module Manifold MeasureTheory
open scoped Manifold ContDiff
open Riemannian (flatMetric)

namespace Published3.EuclideanInner

/-- The integral of a form of top degree with compact support on Euclidean space. -/
theorem integral_euclidean {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ}
    (hη : Continuous η) (hc : HasCompactSupport η) :
    Manifold.integral (𝓡 n) (Manifold.Orientation.euclidean n) η =
      ∫ x, η x fun i => EuclideanSpace.single i 1 := by
  unfold Manifold.integral
  rw [dif_pos finrank_euclideanSpace_fin.symm]
  exact chartSum_euclidean n hη hc (finBasis ℝ _)
    (chartPartition (𝓡 n) (EuclideanSpace ℝ (Fin n))).1.toPartitionOfUnity id

/-- A form of top degree is determined by its value on the standard basis. -/
private theorem ext_single {n : ℕ} {a b : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ}
    (h : (a fun i => EuclideanSpace.single i 1) = b fun i => EuclideanSpace.single i 1) :
    a = b := by
  obtain ⟨e, he⟩ : ∃ e : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ⇑e = fun i => EuclideanSpace.single i (1 : ℝ) :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis, funext fun i => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]⟩
  have h₁ := a.toAlternatingMap.eq_smul_basis_det e
  have h₂ := b.toAlternatingMap.eq_smul_basis_det e
  rw [he] at h₁ h₂
  exact ContinuousAlternatingMap.toAlternatingMap_injective
    (h₁.trans ((congrArg (fun c : ℝ => c • e.det) h).trans h₂.symm))

/-- A form of top degree is continuous if its value on the standard basis is. -/
private theorem continuous_of_single {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ}
    (h : Continuous fun x => η x fun i => EuclideanSpace.single i 1) : Continuous η := by
  by_cases h0 : ∀ x, (η x fun i => EuclideanSpace.single i 1) = 0
  · have h1 : ∀ x, η x = 0 := fun x => ext_single (h0 x)
    exact continuous_const.congr fun x => (h1 x).symm
  · obtain ⟨y, hy⟩ := not_forall.1 h0
    have h1 : ∀ x, η x = ((η x fun i => EuclideanSpace.single i 1) /
        (η y fun i => EuclideanSpace.single i 1)) • η y := fun x => ext_single (by
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hy])
    have h2 : Continuous fun x => ((η x fun i => EuclideanSpace.single i 1) /
        (η y fun i => EuclideanSpace.single i 1)) • η y :=
      (h.div_const _).smul continuous_const
    exact h2.congr fun x => (h1 x).symm

/-- The integral of `α ∧ ⋆β` on Euclidean space is that of the sum of the products of the
coefficients of `α` and `β`. -/
theorem integral_wedgeForms_hodgeStar {k l : ℕ} [NeZero (k + l)]
    {α β : EuclideanSpace ℝ (Fin (k + l)) → EuclideanSpace ℝ (Fin (k + l)) [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport α) :
    Manifold.integral (𝓡 (k + l)) (Manifold.Orientation.euclidean (k + l))
        (wedgeForms (J := 𝓡 (k + l)) α
          (hodgeStar (flatMetric _) (Manifold.Orientation.euclidean (k + l)) l β)) =
      ∫ x, (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Fin (k + l),
        α x (fun i => EuclideanSpace.single (f i) 1) *
          β x (fun i => EuclideanSpace.single (f i) 1) := by
  set γ := hodgeStar (flatMetric _) (Manifold.Orientation.euclidean (k + l)) l β with hγ
  let η : EuclideanSpace ℝ (Fin (k + l)) → EuclideanSpace ℝ (Fin (k + l)) [⋀^Fin (k + l)]→L[ℝ] ℝ :=
    wedgeForms (J := 𝓡 (k + l)) α γ
  have hv : ∀ x, (η x fun i => EuclideanSpace.single i 1) =
      (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Fin (k + l),
        α x (fun i => EuclideanSpace.single (f i) 1) *
          β x (fun i => EuclideanSpace.single (f i) 1) := fun x => by
    let b : Basis (Fin (k + l)) ℝ (TangentSpace (𝓡 (k + l)) x) :=
      (EuclideanSpace.basisFun (Fin (k + l)) ℝ).toBasis
    have hb : ∀ i, b i = EuclideanSpace.single i (1 : ℝ) := fun i =>
      ((EuclideanSpace.basisFun (Fin (k + l)) ℝ).coe_toBasis ▸ EuclideanSpace.basisFun_apply _ _ i :
        (EuclideanSpace.basisFun (Fin (k + l)) ℝ).toBasis i = EuclideanSpace.single i 1)
    have : Nontrivial (EuclideanSpace ℝ (Fin (k + l))) := inferInstance
    have h := (Checks.HodgeStar.eq_manifoldHodgeStar_iff (flatMetric _)
      (Manifold.Orientation.euclidean (k + l)) finrank_euclideanSpace_fin.symm β γ).1 hγ α x b
      (fun i j => (EuclideanSpace.basisFun (Fin (k + l)) ℝ).inner_eq_ite i j)
      (Basis.orientation_reindex _ _)
    simp only [hb, Function.comp_def] at h
    exact (congrArg (⇑(η x)) (funext hb).symm).trans h
  have hcont : Continuous fun x => (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Fin (k + l),
      α x (fun i => EuclideanSpace.single (f i) 1) *
        β x (fun i => EuclideanSpace.single (f i) 1) :=
    continuous_const.mul (continuous_finset_sum _ fun f _ =>
      (hα.continuous.eval_const _).mul (hβ.continuous.eval_const _))
  have hs : HasCompactSupport η := hc.mono fun x hx h0 => hx <|
    ext_single ((hv x).trans (by rw [show α x = 0 from h0]; simp))
  exact (integral_euclidean (continuous_of_single (hcont.congr fun x => (hv x).symm)) hs).trans
    (integral_congr_ae (ae_of_all _ hv))

/-- A smooth one-form with compact support and a positive square. -/
theorem exists_integral_pos (n : ℕ) [NeZero n] :
    ∃ α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ,
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧
        0 < ∫ x, ((Nat.factorial 1 : ℕ) : ℝ)⁻¹ * ∑ f : Fin 1 → Fin n,
          α x (fun i => EuclideanSpace.single (f i) 1) *
            α x (fun i => EuclideanSpace.single (f i) 1) := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  let a : EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0 (EuclideanSpace.proj (0 : Fin n))
  have ha : ∑ f : Fin 1 → Fin n, a (fun i => EuclideanSpace.single (f i) 1) *
      a (fun i => EuclideanSpace.single (f i) 1) = 1 := by
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _
      (fun i => (if i = 0 then 1 else 0 : ℝ)) fun f => ?_).trans (by simp)
    simp [a, eq_comm]
  refine ⟨fun x => φ x • a, φ.contDiff.smul contDiff_const, φ.hasCompactSupport.smul_right, ?_⟩
  have h : ∀ x, ((Nat.factorial 1 : ℕ) : ℝ)⁻¹ * ∑ f : Fin 1 → Fin n,
      (φ x • a) (fun i => EuclideanSpace.single (f i) 1) *
        (φ x • a) (fun i => EuclideanSpace.single (f i) 1) = φ x * φ x := fun x => by
    have h1 : ∀ v, (φ x • a) v = φ x * a v := fun v => rfl
    simp only [h1, mul_mul_mul_comm (φ x), ← Finset.mul_sum, ha]
    simp
  simp only [h]
  refine (φ.continuous.mul φ.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    φ.hasCompactSupport.mul_right (fun x => mul_self_nonneg _) (x := 0) ?_
  exact (mul_pos (φ.pos_of_mem_ball (by simp [φ])) (φ.pos_of_mem_ball (by simp [φ]))).ne'

end Published3.EuclideanInner
