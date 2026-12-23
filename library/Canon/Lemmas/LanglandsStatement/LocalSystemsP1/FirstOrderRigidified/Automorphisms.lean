/-
Maps of first-order deformations of the trivial connection on a chart.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderRigidified

/-!
# Maps between first-order connections are constant

Let the forms `a ω₀` and `a' ω₀` reduce to zero along a map with kernel of square zero, where
`ω₀` has residue one or is zero.  A map of trivialised torsors between `d + a ω₀` and `d + a' ω₀`
is horizontal exactly when it is a constant point `g` of the group with `a g = g a'`: modulo the
kernel it is constant, so its derivative is a multiple of `ω₀`, which has no residue, hence zero.

## Main results

* `LanglandsStatement.ProjectiveLine.pointsMap_includeLeft_of_pureForm`
* `LanglandsStatement.ProjectiveLine.horizontal_iff_exists_constant`
-/

noncomputable section

open TensorProduct HopfAlgebra HopfAlgebra.AffineTorsor WithConv

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {D : Derivation k A A} {ω₀ : A} {P : A →ₗ[k] A}
  {res c₀ : A →ₗ[k] k}

/-- A form `a ω` times a constant is a form `ω`. -/
theorem pureForm_mul_constant (ω : A) (a b : WithConv (H →ₗ[k] R')) :
    pureForm ω a * AlgHom.convMap H (Algebra.TensorProduct.includeLeft : R' →ₐ[k] R' ⊗[k] A) b =
      pureForm ω (a * b) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun h ↦ ?_)
  show _ = (a * b).ofConv h ⊗ₜ[k] ω
  simp only [LinearMap.convMul_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
  | tmul x y => simp

/-- A constant times a form `a ω` is a form `ω`. -/
theorem constant_mul_pureForm (ω : A) (a b : WithConv (H →ₗ[k] R')) :
    AlgHom.convMap H (Algebra.TensorProduct.includeLeft : R' →ₐ[k] R' ⊗[k] A) b * pureForm ω a =
      pureForm ω (b * a) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun h ↦ ?_)
  show _ = (b * a).ofConv h ⊗ₜ[k] ω
  simp only [LinearMap.convMul_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
  | tmul x y => simp

variable {f : R' →ₐ[k] R}

/-- **A gauge transformation between forms `a ω₀` and `a' ω₀` is constant.** -/
theorem pointsMap_includeLeft_of_pureForm (h : IsPrimitive D ω₀ P res c₀)
    (hω : res ω₀ = 1 ∨ ω₀ = 0) (χ : A →ₐ[k] k) (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    {a a' : WithConv (H →ₗ[k] R')} (ha : AlgHom.convMap H f a = 0)
    (ha' : AlgHom.convMap H f a' = 0) {g : Points k H (R' ⊗[k] A)}
    (hg : pureForm ω₀ a * pointForm (g : WithConv (H →ₐ[k] R' ⊗[k] A)) =
      derivForm (baseDerivation R' D).toLinearMap
          (pointForm (g : WithConv (H →ₐ[k] R' ⊗[k] A))) +
        pointForm (g : WithConv (H →ₐ[k] R' ⊗[k] A)) * pureForm ω₀ a') :
    pointsMap k H Algebra.TensorProduct.includeLeft (pointsMap k H (valuesAt R' χ) g) = g ∧
      pureForm ω₀ (a * pointForm (pointsMap k H (valuesAt R' χ) g : WithConv (H →ₐ[k] R'))) =
        pureForm ω₀
          (pointForm (pointsMap k H (valuesAt R' χ) g : WithConv (H →ₐ[k] R')) * a') := by
  set q := chartReduction A f
  set g₁ : Points k H R' := pointsMap k H (valuesAt R' χ) g
  set G := pointForm (g : WithConv (H →ₐ[k] R' ⊗[k] A))
  set G₁ := pointForm (g₁ : WithConv (H →ₐ[k] R'))
  set I := AlgHom.convMap H (Algebra.TensorProduct.includeLeft : R' →ₐ[k] R' ⊗[k] A) G₁ with hI
  have hG₁ : ∀ x, G₁.ofConv x = valuesAt R' χ (G.ofConv x) := fun x ↦ rfl
  have hpa := convMap_pureForm_eq_zero (ω₀ := ω₀) (f := f) ha
  have hpa' := convMap_pureForm_eq_zero (ω₀ := ω₀) (f := f) ha'
  have hred : ∀ x, q (baseDerivation R' D (G.ofConv x)) = 0 := fun x ↦ by
    have e := congrArg (AlgHom.convMap H q) hg
    rw [map_add, map_mul, map_mul, hpa, hpa', zero_mul, mul_zero, add_zero] at e
    exact (LinearMap.congr_fun (congrArg WithConv.ofConv e) x).symm
  -- modulo the kernel the point is constant
  have hGI : AlgHom.convMap H q (G - I) = 0 := by
    refine WithConv.ofConv_injective (LinearMap.ext fun x ↦ ?_)
    show q (G.ofConv x - valuesAt R' χ (G.ofConv x) ⊗ₜ (1 : A)) = 0
    set y := G.ofConv x
    have hy : y = P.lTensor R' (baseDerivation R' D y) + baseFunctional R' c₀ y ⊗ₜ (1 : A) :=
      (h.base_add_const R' y).symm
    have hv : f (valuesAt R' χ (P.lTensor R' (baseDerivation R' D y))) = 0 := by
      have e : ∀ z, f (valuesAt R' χ z) = valuesAt R χ (q z) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z z' hz hz' => simp only [map_add, hz, hz']
        | tmul r b => simp [q]
      rw [e, chartReduction_lTensor, hred, map_zero, map_zero]
    have hqy : q (P.lTensor R' (baseDerivation R' D y)) = 0 := by
      rw [chartReduction_lTensor, hred, map_zero]
    have hvy : valuesAt R' χ y = valuesAt R' χ (P.lTensor R' (baseDerivation R' D y)) +
        baseFunctional R' c₀ y := by
      conv_lhs => rw [hy, map_add]
      simp
    rw [map_sub, sub_eq_zero]
    conv_lhs => rw [hy, map_add, hqy, zero_add]
    rw [hvy, TensorProduct.add_tmul, map_add, right_eq_add]
    show f _ ⊗ₜ[k] (1 : A) = 0
    rw [hv, TensorProduct.zero_tmul]
  have hq := fun x y ↦ mul_eq_zero_of_chartReduction_eq_zero (A := A) f hf (x := x) (y := y)
  have e₁ : pureForm ω₀ a * G = pureForm ω₀ (a * G₁) := by
    rw [← pureForm_mul_constant, ← sub_eq_zero, ← mul_sub]
    exact convMul_eq_zero hq hpa hGI
  have e₂ : G * pureForm ω₀ a' = pureForm ω₀ (G₁ * a') := by
    rw [← constant_mul_pureForm, ← sub_eq_zero, ← sub_mul]
    exact convMul_eq_zero hq hGI hpa'
  rw [e₁, e₂] at hg
  -- the derivative has no residue
  have hd : ∀ x, baseDerivation R' D (G.ofConv x) =
      ((a * G₁).ofConv x - (G₁ * a').ofConv x) ⊗ₜ ω₀ := fun x ↦ by
    have e : (a * G₁).ofConv x ⊗ₜ[k] ω₀ =
        baseDerivation R' D (G.ofConv x) + (G₁ * a').ofConv x ⊗ₜ[k] ω₀ :=
      LinearMap.congr_fun (congrArg WithConv.ofConv hg) x
    rw [TensorProduct.sub_tmul, e, add_sub_cancel_right]
  have hd0 : ∀ x, baseDerivation R' D (G.ofConv x) = 0 := fun x ↦ by
    rcases hω with hω | hω
    · have e := congrArg (baseFunctional R' res) (hd x)
      rw [h.base_res_deriv (R' := R'), baseFunctional_tmul, hω, one_smul] at e
      rw [hd, ← e, TensorProduct.zero_tmul]
    · rw [hd, hω, TensorProduct.tmul_zero]
  constructor
  · refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
    show valuesAt R' χ (G.ofConv x) ⊗ₜ (1 : A) = G.ofConv x
    have hy : G.ofConv x = baseFunctional R' c₀ (G.ofConv x) ⊗ₜ (1 : A) := by
      conv_lhs => rw [← h.base_add_const R' (G.ofConv x), hd0, map_zero, zero_add]
    rw [hy]
    simp
  · refine WithConv.ofConv_injective (LinearMap.ext fun x ↦ sub_eq_zero.1 ?_)
    show (a * G₁).ofConv x ⊗ₜ[k] ω₀ - (G₁ * a').ofConv x ⊗ₜ[k] ω₀ = 0
    rw [← TensorProduct.sub_tmul, ← hd, hd0]

/-- **Horizontal maps are the constants commuting with the vectors.** -/
theorem horizontal_iff_exists_constant (h : IsPrimitive D ω₀ P res c₀)
    (hω : res ω₀ = 1 ∨ ω₀ = 0) (χ : A →ₐ[k] k) (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    {T U : AffineTorsor k H (R' ⊗[k] A)} {δ : Derivation k T.A T.A} {δ' : Derivation k U.A U.A}
    (hd : ∀ c, δ (algebraMap (R' ⊗[k] A) T.A c) =
      algebraMap (R' ⊗[k] A) T.A (baseDerivation R' D c))
    (hd' : ∀ c, δ' (algebraMap (R' ⊗[k] A) U.A c) =
      algebraMap (R' ⊗[k] A) U.A (baseDerivation R' D c))
    {φ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) T}
    {ψ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) U} {a a' : WithConv (H →ₗ[k] R')}
    (ha : AlgHom.convMap H f a = 0) (ha' : AlgHom.convMap H f a' = 0)
    (hφ : IsConnectionForm δ.toLinearMap φ (pureForm ω₀ a))
    (hψ : IsConnectionForm δ'.toLinearMap ψ (pureForm ω₀ a'))
    (m : Hom (AlgHom.id k (R' ⊗[k] A)) T U) :
    (∀ x, m.toAlgHom (δ x) = δ' (m.toAlgHom x)) ↔
      ∃ g₁ : Points k H R', m.mapTrivialisation φ =
          translateLeft (pointsMap k H Algebra.TensorProduct.includeLeft g₁) ψ ∧
        pureForm ω₀ (a * pointForm (g₁ : WithConv (H →ₐ[k] R'))) =
          pureForm ω₀ (pointForm (g₁ : WithConv (H →ₐ[k] R')) * a') := by
  rw [map_deriv_iff_isConnectionForm hd hd' hφ m]
  constructor
  · intro hm
    obtain ⟨g, hg, -⟩ := existsUnique_translateLeft_eq ψ (m.mapTrivialisation φ)
    rw [← hg, isConnectionForm_translateLeft_iff hd' hψ] at hm
    obtain ⟨h₁, h₂⟩ := pointsMap_includeLeft_of_pureForm h hω χ hf ha ha' hm
    exact ⟨pointsMap k H (valuesAt R' χ) g, by rw [h₁, hg], h₂⟩
  · rintro ⟨g₁, hm, h₂⟩
    rw [hm, isConnectionForm_translateLeft_iff hd' hψ]
    have hI : pointForm (pointsMap k H (Algebra.TensorProduct.includeLeft :
        R' →ₐ[k] R' ⊗[k] A) g₁ : WithConv (H →ₐ[k] R' ⊗[k] A)) =
        AlgHom.convMap H Algebra.TensorProduct.includeLeft
          (pointForm (g₁ : WithConv (H →ₐ[k] R'))) :=
      rfl
    rw [hI, pureForm_mul_constant, constant_mul_pureForm, h₂, right_eq_add]
    refine WithConv.ofConv_injective (LinearMap.ext fun x ↦ ?_)
    show baseDerivation R' D ((g₁ : WithConv (H →ₐ[k] R')).ofConv x ⊗ₜ (1 : A)) = 0
    rw [baseDerivation_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero]

end LanglandsStatement.ProjectiveLine

end
