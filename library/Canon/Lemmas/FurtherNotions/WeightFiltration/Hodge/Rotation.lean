/-
The rotation of the forms of smooth projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.SecondDifferential
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Complexification
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Operators

/-!
# The rotation of forms

On a complex manifold the number `e^(iθ)` acts on the tangent spaces, and so on the forms.  For a
smooth projective variety and `θ = 1` this gives an operator on the forms of the components, which
acts on the forms of type `(a, b)` as `e^(i (a - b))`.

## Main definitions

* `FurtherNotions.WeightFiltration.rotationMap J θ`: the multiplication by `e^(iθ)`.
* `FurtherNotions.WeightFiltration.varietyRotation S q`: the rotation of the forms of a variety.

## Main results

* `FurtherNotions.WeightFiltration.varietyRotation_map`: it commutes with the pull-backs along regular
  maps.
* `FurtherNotions.WeightFiltration.d_varietyRotation`,
  `FurtherNotions.WeightFiltration.varietyConjDeriv_varietyRotation`: the operators `d` and `d^c` on
  rotated forms.
* `FurtherNotions.WeightFiltration.aeval_varietyRotation`: the eigenvalues.
-/

open Manifold Polynomial
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace FurtherNotions.WeightFiltration

/-! ### Sequences -/

/-- The combinations of the sequences of powers of the numbers `e^(i (2 a - q))` with `a ≤ q`. -/
def rotationSequences (q : ℕ) : Submodule ℂ (ℕ → ℂ) :=
  Submodule.span ℂ (Set.range fun (a : Fin (q + 1)) (m : ℕ) =>
    (rotationNumber ^ (2 * (a : ℕ)) * (rotationNumber ^ q)⁻¹) ^ m)

/-- The product of a sequence in `rotationSequences q` with the powers of `e^i` lies in
`rotationSequences (q + 1)`. -/
theorem rotation_pow_mul_mem {q : ℕ} {f : ℕ → ℂ} (hf : f ∈ rotationSequences q) :
    (fun m => rotationNumber ^ m) * f ∈ rotationSequences (q + 1) := by
  have h : rotationSequences q ≤ (rotationSequences (q + 1)).comap
      (LinearMap.mulLeft ℂ fun m => rotationNumber ^ m) := Submodule.span_le.2 <| by
    rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ⟨a.succ, funext fun m => ?_⟩
    have h := rotationNumber_ne_zero
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Fin.val_succ]
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  exact h hf

/-- The product of a sequence in `rotationSequences q` with the powers of `e^(-i)` lies in
`rotationSequences (q + 1)`. -/
theorem rotation_inv_pow_mul_mem {q : ℕ} {f : ℕ → ℂ} (hf : f ∈ rotationSequences q) :
    (fun m => rotationNumber⁻¹ ^ m) * f ∈ rotationSequences (q + 1) := by
  have h : rotationSequences q ≤ (rotationSequences (q + 1)).comap
      (LinearMap.mulLeft ℂ fun m => rotationNumber⁻¹ ^ m) := Submodule.span_le.2 <| by
    rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ⟨a.castSucc, funext fun m => ?_⟩
    have h := rotationNumber_ne_zero
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Fin.val_castSucc]
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  exact h hf

/-- If `f` and `g` lie in `rotationSequences q`, then `cos m f(m) + sin m g(m)` lies in
`rotationSequences (q + 1)`. -/
theorem cos_mul_add_sin_mul_mem {q : ℕ} {f g : ℕ → ℂ} (hf : f ∈ rotationSequences q)
    (hg : g ∈ rotationSequences q) :
    (fun m : ℕ => (Real.cos m : ℂ) * f m + (Real.sin m : ℂ) * g m) ∈
      rotationSequences (q + 1) := by
  have h (m : ℕ) : rotationNumber ^ m = Complex.exp (m * Complex.I) :=
    (Complex.exp_nat_mul _ _).symm
  have h' (m : ℕ) : rotationNumber⁻¹ ^ m = Complex.exp (-(m : ℂ) * Complex.I) := by
    rw [inv_pow, h, ← Complex.exp_neg, neg_mul]
  have h1 : (fun m : ℕ => (Real.cos m : ℂ) * f m + (Real.sin m : ℂ) * g m) =
      (2⁻¹ : ℂ) • ((fun m => rotationNumber ^ m) * f + (fun m => rotationNumber⁻¹ ^ m) * f) +
        (Complex.I / 2) •
          ((fun m => rotationNumber⁻¹ ^ m) * g - (fun m => rotationNumber ^ m) * g) := by
    funext m
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, h, h', smul_eq_mul,
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin, Complex.ofReal_natCast]
    ring
  rw [h1]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ (rotation_pow_mul_mem hf)
    (rotation_inv_pow_mul_mem hf))) (Submodule.smul_mem _ _ (Submodule.sub_mem _
      (rotation_inv_pow_mul_mem hg) (rotation_pow_mul_mem hg)))

/-- The values of a multilinear map on rotated vectors. -/
theorem multilinear_rotation_mem {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∀ {q : ℕ} (η : MultilinearMap ℝ (fun _ : Fin q => E) ℝ) (v w : Fin q → E),
      (fun m : ℕ => (η (fun i => Real.cos m • v i + Real.sin m • w i) : ℂ)) ∈ rotationSequences q
  | 0, η, v, w => by
    have h : (fun m : ℕ => (η (fun i => Real.cos m • v i + Real.sin m • w i) : ℂ)) =
        (η v : ℂ) • fun m => (rotationNumber ^ (2 * (0 : ℕ)) * (rotationNumber ^ 0)⁻¹) ^ m :=
      funext fun m => by
        rw [Subsingleton.elim (fun i => Real.cos m • v i + Real.sin m • w i) v]
        simp
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | q + 1, η, v, w => by
    have h (m : ℕ) : η (fun i => Real.cos m • v i + Real.sin m • w i) =
        Real.cos m * η.curryLeft (v 0) (fun i => Real.cos m • v i.succ + Real.sin m • w i.succ) +
          Real.sin m *
            η.curryLeft (w 0) (fun i => Real.cos m • v i.succ + Real.sin m • w i.succ) := by
      rw [← Fin.cons_self_tail (fun i => Real.cos m • v i + Real.sin m • w i), η.cons_add,
        η.cons_smul, η.cons_smul]
      rfl
    simp only [h, Complex.ofReal_add, Complex.ofReal_mul]
    exact cos_mul_add_sin_mul_mem (multilinear_rotation_mem _ _ _) (multilinear_rotation_mem _ _ _)

/-! ### Rotations of forms -/

section Manifold

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {θ : ℝ}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {q : ℕ}

variable (J θ) in
/-- The multiplication by `e^(iθ)` for the complex structure `J` of `ℝⁿ`. -/
def rotationMap : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Real.cos θ • ContinuousLinearMap.id ℝ _ + Real.sin θ • J

/-- The multiplication by `e^(iθ)` takes `v` to `cos θ v + sin θ J v`. -/
theorem rotationMap_apply (v : EuclideanSpace ℝ (Fin n)) :
    rotationMap J θ v = Real.cos θ • v + Real.sin θ • J v := rfl

/-- The multiplication by `e^0` is the identity. -/
theorem rotationMap_zero (v : EuclideanSpace ℝ (Fin n)) : rotationMap J 0 v = v := by
  simp [rotationMap_apply]

/-- A linear map that commutes with the complex structures commutes with the multiplication by
`e^(iθ)`. -/
theorem map_rotationMap {m : ℕ} {J' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (h : ∀ v, L (J v) = J' (L v))
    (v : EuclideanSpace ℝ (Fin n)) : L (rotationMap J θ v) = rotationMap J' θ (L v) := by
  simp only [rotationMap_apply, map_add, map_smul, h]

/-- The multiplications by `e^(iθ)` and `e^(iφ)` have the composite `e^(i(θ + φ))`. -/
theorem rotationMap_rotationMap (hJ : ∀ v, J (J v) = -v) (φ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    rotationMap J θ (rotationMap J φ v) = rotationMap J (θ + φ) v := by
  simp only [rotationMap_apply, map_add, map_smul, hJ, Real.cos_add, Real.sin_add]
  module

/-- If `J` commutes with the changes of charts, so does the multiplication by `e^(iθ)`. -/
theorem CommutesWithCharts.rotationMap (hM : CommutesWithCharts J M) (θ : ℝ) :
    CommutesWithCharts (rotationMap J θ) M := fun x y z hx hy v => by
  simp only [rotationMap_apply, map_add, map_smul, hM x y z hx hy v]

/-- The exterior derivative of a rotated form. -/
theorem rotate_extDeriv_rotationMap (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v)
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) :
    rotate (rotationMap J (-θ)) (extDeriv (𝓡 n) (rotate (rotationMap J θ) η)) =
      Real.cos θ • extDeriv (𝓡 n) η + Real.sin θ • conjDeriv J η := funext fun x => by
  have h1 := rotate_extDeriv_rotate (A := .id ℝ _) (B := .id ℝ _) (fun _ _ _ _ _ _ => rfl)
    (fun v => rfl) hη x
  have h2 := rotate_extDeriv_rotate (B := -J) hM (fun v => by simp [hJ]) hη x
  have h3 := rotate_extDeriv_rotate (B := rotationMap J (-θ)) (hM.rotationMap θ) (fun v => by
    rw [rotationMap_rotationMap hJ, add_neg_cancel, rotationMap_zero]) hη x
  set F := fderiv ℝ (formInChartB (𝓡 n) x η) (extChartAt (𝓡 n) x x)
  have hF : F.comp (rotationMap J (-θ)) =
      Real.cos θ • F.comp (.id ℝ _) + Real.sin θ • F.comp (-J) :=
    ContinuousLinearMap.ext fun v => by simp [rotationMap_apply]
  refine h3.trans ?_
  rw [hF, ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul]
  exact congrArg₂ (· + ·) (congrArg (Real.cos θ • ·) h1.symm) (congrArg (Real.sin θ • ·) h2.symm)

/-- The exterior derivative of a rotated form. -/
theorem extDeriv_rotationMap (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v)
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) :
    extDeriv (𝓡 n) (rotate (rotationMap J θ) η) = rotate (rotationMap J θ)
      (Real.cos θ • extDeriv (𝓡 n) η + Real.sin θ • conjDeriv J η) := by
  rw [← rotate_extDeriv_rotationMap hM hJ hη, rotate_rotate_eq fun v => by
    rw [rotationMap_rotationMap hJ, neg_add_cancel, rotationMap_zero]]

/-- The operator `d^c` on a rotated form. -/
theorem conjDeriv_rotationMap (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v)
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) :
    conjDeriv J (rotate (rotationMap J θ) η) = rotate (rotationMap J θ)
      (Real.cos θ • conjDeriv J η - Real.sin θ • extDeriv (𝓡 n) η) := by
  have h1 (v) : rotationMap J θ (J v) = rotationMap J (θ + Real.pi / 2) v := by
    rw [rotationMap_apply, rotationMap_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hJ]
    module
  have h2 (v) : rotationMap J (θ + Real.pi / 2) (-J v) = rotationMap J θ v := by
    rw [map_neg, ← h1, hJ, map_neg, neg_neg]
  have h3 : rotate J (rotate (rotationMap J θ) η) = rotate (rotationMap J (θ + Real.pi / 2)) η :=
    funext fun x => ContinuousAlternatingMap.ext fun v => congrArg (η x) (funext fun i => h1 (v i))
  rw [conjDeriv, h3, extDeriv_rotationMap hM hJ hη, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, neg_smul, neg_add_eq_sub]
  exact funext fun x => ContinuousAlternatingMap.ext fun v =>
    congrArg ((Real.cos θ • conjDeriv J η - Real.sin θ • extDeriv (𝓡 n) η) x)
      (funext fun i => h2 (v i))

/-- The rotation by `e^i` of the smooth forms of degree `q`. -/
def formRotation (hM : CommutesWithCharts J M) (q : ℕ) :
    smoothForms (𝓡 n) M q →ₗ[ℝ] smoothForms (𝓡 n) M q where
  toFun η := ⟨rotate (rotationMap J 1) η.1, isSmoothForm_rotate (hM.rotationMap 1) η.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Manifold

attribute [local instance] Module.Grassmannian.classicalTopology

open Module.Grassmannian

/-- The rotation by `e^i` of the forms of a smooth projective variety. -/
def varietyRotation (S : SmoothProjectiveVariety) (q : ℕ) :
    componentForms.product.X S q →ₗ[ℝ] componentForms.product.X S q :=
  LinearMap.piMap fun c => formRotation (commutesWithCharts_complexStructure (c := c)) q

variable {S T : SmoothProjectiveVariety} {f : S.points → T.points} {q : ℕ}

/-- The rotation commutes with the pull-backs along regular maps. -/
theorem varietyRotation_map (hf : IsRegularPairMap _ _ f) (η : componentForms.product.X T q) :
    varietyRotation S q (componentForms.product.map hf q η) =
      componentForms.product.map hf q (varietyRotation T q η) := funext fun c => Subtype.ext <|
  (pullback_rotate (fun x v => map_rotationMap
    (show EuclideanSpace ℝ (Fin (2 * componentDim S c)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * componentDim T (componentImage hf c))) from mfderiv
        (𝓡 (2 * componentDim S c)) (𝓡 (2 * componentDim T _)) (componentMap hf c) x)
    (mfderiv_complexStructure hf (fun _ => rfl) x) v) _).symm

/-- The exterior derivative of a rotated form. -/
theorem d_varietyRotation (η : componentForms.product.X S q) :
    componentForms.product.d S q (varietyRotation S q η) = varietyRotation S (q + 1)
      (Real.cos 1 • componentForms.product.d S q η + Real.sin 1 • varietyConjDeriv S q η) :=
  funext fun c => Subtype.ext <| extDeriv_rotationMap commutesWithCharts_complexStructure
    complexStructure_complexStructure (η c).2

/-- The operator `d^c` on a rotated form. -/
theorem varietyConjDeriv_varietyRotation (η : componentForms.product.X S q) :
    varietyConjDeriv S q (varietyRotation S q η) = varietyRotation S (q + 1)
      (Real.cos 1 • varietyConjDeriv S q η - Real.sin 1 • componentForms.product.d S q η) :=
  funext fun c => Subtype.ext <| conjDeriv_rotationMap commutesWithCharts_complexStructure
    complexStructure_complexStructure (η c).2

/-- The powers of the rotation. -/
theorem varietyRotation_pow (m : ℕ) (η : componentForms.product.X S q)
    (c : ConnectedComponents S.points) : ((varietyRotation S q ^ m) η c).1 =
      rotate (rotationMap (complexStructure (componentDim S c)) m) (η c).1 := by
  induction m with
  | zero =>
    refine funext fun x => ContinuousAlternatingMap.ext fun v => congrArg ((η c).1 x)
      (funext fun i => ?_)
    rw [Nat.cast_zero]
    exact (rotationMap_zero _).symm
  | succ m ih =>
    rw [pow_succ']
    change rotate (rotationMap _ 1) ((varietyRotation S q ^ m) η c).1 = _
    rw [ih]
    refine funext fun x => ContinuousAlternatingMap.ext fun v => congrArg ((η c).1 x)
      (funext fun i => ?_)
    rw [Nat.cast_succ]
    exact rotationMap_rotationMap complexStructure_complexStructure _ _

/-- The polynomial with the roots `e^(i (2 a - q))` for `a ≤ q`. -/
def rotationPolynomial (q : ℕ) : ℂ[X] :=
  ∏ a ∈ Finset.range (q + 1), (X - C (rotationNumber ^ (2 * a) * (rotationNumber ^ q)⁻¹))

/-- The first terms of a sequence in `rotationSequences q`, multiplied by the coefficients of the
polynomial `rotationPolynomial q`, have the sum zero. -/
theorem sum_coeff_mul_eq_zero {f : ℕ → ℂ} (hf : f ∈ rotationSequences q) :
    ∑ m ∈ Finset.range ((rotationPolynomial q).natDegree + 1),
      (rotationPolynomial q).coeff m * f m = 0 := by
  let L : (ℕ → ℂ) →ₗ[ℂ] ℂ := ∑ m ∈ Finset.range ((rotationPolynomial q).natDegree + 1),
    (rotationPolynomial q).coeff m • LinearMap.proj m
  have hL (f : ℕ → ℂ) : L f = ∑ m ∈ Finset.range ((rotationPolynomial q).natDegree + 1),
      (rotationPolynomial q).coeff m * f m := by simp [L]
  have h : rotationSequences q ≤ LinearMap.ker L := Submodule.span_le.2 <| by
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hL, ← eval_eq_sum_range, rotationPolynomial, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 a.2) (by simp)
  exact (hL f).symm.trans (h hf)

/-- The value of a real functional on the complexification. -/
def Complexification.eval {M : Type*} [AddCommGroup M] [Module ℝ M] (φ : M →ₗ[ℝ] ℝ) :
    Complexification M →ₗ[ℂ] ℂ where
  toFun x := ⟨φ x.1, φ x.2⟩
  map_add' x y := Complex.ext (map_add φ x.1 y.1) (map_add φ x.2 y.2)
  map_smul' z x := Complex.ext
    (by change φ (z.re • x.1 - z.im • x.2) = z.re * φ x.1 - z.im * φ x.2; simp)
    (by change φ (z.re • x.2 + z.im • x.1) = z.re * φ x.2 + z.im * φ x.1; simp)

/-- An endomorphism whose powers have values in `rotationSequences q`. -/
theorem eval_aeval_rotationPolynomial {M : Type*} [AddCommGroup M] [Module ℝ M] {R : M →ₗ[ℝ] M}
    {φ : M →ₗ[ℝ] ℝ} (h : ∀ x, (fun m => (φ ((R ^ m) x) : ℂ)) ∈ rotationSequences q)
    (x : Complexification M) : Complexification.eval φ
      (aeval (Complexification.map R) (rotationPolynomial q) x) = 0 := by
  have hR (m : ℕ) : Complexification.eval φ ((Complexification.map R ^ m) x) =
      φ ((R ^ m) x.1) + Complex.I * φ ((R ^ m) x.2) := by
    have h1 : (Complexification.map R ^ m) x = ((R ^ m) x.1, (R ^ m) x.2) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, ih]
        rfl
    rw [h1]
    exact Complex.ext (by simp [Complexification.eval]) (by simp [Complexification.eval])
  rw [aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
  refine (Finset.sum_congr rfl fun m _ => ?_).trans (sum_coeff_mul_eq_zero
    (Submodule.add_mem _ (h x.1) (Submodule.smul_mem _ Complex.I (h x.2))))
  rw [LinearMap.smul_apply, map_smul, hR]
  rfl

/-- The rotation acts on the forms of type `(a, q - a)` as `e^(i (2 a - q))`. -/
theorem aeval_varietyRotation :
    aeval (Complexification.map (varietyRotation S q)) (rotationPolynomial q) = 0 := by
  refine LinearMap.ext fun x => ?_
  have key (c : ConnectedComponents S.points) (y : Component S c)
      (v : Fin q → EuclideanSpace ℝ (Fin (2 * componentDim S c))) :=
    eval_aeval_rotationPolynomial (R := varietyRotation S q) (q := q)
      (φ := { toFun η := (η c).1 y v, map_add' _ _ := rfl, map_smul' _ _ := rfl }) (fun η => by
        have h := multilinear_rotation_mem ((η c).1 y).toMultilinearMap v
          fun i => complexStructure (componentDim S c) (v i)
        refine (congrArg (· ∈ rotationSequences q) (funext fun m => ?_)).mpr h
        exact congrArg (fun ζ => (ζ y v : ℂ)) (varietyRotation_pow m η c)) x
  exact Prod.ext (funext fun c => Subtype.ext <| funext fun y => ContinuousAlternatingMap.ext
    fun v => congrArg Complex.re (key c y v)) (funext fun c => Subtype.ext <| funext fun y =>
      ContinuousAlternatingMap.ext fun v => congrArg Complex.im (key c y v))

end FurtherNotions.WeightFiltration

end
