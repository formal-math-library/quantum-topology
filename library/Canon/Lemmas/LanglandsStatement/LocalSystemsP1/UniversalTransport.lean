/-
The transport of the connection d + a dt/t.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ConnectionForm
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ToFamily
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderClasses
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LogClass

/-!
# The family of the first-order connection d + a dt/t

Let `a` be a vector whose convolution square vanishes, as one with values in an ideal of square
zero. Along a map of points moving the coordinate from `t` to `t'` the family of the connection
`d + a dt/t` translates the trivialisation by the exponential of `log (t'/t) a`: it is the family
of the universal connection at `a`.

## Main results

* `LanglandsStatement.ProjectiveLine.familyObj_map_mapTrivialisation_pureForm`
* `LanglandsStatement.ProjectiveLine.familyObj_map_mapTrivialisation_log`
* `LanglandsStatement.ProjectiveLine.pointForm_expUnit_eq_one_add`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open TensorProduct HopfAlgebra HopfAlgebra.AffineTorsor WithConv IsNilpotent
open scoped LaurentPolynomial

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : Type u} [CommRing R]
  [Algebra k R]

section Forms

variable {A : Type u} [CommRing A] [Algebra k A]

/-- Forms `a u` and `a v` multiply to zero when `a` squares to zero. -/
theorem pureForm_mul_pureForm {a : WithConv (H →ₗ[k] R)} (ha : a * a = 0) (u v : A) :
    pureForm u a * pureForm v a = 0 := by
  refine WithConv.ofConv_injective (LinearMap.ext fun h ↦ ?_)
  have h0 : LinearMap.mul' k R (TensorProduct.map a.ofConv a.ofConv (Coalgebra.comul h)) = 0 :=
    LinearMap.congr_fun (congrArg WithConv.ofConv ha) h
  rw [LinearMap.convMul_apply, ofConv_zero, LinearMap.zero_apply,
    show (0 : R ⊗[k] A) = LinearMap.mul' k R (TensorProduct.map a.ofConv a.ofConv
      (Coalgebra.comul h)) ⊗ₜ (u * v) by rw [h0, TensorProduct.zero_tmul]]
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
  | tmul b c => simp

/-- The form `a u` is the multiple by `u` of the constant form `a`. -/
theorem tmul_smul_pureForm_one (u : A) (a : WithConv (H →ₗ[k] R)) :
    ((1 : R) ⊗ₜ[k] u) • pureForm (1 : A) a = pureForm u a :=
  WithConv.ofConv_injective (LinearMap.ext fun h ↦ by simp)

/-- The exponential of a vector of square zero is the unit plus its multiple. -/
theorem pointForm_expUnit_eq_one_add [Algebra ℚ A] (ξ : TangentVector k H A)
    (hξ : ξ.form * ξ.form = 0) {e : A} (he : IsNilpotent e) :
    pointForm (expUnit ξ he : WithConv (H →ₐ[k] A)) = 1 + e • ξ.form := by
  have h2 : (e • ξ.form) ^ 2 = 0 := by rw [smul_pow, pow_two ξ.form, hξ, smul_zero]
  refine Eq.trans (Bialgebra.toLinearMap_formalExp ξ.leibniz he) ?_
  simp [exp_eq_sum h2, Finset.sum_range_succ]

end Forms

variable [CharZero k] [Algebra ℚ R] {E : ObjectProperty (LinePoint k)} {τ : LinePoint k}

/-- **The transport of `d + a ω₀`.** Along a map of points the family of the connection moves the
trivialisation by `1 + a ℓ`, with `ℓ` the integral of `ω₀` over the displacement. -/
theorem familyObj_map_mapTrivialisation_pureForm (hτ : IsChartPoint E τ)
    (P : ChartConnection H R τ) {φ : Hom (Algebra.ofId k (R ⊗[k] τ.alg)) (unit k H) P.torsor}
    {ω₀ : τ.alg} {a : WithConv (H →ₗ[k] R)} (ha : a * a = 0)
    (hφ : IsConnectionForm P.deriv.toLinearMap φ (pureForm ω₀ a))
    {z w : E.FullSubcategory} (f : z ⟶ w) {n : ℕ}
    (hn : (f.hom.toAlgHom z.obj.pt - w.obj.pt) ^ (n + 1) = 0)
    {g : Points k H (R ⊗[k] w.obj.alg)}
    (hg : pointForm (g : WithConv (H →ₐ[k] R ⊗[k] w.obj.alg)) = 1 + pureForm
      (∑ i ∈ Finset.range n, dividedPow (f.hom.toAlgHom z.obj.pt - w.obj.pt) (i + 1) *
        (ChartConnection.pointHom hτ w).toAlgHom
          (((ChartConnection.coordDeriv hτ : τ.alg →ₗ[k] τ.alg) ^ i) ω₀)) a) :
    ((P.familyObj hτ).map f).mapTrivialisation
        ((P.torsor.baseChangeHom
          (valuesMap R (ChartConnection.pointHom hτ z))).mapTrivialisation φ) =
      translateLeft g ((P.torsor.baseChangeHom
        (valuesMap R (ChartConnection.pointHom hτ w))).mapTrivialisation φ) := by
  set D := ChartConnection.coordDeriv hτ
  set p := ChartConnection.pointHom hτ w
  let V := P.torsor.baseChange (valuesMap R p)
  let b : Hom (valuesMap R p) P.torsor V := P.torsor.baseChangeHom (valuesMap R p)
  let ι := AlgHom.convMap H P.torsor.baseMap
  let Φ := pointForm (homPoint φ : WithConv (H →ₐ[k] P.torsor.A))
  let Ψ := pointForm (homPoint (b.mapTrivialisation φ) : WithConv (H →ₐ[k] V.A))
  have hd := P.deriv_algebraMap hτ (ChartConnection.coordDeriv_pt hτ)
  -- the derivatives of the trivialisation
  have hpow : ∀ (i : ℕ) (h : H), ((P.deriv : P.torsor.A →ₗ[k] P.torsor.A) ^ (i + 1))
      (φ.toAlgHom h) =
        (ι (pureForm (((D : τ.alg →ₗ[k] τ.alg) ^ i) ω₀) a) * Φ).ofConv h := by
    intro i
    induction i with
    | zero => intro h; rw [pow_one]; exact hφ.apply h
    | succ i ih =>
      intro h
      rw [pow_succ' _ (i + 1), Module.End.mul_apply, ih]
      have e : derivForm P.deriv.toLinearMap
          (ι (pureForm (((D : τ.alg →ₗ[k] τ.alg) ^ i) ω₀) a) * Φ) =
            ι (pureForm (((D : τ.alg →ₗ[k] τ.alg) ^ (i + 1)) ω₀) a) * Φ := by
        rw [derivForm_mul, show derivForm P.deriv.toLinearMap Φ = ι (pureForm ω₀ a) * Φ from hφ,
          ← mul_assoc (ι (pureForm _ a)), ← map_mul ι, pureForm_mul_pureForm ha, map_zero,
          zero_mul, add_zero]
        refine congrArg (· * Φ) (WithConv.ofConv_injective (LinearMap.ext fun x ↦ ?_))
        refine (hd _).trans ?_
        rw [pow_succ', Module.End.mul_apply]
        rfl
      exact LinearMap.congr_fun (congrArg WithConv.ofConv e) h
  -- their images at `w`
  have himg : ∀ (i : ℕ) (h : H),
      b.toAlgHom (((P.deriv : P.torsor.A →ₗ[k] P.torsor.A) ^ (i + 1)) (φ.toAlgHom h)) =
        (AlgHom.convMap H V.baseMap
          (pureForm (p.toAlgHom (((D : τ.alg →ₗ[k] τ.alg) ^ i) ω₀)) a) * Ψ).ofConv h := by
    intro i h
    rw [hpow]
    have e : AlgHom.convMap H b.toAlgHom
        (ι (pureForm (((D : τ.alg →ₗ[k] τ.alg) ^ i) ω₀) a) * Φ) =
          AlgHom.convMap H V.baseMap
            (pureForm (p.toAlgHom (((D : τ.alg →ₗ[k] τ.alg) ^ i) ω₀)) a) * Ψ := by
      rw [map_mul]
      refine congrArg₂ (· * ·) (WithConv.ofConv_injective (LinearMap.ext fun x ↦ ?_)) rfl
      exact b.map_algebraMap _
    exact LinearMap.congr_fun (congrArg WithConv.ofConv e) h
  set e := f.hom.toAlgHom z.obj.pt - w.obj.pt
  set c : ℕ → w.obj.alg := fun i ↦
    dividedPow e (i + 1) * p.toAlgHom (((D : τ.alg →ₗ[k] τ.alg) ^ i) ω₀)
  have hdp : ∀ i, dividedPow (ChartConnection.displacement R f.hom) i = 1 ⊗ₜ dividedPow e i :=
    fun i ↦
    (map_dividedPow (Algebra.TensorProduct.includeRight : w.obj.alg →ₐ[k] R ⊗[k] w.obj.alg).toRingHom
      e i).symm
  have hn' : ChartConnection.displacement R f.hom ^ (n + 1) = 0 := by
    show ((1 : R) ⊗ₜ[k] e) ^ (n + 1) = 0
    rw [Algebra.TensorProduct.tmul_pow, hn, TensorProduct.tmul_zero]
  refine Hom.ext (AlgHom.ext fun h ↦ ?_)
  have hrhs : pointForm (homPoint (translateLeft g (b.mapTrivialisation φ)) :
      WithConv (H →ₐ[k] V.A)) =
        Ψ + ∑ i ∈ Finset.range n, AlgHom.convMap H V.baseMap (pureForm (c i) a) * Ψ := by
    rw [homPoint_translateLeft, Units.val_mul, map_mul pointForm]
    show AlgHom.convMap H V.baseMap (pointForm (g : WithConv (H →ₐ[k] R ⊗[k] w.obj.alg))) * Ψ = _
    rw [hg, map_add, map_one, add_mul, one_mul, ← Finset.sum_mul, ← map_sum]
    refine congrArg (fun F ↦ Ψ + AlgHom.convMap H V.baseMap F * Ψ) ?_
    exact WithConv.ofConv_injective (LinearMap.ext fun x ↦ by simp [c])
  refine Eq.trans ?_ (LinearMap.congr_fun (congrArg WithConv.ofConv hrhs) h).symm
  refine (P.familyObj_map_apply hτ f (φ.toAlgHom h)).trans ?_
  rw [taylor_apply _ hn', Finset.sum_range_succ', dividedPow_zero, one_smul, pow_zero, add_comm,
    ofConv_add, LinearMap.add_apply, ofConv_sum, LinearMap.sum_apply]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [AlgHom.toLinearMap_apply, himg, hdp]
  refine (LinearMap.congr_fun (congrArg WithConv.ofConv (?_ :
    ((1 : R) ⊗ₜ[k] dividedPow e (i + 1)) • (AlgHom.convMap H V.baseMap
      (pureForm (p.toAlgHom (((D : τ.alg →ₗ[k] τ.alg) ^ i) ω₀)) a) * Ψ) =
      AlgHom.convMap H V.baseMap (pureForm (c i) a) * Ψ)) h)
  rw [← smul_mul_assoc]
  refine congrArg (· * Ψ) (WithConv.ofConv_injective (LinearMap.ext fun x ↦ ?_))
  show ((1 : R) ⊗ₜ[k] dividedPow e (i + 1)) • algebraMap (R ⊗[k] w.obj.alg) V.A
      (a.ofConv x ⊗ₜ p.toAlgHom (((D : τ.alg →ₗ[k] τ.alg) ^ i) ω₀)) =
    algebraMap (R ⊗[k] w.obj.alg) V.A (a.ofConv x ⊗ₜ c i)
  rw [Algebra.smul_def, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

omit [CharZero k] in
/-- The derivatives of `T⁻¹`. -/
theorem pow_coordDeriv_T_neg_one (D : Derivation k k[T;T⁻¹] k[T;T⁻¹])
    (hD : D (LaurentPolynomial.T 1) = 1) (i : ℕ) :
    ((D : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹]) ^ i) (LaurentPolynomial.T (-1)) =
      ((-1) ^ i * i.factorial : k) • LaurentPolynomial.T (-1) ^ (i + 1) := by
  have h1 : D (LaurentPolynomial.T (-1)) = -(LaurentPolynomial.T (-1) ^ 2) := by
    have h : LaurentPolynomial.T (R := k) 1 * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    have h' := congrArg D h
    rw [Derivation.leibniz, hD, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul, mul_one] at h'
    linear_combination (LaurentPolynomial.T (R := k) (-1)) * h' -
      D (LaurentPolynomial.T (-1)) * h
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, Derivation.coeFn_coe, Derivation.leibniz_pow,
      h1, Nat.add_sub_cancel, smul_eq_mul, mul_neg, ← pow_add, smul_neg, smul_neg,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, ← neg_smul, Nat.factorial_succ]
    congr 1
    push_cast
    ring

omit [CharZero k] in
/-- The coefficients of `(t + e)⁻¹`. -/
theorem coeff_displaced_neg_one {B : Type*} [CommRing B] (t : Bˣ) (i : ℕ) :
    PowerSeries.coeff i
        ((FormalLine.displaced t ^ (-1 : ℤ) : (PowerSeries B)ˣ) : PowerSeries B) =
      (-1) ^ i * ((t⁻¹ : Bˣ) : B) ^ (i + 1) := by
  set F := ((FormalLine.displaced t ^ (-1 : ℤ) : (PowerSeries B)ˣ) : PowerSeries B)
  have h : (PowerSeries.C (t : B) + PowerSeries.X) * F = 1 := by
    rw [← FormalLine.coe_displaced, ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one]
  induction i with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) h
    rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, add_zero,
      PowerSeries.coeff_one, if_pos rfl] at h0
    rw [pow_zero, one_mul, zero_add, pow_one]
    exact (Units.inv_eq_of_mul_eq_one_right h0).symm
  | succ i ih =>
    have h1 := congrArg (PowerSeries.coeff (i + 1)) h
    rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ih,
      PowerSeries.coeff_one, if_neg i.succ_ne_zero] at h1
    linear_combination ((t⁻¹ : Bˣ) : B) * h1 -
      PowerSeries.coeff (i + 1) F * t.inv_mul

/-- **The universal connection.** On the punctured line the family of `d + a dt/t` moves the
trivialisation along a map of points by `1 + log (t'/t) a`, where `t'` and `t` are the coordinates
of the source and of the target. -/
theorem familyObj_map_mapTrivialisation_log (P : ChartConnection H R (puncturedTaut k))
    {φ : Hom (Algebra.ofId k (R ⊗[k] (puncturedTaut k).alg)) (unit k H) P.torsor}
    {a : WithConv (H →ₗ[k] R)} (ha : a * a = 0)
    (hφ : IsConnectionForm P.deriv.toLinearMap φ
      (pureForm (LaurentPolynomial.T (-1) : k[T;T⁻¹]) a))
    {z w : (puncturedFinitePoints (k := k)).FullSubcategory} (f : z ⟶ w)
    {t t' : (w.obj.alg : Type u)ˣ} (ht : (t : w.obj.alg) = w.obj.pt)
    (ht' : (t' : w.obj.alg) = f.hom.toAlgHom z.obj.pt)
    {g : Points k H (R ⊗[k] w.obj.alg)}
    (hg : pointForm (g : WithConv (H →ₐ[k] R ⊗[k] w.obj.alg)) =
      1 + pureForm (logUnipotent ((t' * t⁻¹ : (w.obj.alg : Type u)ˣ) : w.obj.alg)) a) :
    ((P.familyObj isChartPoint_puncturedTaut).map f).mapTrivialisation
        ((P.torsor.baseChangeHom (valuesMap R
          (ChartConnection.pointHom isChartPoint_puncturedTaut z))).mapTrivialisation φ) =
      translateLeft g ((P.torsor.baseChangeHom (valuesMap R
        (ChartConnection.pointHom isChartPoint_puncturedTaut w))).mapTrivialisation φ) := by
  set p := ChartConnection.pointHom isChartPoint_puncturedTaut w
  set e := f.hom.toAlgHom z.obj.pt - w.obj.pt with he'
  obtain ⟨n, hn⟩ := isNilpotent_pt f.hom
  have hn1 : e ^ (n + 1) = 0 := pow_eq_zero_of_le n.le_succ hn
  refine familyObj_map_mapTrivialisation_pureForm _ P ha hφ f hn1 ?_
  have hp : p.toAlgHom (LaurentPolynomial.T (-1) : k[T;T⁻¹]) = ((t⁻¹ : (w.obj.alg : Type u)ˣ) :
      w.obj.alg) := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
    refine Eq.trans (congrArg (· * _) (ht.trans
      (ChartConnection.pointHom_pt isChartPoint_puncturedTaut w).symm)) ?_
    refine (map_mul p.toAlgHom _ _).symm.trans ?_
    have h1 : LaurentPolynomial.T (R := k) 1 * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]
      simp
    exact (congrArg p.toAlgHom h1).trans (map_one _)
  have htt : (t' : w.obj.alg) = t + e := by rw [ht, ht', he', add_sub_cancel]
  rw [hg, ← FormalLine.evalNilpotent_logPrimitive (δ := e) ⟨n + 1, hn1⟩ htt,
    FormalLine.evalNilpotent_apply hn1, Finset.sum_range_succ']
  refine congrArg (fun l : w.obj.alg ↦ 1 + pureForm l a) ?_
  simp only [pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    FormalLine.constantCoeff_logPrimitive, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FormalLine.logPrimitive, PowerSeries.coeff_mk, if_neg i.succ_ne_zero, Nat.add_sub_cancel,
    coeff_displaced_neg_one]
  refine Eq.trans ?_ (congrArg (fun x ↦ dividedPow e (i + 1) * p.toAlgHom x)
    (pow_coordDeriv_T_neg_one _ (ChartConnection.coordDeriv_pt isChartPoint_puncturedTaut) i)).symm
  refine Eq.trans ?_ (congrArg (fun x ↦ dividedPow e (i + 1) * x)
    ((map_smul p.toAlgHom _ _).trans (congrArg _ ((map_pow p.toAlgHom _ _).trans
      (congrArg (· ^ (i + 1)) hp))))).symm
  rw [dividedPow, Algebra.smul_def, Algebra.smul_def,
    show algebraMap k w.obj.alg ((-1) ^ i * (i.factorial : k)) =
      (-1) ^ i * algebraMap ℚ w.obj.alg (i.factorial : ℚ) by
        rw [map_mul, map_pow, map_neg, map_one, map_natCast, map_natCast]]
  have hq : algebraMap ℚ w.obj.alg ((i + 1).factorial : ℚ)⁻¹ *
      algebraMap ℚ w.obj.alg (i.factorial : ℚ) =
        algebraMap ℚ w.obj.alg ((i + 1 : ℕ) : ℚ)⁻¹ := by
    rw [← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.factorial_ne_zero), mul_one]
  rw [← hq]
  ring

end LanglandsStatement.ProjectiveLine

end
