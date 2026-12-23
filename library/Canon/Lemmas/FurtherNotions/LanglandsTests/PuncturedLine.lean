import Canon.Lemmas.FurtherNotions.LanglandsTests.AffineSpaceCohomology

/-!
# The logarithmic form on the punctured line

On the punctured line over a field the form `dx / x` is a section of the de Rham complex of the
structure sheaf which is not the differential of a function.

## Main results

* `FurtherNotions.LanglandsTests.exists_forall_d_ne`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AffineDModule PrimeSpectrum

open MvPolynomial (pderiv)

open AlgebraicGeometry.StructureSheaf (toOpenₗ const)

universe u

namespace FurtherNotions.LanglandsTests

attribute [local instance] functionsModule functions_isScalarTower forms_isScalarTower

variable {K : Type u} [Field K]

/-- No rational function `P / x ^ n` has derivative `1 / x`. -/
theorem numerator_ne (P : MvPolynomial (Fin 1) K) (n : ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) * (MvPolynomial.X 0 ^ n * pderiv 0 P -
      pderiv 0 (MvPolynomial.X 0 ^ n) * P) ≠ MvPolynomial.X 0 ^ n * MvPolynomial.X 0 ^ n := by
  have hc (d : Fin 1 →₀ ℕ) : MvPolynomial.coeff d (MvPolynomial.X 0 * pderiv 0 P) =
      d 0 * MvPolynomial.coeff d P := by
    induction P using MvPolynomial.induction_on' with
    | monomial m a =>
      classical
      rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      split_ifs with hm
      · rw [hm, nsmul_eq_mul]
      · simp
    | add p q hp hq =>
      rw [map_add, mul_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add, mul_add]
  intro h
  have hn : (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) * pderiv 0 (MvPolynomial.X 0 ^ n) =
      (n : MvPolynomial (Fin 1) K) * MvPolynomial.X 0 ^ n := by
    rcases n with _ | n
    · simp
    · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, Nat.add_sub_cancel]
      ring
  have h' : MvPolynomial.X 0 * pderiv 0 P - (n : MvPolynomial (Fin 1) K) * P =
      MvPolynomial.X 0 ^ n := by
    refine mul_left_cancel₀ (pow_ne_zero n (MvPolynomial.X_ne_zero (0 : Fin 1))) ?_
    rw [← h, mul_sub, mul_sub]
    linear_combination P * hn
  have e := congrArg (MvPolynomial.coeff (Finsupp.single 0 n)) h'
  rw [MvPolynomial.coeff_sub, hc, Finsupp.single_eq_same, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial, if_pos rfl, ← nsmul_eq_mul, ← nsmul_eq_mul,
    MvPolynomial.coeff_smul, sub_self] at e
  exact zero_ne_one e

variable (K) in
/-- The structure sheaf of the line. -/
abbrev lineSheaf : ModuleCat.{u} (WeylAlgebra K (Fin 1)) := structureSheaf K (Fin 1)

variable (K) in
/-- The unit vector field on the line. -/
abbrev unitField (p : ℕ) : Fin p → Fin 1 → K := fun _ _ => 1

/-- The value of a form on the unit vector field, as a polynomial. -/
def formValue (p : ℕ) :
    forms (lineSheaf K) p →ₗ[MvPolynomial (Fin 1) K] MvPolynomial (Fin 1) K where
  toFun ω := functionsEquiv K (Fin 1) (ω (unitField K p))
  map_add' _ _ := rfl
  map_smul' q ω :=
    Connection.ofPolynomial_smul_section
      (N := ModuleCat.of (MvPolynomial (Fin 1) K) (MvPolynomial (Fin 1) K)) _ q
      (functionsEquiv K (Fin 1) (ω (unitField K p)))

/-- The differential of a function is its derivative. -/
theorem formValue_deRhamDifferential (ω : forms (lineSheaf K) 0) :
    formValue 1 (deRhamDifferential _ 0 ω) = pderiv 0 (formValue 0 ω) := by
  show functionsEquiv K (Fin 1) (deRhamDifferential _ 0 ω (unitField K 1)) = _
  rw [deRhamDifferential_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    functionsEquiv_nabla, polynomialNabla_apply, Fin.sum_univ_one, one_smul]
  rfl

/-- On the punctured line no function has the differential `dx / x`. -/
theorem sheafMap_ne_const {dx : forms (lineSheaf K) 1} (hdx : formValue 1 dx = 1)
    (f : (FirstOrder.moduleSheaf K (forms (lineSheaf K) 0)).obj.obj
      (op (basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 1) K)))) :
    ((FirstOrder.sheafMap (deRhamDifferential (lineSheaf K) 0)
      (isFirstOrder_deRhamDifferential (lineSheaf K) 0)).hom.app (op _)).hom f ≠
        const dx (MvPolynomial.X 0) _ le_rfl := by
  intro h
  let x : MvPolynomial (Fin 1) K := MvPolynomial.X 0
  let η : PrimeSpectrum (MvPolynomial (Fin 1) K) := ⟨⊥, Ideal.isPrime_bot⟩
  have hx : x ∈ η.asIdeal.primeCompl := fun h => MvPolynomial.X_ne_zero (0 : Fin 1) h
  obtain ⟨⟨m, ⟨_, n, rfl⟩⟩, e⟩ := IsLocalizedModule.surj (Submonoid.powers x)
    (toOpenₗ (MvPolynomial (Fin 1) K) (forms (lineSheaf K) 0) (basicOpen x)) f
  have hs : x ^ n ∈ η.asIdeal.primeCompl := pow_mem hx n
  have e' : x ^ n • f.1 ⟨η, hx⟩ = LocalizedModule.mk m 1 :=
    congrFun (congrArg Subtype.val e) ⟨η, hx⟩
  have e1 : f.1 ⟨η, hx⟩ = LocalizedModule.mk m ⟨x ^ n, hs⟩ := by
    refine IsLocalizedModule.smul_injective
      (LocalizedModule.mkLinearMap η.asIdeal.primeCompl (forms (lineSheaf K) 0)) ⟨x ^ n, hs⟩ ?_
    refine e'.trans (Eq.trans ?_
      (LocalizedModule.smul'_mk (S := η.asIdeal.primeCompl) (x ^ n) m ⟨x ^ n, hs⟩).symm)
    exact LocalizedModule.mk_eq.2 ⟨1, by simp [Submonoid.smul_def]⟩
  have h1 : FirstOrder.localizeAt _ _ η (f.1 ⟨η, hx⟩) = LocalizedModule.mk dx ⟨x, hx⟩ :=
    congrFun (congrArg Subtype.val h) ⟨η, hx⟩
  rw [e1] at h1
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 ((FirstOrder.localize_mk ..).symm.trans h1)
  have h2 := congrArg (formValue 1) hu
  simp only [Submonoid.smul_def, Submonoid.coe_mul, map_smul, smul_eq_mul, hdx, mul_one] at h2
  refine numerator_ne (formValue 0 m) n (mul_left_cancel₀ (a := (u : MvPolynomial (Fin 1) K))
    (fun hu => u.2 hu) (Eq.trans ?_ h2))
  have h3 : formValue 1 (FirstOrder.numerator (deRhamDifferential (lineSheaf K) 0) m (x ^ n)) =
      x ^ n * pderiv 0 (formValue 0 m) - pderiv 0 (x ^ n) * formValue 0 m := by
    rw [FirstOrder.numerator, FirstOrder.commutator, map_sub, map_sub, map_smul,
      formValue_deRhamDifferential, formValue_deRhamDifferential, map_smul, smul_eq_mul,
      smul_eq_mul, MvPolynomial.pderiv_mul]
    ring
  rw [h3]

variable (K) in
/-- Some section in degree one of the de Rham complex on the punctured line is not the differential
of a function: `dx / x`. -/
theorem exists_forall_d_ne :
    ∃ ω : ((deRhamSheafComplex (lineSheaf K)).X 1).obj.obj
        (op (basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 1) K))),
      ∀ f, (((deRhamSheafComplex (lineSheaf K)).d 0 1).hom.app (op _)).hom f ≠ ω := by
  let U := basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 1) K)
  let x : forms (lineSheaf K) 0 := AlternatingMap.constOfIsEmpty K (Fin 1 → K) (Fin 0)
    ((functionsEquiv K (Fin 1)).symm (MvPolynomial.X 0))
  have hx : formValue 1 (deRhamDifferential _ 0 x) = 1 :=
    (formValue_deRhamDifferential x).trans (MvPolynomial.pderiv_X_self 0)
  let e₀ := deRhamSheafComplexXIso (lineSheaf K) 0
  let e₁ := deRhamSheafComplexXIso (lineSheaf K) 1
  let w : (FirstOrder.moduleSheaf K (forms (lineSheaf K) 1)).obj.obj (op U) :=
    const (deRhamDifferential _ 0 x) (MvPolynomial.X 0) U le_rfl
  refine ⟨(e₁.inv.hom.app (op U)).hom w,
    fun f hf => sheafMap_ne_const hx ((e₀.hom.hom.app (op U)).hom f) ?_⟩
  have h : (deRhamSheafComplex (lineSheaf K)).d ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ) ≫ e₁.hom =
      e₀.hom ≫ FirstOrder.sheafMap (deRhamDifferential (lineSheaf K) 0)
        (isFirstOrder_deRhamDifferential (lineSheaf K) 0) := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    exact deRhamSheafComplex_d_eq (lineSheaf K) 0
  exact (congrArg (fun g => (g.hom.app (op U)).hom f) h).symm.trans
    ((congrArg (e₁.hom.hom.app (op U)).hom hf).trans
      (congrArg (fun g : FirstOrder.moduleSheaf K (forms (lineSheaf K) 1) ⟶ _ =>
        (g.hom.app (op U)).hom w) e₁.inv_hom_id))

end FurtherNotions.LanglandsTests
