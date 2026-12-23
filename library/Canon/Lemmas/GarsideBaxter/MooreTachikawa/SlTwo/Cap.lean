/-
The cap of the field theory for `SL₂`: the group times the slice `e + ℂ f`.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoSlice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.KostantSlice
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SliceBundle

/-!
# The cap for `SL₂`

The forms `ξ ↦ tr (!![0, 1; t, 0] ξ)` form a line in the dual of the Lie algebra, and `SL₂` times
this line is a symplectic subvariety of `T*SL₂`.  Its functions are the polynomials in the
parameter with coefficients in the functions on the group.  Functions of the second column of
the group commute.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlTwo.IsCapCoordinates C ε`: the functions on the cap as
  polynomials in the parameter, with the action, the moment map and the bracket that is needed.

## Main results

* `GarsideBaxter.MooreTachikawa.SlTwo.exists_cap`: the cap exists.
* `GarsideBaxter.MooreTachikawa.SlTwo.finiteType_of_capEquiv`,
  `GarsideBaxter.MooreTachikawa.SlTwo.isReduced_of_capEquiv`: its functions are of finite type
  and reduced.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup Polynomial
open SlTwo (Lie mat mat_e mat_h mat_f tangentE tangentH tangentF smooth_functions)
open HopfAlgebra.SpecialLinearFunctions (entry)

namespace GarsideBaxter.MooreTachikawa.SlTwo

/-- The slice point with parameter `t`. -/
def capForm (t : ℂ) : Module.Dual ℂ Lie :=
  traceDual !![0, 1; t, 0]

/-- The value of a slice point. -/
theorem capForm_apply (t : ℂ) (ξ : Lie) : capForm t ξ = mat ξ 1 0 + t * mat ξ 0 1 := by
  change (!![0, 1; t, 0] * mat ξ).trace = _
  simp [Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The value of a fibre coordinate along the slice, as a polynomial in the parameter. -/
def capFibre : Lie →ₗ[ℂ] Polynomial (specialLinear 2).functions where
  toFun ξ := C (algebraMap ℂ _ (mat ξ 1 0)) + C (algebraMap ℂ _ (mat ξ 0 1)) * X
  map_add' ξ η := by
    simp only [map_add, Matrix.add_apply, add_mul]
    ring
  map_smul' c ξ := by
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def,
      map_mul, Polynomial.algebraMap_apply, mul_add, mul_assoc]

/-- Restriction of functions to `SL₂` times the slice. -/
def restrictCap :
    (specialLinear 2).CotangentFunctions →ₐ[ℂ] Polynomial (specialLinear 2).functions :=
  Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom ℂ _ _)
    (SymmetricAlgebra.lift capFibre)

/-- The restriction of a function on the group. -/
theorem restrictCap_base (f : (specialLinear 2).functions) :
    restrictCap (baseFunction f) = C f := by
  simp [restrictCap]

/-- The restriction of a fibre coordinate. -/
theorem restrictCap_fibre (ξ : Lie) : restrictCap (fibreFunction ξ) = capFibre ξ := by
  simp [restrictCap]

/-- Evaluation at a point of the group and a value of the parameter. -/
def capEval (g : (specialLinear 2).Point) (t : ℂ) :
    Polynomial (specialLinear 2).functions →ₐ[ℂ] ℂ :=
  (Polynomial.aeval t).comp (Polynomial.mapAlgHom g)

/-- The value of a constant polynomial. -/
@[simp]
theorem capEval_C (g : (specialLinear 2).Point) (t : ℂ) (f : (specialLinear 2).functions) :
    capEval g t (C f) = g f := by
  simp [capEval]

/-- The value of the parameter. -/
@[simp]
theorem capEval_X (g : (specialLinear 2).Point) (t : ℂ) : capEval g t X = t := by
  simp [capEval]

/-- A polynomial with all values zero is zero. -/
theorem eq_zero_of_capEval {p : Polynomial (specialLinear 2).functions}
    (h : ∀ g t, capEval g t p = 0) : p = 0 := by
  have := smooth_functions
  refine Polynomial.ext fun n ↦ eq_of_forall_point fun g ↦ ?_
  have hz : p.map (g : (specialLinear 2).functions →+* ℂ) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun t _ ↦ by
      simpa [capEval] using h g t)
  simpa using congrArg (Polynomial.coeff · n) hz

/-- The restriction evaluates as the function at the point of the slice. -/
theorem capEval_restrictCap (g : (specialLinear 2).Point) (t : ℂ)
    (x : (specialLinear 2).CotangentFunctions) :
    capEval g t (restrictCap x) = cotangentEval g (capForm t) x := by
  refine DFunLike.congr_fun (cotangentFunctions_algHom_ext
    (F := (capEval g t).comp restrictCap) (fun f ↦ ?_) fun ξ ↦ ?_) x
  · rw [AlgHom.comp_apply, restrictCap_base, capEval_C]
    simp [cotangentEval, restrictFibre]
  · rw [AlgHom.comp_apply, restrictCap_fibre]
    simp [capFibre, cotangentEval, restrictFibre, capForm_apply, mul_comm t]

/-- A function restricts to zero exactly when it vanishes on `SL₂` times the slice. -/
theorem restrictCap_eq_zero_iff (x : (specialLinear 2).CotangentFunctions) :
    restrictCap x = 0 ↔ ∀ g, ∀ ν ∈ Set.range capForm, cotangentEval g ν x = 0 := by
  refine ⟨?_, fun h ↦ eq_zero_of_capEval fun g t ↦ ?_⟩
  · rintro h g _ ⟨t, rfl⟩
    rw [← capEval_restrictCap, h, map_zero]
  · rw [capEval_restrictCap]
    exact h g _ ⟨t, rfl⟩

/-- The isomorphism `ε` gives the coordinates of the cap: its functions are polynomials in the
parameter over the functions on the group, the group translating on the left, with the moment
map of the slice and with commuting functions of the second column. -/
structure IsCapCoordinates (Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2)
    (ε : Z.carrier ≃ₐ[ℂ] Polynomial (specialLinear 2).functions) : Prop where
  /-- The group translates on the left. -/
  act_base : ∀ g f, ε ((Z.action ()).act g (ε.symm (C f))) = C (leftShift (pointInv g) f)
  /-- The parameter is invariant. -/
  act_param : ∀ g, (Z.action ()).act g (ε.symm X) = ε.symm X
  /-- The moment map at `g` and `t` is the slice point moved by `g`. -/
  capEval_comoment : ∀ g t ξ, capEval g t (ε ((Z.action ()).comoment ξ)) =
    capForm t (PointDerivation.adjoint (pointInv g) ξ)
  /-- The entries of the second column commute. -/
  bracket_column : Z.poisson.bracket (ε.symm (C (entry ℂ 2 0 1))) (ε.symm (C (entry ℂ 2 1 1))) = 0

/-- An algebra that is polynomial over the functions on `SL₂` is of finite type. -/
theorem finiteType_of_capEquiv {A : Type} [CommRing A] [Algebra ℂ A]
    (ε : A ≃ₐ[ℂ] Polynomial (specialLinear 2).functions) : Algebra.FiniteType ℂ A :=
  haveI : Algebra.FiniteType ℂ (Polynomial (specialLinear 2).functions) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ (specialLinear 2).functions)
      inferInstance
  Algebra.FiniteType.equiv inferInstance ε.symm

/-- An algebra that is polynomial over the functions on `SL₂` is reduced. -/
theorem isReduced_of_capEquiv {A : Type} [CommRing A] [Algebra ℂ A]
    (ε : A ≃ₐ[ℂ] Polynomial (specialLinear 2).functions) : IsReduced A := by
  refine ⟨fun x ⟨n, hx⟩ ↦ ε.injective ?_⟩
  rw [map_zero]
  refine eq_zero_of_capEval fun g t ↦ IsReduced.eq_zero _ ⟨n, ?_⟩
  rw [← map_pow, ← map_pow, hx, map_zero, map_zero]

/-- The cap: `SL₂` times the slice inside the cotangent bundle. -/
theorem exists_cap :
    ∃ (Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2)
      (ε : Z.carrier ≃ₐ[ℂ] Polynomial (specialLinear 2).functions),
      HamiltonianAlgebra.IsSliceBundle
        (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) Z ∧ IsCapCoordinates Z ε := by
  have := smooth_functions
  obtain ⟨T, e, hT⟩ := SlTwo.exists_cotangent
  let ρ : T.carrier →ₐ[ℂ] Polynomial (specialLinear 2).functions :=
    restrictCap.comp e.symm.toAlgHom
  let I : Ideal T.carrier := RingHom.ker ρ
  have hI : ∀ x, x ∈ I ↔ ρ x = 0 := fun x ↦ RingHom.mem_ker
  let η : Lie → T.carrier := fun ξ ↦ e (fibreFunction ξ)
  let b : (specialLinear 2).functions →ₐ[ℂ] T.carrier :=
    e.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let D : Lie → (specialLinear 2).functions → (specialLinear 2).functions := fun ξ f ↦
    TensorProduct.rid ℂ _ ((PointDerivation.toForm ℂ (specialLinear 2).functions ξ).lTensor
      (specialLinear 2).functions (Coalgebra.comul f))
  have hρb : ∀ f, ρ (b f) = C f := fun f ↦ by simp [ρ, b, restrictCap]
  have hρf : ∀ ξ, ρ (η ξ) = capFibre ξ := fun ξ ↦ by simp [ρ, η, restrictCap_fibre]
  have hρE : ρ (η tangentE) = X := by simp [hρf, capFibre, mat_e]
  let s : Set T.carrier := {η tangentH, η tangentF - 1}
  have hs : ∀ x ∈ s, x ∈ I := by
    rintro x (rfl | rfl) <;> simp [hI, hρf, capFibre, mat_h, mat_f]
  have hH : η tangentH ∈ I := hs _ (Or.inl rfl)
  have hF : η tangentF - 1 ∈ I := hs _ (Or.inr rfl)
  let back : Polynomial (specialLinear 2).functions →ₐ[ℂ] T.carrier :=
    Polynomial.aevalTower b (η tangentE)
  have hspan : I = Ideal.span s := by
    refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.2 hs)
    have key : ((Ideal.Quotient.mkₐ ℂ (Ideal.span s)).comp (back.comp ρ)).comp e.toAlgHom =
        (Ideal.Quotient.mkₐ ℂ (Ideal.span s)).comp e.toAlgHom := by
      refine cotangentFunctions_algHom_ext (fun f ↦ ?_) fun ξ ↦ ?_
      · change Ideal.Quotient.mkₐ ℂ _ (back (ρ (b f))) = Ideal.Quotient.mkₐ ℂ _ (b f)
        rw [hρb]
        simp [back]
      · change Ideal.Quotient.mkₐ ℂ _ (back (ρ (η ξ))) = Ideal.Quotient.mkₐ ℂ _ (η ξ)
        rw [hρf]
        refine (Ideal.Quotient.eq.2 ?_).symm
        have e1 : η ξ - back (capFibre ξ) =
            mat ξ 0 0 • η tangentH + mat ξ 1 0 • (η tangentF - 1) := by
          have hξ : η ξ = mat ξ 0 1 • η tangentE + mat ξ 0 0 • η tangentH +
              mat ξ 1 0 • η tangentF := by
            conv_lhs => rw [SlTwo.eq_combination ξ]
            simp only [η, fibreFunction, map_add, map_smul, tmul_add, tmul_smul]
          rw [hξ]
          simp only [back, capFibre, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul,
            Polynomial.aevalTower_C, Polynomial.aevalTower_X, AlgHom.commutes, Algebra.smul_def]
          ring
        change η ξ - back (capFibre ξ) ∈ Ideal.span s
        rw [e1]
        exact add_mem (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span (Or.inl rfl)))
          (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span (Or.inr rfl)))
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := DFunLike.congr_fun key (e.symm x)
    simpa [(hI x).1 hx] using this.symm
  have hgen : ∀ a, (∀ x ∈ s, T.poisson.bracket a x ∈ I) → ∀ i ∈ I, T.poisson.bracket a i ∈ I :=
    fun a ha i hi ↦ by
      rw [hspan] at hi ⊢
      exact T.poisson.bracket_mem_span (fun x hx ↦ hspan ▸ ha x hx) hi
  have hbf : ∀ f ξ, T.poisson.bracket (b f) (η ξ) = b (D ξ f) := fun f ξ ↦
    (T.poisson.bracket_swap _ _).trans
      ((congrArg Neg.neg (hT.bracket_fibre_base ξ f)).trans (neg_neg _))
  have hfb : ∀ f ξ, T.poisson.bracket (η ξ) (b f) = -b (D ξ f) := fun f ξ ↦
    hT.bracket_fibre_base ξ f
  have hbb : ∀ f f', T.poisson.bracket (b f) (b f') = 0 := hT.bracket_base
  have hff : ∀ ξ ζ, T.poisson.bracket (η ξ) (η ζ) = -η ⁅ξ, ζ⁆ := fun ξ ζ ↦ hT.bracket_fibre ξ ζ
  have hηtwo : ∀ ξ, η (2 • ξ) = 2 * η ξ := fun ξ ↦ by
    simp only [η, fibreFunction, map_nsmul, tmul_smul]
    simp [two_mul, two_smul]
  have hηneg : ∀ ξ, η (-ξ) = -η ξ := fun ξ ↦ by simp [η, fibreFunction, tmul_neg]
  have hHF : T.poisson.bracket (η tangentH) (η tangentF) = 2 * η tangentF := by
    rw [hff, SlTwo.lie_h_f, hηneg, neg_neg, hηtwo]
  have hFH : T.poisson.bracket (η tangentF) (η tangentH) = -(2 * η tangentF) := by
    rw [T.poisson.bracket_swap, hHF]
  have hEH : T.poisson.bracket (η tangentE) (η tangentH) = 2 * η tangentE := by
    rw [T.poisson.bracket_swap, hff, SlTwo.lie_h_e, neg_neg, hηtwo]
  have hEF : T.poisson.bracket (η tangentE) (η tangentF) = -η tangentH := by
    rw [hff, SlTwo.lie_e_f]
  have hone : ∀ a, T.poisson.bracket a (1 : T.carrier) = 0 := fun a ↦ by
    simpa using T.poisson.leibniz a 1 1
  have hone' : ∀ a, T.poisson.bracket (1 : T.carrier) a = 0 := fun a ↦ by
    rw [T.poisson.bracket_swap, hone, neg_zero]
  have hml : ∀ x y z, T.poisson.bracket (x * y) z =
      x * T.poisson.bracket y z + y * T.poisson.bracket x z := fun x y z ↦ by
    rw [T.poisson.bracket_swap, T.poisson.leibniz, T.poisson.bracket_swap z x,
      T.poisson.bracket_swap z y]
    ring
  -- representatives tangent to the slice
  let lift : (specialLinear 2).functions → T.carrier := fun f ↦
    b f + b ((-1 / 2 : ℂ) • D tangentF f) * η tangentH +
      b ((1 / 2 : ℂ) • D tangentH f) * (η tangentF - 1)
  have hhalf : algebraMap ℂ T.carrier (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℂ T.carrier) 2, ← map_mul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one]
  have hneghalf : algebraMap ℂ T.carrier (-1 / 2) = -algebraMap ℂ T.carrier (1 / 2) := by
    rw [← map_neg]
    norm_num
  have hlift : ∀ f, ∀ i ∈ I, T.poisson.bracket (lift f) i ∈ I := fun f ↦ hgen _ (by
    rintro x (rfl | rfl)
    · simp only [lift, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hml, hbf,
        T.poisson.bracket_self, hFH, hone', mul_zero, zero_add, sub_zero]
      rw [show b (D tangentH f) + η tangentH * b (D tangentH ((-1 / 2 : ℂ) • D tangentF f)) +
          (b ((1 / 2 : ℂ) • D tangentH f) * -(2 * η tangentF) +
            (η tangentF - 1) * b (D tangentH ((1 / 2 : ℂ) • D tangentH f))) =
          η tangentH * b (D tangentH ((-1 / 2 : ℂ) • D tangentF f)) +
            (η tangentF - 1) * (b (D tangentH ((1 / 2 : ℂ) • D tangentH f)) - b (D tangentH f)) by
        simp only [Algebra.smul_def, map_mul, AlgHom.commutes]
        linear_combination -(b (D tangentH f) * η tangentF) * hhalf]
      exact add_mem (I.mul_mem_right _ hH) (I.mul_mem_right _ hF)
    · simp only [lift, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hml, hbf, hone,
        hone', T.poisson.bracket_self, hHF, mul_zero, zero_add, add_zero, sub_zero]
      rw [show b (D tangentF f) + (b ((-1 / 2 : ℂ) • D tangentF f) * (2 * η tangentF) +
            η tangentH * b (D tangentF ((-1 / 2 : ℂ) • D tangentF f))) +
            (η tangentF - 1) * b (D tangentF ((1 / 2 : ℂ) • D tangentH f)) =
          η tangentH * b (D tangentF ((-1 / 2 : ℂ) • D tangentF f)) +
            (η tangentF - 1) * (b (D tangentF ((1 / 2 : ℂ) • D tangentH f)) - b (D tangentF f)) by
        simp only [Algebra.smul_def, map_mul, AlgHom.commutes, hneghalf]
        linear_combination -(b (D tangentF f) * η tangentF) * hhalf]
      exact add_mem (I.mul_mem_right _ hH) (I.mul_mem_right _ hF))
  have hρlift : ∀ f, ρ (lift f) = C f := fun f ↦ by
    simp [lift, hρb, (hI _).1 hH, (hI _).1 hF]
  have hliftE : ∀ i ∈ I, T.poisson.bracket (η tangentE * η tangentF) i ∈ I := hgen _ (by
    rintro x (rfl | rfl)
    · rw [hml, hFH, hEH, show η tangentE * -(2 * η tangentF) + η tangentF * (2 * η tangentE) = 0
        by ring]
      exact I.zero_mem
    · rw [map_sub, hml, hEF, T.poisson.bracket_self, hone, mul_zero, zero_add, sub_zero, mul_neg]
      exact neg_mem (I.mul_mem_left _ hH))
  have hρF : ρ (η tangentF) = 1 := by simp [hρf, capFibre, mat_f]
  have htan : ∀ z, ∃ a, a - z ∈ I ∧ ∀ i ∈ I, T.poisson.bracket a i ∈ I := by
    have hsurj : ∀ p, p ∈ (HamiltonianAction.tangentSubalgebra T.poisson I).map ρ := fun p ↦ by
      induction p using Polynomial.induction_on with
      | C f => exact ⟨lift f, hlift f, hρlift f⟩
      | add p q hp hq => exact add_mem hp hq
      | monomial n f hn =>
        rw [pow_succ, ← mul_assoc]
        exact mul_mem hn ⟨_, hliftE, by simp [hρE, hρF]⟩
    intro z
    obtain ⟨a, ha, hz⟩ := hsurj (ρ z)
    refine ⟨a, (hI _).2 ?_, ha⟩
    rw [map_sub, sub_eq_zero]
    exact hz
  have hstable : ∀ g, ∀ x ∈ I, (T.action (.inl ())).act g x ∈ I := fun g x hx ↦ by
    have hle : Ideal.span s ≤ I.comap ((T.action (.inl ())).act g) := by
      refine Ideal.span_le.2 fun y hy ↦ ?_
      rw [SetLike.mem_coe, Ideal.mem_comap]
      rcases hy with rfl | rfl
      · rw [show (T.action (.inl ())).act g (η tangentH) = _ from hT.act_left_fibre g _]
        exact hH
      · rw [map_sub, show (T.action (.inl ())).act g (η tangentF) = _ from hT.act_left_fibre g _,
          map_one]
        exact hF
    exact hle (hspan ▸ hx)
  have hρsurj : Function.Surjective ρ := fun p ↦ by
    induction p using Polynomial.induction_on with
    | C f => exact ⟨b f, hρb f⟩
    | add p q hp hq =>
      obtain ⟨u, rfl⟩ := hp
      obtain ⟨v, rfl⟩ := hq
      exact ⟨u + v, map_add ρ u v⟩
    | monomial n f hn =>
      obtain ⟨u, hu⟩ := hn
      exact ⟨u * η tangentE, by rw [map_mul, hu, hρE, pow_succ, mul_assoc]⟩
  obtain ⟨Z, ε, hZ, hact, hμ, hbr⟩ := exists_isSliceBundle hT hρsurj (S := Set.range capForm)
    isKostantSlice_specialLinear_two
    (fun x ↦ by simpa [ρ] using restrictCap_eq_zero_iff x) hstable htan
  refine ⟨Z, ε, hZ, ⟨fun g f ↦ ?_, fun g ↦ ?_, fun g t ξ ↦ ?_, ?_⟩⟩
  · rw [← hρb, hact, AlgEquiv.apply_symm_apply]
    exact (congrArg ρ (hT.act_left_base g f)).trans (hρb _)
  · rw [← hρE, hact]
    exact congrArg (fun x ↦ ε.symm (ρ x)) (hT.act_left_fibre g _)
  · rw [hμ]
    change capEval g t (restrictCap (e.symm _)) = _
    rw [capEval_restrictCap]
    exact (congrArg (SymmetricAlgebra.lift (capForm t)) (hT.comoment_left g ξ)).trans
      (SymmetricAlgebra.lift_ι_apply _ _)
  · let u : (specialLinear 2).functions := entry ℂ 2 0 1
    let v : (specialLinear 2).functions := entry ℂ 2 1 1
    change Z.poisson.bracket (ε.symm (C u)) (ε.symm (C v)) = 0
    rw [← hρlift u, ← hρb v, hbr (lift u) (hlift u) (b v), map_eq_zero_iff ε.symm ε.symm.injective,
      ← hI]
    have hD : ∀ i, D tangentF (entry ℂ 2 i 1) = 0 := fun i ↦
      (leftInvariant_entry tangentF i 1).trans (by
        rw [Fin.sum_univ_two]
        show mat tangentF 0 1 • entryFunction 2 i 0 + mat tangentF 1 1 • entryFunction 2 i 1 = 0
        simp [mat_f])
    have hu : D tangentF u = 0 := hD 0
    have hv : D tangentF v = 0 := hD 1
    simp only [lift, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hml, hbb, hfb,
      hone', hu, hv, smul_zero, map_zero, mul_zero, zero_mul, neg_zero,
      sub_zero, add_zero]
    exact I.zero_mem

end GarsideBaxter.MooreTachikawa.SlTwo
