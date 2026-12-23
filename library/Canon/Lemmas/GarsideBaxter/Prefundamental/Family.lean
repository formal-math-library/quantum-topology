import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Borel.Existence
import Canon.Lemmas.GarsideBaxter.Borel.Finiteness
import Canon.Lemmas.GarsideBaxter.Borel.Triangular
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces
import Canon.Lemmas.QuantumLoop.RatioSeries

/-!
# Families of highest ℓ-weights through the prefundamental ones

For a node `i` and `ρ σ : ℂ` the ℓ-weight `familyLWeight i ρ σ` is `(1 - σ z) / (1 - ρ z)` at `i`
and `1` at the other nodes. Let `ρ` and `σ` depend polynomially on `s`. The component along the
highest vector of the action of an element `u` of the Borel algebra on that vector is then one
polynomial `topPoly i ρ σ u` in `s`, for all modules of these highest ℓ-weights. The ℓ-weights of
the family are rational, so the simple modules of the prefundamental ones lie in category `O`.

## Main definitions

* `GarsideBaxter.Prefundamental.familyLWeight`, `GarsideBaxter.Prefundamental.topPoly`

## Main statements

* `GarsideBaxter.Prefundamental.exists_prefundamental`
* `GarsideBaxter.Prefundamental.act_sub_vermaCoord_smul_mem`
* `GarsideBaxter.Prefundamental.act_sub_topPoly_smul_mem`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.LoweringWord
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsSimpleOfLWeight IsRationalLWeight
  prefundamentalLWeight)
open GarsideBaxter.Borel
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} [DecidableEq I]

/-- The ℓ-weight that is `(1 - σ z) / (1 - ρ z)` at `i` and `1` at the other nodes. -/
noncomputable def familyLWeight (i : I) (ρ σ : ℂ) : I → PowerSeries ℂ :=
  Function.update 1 i ((1 - PowerSeries.C σ * PowerSeries.X) * PowerSeries.mk fun n => ρ ^ n)

/-- At `ρ = 0` the family passes through the positive prefundamental ℓ-weights. -/
theorem familyLWeight_zero_left (i : I) (a : ℂˣ) :
    familyLWeight i 0 (a : ℂ) = QuantumAffine.Borel.prefundamentalLWeight i a 1 := by
  have h : (PowerSeries.mk fun n => (0 : ℂ) ^ n) = 1 := by
    ext n
    rcases n with _ | n <;> simp
  rw [familyLWeight, h, mul_one, QuantumAffine.Borel.prefundamentalLWeight, if_pos rfl]

/-- At `σ = 0` the family passes through the negative prefundamental ℓ-weights. -/
theorem familyLWeight_zero_right (i : I) (a : ℂˣ) :
    familyLWeight i (a : ℂ) 0 = QuantumAffine.Borel.prefundamentalLWeight i a (-1) := by
  rw [familyLWeight, map_zero, zero_mul, sub_zero, one_mul,
    QuantumAffine.Borel.prefundamentalLWeight, if_neg (show ¬ ((-1 : ℤˣ) = 1) by decide)]

/-- The constant terms of the family are `1`. -/
@[simp]
theorem constantCoeff_familyLWeight (i j : I) (ρ σ : ℂ) :
    PowerSeries.constantCoeff (familyLWeight i ρ σ j) = 1 := by
  rcases eq_or_ne j i with rfl | h
  · simp [familyLWeight, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mul]
  · simp [familyLWeight, Function.update_of_ne h]

/-- The constant terms of a prefundamental ℓ-weight are `1`. -/
theorem constantCoeff_prefundamentalLWeight (i j : I) (a : ℂˣ) (s : ℤˣ) :
    PowerSeries.constantCoeff (prefundamentalLWeight i a s j) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [← familyLWeight_zero_left, constantCoeff_familyLWeight]
  · rw [← familyLWeight_zero_right, constantCoeff_familyLWeight]

/-- The family is the product of the two prefundamental ℓ-weights. -/
theorem familyLWeight_eq_mul (i : I) (ρ σ : ℂˣ) :
    familyLWeight i (ρ : ℂ) σ = QuantumAffine.Borel.prefundamentalLWeight i σ 1 *
      QuantumAffine.Borel.prefundamentalLWeight i ρ (-1) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [familyLWeight, QuantumAffine.Borel.prefundamentalLWeight]
  · simp [familyLWeight, QuantumAffine.Borel.prefundamentalLWeight, h]

/-- The ℓ-weights of the family are rational. -/
theorem isRationalLWeight_familyLWeight (i : I) (ρ σ : ℂ) :
    IsRationalLWeight (familyLWeight i ρ σ) := fun j => by
  refine ⟨by simp, if j = i then 1 - Polynomial.C σ * Polynomial.X else 1,
    if j = i then 1 - Polynomial.C ρ * Polynomial.X else 1, by split_ifs <;> simp, ?_⟩
  rcases eq_or_ne j i with rfl | h
  · simp only [familyLWeight, Function.update_self, if_true, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    linear_combination (1 - PowerSeries.C σ * PowerSeries.X) *
      QuantumLoop.one_sub_C_mul_X_mul_mk_pow ρ
  · simp [familyLWeight, h]

/-- The Euler derivative of `(1 - σ X) / (1 - ρ X)`. -/
theorem euler_linear_ratio (ρ σ : ℂ) :
    QuantumLoop.euler ((1 - PowerSeries.C σ * PowerSeries.X) * PowerSeries.mk fun n => ρ ^ n) =
      (PowerSeries.mk fun m => ρ ^ m - σ ^ m) *
        ((1 - PowerSeries.C σ * PowerSeries.X) * PowerSeries.mk fun n => ρ ^ n) := by
  have hd : ∀ a : ℂ, QuantumLoop.euler ((1 : PowerSeries ℂ) - PowerSeries.C a * PowerSeries.X) =
      -(PowerSeries.C a * PowerSeries.X) := fun a => by
    rw [QuantumLoop.euler_sub, QuantumLoop.euler_mul, QuantumLoop.euler_C, QuantumLoop.euler_X,
      zero_mul, zero_add, QuantumLoop.euler_one, zero_sub]
  set g : PowerSeries ℂ := PowerSeries.mk fun n => ρ ^ n
  set g' : PowerSeries ℂ := PowerSeries.mk fun n => σ ^ n
  have hg : (1 - PowerSeries.C ρ * PowerSeries.X) * g = 1 :=
    QuantumLoop.one_sub_C_mul_X_mul_mk_pow ρ
  have hg' : (1 - PowerSeries.C σ * PowerSeries.X) * g' = 1 :=
    QuantumLoop.one_sub_C_mul_X_mul_mk_pow σ
  have hsum : (PowerSeries.mk fun m => ρ ^ m - σ ^ m) = g - g' := by
    ext m
    simp [g, g']
  have he : QuantumLoop.euler g = PowerSeries.C ρ * PowerSeries.X * g * g := by
    have h := congrArg QuantumLoop.euler hg
    rw [QuantumLoop.euler_mul, hd, QuantumLoop.euler_one] at h
    linear_combination g * h - QuantumLoop.euler g * hg
  rw [QuantumLoop.euler_mul, hd, he, hsum]
  linear_combination (-((1 - PowerSeries.C σ * PowerSeries.X) * g)) * hg + g * hg'

variable (C : CartanDatum I) (q : ℂˣ)

/-- The scalars of the `h_{j,r}` at `familyLWeight i (ρ s) (σ s)`, as polynomials in `s`. -/
noncomputable def familyScalar (i : I) (ρ σ : Polynomial ℂ) (j : I) (r : ℤ) : Polynomial ℂ :=
  if j = i ∧ 0 < r then
    Polynomial.C ((r : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)))⁻¹ *
      (ρ ^ r.toNat - σ ^ r.toNat)
  else 0

/-- The parameters of the lowering words at `familyLWeight i (ρ s) (σ s)`. -/
noncomputable def familyParam (i : I) (ρ σ : Polynomial ℂ) (s : ℂ) : VermaParam I :=
  (0, fun j r => (familyScalar C q i ρ σ j r).eval s)

variable {C q}

/-- The highest ℓ-weight of the lowering words at the parameters of the family. -/
theorem vermaTop_familyParam (hq : ∀ j, ¬ IsOfFinOrder (qPow C q j)) (i : I) (ρ σ : Polynomial ℂ)
    (s : ℂ) (j : I) (m : ℕ) :
    vermaTop C q (familyParam C q i ρ σ s) j m =
      PowerSeries.coeff m (familyLWeight i (ρ.eval s) (σ.eval s) j) := by
  set Ψ := familyLWeight i (ρ.eval s) (σ.eval s) j with hΨ
  have hw : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hL : ∀ t : ℕ, (((t + 1 : ℕ) : ℂ) * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))) *
      (familyParam C q i ρ σ s).2 j ((t + 1 : ℕ) : ℤ) =
      if j = i then ρ.eval s ^ (t + 1) - σ.eval s ^ (t + 1) else 0 := by
    intro t
    simp only [familyParam, familyScalar]
    rcases eq_or_ne j i with rfl | h
    · rw [if_pos ⟨rfl, by omega⟩, if_pos rfl, Polynomial.eval_mul, Polynomial.eval_C,
        Int.toNat_natCast, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_pow,
        ← mul_assoc, Int.cast_natCast, mul_inv_cancel₀ (mul_ne_zero
          (Nat.cast_ne_zero.2 t.succ_ne_zero) hw), one_mul]
    · rw [if_neg (fun h' => h h'.1), if_neg h, Polynomial.eval_zero, mul_zero]
  have hE : QuantumLoop.euler Ψ =
      (PowerSeries.mk fun m => if j = i then ρ.eval s ^ m - σ.eval s ^ m else 0) * Ψ := by
    rw [hΨ, familyLWeight]
    rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self]
      simpa using euler_linear_ratio (ρ.eval s) (σ.eval s)
    · rw [Function.update_of_ne h, Pi.one_apply, QuantumLoop.euler_one]
      simp only [if_neg h, mul_one]
      ext n
      simp
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | n
    · rw [vermaTop_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hΨ,
        constantCoeff_familyLWeight]
      simp [familyParam]
    · refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero : ((n + 1 : ℕ) : ℂ) ≠ 0) ?_
      have h := congrArg (PowerSeries.coeff (n + 1)) hE
      simp only [QuantumLoop.euler, PowerSeries.coeff_mk, PowerSeries.coeff_mul, nsmul_eq_mul] at h
      rw [vermaTop_succ, h, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [pow_zero, sub_self, ite_self, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [ih (n - t) (by omega), hL]

variable [Fintype I]

section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (borel C q) M]
  [IsScalarTower ℂ (borel C q) M]

/-- A linear map that commutes with the `k_i` respects the parts strictly below a weight. -/
theorem map_mem_strictBelow {N : Type*} [AddCommGroup N] [Module ℂ N] [Module (borel C q) N]
    [IsScalarTower ℂ (borel C q) N] (f : M →ₗ[borel C q] N) (ω : I → ℂˣ) {x : M}
    (hx : x ∈ strictBelow C q M ω) : f x ∈ strictBelow C q N ω := by
  have hle : strictBelow C q M ω ≤ (strictBelow C q N ω).comap (f.restrictScalars ℂ) := by
    refine iSup₂_le fun n hn => le_trans ?_ (Submodule.comap_mono
      (weightSpace_le_strictBelow (C := C) (q := q) (V := N) ω hn))
    intro y hy
    rw [Submodule.mem_comap, Borel.mem_weightSpace_iff] at *
    intro l
    rw [LinearMap.restrictScalars_apply, ← map_smul, hy l, LinearMap.map_smul_of_tower]
  exact hle hx

/-- **The component along a highest vector does not depend on the module.** If `v` is killed by
the `e_j` and has the eigenvalues of the lowering words at a parameter `(0, η)`, then `u v` is the
component of `u` at those lowering words times `v`, up to lower weights. -/
theorem act_sub_vermaCoord_smul_mem (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (η : I → ℤ → ℂ) {v : M} (hx : ∀ j, xPlus C q M j 0 v = 0)
    (hv : ∀ j (m : ℕ), phiPlus C q M j m v = vermaTop C q ((0, η) : VermaParam I) j m • v)
    {u : QuantumLoop C q} (hu : u ∈ borel C q) :
    act C q M u v - vermaCoord C q ((0, η) : VermaParam I) u • v ∈ strictBelow C q M 1 := by
  set p : VermaParam I := (0, η)
  have hφ : ∀ (j : I) (m : ℕ), toLoop C q (phi C q 1 j m) ∈ borel C q := fun j m =>
    phi_mem_borel hC hind hq j m
  let W := WordSpace I ⧸ radical C q p.1 p.2 (wordBasis I)
  let _ : Module (borel C q) W :=
    Module.compHom W ((loopVerma C q p).comp (borel C q).val).toRingHom
  have : IsScalarTower ℂ (borel C q) W := ⟨fun c b x => by
    change (loopVerma C q p) ((c • b : borel C q) : QuantumLoop C q) x = c • loopVerma C q p b x
    rw [Subalgebra.coe_smul, map_smul, LinearMap.smul_apply]⟩
  have hact : ∀ {w : QuantumLoop C q}, w ∈ borel C q → ∀ y : W,
      act C q W w y = loopVerma C q p w y := fun hw y => act_apply hw y
  set vac : W := vacBar C q p.1 p.2 (wordBasis I) with hvac
  have hprod : ∀ {w : QuantumLoop C q}, w ∈ borel C q → ∀ x : M × W,
      act C q (M × W) w x = (act C q M w x.1, act C q W w x.2) := fun hw x => by
    rw [act_apply hw, act_apply hw, act_apply hw]
    rfl
  -- the highest vector of the lowering words
  have hxW : ∀ j, xPlus C q W j 0 vac = 0 := fun j => by
    rw [xPlus, hact (toLoop_x_zero_mem_borel j), hvac, QuantumAffine.x, vacBar,
      loopVerma_toLoop_mk]
    simp only [freeX, FreeAlgebra.lift_ι_apply, gen, if_true]
    rw [raise_basis_nil, Submodule.Quotient.mk_zero]
  have hvW : ∀ j (m : ℕ), phiPlus C q W j m vac = vermaTop C q p j m • vac := fun j m => by
    rw [phiPlus, hact (hφ j m), hvac, phi, vacBar, loopVerma_toLoop_mk, lift_gen_freePhi,
      cartan_nil, Submodule.Quotient.mk_smul]
  -- the orbit of the pair lies in its line and below
  have hxP : ∀ j, xPlus C q (M × W) j 0 (v, vac) = 0 := fun j => by
    rw [xPlus, hprod (toLoop_x_zero_mem_borel j), ← xPlus, ← xPlus, hx, hxW]
    rfl
  have hvP : ∀ j (m : ℕ), phiPlus C q (M × W) j m (v, vac) = vermaTop C q p j m • (v, vac) :=
    fun j m => by
      rw [phiPlus, hprod (hφ j m), ← phiPlus, ← phiPlus, hv, hvW]
      rfl
  obtain ⟨g, hg, hgu⟩ := exists_act_eq_act_loweringPart hC hind hq hxP
    (fun j m => ⟨_, hvP j m⟩) hu
  have hwt : (v, vac) ∈ QuantumAffine.Borel.weightSpace C q (M × W) (1 : I → ℂˣ) := by
    rw [Borel.mem_weightSpace_iff]
    intro j
    rw [← phiPlus_zero_apply, hvP, vermaTop_zero]
    simp [p]
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (act_loweringPart_mem_sup hC hind hq hwt hg)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [← hgu, hprod hu] at hyz
  have h1 : a • v + z.1 = act C q M u v := congrArg Prod.fst hyz
  have h2 : a • vac + z.2 = act C q W u vac := congrArg Prod.snd hyz
  -- the component vanishes strictly below
  have hcoord : ∀ y ∈ strictBelow C q W 1,
      coordBar (C := C) (q := q) (wt := p.1) (η := p.2) (e := wordBasis I) y = 0 := by
    intro y hy
    suffices hle : strictBelow C q W 1 ≤
        LinearMap.ker (coordBar (C := C) (q := q) (wt := p.1) (η := p.2) (e := wordBasis I)) from
      hle hy
    refine iSup₂_le fun n hn => fun x hx' => LinearMap.mem_ker.2 ?_
    obtain ⟨j, hj⟩ : ∃ j, rootWeight C q (-fun l => (n l : ℤ)) j ≠ 1 := by
      by_contra! hall
      refine hn (funext fun l => ?_)
      have h0 := congrFun (rootWeight_injective hC hq ((funext hall : _ = (1 : I → ℂˣ)).trans
        (rootWeight_zero (C := C) (q := q)).symm)) l
      simpa using h0
    have hk := Borel.mem_weightSpace_iff.1 hx' j
    rw [← phiPlus_zero_apply, phiPlus, hact (hφ j 0), Nat.cast_zero, phi_zero, one_mul] at hk
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hk' := congrArg (coordBar (C := C) (q := q) (wt := p.1) (η := p.2) (e := wordBasis I)) hk
    rw [QuantumAffine.k, loopVerma_toLoop_mk, map_smul] at hk'
    simp only [freeK, FreeAlgebra.lift_ι_apply, gen, coordBar, Submodule.liftQ_apply,
      smul_eq_mul] at hk'
    rw [coord_nil_kOp] at hk'
    simp [p] at hk'
    have h0 : ((rootWeight C q (-fun l => (n l : ℤ)) j : ℂ) - 1) * x [] = 0 := by
      rw [sub_mul, one_mul, ← hk', sub_self]
    refine (mul_eq_zero.1 h0).resolve_left fun h => hj (Units.ext ?_)
    rw [Units.val_one, sub_eq_zero.1 h]
  have hval : vermaCoord C q p u = a := by
    change coordBar (loopVerma C q p u vac) = a
    rw [← hact hu, ← h2, map_add, map_smul, hcoord z.2 (map_mem_strictBelow
      (LinearMap.snd (borel C q) M W) 1 hz), add_zero, hvac, vacBar, coordBar,
      Submodule.liftQ_apply]
    simp [Basis.coord_apply]
  rw [hval, ← h1, add_sub_cancel_left]
  exact map_mem_strictBelow (LinearMap.fst (borel C q) M W) 1 hz

end

variable (C q) in
/-- The component along the highest vector as a polynomial in `s`. -/
noncomputable def topPoly (i : I) (ρ σ : Polynomial ℂ) (u : QuantumLoop C q) : Polynomial ℂ :=
  MvPolynomial.aeval
    (Sum.elim (fun _ : I × ℤˣ => 1) fun x : I × ℤ => familyScalar C q i ρ σ x.1 x.2)
    (exists_onParams_eq_vermaCoord (C := C) (q := q) u).choose

omit [Fintype I] in
/-- The values of `topPoly`. -/
theorem eval_topPoly (i : I) (ρ σ : Polynomial ℂ) (u : QuantumLoop C q) (s : ℂ) :
    (topPoly C q i ρ σ u).eval s = vermaCoord C q (familyParam C q i ρ σ s) u := by
  have h := (exists_onParams_eq_vermaCoord (C := C) (q := q) u).choose_spec
    (familyParam C q i ρ σ s)
  rw [← h, onParams_apply, topPoly, ← Polynomial.coe_evalRingHom, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_comp_left]
  refine congrArg₂ (fun a b => MvPolynomial.eval₂ a b _) (RingHom.ext fun c => by simp) ?_
  funext x
  rcases x with x | x <;> simp [vermaPoint, familyParam]

/-- **The component along the highest vector is polynomial in the parameter.** -/
theorem act_sub_topPoly_smul_mem {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (borel C q) M]
    [IsScalarTower ℂ (borel C q) M] (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (i : I) (ρ σ : Polynomial ℂ) (s : ℂ) {v : M}
    (hx : ∀ j, xPlus C q M j 0 v = 0)
    (hv : ∀ j (m : ℕ), phiPlus C q M j m v =
      PowerSeries.coeff m (familyLWeight i (ρ.eval s) (σ.eval s) j) • v)
    {u : QuantumLoop C q} (hu : u ∈ borel C q) :
    act C q M u v - (topPoly C q i ρ σ u).eval s • v ∈ strictBelow C q M 1 := by
  rw [eval_topPoly]
  refine act_sub_vermaCoord_smul_mem hC hind hq _ hx (fun j m => ?_) hu
  rw [hv, ← vermaTop_familyParam (fun j => not_isOfFinOrder_qPow hq j) i ρ σ s j m]
  rfl

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **The simple modules of the prefundamental ℓ-weights exist in category `O`.** -/
theorem exists_prefundamental (i : I) (a : ℂˣ) (s : ℤˣ) :
    ∃ L : ModuleCat.{0} (borel C q),
      IsSimpleOfLWeight C q L (prefundamentalLWeight i a s) ∧ IsCategoryO C q L := by
  have h : IsRationalLWeight (prefundamentalLWeight i a s) := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact familyLWeight_zero_left i a ▸ isRationalLWeight_familyLWeight i 0 a
    · exact familyLWeight_zero_right i a ▸ isRationalLWeight_familyLWeight i a 0
  obtain ⟨L, hL⟩ := exists_isSimpleOfLWeight (not_isOfFinOrder_qPow hq)
    (fun j m => phi_mem_borel hC hind hq j m) _ fun j => (h j).1
  exact ⟨L, hL, IsSimpleOfLWeight.isCategoryO hC hind hq h hL⟩

end GarsideBaxter.Prefundamental
