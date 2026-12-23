/-
The product of the q-exponentials at the root vectors of a word is the root part of the official
R-matrix.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.BraidWord
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalEquiv
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.QuantumGroup.UhRMatrix

/-!
# Root vectors and the root part of the R-matrix of the `h`-adic quantum group

The proofs write the root part `∏_r exp ((q_r - q_r⁻¹) E_r ⊗ F_r)` of the universal R-matrix along
a word as a series `Canon.FormalQuantumGroup.rootExpProd` over the tensor square of the free algebra
on symbols `H_i`, `E_i`, `F_i`.  Its root vectors are the symbols moved by the braid symmetries,
`Canon.FormalQuantumGroup.braidWord`.  When the symbols are read as the generators of the official
`h`-adic quantum group `QuantumGroup.UhB k C t`, the root vectors of the proofs are the official
ones, and the series has the official value `QuantumGroup.UhB.rMatrix.quasi k C t w`.  This holds
for every Cartan datum `C`, every word `w` and every parameter `t` for which the scalings `d i` of
the proofs satisfy `d i / 2 = -d_i t`: at `t = -1` these are the scalings `2 d_i` of the
R-matrix of Drinfeld and Jimbo.

## Main definitions

* `Published2.Links.RootExponential.generators`: the symbols as the generators.
* `Published2.Links.RootExponential.square`: series over the tensor square of the free algebra, in
  the completed tensor square of the `h`-adic quantum group.

## Main results

* `Published2.Links.RootExponential.posRootVectorInv_eq`, `negRootVectorInv_eq`: the root vectors.
* `Published2.Links.RootExponential.square_rootExpProd`: the root part of the R-matrix.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup Published2.Links.SymbolSeries
open QuantumGroup (CartanDatum UhB)
open scoped TensorProduct

namespace Published2.Links.RootExponential

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The symbols `H_i`, `E_i`, `F_i` of the proofs as the generators of the official `h`-adic quantum
group. -/
def generators : Free I k →+* UhB k C t :=
  (UhB.mk k C t).comp ((PowerSeries.C).comp (FormalUh.symbols I k : Free I k →+* _))

@[simp] theorem generators_freeE (i : I) : generators k C t (freeE i) = UhB.E k C t i := by
  simp [generators, UhB.E, UhB.preE]

@[simp] theorem generators_freeF (i : I) : generators k C t (freeF i) = UhB.F k C t i := by
  simp [generators, UhB.F, UhB.preF]

@[simp] theorem generators_freeH (i : I) : generators k C t (freeH i) = UhB.H k C t i := by
  simp [generators, UhB.H, UhB.preH]

theorem generators_algebraMap (c : k) :
    generators k C t (algebraMap k (Free I k) c) =
      algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c) := by
  have h : (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c) : UhB.Pre k I) =
      UhB.preScalar k (PowerSeries.C c) := (PowerSeries.map_C _ _).symm
  simp only [generators, RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.commutes, h]
  rfl

variable {k C t} {d : I → kˣ} (ht : ∀ i, PowerSeries.C (half d i) = -(C.d i • t))
include ht

/-- The parameters `q_i` of the proofs are the official `e^{-d_i t h}`. -/
theorem q_pow_eq (i : I) : UhB.q k (-t) ^ C.d i = q d i := by
  refine Units.ext ?_
  rw [UhB.q_pow_val, smul_neg, ← ht, FormalUh.exp_subst_X_mul_C]
  rfl

/-- The scalings symmetrise the Cartan matrix. -/
theorem half_mul_cartan (i j : I) :
    half d i * (C.cartan i j : k) = half d j * (C.cartan j i : k) := by
  refine PowerSeries.C_injective ?_
  have h : ∀ i j, PowerSeries.C (half d i * (C.cartan i j : k)) =
      -(((C.d i : ℤ) * C.cartan i j : ℤ) : k⟦X⟧) * t := fun i j => by
    rw [map_mul, ht, map_intCast, nsmul_eq_mul]
    push_cast
    ring
  rw [h, h, C.symm]

/-- The series `K_i` of the proofs has the official value `K_i⁻¹`. -/
theorem eval_kSeries_freeH (i : I) :
    Hadic.seriesEval (X : k⟦X⟧) (generators k C t) (kSeries d i (freeH i)) =
      (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [BraidWord.eval_kSeries (generators_algebraMap k C t), generators_freeH, ht, smul_smul,
    UhB.K_inv_eq_exp]

/-- The series `K_i⁻¹` of the proofs has the official value `K_i`. -/
theorem eval_kSeries_neg_freeH (i : I) :
    Hadic.seriesEval (X : k⟦X⟧) (generators k C t) (kSeries d i (-freeH i)) =
      (UhB.K k C t i : UhB k C t) := by
  rw [BraidWord.eval_kSeries (generators_algebraMap k C t), map_neg, generators_freeH, smul_neg,
    ← neg_smul, ht, neg_neg, smul_smul, UhB.K_eq_exp]

variable [DecidableEq I]

/-- The value of a symbol along a word. -/
theorem eval_braidWord (w : List I) {x : Free I k} {x' : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I)}
    (hx : ∀ T : Free I k →+* UhB k C t, T x = BraidWord.value d T x') :
    Hadic.seriesEval (X : k⟦X⟧) (generators k C t) (braidWord C.cartan d w x) =
      FreeAlgebra.lift k⟦X⟧ (Sum.elim (UhB.E k C t) (Sum.elim (UhB.F k C t)
        (Sum.elim (fun i => (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
          fun i => (UhB.K k C t i : UhB k C t))))
        (w.foldr (fun i y => QuantumGroup.braidSubst k⟦X⟧ (UhB.q k (-t)) C i y) x') := by
  rw [BraidWord.eval_braidWord (generators_algebraMap k C t) (q_pow_eq ht) (fun i j => ?_)
    (half_mul_cartan ht) w hx]
  · simp only [BraidWord.value, generators_freeE, generators_freeF, eval_kSeries_freeH ht,
      eval_kSeries_neg_freeH ht]
  · rw [generators_freeH, generators_freeH]
    exact UhB.H_mul_H k C t i j

/-- The root vector `E_r` of the proofs along a word is the official one, formed at the parameter
`e^{-t h}`. -/
theorem posRootVectorInv_eq (w : List I) (r : Fin w.length) :
    Hadic.seriesEval (X : k⟦X⟧) (generators k C t)
        (braidWord C.cartan d (w.take r) (freeE (w.get r))) = UhB.posRootVectorInv k C t w r :=
  eval_braidWord ht _ fun T => by rw [BraidWord.value, FreeAlgebra.lift_ι_apply, Sum.elim_inl]

/-- The root vector `F_r` of the proofs along a word is the official one, formed at the parameter
`e^{-t h}`. -/
theorem negRootVectorInv_eq (w : List I) (r : Fin w.length) :
    Hadic.seriesEval (X : k⟦X⟧) (generators k C t)
        (braidWord C.cartan d (w.take r) (freeF (w.get r))) = UhB.negRootVectorInv k C t w r :=
  eval_braidWord ht _ fun T => by
    rw [BraidWord.value, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]

omit ht [DecidableEq I]

variable (k C t)

/-- The `h`-adic quantum group in a factor of its completed tensor square. -/
def factor (i : Fin 2) : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  ![Hadic.inl k (UhB k C t) (UhB k C t), Hadic.inr k (UhB k C t) (UhB k C t)] i

/-- The two factors commute. -/
theorem commute_factor {i j : Fin 2} (hij : i ≠ j) (x y : UhB k C t) :
    Commute (factor k C t i x) (factor k C t j y) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact (Hadic.inl_mul_inr k x y).trans (Hadic.inr_mul_inl k x y).symm
  · exact (Hadic.inr_mul_inl k y x).trans (Hadic.inl_mul_inr k y x).symm
  · exact absurd rfl hij

/-- The tensor square of the free algebra on the symbols, in the completed tensor square of the
`h`-adic quantum group: the symbols in a factor are the generators in that factor. -/
def squareSymbols : (⨂[k] _ : Fin 2, Free I k) →+*
    Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  letI : Algebra k (Hadic.completedTensor k (UhB k C t) (UhB k C t)) :=
    ((algebraMap k⟦X⟧ _).comp PowerSeries.C).toAlgebra' fun _ x => Algebra.commutes _ x
  (Canon.tensorPowerLift (k := k)
    (fun i => ({ toRingHom := (factor k C t i : UhB k C t →+* _).comp (generators k C t)
                 commutes' := fun c => by
                  change factor k C t i (generators k C t (algebraMap k _ c)) = _
                  rw [generators_algebraMap, AlgHom.commutes]
                  rfl } : Free I k →ₐ[k] Hadic.completedTensor k (UhB k C t) (UhB k C t)))
    fun _ _ hij _ _ => commute_factor k C t hij _ _).toRingHom

/-- A symbol in a factor. -/
theorem squareSymbols_single (i : Fin 2) (x : Free I k) :
    squareSymbols k C t
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => Free I k) i x) =
      factor k C t i (generators k C t x) := by
  let : Algebra k (Hadic.completedTensor k (UhB k C t) (UhB k C t)) :=
    ((algebraMap k⟦X⟧ _).comp PowerSeries.C).toAlgebra' fun _ x => Algebra.commutes _ x
  exact Canon.tensorPowerLift_single _ _ i x

/-- The scalars. -/
theorem squareSymbols_algebraMap (c : k) :
    squareSymbols k C t (algebraMap k _ c) = algebraMap k⟦X⟧ _ (PowerSeries.C c) := by
  let : Algebra k (Hadic.completedTensor k (UhB k C t) (UhB k C t)) :=
    ((algebraMap k⟦X⟧ _).comp PowerSeries.C).toAlgebra' fun _ x => Algebra.commutes _ x
  exact AlgHom.commutes (Canon.tensorPowerLift _ _) c

/-- Series over the tensor square of the free algebra on the symbols, in the completed tensor square
of the official `h`-adic quantum group, with the symbols as the generators. -/
def square : PowerSeries (⨂[k] _ : Fin 2, Free I k) →+*
    Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  Hadic.seriesEval (X : k⟦X⟧) (squareSymbols k C t)

/-- The value of a series in one factor. -/
theorem square_legSeries (i : Fin 2) (u : PowerSeries (Free I k)) :
    square k C t (Canon.legSeries (k := k) i u) =
      factor k C t i (Hadic.seriesEval (X : k⟦X⟧) (generators k C t) u) := by
  rw [← eval_comp, square, Canon.legSeries, PowerSeries.mapAlgHom_apply]
  refine (Hadic.seriesEval_map (X : k⟦X⟧) (squareSymbols k C t) _ u).trans ?_
  exact congrArg (fun T => Hadic.seriesEval (X : k⟦X⟧) T u)
    (RingHom.ext fun x => squareSymbols_single k C t i x)

variable {k C t} [DecidableEq I]
include ht

/-- **The root part of the R-matrix.**  For every word, the product of `q`-exponentials of the
proofs has the value `R̃ = ∏_r exp ((p_r - p_r⁻¹) E_r ⊗̂ F_r)` of the official R-matrix in the
completed tensor square of the `h`-adic quantum group. -/
theorem square_rootExpProd (w : List I) :
    square k C t (rootExpProd C.cartan d w) = UhB.rMatrix.quasi k C t w := by
  refine (map_list_prod (square k C t) _).trans ?_
  rw [List.map_ofFn, UhB.rMatrix.quasi]
  refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
  rw [Function.comp_apply]
  refine (eval_qExp (squareSymbols_algebraMap k C t) (constantCoeff_q_inv_sq d _) ?_).trans ?_
  · rw [map_mul, scalarSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_q_sub_inv, map_zero, zero_mul]
  · rw [eval_scalarSeries_mul (squareSymbols_algebraMap k C t), map_mul, q_pow_eq ht]
    refine congrArg₂ (Hadic.qExp k) ?_ (congrArg _ ?_)
    · rw [zpow_neg, inv_pow, zpow_ofNat]
    · refine (congrArg₂ (· * ·) (square_legSeries k C t 0 _) (square_legSeries k C t 1 _)).trans ?_
      rw [posRootVectorInv_eq ht, negRootVectorInv_eq ht]
      exact Hadic.inl_mul_inr k _ _

end Published2.Links.RootExponential
