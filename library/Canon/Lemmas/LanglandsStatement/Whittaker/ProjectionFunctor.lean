import Canon.Lemmas.ClassicalLanglands.Exponential.Pullback
import Canon.Lemmas.LanglandsStatement.Whittaker.ProjectionPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.StructureSheafPerfect
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Flat.Basic

/-!
# Pullback of D-modules along a projection of affine spaces, as an exact functor

Pullback along `𝔸^(n+1) → 𝔸^n` forgetting `X_0` is an exact functor, as `k[X_0, …, X_n]` is free
over `k[X_1, …, X_n]`. It carries the Weyl algebra to the quotient of the Weyl algebra of
`𝔸^(n+1)` by right multiplication with `∂_0`, and maps from the latter into a pullback that kill
`∂_0` are those induced from the module.

## Main results

* `AffineDModule.projectionPullback`: the functor, with its exactness.
* `AffineDModule.shortExact_projection`: the presentation of the pullback of the Weyl algebra.
* `AffineDModule.exists_comp_mulRightD_zero`, `AffineDModule.existsUnique_map_eq`: maps out of it.
-/

noncomputable section

open CategoryTheory Limits TensorProduct

universe u

namespace AffineDModule

variable {k : Type u} [Field k] {n : ℕ}

open ExponentialPullback (map_smul_of_generators)
open Monodromic (Weyl.induction_left Weyl.symbol_bijective)

section Map

variable {M N : ModuleCat.{u} (WeylAlgebra k (Fin n))} (f : M ⟶ N)

/-- A map of D-modules, on the underlying modules over the functions. -/
abbrev functionsMap : functions M →ₗ[MvPolynomial (Fin n) k] functions N :=
  ((ModuleCat.restrictScalars
    (WeylAlgebra.ofPolynomial (R := k) (σ := Fin n)).toRingHom).map f).hom

/-- The map of pullbacks along the projection induced by a map of modules. -/
def pullbackMap :
    pullbackFunctions (projection (k := k)) M →+ pullbackFunctions (projection (k := k)) N :=
  letI := (MvPolynomial.aeval (R := k) (projection (k := k) (n := n))).toRingHom.toAlgebra
  ((functionsMap f).lTensor (MvPolynomial (Fin (n + 1)) k)).toAddMonoidHom

@[simp] theorem pullbackMap_tmul (p : MvPolynomial (Fin (n + 1)) k) (m : functions M) :
    pullbackMap f (pullbackTmul projection M p m) =
      pullbackTmul projection N p (functionsMap f m) :=
  rfl

theorem functionsMap_del (i : Fin n) (m : functions M) :
    functionsMap f (del M i m) = del N i (functionsMap f m) :=
  f.hom.map_smul (WeylAlgebra.D i : WeylAlgebra k (Fin n)) m

theorem pullbackMap_del (i : Fin (n + 1)) (x : pullbackFunctions (projection (k := k)) M) :
    pullbackMap f (pullbackDel projection M i x) = pullbackDel projection N i (pullbackMap f x) := by
  induction x using pullback_induction with
  | zero => simp
  | tmul p m => simp only [pullbackDel_tmul, map_add, map_sum, pullbackMap_tmul, functionsMap_del]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A section of a pullback along the projection, seen in its D-module. -/
abbrev pullbackPoint (x : pullbackFunctions (projection (k := k)) M) :
    pullback (projection (k := k)) M :=
  x

theorem D_smul_pullbackPoint (i : Fin (n + 1)) (x : pullbackFunctions (projection (k := k)) M) :
    (WeylAlgebra.D i : WeylAlgebra k (Fin (n + 1))) • pullbackPoint x =
      pullbackPoint (pullbackDel projection M i x) :=
  Connection.D_smul_section _ i x

theorem ofPolynomial_smul_pullbackPoint (p : MvPolynomial (Fin (n + 1)) k)
    (x : pullbackFunctions (projection (k := k)) M) :
    WeylAlgebra.ofPolynomial p • pullbackPoint x = pullbackPoint (p • x) :=
  Connection.ofPolynomial_smul_section _ p x

theorem X_smul_pullbackPoint (i : Fin (n + 1)) (x : pullbackFunctions (projection (k := k)) M) :
    (WeylAlgebra.X i : WeylAlgebra k (Fin (n + 1))) • pullbackPoint x =
      pullbackPoint ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k) • x) := by
  rw [← WeylAlgebra.ofPolynomial_X, ofPolynomial_smul_pullbackPoint]

theorem ofPolynomial_smul_tmul (p q : MvPolynomial (Fin (n + 1)) k) (m : functions M) :
    WeylAlgebra.ofPolynomial p • pullbackPoint (pullbackTmul projection M q m) =
      pullbackPoint (pullbackTmul projection M (p * q) m) :=
  (ofPolynomial_smul_pullbackPoint p _).trans
    (congrArg pullbackPoint (smul_pullbackTmul projection M p q m))

/-- The map of pullbacks along the projection, linear over the Weyl algebra. -/
def pullbackLinearMap :
    pullback (projection (k := k)) M →ₗ[WeylAlgebra k (Fin (n + 1))]
      pullback (projection (k := k)) N where
  toFun x := pullbackPoint (pullbackMap f x)
  map_add' := map_add (pullbackMap f)
  map_smul' a x := by
    refine map_smul_of_generators
      (show pullback (projection (k := k)) M →+ pullback (projection (k := k)) N from pullbackMap f)
      (fun p m ↦ ?_) (fun i m ↦ ?_) a x
    · refine (congrArg (pullbackMap f) (ofPolynomial_smul_pullbackPoint p m)).trans ?_
      refine Eq.trans ?_ (ofPolynomial_smul_pullbackPoint p (pullbackMap f m)).symm
      let := (MvPolynomial.aeval (R := k) (projection (k := k) (n := n))).toRingHom.toAlgebra
      induction (show pullbackFunctions (projection (k := k)) M from m) using pullback_induction with
      | zero => simp
      | tmul q m =>
        exact (pullbackMap_tmul f (p * q) m).trans
          (congrArg (p • ·) (pullbackMap_tmul f q m) |>.trans (smul_pullbackTmul _ N p q _)).symm
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    · refine (congrArg (pullbackMap f) (D_smul_pullbackPoint i m)).trans ?_
      exact (pullbackMap_del f i m).trans (D_smul_pullbackPoint i (pullbackMap f m)).symm

/-- The map of pullbacks along the projection, as a morphism of modules. -/
def pullbackModuleMap :
    pullback (projection (k := k)) M ⟶ pullback (projection (k := k)) N :=
  ModuleCat.ofHom (X := ↑(pullback (projection (k := k)) M)) (Y := ↑(pullback (projection (k := k)) N))
    (pullbackLinearMap f)

end Map

variable (k n) in
/-- Pullback along the projection `𝔸^(n+1) → 𝔸^n` forgetting the first coordinate. -/
def projectionPullback :
    ModuleCat.{u} (WeylAlgebra k (Fin n)) ⥤ ModuleCat.{u} (WeylAlgebra k (Fin (n + 1))) where
  obj M := pullback (projection (k := k)) M
  map f := pullbackModuleMap f
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    show pullbackMap (𝟙 M) x = x
    induction (show pullbackFunctions (projection (k := k)) M from x) using pullback_induction with
    | zero => simp
    | tmul p m => rfl
    | add x y hx hy => simp only [map_add, hx, hy])
  map_comp {M N P} f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    show pullbackMap (f ≫ g) x = pullbackMap g (pullbackMap f x)
    induction (show pullbackFunctions (projection (k := k)) M from x) using pullback_induction with
    | zero => simp
    | tmul p m => rfl
    | add x y hx hy => simp only [map_add, hx, hy])

instance : (projectionPullback k n).Additive where
  map_add {M N f g} := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    rw [ModuleCat.hom_add, LinearMap.add_apply]
    show pullbackMap (f + g) x = pullbackMap f x + pullbackMap g x
    induction (show pullbackFunctions (projection (k := k)) M from x) using pullback_induction with
    | zero => simp
    | tmul p m => exact pullbackTmul_add _ N p _ _
    | add x y hx hy => simp only [map_add, hx, hy]; abel)

/-- `k[X_0, …, X_n]` is flat over `k[X_1, …, X_n]`. -/
theorem flat_projection :
    letI := (MvPolynomial.aeval (R := k) (projection (k := k) (n := n))).toRingHom.toAlgebra
    Module.Flat (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k) := by
  let : Algebra (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k) :=
    (MvPolynomial.aeval (R := k) (projection (k := k) (n := n))).toRingHom.toAlgebra
  let φ := MvPolynomial.finSuccEquiv k n
  have h : ∀ q : MvPolynomial (Fin n) k, φ (MvPolynomial.aeval projection q) = Polynomial.C q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [φ, MvPolynomial.finSuccEquiv_apply, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, φ, projection, MvPolynomial.finSuccEquiv_X_succ]
  let e : MvPolynomial (Fin (n + 1)) k ≃ₗ[MvPolynomial (Fin n) k]
      Polynomial (MvPolynomial (Fin n) k) :=
    { φ.toRingEquiv.toAddEquiv with
      map_smul' := fun q p ↦ by
        show φ (MvPolynomial.aeval projection q * p) = q • φ p
        rw [map_mul, h, ← Polynomial.smul_eq_C_mul] }
  exact Module.Flat.of_linearEquiv e

theorem exact_projectionPullback (S : ShortComplex (ModuleCat.{u} (WeylAlgebra k (Fin n))))
    (hS : S.Exact) : (S.map (projectionPullback k n)).Exact := by
  let : Algebra (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k) :=
    (MvPolynomial.aeval (R := k) (projection (k := k) (n := n))).toRingHom.toAlgebra
  have := flat_projection (k := k) (n := n)
  have h : Function.Exact (functionsMap S.f) (functionsMap S.g) :=
    (CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS
  exact (CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    (show Function.Exact (pullbackMap S.f) (pullbackMap S.g) from
      Module.Flat.lTensor_exact (MvPolynomial (Fin (n + 1)) k) h)

instance : PreservesFiniteLimits (projectionPullback k n) :=
  (((Functor.exact_tfae (projectionPullback k n)).out 1 3
    (a := ∀ S : ShortComplex _, S.Exact → (S.map (projectionPullback k n)).Exact) (b := _ ∧ _)).1
      exact_projectionPullback).1

instance : PreservesFiniteColimits (projectionPullback k n) :=
  (((Functor.exact_tfae (projectionPullback k n)).out 1 3
    (a := ∀ S : ShortComplex _, S.Exact → (S.map (projectionPullback k n)).Exact) (b := _ ∧ _)).1
      exact_projectionPullback).2

variable (k n) in
/-- The inclusion of the Weyl algebra of `𝔸^n` in that of `𝔸^(n+1)`. -/
def weylSucc : WeylAlgebra k (Fin n) →ₐ[k] WeylAlgebra k (Fin (n + 1)) :=
  WeylAlgebra.lift (fun i ↦ WeylAlgebra.X i.succ) (fun i ↦ WeylAlgebra.D i.succ)
    (fun _ _ ↦ WeylAlgebra.X_mul_comm _ _) (fun _ _ ↦ WeylAlgebra.D_mul_comm _ _)
    (fun _ _ h ↦ WeylAlgebra.D_mul_X_of_ne fun e ↦ h (Fin.succ_injective _ e))
    (fun _ ↦ WeylAlgebra.D_mul_X_self_eq _)

@[simp] theorem weylSucc_X (i : Fin n) :
    weylSucc k n (WeylAlgebra.X i) = WeylAlgebra.X i.succ := by
  simp [weylSucc, WeylAlgebra.lift, WeylAlgebra.X]

@[simp] theorem weylSucc_D (i : Fin n) :
    weylSucc k n (WeylAlgebra.D i) = WeylAlgebra.D i.succ := by
  simp [weylSucc, WeylAlgebra.lift, WeylAlgebra.D]

theorem D_zero_mul_weylSucc (w : WeylAlgebra k (Fin n)) :
    WeylAlgebra.D 0 * weylSucc k n w = weylSucc k n w * WeylAlgebra.D 0 := by
  induction w using Weyl.induction_left with
  | one => simp
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | smul c a ha => simp only [map_smul, mul_smul_comm, smul_mul_assoc, ha]
  | X i a ha =>
    rw [map_mul, weylSucc_X, ← mul_assoc, WeylAlgebra.D_mul_X_of_ne (Fin.succ_ne_zero i).symm,
      mul_assoc, ha, mul_assoc]
  | D i a ha =>
    rw [map_mul, weylSucc_D, ← mul_assoc, WeylAlgebra.D_mul_comm, mul_assoc, ha, mul_assoc]

theorem weylSucc_ofPolynomial (q : MvPolynomial (Fin n) k) :
    weylSucc k n (WeylAlgebra.ofPolynomial q) =
      WeylAlgebra.ofPolynomial (MvPolynomial.aeval projection q) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (weylSucc k n).comp WeylAlgebra.ofPolynomial)
    (g := WeylAlgebra.ofPolynomial.comp (MvPolynomial.aeval projection)) fun i ↦ by simp) q

variable (k n) in
/-- The free module of rank one over the Weyl algebra. -/
abbrev weylModule : ModuleCat.{u} (WeylAlgebra k (Fin n)) :=
  ModuleCat.of (WeylAlgebra k (Fin n)) (WeylAlgebra k (Fin n))

/-- The section `p ⊗ w` of the pullback of the Weyl algebra. -/
def weylTmul (p : MvPolynomial (Fin (n + 1)) k) (w : WeylAlgebra k (Fin n)) :
    pullback (projection (k := k)) (weylModule k n) :=
  pullbackPoint (pullbackTmul projection (weylModule k n) p
    (show functions (weylModule k n) from w))

theorem weylTmul_add (p : MvPolynomial (Fin (n + 1)) k) (v w : WeylAlgebra k (Fin n)) :
    weylTmul p (v + w) = weylTmul p v + weylTmul p w :=
  pullbackTmul_add (projection (k := k)) (weylModule k n) p
    (show functions (weylModule k n) from v) (show functions (weylModule k n) from w)

theorem weylTmul_zero_left (w : WeylAlgebra k (Fin n)) :
    weylTmul (0 : MvPolynomial (Fin (n + 1)) k) w = 0 :=
  zero_pullbackTmul (projection (k := k)) (weylModule k n) (show functions (weylModule k n) from w)

theorem weylTmul_induction {P : pullback (projection (k := k)) (weylModule k n) → Prop}
    (x : pullback (projection (k := k)) (weylModule k n)) (zero : P 0)
    (tmul : ∀ p w, P (weylTmul p w)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  pullback_induction (projection (k := k)) (weylModule k n) (P := fun x ↦ P (pullbackPoint x))
    (show pullbackFunctions (projection (k := k)) (weylModule k n) from x) zero
    (fun p m ↦ tmul p m) add

theorem ofPolynomial_smul_weylTmul (p q : MvPolynomial (Fin (n + 1)) k)
    (w : WeylAlgebra k (Fin n)) :
    WeylAlgebra.ofPolynomial p • weylTmul q w = weylTmul (p * q) w :=
  ofPolynomial_smul_tmul p q _

theorem weylTmul_ofPolynomial_mul (p : MvPolynomial (Fin (n + 1)) k)
    (q : MvPolynomial (Fin n) k) (w : WeylAlgebra k (Fin n)) :
    weylTmul p (WeylAlgebra.ofPolynomial q * w) =
      weylTmul (MvPolynomial.aeval projection q * p) w :=
  congrArg pullbackPoint (pullbackTmul_smul (projection (k := k)) (weylModule k n) p q
    (show functions (weylModule k n) from w))

theorem D_zero_smul_weylTmul (q : MvPolynomial (Fin (n + 1)) k) (w : WeylAlgebra k (Fin n)) :
    (WeylAlgebra.D 0 : WeylAlgebra k (Fin (n + 1))) • weylTmul q w =
      weylTmul (MvPolynomial.pderiv 0 q) w :=
  (D_smul_pullbackPoint 0 _).trans (congrArg pullbackPoint (pullbackDel_zero_tmul _ q _))

theorem D_succ_smul_weylTmul (j : Fin n) (q : MvPolynomial (Fin (n + 1)) k)
    (w : WeylAlgebra k (Fin n)) :
    (WeylAlgebra.D j.succ : WeylAlgebra k (Fin (n + 1))) • weylTmul q w =
      weylTmul (MvPolynomial.pderiv j.succ q) w + weylTmul q (WeylAlgebra.D j * w) := by
  refine (D_smul_pullbackPoint j.succ _).trans ?_
  refine (congrArg pullbackPoint (pullbackDel_tmul (projection (k := k)) (weylModule k n) j.succ q
    (show functions (weylModule k n) from w))).trans ?_
  refine congrArg (pullbackTmul (projection (k := k)) (weylModule k n) _ _ + ·) ?_
  classical
  rw [Finset.sum_eq_single j]
  · rw [show MvPolynomial.pderiv j.succ (projection (k := k) j) = 1 from
      MvPolynomial.pderiv_X_self _, mul_one]
    rfl
  · intro l _ hl
    rw [show MvPolynomial.pderiv j.succ (projection (k := k) l) = 0 from
      MvPolynomial.pderiv_X_of_ne fun e => hl (Fin.succ_injective _ e), mul_zero,
      zero_pullbackTmul]
  · simp

theorem weylSucc_smul_weylTmul (w : WeylAlgebra k (Fin n)) :
    weylSucc k n w • weylTmul 1 (1 : WeylAlgebra k (Fin n)) = weylTmul 1 w := by
  induction w using Weyl.induction_left with
  | one => rw [map_one, one_smul]
  | add a b ha hb => rw [map_add, add_smul, ha, hb, weylTmul_add]
  | smul c a ha =>
    rw [map_smul, Algebra.smul_def, mul_smul, ha,
      ← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := Fin (n + 1))),
      ofPolynomial_smul_weylTmul, mul_one, Algebra.smul_def,
      ← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := Fin n)), weylTmul_ofPolynomial_mul,
      AlgHom.commutes, mul_one]
  | X i a ha =>
    rw [map_mul, weylSucc_X, mul_smul, ha, ← WeylAlgebra.ofPolynomial_X,
      ofPolynomial_smul_weylTmul, ← WeylAlgebra.ofPolynomial_X, weylTmul_ofPolynomial_mul,
      MvPolynomial.aeval_X]
  | D i a ha =>
    rw [map_mul, weylSucc_D, mul_smul, ha, D_succ_smul_weylTmul, MvPolynomial.pderiv_one,
      weylTmul_zero_left, zero_add]

variable (k n) in
/-- The left ideal of the multiples of `∂_0`. -/
abbrev multiplesZero :
    Submodule (WeylAlgebra k (Fin (n + 1))) (WeylAlgebra k (Fin (n + 1))) :=
  LinearMap.range (mulRightD (k := k) (n := n + 1) 0)

variable (k n) in
/-- A section `p ⊗ w` of the pullback of the Weyl algebra as the class of `p w`. -/
def unitClass : pullback (projection (k := k)) (weylModule k n) →+
    WeylAlgebra k (Fin (n + 1)) ⧸ multiplesZero k n :=
  letI := (MvPolynomial.aeval (R := k) (projection (k := k) (n := n))).toRingHom.toAlgebra
  TensorProduct.liftAddHom
    { toFun := fun p ↦ AddMonoidHom.mk'
        (fun w ↦ Submodule.Quotient.mk (WeylAlgebra.ofPolynomial p *
          weylSucc k n (show WeylAlgebra k (Fin n) from w)))
        fun a b ↦ by rw [← Submodule.Quotient.mk_add, ← mul_add, ← map_add]; rfl
      map_zero' := AddMonoidHom.ext fun w ↦ by simp
      map_add' := fun p q ↦ AddMonoidHom.ext fun w ↦ by simp [add_mul] }
    fun q p w ↦ by
      show Submodule.Quotient.mk (WeylAlgebra.ofPolynomial (MvPolynomial.aeval projection q * p) * _)
        = Submodule.Quotient.mk (WeylAlgebra.ofPolynomial p *
            weylSucc k n (WeylAlgebra.ofPolynomial q * (show WeylAlgebra k (Fin n) from w)))
      rw [map_mul (weylSucc k n), weylSucc_ofPolynomial, mul_comm (MvPolynomial.aeval projection q),
        map_mul, mul_assoc]

theorem unitClass_weylTmul (p : MvPolynomial (Fin (n + 1)) k) (w : WeylAlgebra k (Fin n)) :
    unitClass k n (weylTmul p w) =
      Submodule.Quotient.mk (WeylAlgebra.ofPolynomial p * weylSucc k n w) :=
  rfl

theorem unitClass_smul (a : WeylAlgebra k (Fin (n + 1)))
    (x : pullback (projection (k := k)) (weylModule k n)) :
    unitClass k n (a • x) = a • unitClass k n x := by
  refine map_smul_of_generators (N := ModuleCat.of (WeylAlgebra k (Fin (n + 1))) _)
    (unitClass k n) (fun p m ↦ ?_) (fun i m ↦ ?_) a x
  · induction m using weylTmul_induction with
    | zero => rw [smul_zero, map_zero]; exact (smul_zero _).symm
    | tmul q w =>
      rw [ofPolynomial_smul_weylTmul, unitClass_weylTmul, unitClass_weylTmul]
      exact congrArg Submodule.Quotient.mk (by rw [map_mul, smul_eq_mul, mul_assoc] :
        WeylAlgebra.ofPolynomial (p * q) * weylSucc k n w =
          WeylAlgebra.ofPolynomial p • (WeylAlgebra.ofPolynomial q * weylSucc k n w))
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, hx, hy]
      exact (smul_add _ _ _).symm
  · induction m using weylTmul_induction with
    | zero => rw [smul_zero, map_zero]; exact (smul_zero _).symm
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, hx, hy]
      exact (smul_add _ _ _).symm
    | tmul q w =>
      refine Eq.trans ?_ (Submodule.Quotient.mk_smul (multiplesZero k n) (WeylAlgebra.D i)
        (WeylAlgebra.ofPolynomial q * weylSucc k n w))
      rw [smul_eq_mul, ← mul_assoc, WeylAlgebra.D_mul_ofPolynomial, add_mul, mul_assoc]
      cases i using Fin.cases with
      | zero =>
        rw [D_zero_smul_weylTmul, unitClass_weylTmul, D_zero_mul_weylSucc]
        refine ((Submodule.Quotient.eq _).2 ?_).symm
        rw [add_sub_cancel_right]
        exact ⟨WeylAlgebra.ofPolynomial q * weylSucc k n w, by simp [mul_assoc]⟩
      | succ j =>
        rw [D_succ_smul_weylTmul, map_add, unitClass_weylTmul, unitClass_weylTmul,
          ← Submodule.Quotient.mk_add, map_mul (weylSucc k n), weylSucc_D]
        exact congrArg Submodule.Quotient.mk (add_comm _ _)

/-- The projection of the Weyl algebra of `𝔸^(n+1)` on the pullback of that of `𝔸^n`. -/
abbrev toPullbackWeyl : ModuleCat.of (WeylAlgebra k (Fin (n + 1))) (WeylAlgebra k (Fin (n + 1))) ⟶
    (projectionPullback k n).obj (weylModule k n) :=
  ModuleCat.ofHom (Y := ↑(pullback (projection (k := k)) (weylModule k n)))
    (LinearMap.toSpanSingleton _ _ (weylTmul 1 (1 : WeylAlgebra k (Fin n))))

theorem mulRightD_zero_toPullbackWeyl :
    ModuleCat.ofHom (mulRightD (k := k) (n := n + 1) 0) ≫ toPullbackWeyl (k := k) (n := n) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  show ((1 : WeylAlgebra k (Fin (n + 1))) • (WeylAlgebra.D 0 : WeylAlgebra k (Fin (n + 1)))) • weylTmul 1 (1 : WeylAlgebra k (Fin n)) = 0
  rw [one_smul, D_zero_smul_weylTmul, MvPolynomial.pderiv_one, weylTmul_zero_left]

/-- The presentation of the pullback of the Weyl algebra. -/
theorem shortExact_projection :
    (ShortComplex.mk _ _ (mulRightD_zero_toPullbackWeyl (k := k) (n := n))).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun (a : WeylAlgebra k (Fin (n + 1)))
      (ha : a • weylTmul 1 (1 : WeylAlgebra k (Fin n)) = 0) ↦ by
    have h := unitClass_smul a (weylTmul 1 (1 : WeylAlgebra k (Fin n)))
    rw [ha, map_zero, unitClass_weylTmul, map_one, map_one, one_mul,
      ← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
      mul_one] at h
    exact h
  mono_f := (ModuleCat.mono_iff_injective _).2 fun a b hab ↦ by
    have h : (show WeylAlgebra k (Fin (n + 1)) from a) * WeylAlgebra.D 0 =
        (show WeylAlgebra k (Fin (n + 1)) from b) * WeylAlgebra.D 0 := hab
    refine (Weyl.symbol_bijective (k := k) (ι := Fin (n + 1))).1
      (mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := k) (Sum.inr (0 : Fin (n + 1)))) ?_)
    rw [← symbol_mul_D, ← symbol_mul_D]
    exact congrArg _ h
  epi_g := (ModuleCat.epi_iff_surjective _).2 fun x ↦ by
    induction (show pullback (projection (k := k)) (weylModule k n) from x)
      using weylTmul_induction with
    | zero => exact ⟨0, map_zero _⟩
    | tmul p w =>
      refine ⟨WeylAlgebra.ofPolynomial p * weylSucc k n w, ?_⟩
      show (WeylAlgebra.ofPolynomial p * weylSucc k n w) • weylTmul 1 (1 : WeylAlgebra k (Fin n)) = _
      rw [mul_smul, weylSucc_smul_weylTmul, ofPolynomial_smul_weylTmul, mul_one]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)⟩

variable [CharZero k] (M : ModuleCat.{u} (WeylAlgebra k (Fin n)))

/-- Every map into a pullback factors through `∂_0`. -/
theorem exists_comp_mulRightD_zero
    (ψ : ModuleCat.of (WeylAlgebra k (Fin (n + 1))) (WeylAlgebra k (Fin (n + 1))) ⟶
      (projectionPullback k n).obj M) :
    ∃ χ, ModuleCat.ofHom (mulRightD (k := k) (n := n + 1) 0) ≫ χ = ψ := by
  obtain ⟨u, hu⟩ := pullbackDel_zero_surjective M (ψ.hom 1)
  refine ⟨ModuleCat.ofHom (Y := ↑(pullback (projection (k := k)) M))
    (LinearMap.toSpanSingleton _ _ (pullbackPoint u)),
    ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
  show ((1 : WeylAlgebra k (Fin (n + 1))) • (WeylAlgebra.D 0 : WeylAlgebra k (Fin (n + 1)))) • pullbackPoint u = ψ.hom 1
  rw [one_smul, D_smul_pullbackPoint, hu]

/-- A map into a pullback that kills `∂_0` comes from exactly one map into the module. -/
theorem existsUnique_map_eq
    (ψ : ModuleCat.of (WeylAlgebra k (Fin (n + 1))) (WeylAlgebra k (Fin (n + 1))) ⟶
      (projectionPullback k n).obj M)
    (hψ : ModuleCat.ofHom (mulRightD (k := k) (n := n + 1) 0) ≫ ψ = 0) :
    ∃! φ : weylModule k n ⟶ M, toPullbackWeyl (k := k) (n := n) ≫ (projectionPullback k n).map φ = ψ := by
  have h0 : pullbackDel projection M 0 (ψ.hom 1) = 0 := by
    have h : ψ.hom ((1 : WeylAlgebra k (Fin (n + 1))) • (WeylAlgebra.D 0 : WeylAlgebra k (Fin (n + 1)))) = 0 :=
      ConcreteCategory.congr_hom hψ (1 : WeylAlgebra k (Fin (n + 1)))
    rw [one_smul, ← mul_one (WeylAlgebra.D (0 : Fin (n + 1))), ← smul_eq_mul, map_smul] at h
    exact (D_smul_pullbackPoint 0 _).symm.trans h
  obtain ⟨m, hm⟩ := (pullbackDel_zero_eq_zero_iff M _).1 h0
  have key : ∀ φ : weylModule k n ⟶ M, toPullbackWeyl (k := k) (n := n) ≫ (projectionPullback k n).map φ = ψ ↔
      pullbackSectionHom M (φ.hom (1 : WeylAlgebra k (Fin n))) = pullbackSectionHom M m := by
    intro φ
    rw [hm]
    constructor
    · rintro rfl
      show pullbackTmul projection M 1 _ = pullbackMap φ ((1 : WeylAlgebra k (Fin (n + 1))) • weylTmul 1 (1 : WeylAlgebra k (Fin n)))
      rw [one_smul]
      exact (pullbackMap_tmul φ 1 _).symm
    · intro h
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      show pullbackMap φ ((1 : WeylAlgebra k (Fin (n + 1))) • weylTmul 1 (1 : WeylAlgebra k (Fin n))) = _
      rw [one_smul]
      exact (pullbackMap_tmul φ 1 _).trans h
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton _ M (show M from m)), (key _).2 ?_,
    fun φ hφ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
  · exact congrArg (pullbackSectionHom M) (one_smul (WeylAlgebra k (Fin n)) (show M from m))
  · show φ.hom (1 : WeylAlgebra k (Fin n)) = (1 : WeylAlgebra k (Fin n)) • (show M from m)
    rw [one_smul]
    exact pullbackSectionHom_injective M ((key φ).1 hφ)

end AffineDModule

end
