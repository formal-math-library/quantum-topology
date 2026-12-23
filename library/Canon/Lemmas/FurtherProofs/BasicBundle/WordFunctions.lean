/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.TangentWords

/-!
# Functions of words on a curve

Consider the functions of the words over all algebras that are compatible with changes of the
parameters and depend only on the product of the word and its operator on the vacuum module of
level one, with a factor that is the `ℓ`-th power of that of the operator.  The functions on the
overlap of the charts with values in the Lie algebra act on them by derivatives, with the relations
of the affine Lie algebra at level `ℓ`.

## Main definitions

* `HopfAlgebra.CellDatum.WordFunction`: functions of all words.
* `HopfAlgebra.CellDatum.WordFunction.sections`: functions of level `ℓ` of the words at which a
  given function is not a zero divisor.
* `HopfAlgebra.CellDatum.WordFunction.action`: the derivatives.

## Main results

* `HopfAlgebra.CellDatum.WordFunction.derivative_mul_sub_mul`: **the commutator of derivatives.**
* `HopfAlgebra.CellDatum.WordFunction.app_eq_zero`: a function that vanishes to infinite order at
  one word vanishes.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Polynomial nonZeroDivisors

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {C : TwoChartCurve ℂ} {E : C.Disc}

variable (D hκ hκs E) in
/-- A function of words over all algebras that is compatible with changes of the parameters and
depends only on the product and the operators of the word. -/
structure WordFunction where
  /-- The function. -/
  toFun (R : Type) [CommRing R] [Algebra ℂ R] : List (ι × R ⊗[ℂ] C.A) → R
  map {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
    {v : List (ι × R ⊗[ℂ] C.A)} {w : List (ι × S ⊗[ℂ] C.A)}
    (h : D.IsRelated hκ hκs E 1 (mapBase f v) w) : f (toFun R v) = toFun S w

section Polynomial

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- The value of a polynomial. -/
def evalHom (s : R) : R[X] →ₐ[ℂ] R :=
  (Polynomial.aeval s).restrictScalars ℂ

/-- The value of a polynomial at an element with square zero. -/
theorem evalHom_of_sq_eq_zero {s : R} (hs : s * s = 0) (p : R[X]) :
    evalHom s p = p.coeff 0 + s * p.coeff 1 := by
  have h := Polynomial.aeval_add_of_sq_eq_zero p 0 s (by rw [pow_two, hs])
  rw [zero_add] at h
  refine h.trans ?_
  rw [mul_comm s]
  simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_derivative]

theorem evalHom_zero (p : R[X]) : evalHom 0 p = p.coeff 0 := by
  rw [evalHom_of_sq_eq_zero (mul_zero 0), zero_mul, add_zero]

theorem mapBase_evalHom (s : R) (v : List (ι × R ⊗[ℂ] C.A)) (q : List (ι × ℂ[X] ⊗[ℂ] C.A)) :
    mapBase (evalHom s) (mapBase Polynomial.CAlgHom v ++ substWord Polynomial.X q) =
      v ++ substWord s q := by
  have h : (evalHom s).comp Polynomial.CAlgHom = AlgHom.id ℂ R :=
    AlgHom.ext fun r => Polynomial.aeval_C s r
  have hX : evalHom s Polynomial.X = s := Polynomial.aeval_X s
  rw [mapBase_append, mapBase_mapBase, mapBase_substWord, h, hX, mapBase_id]

end Polynomial

namespace WordFunction

variable (θ : D.WordFunction hκ hκs E)

section Regular

variable {θ} {R : Type} [CommRing R] [Algebra ℂ R] {v : List (ι × R ⊗[ℂ] C.A)}
  {q : List (ι × ℂ[X] ⊗[ℂ] C.A)} {t : C.A ⊗[ℂ] PointDerivation ℂ H}

/-- The value at a word with one more parameter. -/
theorem coeff_zero_toFun (hq : D.IsTangent hκ hκs E q t) :
    (θ.toFun R[X] (mapBase Polynomial.CAlgHom v ++ substWord Polynomial.X q)).coeff 0 =
      θ.toFun R v := by
  rw [← evalHom_zero]
  refine θ.map _ ?_
  rw [mapBase_evalHom]
  simpa using hq.isRelated_zero.append_left v

theorem mem_poly (hq : D.IsTangent hκ hκs E q t) (h : θ.toFun R v ∈ R⁰) :
    θ.toFun R[X] (mapBase Polynomial.CAlgHom v ++ substWord Polynomial.X q) ∈ R[X]⁰ :=
  Polynomial.mem_nonzeroDivisors_of_coeff_mem 0 (by rwa [coeff_zero_toFun hq])

theorem mem_append (hq : D.IsTangent hκ hκs E q t) {s : R} (hs : s * s = 0)
    (h : θ.toFun R v ∈ R⁰) : θ.toFun R (v ++ substWord s q) ∈ R⁰ := by
  set p := θ.toFun R[X] (mapBase Polynomial.CAlgHom v ++ substWord Polynomial.X q) with hp
  have h1 : evalHom s p = θ.toFun R (v ++ substWord s q) := θ.map (evalHom s) (by
    rw [mapBase_evalHom]
    exact isRelated_refl _)
  rw [← h1, evalHom_of_sq_eq_zero hs, hp, coeff_zero_toFun hq, ← hp]
  set a := θ.toFun R v
  set b := p.coeff 1
  refine mem_nonZeroDivisors_iff_right.2 fun z hz => ?_
  have h2 : z * a * a = 0 := by linear_combination (a - s * b) * hz + z * b * b * hs
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff h).1
    ((mul_right_mem_nonZeroDivisors_eq_zero_iff h).1 h2)

end Regular

/-- A word over an algebra at which `θ` is not a zero divisor. -/
structure Point where
  /-- The algebra. -/
  R : Type
  [commRing : CommRing R]
  [algebra : Algebra ℂ R]
  /-- The word. -/
  w : List (ι × R ⊗[ℂ] C.A)
  mem : θ.toFun R w ∈ R⁰

instance (x : θ.Point) : CommRing x.R := x.commRing

instance (x : θ.Point) : Algebra ℂ x.R := x.algebra

/-- The functions of level `ℓ` on the words at which `θ` is not a zero divisor. -/
def sections (ℓ : ℕ) : Submodule ℂ (∀ x : θ.Point, x.R) where
  carrier := {h | ∀ (x y : θ.Point) (f : x.R →ₐ[ℂ] y.R) (c : y.R),
    D.IsRelated hκ hκs E c (mapBase f x.w) y.w → f (h x) = c ^ ℓ * h y}
  zero_mem' x y f c _ := by simp
  add_mem' {h h'} hh hh' x y f c hc := by
    rw [Pi.add_apply, Pi.add_apply, map_add, hh x y f c hc, hh' x y f c hc, mul_add]
  smul_mem' r h hh x y f c hc := by
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, hh x y f c hc, mul_smul_comm]

variable {θ} {ℓ : ℕ} {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  {v : List (ι × R ⊗[ℂ] C.A)} {w : List (ι × S ⊗[ℂ] C.A)} {q : List (ι × ℂ[X] ⊗[ℂ] C.A)}
  {t : C.A ⊗[ℂ] PointDerivation ℂ H}

/-- The value of a function at a word. -/
def app (h : θ.sections ℓ) (v : List (ι × R ⊗[ℂ] C.A)) (hv : θ.toFun R v ∈ R⁰) : R :=
  h.1 ⟨R, v, hv⟩

theorem ext_app {h h' : θ.sections ℓ} (H : ∀ x : θ.Point, app h x.w x.mem = app h' x.w x.mem) :
    h = h' :=
  Subtype.ext (funext H)

@[simp]
theorem app_add (h h' : θ.sections ℓ) (v : List (ι × R ⊗[ℂ] C.A)) (hv : θ.toFun R v ∈ R⁰) :
    app (h + h') v hv = app h v hv + app h' v hv :=
  rfl

@[simp]
theorem app_sub (h h' : θ.sections ℓ) (v : List (ι × R ⊗[ℂ] C.A)) (hv : θ.toFun R v ∈ R⁰) :
    app (h - h') v hv = app h v hv - app h' v hv :=
  rfl

@[simp]
theorem app_smul (r : ℂ) (h : θ.sections ℓ) (v : List (ι × R ⊗[ℂ] C.A)) (hv : θ.toFun R v ∈ R⁰) :
    app (r • h) v hv = r • app h v hv :=
  rfl

theorem map_app (h : θ.sections ℓ) (hv : θ.toFun R v ∈ R⁰) (hw : θ.toFun S w ∈ S⁰) {f : R →ₐ[ℂ] S}
    {c : S} (hc : D.IsRelated hκ hκs E c (mapBase f v) w) :
    f (app h v hv) = c ^ ℓ * app h w hw :=
  h.2 ⟨R, v, hv⟩ ⟨S, w, hw⟩ f c hc

theorem mapBase_mapAlgHom (f : R →ₐ[ℂ] S) (v : List (ι × R ⊗[ℂ] C.A))
    (q : List (ι × ℂ[X] ⊗[ℂ] C.A)) : mapBase (Polynomial.mapAlgHom f)
      (mapBase Polynomial.CAlgHom v ++ substWord Polynomial.X q) =
        mapBase Polynomial.CAlgHom (mapBase f v) ++ substWord Polynomial.X q := by
  have h : (Polynomial.mapAlgHom f).comp (Polynomial.CAlgHom : R →ₐ[ℂ] R[X]) =
      Polynomial.CAlgHom.comp f := AlgHom.ext fun r => Polynomial.map_C _
  rw [mapBase_append, mapBase_mapBase, mapBase_mapBase, h, mapBase_substWord]
  exact congrArg (_ ++ substWord · q) (Polynomial.map_X _)

/-- The derivative of a function on words along a tangent word. -/
def derivative (hq : D.IsTangent hκ hκs E q t) : Module.End ℂ (θ.sections ℓ) where
  toFun h := ⟨fun x => (app h (mapBase Polynomial.CAlgHom x.w ++ substWord Polynomial.X q)
      (mem_poly hq x.mem)).coeff 1, fun x y f c hc => by
    have h1 := map_app h (mem_poly hq x.mem) (mem_poly hq y.mem) (f := Polynomial.mapAlgHom f)
      (c := Polynomial.C c) (by
        rw [mapBase_mapAlgHom]
        exact (hc.map Polynomial.CAlgHom).append_right _)
    rw [← Polynomial.C_pow] at h1
    rw [← Polynomial.coeff_C_mul, ← h1]
    exact (Polynomial.coeff_map _ _).symm⟩
  map_add' h h' := rfl
  map_smul' r h := Subtype.ext (funext fun x => Polynomial.coeff_smul _ _ _)

theorem app_derivative (hq : D.IsTangent hκ hκs E q t) (h : θ.sections ℓ) (hv : θ.toFun R v ∈ R⁰) :
    app (derivative hq h) v hv =
      (app h (mapBase Polynomial.CAlgHom v ++ substWord Polynomial.X q) (mem_poly hq hv)).coeff 1 :=
  rfl

theorem coeff_zero_app (h : θ.sections ℓ) (hq : D.IsTangent hκ hκs E q t)
    (hv : θ.toFun R v ∈ R⁰) : (app h _ (mem_poly hq hv)).coeff 0 = app h v hv := by
  have h1 := map_app h (mem_poly hq hv) hv (f := evalHom 0) (c := 1) (by
    rw [mapBase_evalHom]
    simpa using hq.isRelated_zero.append_left v)
  rwa [one_pow, one_mul, evalHom_zero] at h1

/-- **Taylor's formula** for an element with square zero. -/
theorem app_append (h : θ.sections ℓ) (hq : D.IsTangent hκ hκs E q t) {s : R} (hs : s * s = 0)
    (hv : θ.toFun R v ∈ R⁰) :
    app h (v ++ substWord s q) (mem_append hq hs hv) =
      app h v hv + s * app (derivative hq h) v hv := by
  have h1 := map_app h (mem_poly hq hv) (mem_append hq hs hv) (f := evalHom s) (c := 1) (by
    rw [mapBase_evalHom]
    exact isRelated_refl _)
  rw [one_pow, one_mul] at h1
  rw [← h1, evalHom_of_sq_eq_zero hs, coeff_zero_app h hq, app_derivative]

theorem app_congr (h : θ.sections ℓ) {w : List (ι × R ⊗[ℂ] C.A)} (hv : θ.toFun R v ∈ R⁰)
    (hw : θ.toFun R w ∈ R⁰) {c : R} (hc : D.IsRelated hκ hκs E c v w) :
    app h v hv = c ^ ℓ * app h w hw :=
  map_app h hv hw (f := AlgHom.id ℂ R) (by rwa [mapBase_id])

theorem mem_dual (hv : θ.toFun R v ∈ R⁰) :
    θ.toFun (DualNumber R) (mapBase (inlAlgHom ℂ R) v) ∈ (DualNumber R)⁰ := by
  rw [← θ.map (inlAlgHom ℂ R) (isRelated_refl _)]
  refine mem_nonZeroDivisors_iff_right.2 fun z hz => ?_
  have h1 := congrArg TrivSqZeroExt.fst hz
  have h2 := congrArg TrivSqZeroExt.snd hz
  rw [inlAlgHom_apply, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero,
    mul_right_mem_nonZeroDivisors_eq_zero_iff hv] at h1
  rw [inlAlgHom_apply, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    smul_zero, zero_add, TrivSqZeroExt.snd_zero, op_smul_eq_mul,
    mul_right_mem_nonZeroDivisors_eq_zero_iff hv] at h2
  exact TrivSqZeroExt.ext h1 h2

theorem app_dual (h : θ.sections ℓ) (hv : θ.toFun R v ∈ R⁰) :
    app h (mapBase (inlAlgHom ℂ R) v) (mem_dual hv) = TrivSqZeroExt.inl (app h v hv) := by
  have h1 := map_app (S := DualNumber R) (w := mapBase (inlAlgHom ℂ R) v) h hv (mem_dual hv)
    (f := inlAlgHom ℂ R) (c := 1) (isRelated_refl _)
  rw [one_pow, one_mul] at h1
  exact h1.symm

/-- The derivative in the direction of a multiple of a function. -/
theorem derivative_smul {q' : List (ι × ℂ[X] ⊗[ℂ] C.A)} {r : ℂ} (hq : D.IsTangent hκ hκs E q t)
    (hq' : D.IsTangent hκ hκs E q' (r • t)) :
    (derivative hq' : Module.End ℂ (θ.sections ℓ)) = r • derivative hq := by
  refine LinearMap.ext fun h => ext_app fun x => ?_
  have hs : (DualNumber.eps : DualNumber x.R) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  have hs' : (r • DualNumber.eps : DualNumber x.R) * r • DualNumber.eps = 0 := by
    rw [smul_mul_smul_comm, hs, smul_zero]
  have h1 := app_congr h (mem_append hq' hs (mem_dual x.mem)) (mem_append hq hs' (mem_dual x.mem))
    ((hq.isRelated hq' hs).append_left _)
  rw [one_pow, one_mul, app_append h hq' hs (mem_dual x.mem), app_append h hq hs' (mem_dual x.mem),
    add_right_inj, app_dual _ x.mem, app_dual _ x.mem] at h1
  simpa using congrArg TrivSqZeroExt.snd h1

/-- The derivative in the direction of a sum. -/
theorem derivative_append {q' : List (ι × ℂ[X] ⊗[ℂ] C.A)} {t' : C.A ⊗[ℂ] PointDerivation ℂ H}
    (hq : D.IsTangent hκ hκs E q t) (hq' : D.IsTangent hκ hκs E q' t') :
    (derivative (hq.append hq') : Module.End ℂ (θ.sections ℓ)) =
      derivative hq + derivative hq' := by
  refine LinearMap.ext fun h => ext_app fun x => ?_
  have hs : (DualNumber.eps : DualNumber x.R) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  have h1 := app_congr h (c := 1) (mem_append (hq.append hq') hs (mem_dual x.mem))
    (mem_append hq' hs (mem_append hq hs (mem_dual x.mem))) (by
      rw [substWord_append, List.append_assoc]
      exact isRelated_refl _)
  rw [one_pow, one_mul, app_append h _ hs (mem_dual x.mem),
    app_append h hq' hs (mem_append hq hs (mem_dual x.mem)),
    app_append h hq hs (mem_dual x.mem), app_append _ hq hs (mem_dual x.mem), app_dual _ x.mem,
    app_dual _ x.mem, app_dual _ x.mem, app_dual _ x.mem] at h1
  simpa using congrArg TrivSqZeroExt.snd h1

section Bracket

variable {a b : C.A} {x y : PointDerivation ℂ H} {q q' q'' : List (ι × ℂ[X] ⊗[ℂ] C.A)}
  (hq : D.IsTangent hκ hκs E q (a ⊗ₜ x)) (hq' : D.IsTangent hκ hκs E q' (b ⊗ₜ y))
  (hq'' : D.IsTangent hκ hκs E q'' ((a * b) ⊗ₜ ⁅x, y⁆))

include hq hq' hq'' in
/-- The commutator of two derivatives, times two elements with square zero. -/
theorem mul_app_derivative_commutator (h : θ.sections ℓ) (hv : θ.toFun R v ∈ R⁰) {s s' : R}
    (hs : s * s = 0) (hs' : s' * s' = 0) :
    s * s' * (app (derivative hq (derivative hq' h)) v hv -
      app (derivative hq' (derivative hq h)) v hv) = s * s' * (app (derivative hq'' h) v hv +
        ℓ * algebraMap ℂ R (LaurentSeries.residuePairing ℂ (E.exp a) (E.exp b) * κ x y) *
          app h v hv) := by
  have hss : s * s' * (s * s') = 0 := by linear_combination s' * s' * hs
  have h1 := app_congr h (mem_append hq' hs' (mem_append hq hs hv))
    (mem_append hq'' hss (mem_append hq hs (mem_append hq' hs' hv))) (by
      have h2 := (hq.isRelated_bracket hq' hq'' hs hs').append_left v
      simpa only [List.append_assoc] using h2)
  rw [one_add_pow_of_mul_self_eq_zero (by grind), app_append h hq' hs' (mem_append hq hs hv),
    app_append h hq hs hv, app_append _ hq hs hv,
    app_append h hq'' hss (mem_append hq hs (mem_append hq' hs' hv)),
    app_append h hq hs (mem_append hq' hs' hv), app_append h hq' hs' hv,
    app_append _ hq' hs' hv, app_append _ hq hs (mem_append hq' hs' hv),
    app_append _ hq' hs' hv, app_append _ hq' hs' hv] at h1
  grind

include hq hq' hq'' in
/-- The commutator of two derivatives, times one element with square zero. -/
theorem mul_app_derivative_commutator' (h : θ.sections ℓ) (hv : θ.toFun R v ∈ R⁰) {s : R}
    (hs : s * s = 0) :
    s * (app (derivative hq (derivative hq' h)) v hv -
      app (derivative hq' (derivative hq h)) v hv) = s * (app (derivative hq'' h) v hv +
        ℓ * algebraMap ℂ R (LaurentSeries.residuePairing ℂ (E.exp a) (E.exp b) * κ x y) *
          app h v hv) := by
  have h1 := mul_app_derivative_commutator (R := DualNumber R) (v := mapBase (inlAlgHom ℂ R) v)
    (s := TrivSqZeroExt.inl s) (s' := DualNumber.eps) hq hq' hq'' h (mem_dual hv)
    (by rw [← TrivSqZeroExt.inl_mul, hs, TrivSqZeroExt.inl_zero]) DualNumber.eps_mul_eps
  simp only [app_dual _ hv] at h1
  simpa [TrivSqZeroExt.algebraMap_eq_inl'] using congrArg TrivSqZeroExt.snd h1

/-- **The commutator of two derivatives.** -/
theorem derivative_mul_sub_mul :
    (derivative hq * derivative hq' - derivative hq' * derivative hq :
        Module.End ℂ (θ.sections ℓ)) = derivative hq'' +
      (ℓ * (LaurentSeries.residuePairing ℂ (E.exp a) (E.exp b) * κ x y)) • 1 := by
  refine LinearMap.ext fun h => ext_app fun p => ?_
  have h1 := mul_app_derivative_commutator' (R := DualNumber p.R) (s := DualNumber.eps)
    (v := mapBase (inlAlgHom ℂ p.R) p.w) hq hq' hq'' h (mem_dual p.mem) DualNumber.eps_mul_eps
  simp only [app_dual _ p.mem] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp [TrivSqZeroExt.algebraMap_eq_inl'] at h2
  rw [LinearMap.sub_apply, LinearMap.add_apply, app_sub, app_add, LinearMap.smul_apply, app_smul,
    Algebra.smul_def, map_mul, map_mul, map_natCast]
  linear_combination h2

end Bracket

/-- The derivative depends only on the function to which the word is tangent. -/
theorem derivative_congr {q' : List (ι × ℂ[X] ⊗[ℂ] C.A)} (hq : D.IsTangent hκ hκs E q t)
    (hq' : D.IsTangent hκ hκs E q' t) :
    (derivative hq' : Module.End ℂ (θ.sections ℓ)) = derivative hq :=
  (derivative_smul (r := 1) hq (by rwa [one_smul])).trans (one_smul _ _)

section Action

variable [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
  (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)

variable (θ ℓ) in
/-- **The action of the functions with values in the Lie algebra** on the functions on words. -/
def action : C.A ⊗[ℂ] PointDerivation ℂ H →ₗ[ℂ] Module.End ℂ (θ.sections ℓ) where
  toFun t := derivative (exists_isTangent hD t).choose_spec
  map_add' t t' := by
    rw [← derivative_append]
    exact derivative_congr _ _
  map_smul' r t := derivative_smul _ _

theorem action_eq (hq : D.IsTangent hκ hκs E q t) : action θ ℓ hD t = derivative hq :=
  derivative_congr hq (exists_isTangent hD t).choose_spec

end Action

/-- The letters of one root with one parameter. -/
theorem isRelated_substWord_add (i : ι) (a : C.A) (s s' : R) :
    D.IsRelated hκ hκs E 1 (substWord (s + s') [(i, (Polynomial.X : ℂ[X]) ⊗ₜ[ℂ] a)])
      (substWord s [(i, Polynomial.X ⊗ₜ[ℂ] a)] ++ substWord s' [(i, Polynomial.X ⊗ₜ[ℂ] a)]) := by
  have h (s : R) : substWord s [(i, (Polynomial.X : ℂ[X]) ⊗ₜ[ℂ] a)] = [(i, s ⊗ₜ a)] := by
    simp [substWord, mapBase]
  rw [h, h, h, TensorProduct.add_tmul]
  refine ⟨?_, fun ℓ N => ?_⟩
  · simp [word, D.x_add]
  · rw [one_pow, one_smul, N.operator_singleton_add]
    rfl

/-- The derivative with respect to the parameter of a letter. -/
theorem derivative_app (h : θ.sections ℓ) (i : ι) (a : C.A) (hv : θ.toFun R v ∈ R⁰) :
    Polynomial.derivative (app h _ (mem_poly (isTangent_singleton i a) hv)) =
      app (derivative (isTangent_singleton i a) h) _ (mem_poly (isTangent_singleton i a) hv) := by
  let q : List (ι × ℂ[X] ⊗[ℂ] C.A) := [(i, Polynomial.X ⊗ₜ a)]
  have hq : D.IsTangent hκ hκs E q (a ⊗ₜ D.rootVector i) := isTangent_singleton i a
  have hs : (DualNumber.eps : DualNumber R[X]) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  let φ : R[X] →ₐ[R] DualNumber R[X] := TrivSqZeroExt.inlAlgHom R R[X] R[X]
  let f : R[X] →ₐ[ℂ] DualNumber R[X] :=
    (Polynomial.aeval (φ Polynomial.X + DualNumber.eps)).restrictScalars ℂ
  have hf (p : R[X]) : f p = TrivSqZeroExt.inl p + DualNumber.eps *
      TrivSqZeroExt.inl (Polynomial.derivative p) := by
    refine (Polynomial.aeval_add_of_sq_eq_zero p _ _ (by rw [pow_two, hs])).trans ?_
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply,
      Polynomial.aeval_X_left_apply, mul_comm]
    rfl
  set v' := mapBase (Polynomial.CAlgHom : R →ₐ[ℂ] R[X]) v ++ substWord Polynomial.X q with hv'
  have hm : θ.toFun R[X] v' ∈ R[X]⁰ := mem_poly hq hv
  have hc : D.IsRelated hκ hκs E (1 : DualNumber R[X]) (mapBase f v')
      (mapBase (inlAlgHom ℂ R[X]) v' ++ substWord DualNumber.eps q) := by
    have h1 : f.comp Polynomial.CAlgHom = (inlAlgHom ℂ R[X]).comp Polynomial.CAlgHom :=
      AlgHom.ext fun r => by
        refine (hf (Polynomial.C r)).trans ?_
        rw [Polynomial.derivative_C, TrivSqZeroExt.inl_zero, mul_zero, add_zero]
        rfl
    have h2 : f Polynomial.X = inlAlgHom ℂ R[X] Polynomial.X + DualNumber.eps := by
      rw [hf, Polynomial.derivative_X, TrivSqZeroExt.inl_one, mul_one]
      rfl
    rw [hv', mapBase_append, mapBase_append, mapBase_mapBase, mapBase_mapBase, mapBase_substWord,
      mapBase_substWord, h1, h2, List.append_assoc]
    exact (isRelated_substWord_add i a _ _).append_left _
  have h1 := map_app (S := DualNumber R[X])
    (w := mapBase (inlAlgHom ℂ R[X]) v' ++ substWord DualNumber.eps q) h hm
    (mem_append hq hs (mem_dual hm)) hc
  rw [one_pow, one_mul, app_append (R := DualNumber R[X]) h hq hs (mem_dual hm), app_dual h hm,
    app_dual _ hm, hf, add_right_inj] at h1
  simpa using congrArg TrivSqZeroExt.snd h1

/-- The coefficients with respect to the parameter of a letter are the higher derivatives. -/
theorem factorial_smul_coeff_app (h : θ.sections ℓ) (i : ι) (a : C.A) (hv : θ.toFun R v ∈ R⁰)
    (n : ℕ) : n.factorial • (app h _ (mem_poly (isTangent_singleton i a) hv)).coeff n =
      app ((derivative (isTangent_singleton i a) ^ n) h) v hv := by
  induction n generalizing h with
  | zero =>
    rw [Nat.factorial_zero, one_smul, coeff_zero_app h (isTangent_singleton i a), pow_zero,
      Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ← ih, ← derivative_app h i a hv,
      Polynomial.coeff_derivative, Nat.factorial_succ, mul_smul, smul_comm, nsmul_eq_mul (n + 1),
      mul_comm]
    push_cast
    rfl

section Vanish

variable [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
  (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)

/-- **A function on words that vanishes to infinite order at a word vanishes.** -/
theorem app_eq_zero (h : θ.sections ℓ) {u : List (ι × ℂ ⊗[ℂ] C.A)} (hu : θ.toFun ℂ u ∈ ℂ⁰)
    (h0 : ∀ s : List (C.A × PointDerivation ℂ H),
      app ((s.map fun p => action θ ℓ hD (p.1 ⊗ₜ p.2)).prod h) u hu = 0)
    (v : List (ι × ℂ ⊗[ℂ] C.A)) (hv : θ.toFun ℂ (u ++ v) ∈ ℂ⁰) : app h (u ++ v) hv = 0 := by
  have key : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (V : List (ι × R ⊗[ℂ] C.A))
      (hV : θ.toFun R V ∈ R⁰) (e : R →ₐ[ℂ] ℂ), mapBase e V = u ++ v ∧
        ∀ s : List (C.A × PointDerivation ℂ H),
          app ((s.map fun p => action θ ℓ hD (p.1 ⊗ₜ p.2)).prod h) V hV = 0 := by
    clear hv
    induction v using List.reverseRecOn with
    | nil => exact ⟨ℂ, _, _, u, hu, AlgHom.id ℂ ℂ, by rw [mapBase_id, List.append_nil], h0⟩
    | append_singleton v p ih =>
      obtain ⟨R, _, _, V, hV, e, he, hR⟩ := ih
      obtain ⟨i, b⟩ := p
      obtain ⟨a, rfl⟩ : ∃ a : C.A, b = 1 ⊗ₜ a :=
        ⟨TensorProduct.lid ℂ C.A b, ((TensorProduct.lid ℂ C.A).symm_apply_apply b).symm⟩
      refine ⟨R[X], _, _, _, mem_poly (isTangent_singleton i a) hV,
        (evalHom 1).comp (Polynomial.mapAlgHom e), ?_, fun s => ?_⟩
      · rw [← mapBase_mapBase, mapBase_mapAlgHom, mapBase_evalHom, he, List.append_assoc]
        simp [substWord, mapBase]
      · ext n
        have h1 := hR (List.replicate n (a, D.rootVector i) ++ s)
        rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
          action_eq hD (isTangent_singleton i a), Module.End.mul_apply,
          ← factorial_smul_coeff_app, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero,
          or_iff_right (Nat.cast_ne_zero.2 n.factorial_ne_zero)] at h1
        exact h1
  obtain ⟨R, _, _, V, hV, e, he, hR⟩ := key
  have h1 := map_app h hV hv (f := e) (c := 1) (by
    rw [he]
    exact isRelated_refl _)
  rw [one_pow, one_mul] at h1
  rw [← h1]
  exact (congrArg e (hR [])).trans (map_zero e)

end Vanish

end WordFunction

end HopfAlgebra.CellDatum
