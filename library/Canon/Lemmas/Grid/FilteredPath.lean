/-
Two variables that act by filtered homotopic maps give quasi-isomorphic filtered complexes.
-/
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.Grid.FilteredQuasiIso
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Changing one variable of a filtered complex by a homotopy

Let `A` be a filtered chain complex over a polynomial ring `k[τ]`, regarded over `k[σ]` through a
map `u : σ → τ` of the variables, and let `b` be a variable of `k[τ]` whose action on `A` is
homotopic to the action of `u i₀`, by a homotopy `H` that is linear over `k[τ]`, lowers the
grading by one and carries every level into the level lowered by the weight of `i₀`.  Then `A`
regarded over `k[σ]` through `u` and through `u` changed at `i₀` to `b` are quasi-isomorphic
filtered complexes (`Grid.FilteredQuasiIsomorphicAlong.of_homotopy_update`).

The roof is the complex of triples `(x, z, w)` of elements of `A` with the differential
`(x, z, w) ↦ (∂x, ∂z, x - z - ∂w)` (`Grid.PathObject`), on which a polynomial `p` of `k[σ]` acts
by `p • (x, z, w) = (p(u) x, p(u') z, p(u) w - H (δp · z))`; here `p(u)` and `p(u')` are `p`
with its variables renamed along `u` and along `u' = Function.update u i₀ b`, and `δp` is the
divided difference `(p(u') - p(u)) / (U_b - U_(u i₀))` (`Grid.dividedDiff`).  So the variable
`i₀` acts by `(x, z, w) ↦ (U_(u i₀) x, U_b z, U_(u i₀) w - H z)` and every other variable acts on
the three entries.  The two projections `(x, z, w) ↦ x` and `(x, z, w) ↦ z` are filtered
quasi-isomorphisms.
-/

universe u v w w'

open MvPolynomial

namespace Grid

/-! ### The divided difference of a polynomial between two variables -/

section DividedDifference

variable {k : Type u} [CommRing k] {σ τ : Type w} [DecidableEq σ] (u : σ → τ) (i₀ : σ) (b : τ)

/-- The polynomial `p` of `k[σ]` with the variable `i₀` replaced by `U_{u i₀} + y` and every
other variable `i` by `U_{u i}`, a polynomial in `y` over `k[τ]`. -/
noncomputable def shiftHom : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial τ k) :=
  MvPolynomial.aeval fun i =>
    Polynomial.C (X (u i) : MvPolynomial τ k) + if i = i₀ then Polynomial.X else 0

/-- The divided difference `(p(u') - p(u)) / (U_b - U_{u i₀})` of a polynomial `p` of `k[σ]`,
where `u' = Function.update u i₀ b`: the polynomial `(p(U_{u i₀} + y) - p(U_{u i₀})) / y` at
`y = U_b - U_{u i₀}`. -/
noncomputable def dividedDiff (p : MvPolynomial σ k) : MvPolynomial τ k :=
  (shiftHom (k := k) u i₀ p).divX.eval (X b - X (u i₀))

/-- At `y = 0` the shifted polynomial is `p` renamed along `u`. -/
theorem shiftHom_coeff_zero (p : MvPolynomial σ k) :
    (shiftHom (k := k) u i₀ p).coeff 0 = rename u p := by
  have h : ((Polynomial.aeval (0 : MvPolynomial τ k)).restrictScalars k).comp
      (shiftHom (k := k) u i₀) = rename u := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [shiftHom, AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply, rename_X,
      map_add, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [← h, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval,
    Polynomial.coeff_zero_eq_eval_zero]

/-- At `y = U_b - U_{u i₀}` the shifted polynomial is `p` renamed along
`Function.update u i₀ b`. -/
theorem shiftHom_eval (p : MvPolynomial σ k) :
    (shiftHom (k := k) u i₀ p).eval (X b - X (u i₀)) = rename (Function.update u i₀ b) p := by
  have h : ((Polynomial.aeval (X b - X (u i₀) : MvPolynomial τ k)).restrictScalars k).comp
      (shiftHom (k := k) u i₀) = rename (Function.update u i₀ b) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [shiftHom, AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply, rename_X,
      map_add, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hi : i = i₀
    · subst hi
      simp
    · simp [hi]
  rw [← h, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]

/-- The divided difference is additive. -/
theorem dividedDiff_add (p q : MvPolynomial σ k) :
    dividedDiff (k := k) u i₀ b (p + q) = dividedDiff u i₀ b p + dividedDiff u i₀ b q := by
  unfold dividedDiff
  rw [map_add, Polynomial.divX_add, Polynomial.eval_add]

/-- The divided difference of zero is zero. -/
theorem dividedDiff_zero : dividedDiff (k := k) u i₀ b 0 = 0 := by
  unfold dividedDiff
  rw [map_zero, Polynomial.divX_zero, Polynomial.eval_zero]

/-- The divided difference of a constant is zero. -/
theorem dividedDiff_C (a : k) : dividedDiff (k := k) u i₀ b (C a) = 0 := by
  unfold dividedDiff shiftHom
  rw [aeval_C, Polynomial.algebraMap_apply, Polynomial.divX_C, Polynomial.eval_zero]

/-- The divided difference of one is zero. -/
theorem dividedDiff_one : dividedDiff (k := k) u i₀ b 1 = 0 := by
  have h := dividedDiff_C (k := k) u i₀ b 1
  rwa [C_1] at h

/-- The divided difference of a variable: one for the variable `i₀`, zero for the others. -/
theorem dividedDiff_X (i : σ) :
    dividedDiff (k := k) u i₀ b (X i) = if i = i₀ then 1 else 0 := by
  unfold dividedDiff shiftHom
  rw [aeval_X, Polynomial.divX_add, Polynomial.divX_C, zero_add]
  split_ifs
  · have h : (Polynomial.X : Polynomial (MvPolynomial τ k)).divX = 1 := by
      have := Polynomial.divX_X_pow (R := MvPolynomial τ k) (n := 1)
      simpa using this
    rw [h, Polynomial.eval_one]
  · rw [Polynomial.divX_zero, Polynomial.eval_zero]

/-- The quotient by `y` of a product of two polynomials in `y`. -/
theorem divX_mul {R : Type*} [CommRing R] (P Q : Polynomial R) :
    (P * Q).divX = Polynomial.C (P.coeff 0) * Q.divX + P.divX * Q := by
  have hP := Polynomial.divX_mul_X_add P
  have hQ := Polynomial.divX_mul_X_add Q
  have h : P * Q = (Polynomial.C (P.coeff 0) * Q.divX + P.divX * Q) * Polynomial.X +
      Polynomial.C (P.coeff 0 * Q.coeff 0) :=
    calc P * Q = (P.divX * Polynomial.X + Polynomial.C (P.coeff 0)) * Q := by rw [hP]
      _ = P.divX * Q * Polynomial.X + Polynomial.C (P.coeff 0) * Q := by ring
      _ = P.divX * Q * Polynomial.X +
          Polynomial.C (P.coeff 0) * (Q.divX * Polynomial.X + Polynomial.C (Q.coeff 0)) := by
        rw [hQ]
      _ = (Polynomial.C (P.coeff 0) * Q.divX + P.divX * Q) * Polynomial.X +
          Polynomial.C (P.coeff 0 * Q.coeff 0) := by
        rw [Polynomial.C_mul]
        ring
  conv_lhs => rw [h]
  ext n
  rw [Polynomial.coeff_divX, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_succ,
    add_zero]

/-- The divided difference of a product. -/
theorem dividedDiff_mul (p q : MvPolynomial σ k) :
    dividedDiff (k := k) u i₀ b (p * q) =
      rename u p * dividedDiff u i₀ b q +
        dividedDiff u i₀ b p * rename (Function.update u i₀ b) q := by
  unfold dividedDiff
  rw [map_mul, divX_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, shiftHom_coeff_zero, shiftHom_eval]

/-- The divided difference times the difference of the two variables. -/
theorem sub_mul_dividedDiff (p : MvPolynomial σ k) :
    (X b - X (u i₀)) * dividedDiff (k := k) u i₀ b p =
      rename (Function.update u i₀ b) p - rename u p := by
  have h := congrArg (Polynomial.eval (X b - X (u i₀) : MvPolynomial τ k))
    (Polynomial.X_mul_divX_add (shiftHom (k := k) u i₀ p))
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    shiftHom_coeff_zero, shiftHom_eval] at h
  unfold dividedDiff
  rw [← h]
  ring

end DividedDifference

/-! ### The path object -/

noncomputable section PathObject

variable {k : Type u} [CommRing k] {σ τ : Type w} [DecidableEq σ] {ι : Type w'} {A : Type v}
  [AddCommGroup A] [Module (MvPolynomial τ k) A]

/-- The path object of a module `A` over `k[τ]` with an endomorphism `H`: the group `A × A × A`,
regarded as a module over `k[σ]` by
`p • (x, z, w) = (p(u) x, p(u') z, p(u) w - H (δp · z))`, where `u' = Function.update u i₀ b`
and `δp` is the divided difference of `p`. -/
def PathObject (_u : σ → τ) (_i₀ : σ) (_b : τ) (_H : A →ₗ[MvPolynomial τ k] A) : Type v :=
  A × A × A

namespace PathObject

variable (u : σ → τ) (i₀ : σ) (b : τ) (H : A →ₗ[MvPolynomial τ k] A)

/-- The additive group of the path object is that of `A × A × A`. -/
instance : AddCommGroup (PathObject u i₀ b H) := inferInstanceAs (AddCommGroup (A × A × A))

/-- The action of the polynomials of `k[σ]` on the path object. -/
instance : SMul (MvPolynomial σ k) (PathObject u i₀ b H) :=
  ⟨fun p m => ((rename u p • m.1, rename (Function.update u i₀ b) p • m.2.1,
    rename u p • m.2.2 - H (dividedDiff u i₀ b p • m.2.1)) : A × A × A)⟩

variable {u i₀ b H}

/-- The action of a polynomial on the path object. -/
theorem smul_def (p : MvPolynomial σ k) (m : PathObject u i₀ b H) :
    p • m = ((rename u p • m.1, rename (Function.update u i₀ b) p • m.2.1,
      rename u p • m.2.2 - H (dividedDiff u i₀ b p • m.2.1)) : A × A × A) :=
  rfl

variable (u i₀ b H)

/-- The path object is a module over `k[σ]`. -/
instance : Module (MvPolynomial σ k) (PathObject u i₀ b H) where
  one_smul m := by
    rw [smul_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [map_one, one_smul]
    · simp only [map_one, one_smul]
    · simp only [map_one, one_smul, dividedDiff_one, zero_smul, map_zero, sub_zero]
  mul_smul p q m := by
    rw [smul_def, smul_def, smul_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [map_mul, mul_smul]
    · simp only [map_mul, mul_smul]
    · simp only [map_mul, mul_smul, dividedDiff_mul, add_smul, map_add, smul_sub, map_smul]
      abel
  smul_zero p := by
    rw [smul_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact smul_zero _
    · exact smul_zero _
    · change rename u p • (0 : A) - H (dividedDiff u i₀ b p • (0 : A)) = 0
      rw [smul_zero, smul_zero, map_zero, sub_zero]
  smul_add p m m' := by
    rw [smul_def, smul_def, smul_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact smul_add _ _ _
    · exact smul_add _ _ _
    · change rename u p • (m.2.2 + m'.2.2) - H (dividedDiff u i₀ b p • (m.2.1 + m'.2.1)) =
        rename u p • m.2.2 - H (dividedDiff u i₀ b p • m.2.1) +
          (rename u p • m'.2.2 - H (dividedDiff u i₀ b p • m'.2.1))
      rw [smul_add, smul_add, map_add]
      abel
  add_smul p q m := by
    rw [smul_def, smul_def, smul_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [map_add, add_smul]
      rfl
    · simp only [map_add, add_smul]
      rfl
    · change rename u (p + q) • m.2.2 - H (dividedDiff u i₀ b (p + q) • m.2.1) =
        rename u p • m.2.2 - H (dividedDiff u i₀ b p • m.2.1) +
          (rename u q • m.2.2 - H (dividedDiff u i₀ b q • m.2.1))
      rw [map_add, add_smul, dividedDiff_add, add_smul, map_add]
      abel
  zero_smul m := by
    rw [smul_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [map_zero, zero_smul]
      rfl
    · simp only [map_zero, zero_smul]
      rfl
    · simp only [map_zero, zero_smul, dividedDiff_zero, sub_zero]
      rfl

/-- The first projection of the path object, semilinear along the renaming by `u`. -/
def fst : PathObject u i₀ b H →ₛₗ[(MvPolynomial.rename u :
    MvPolynomial σ k →ₐ[k] MvPolynomial τ k).toRingHom] A where
  toFun m := m.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The second projection of the path object, semilinear along the renaming by
`Function.update u i₀ b`. -/
def snd : PathObject u i₀ b H →ₛₗ[(MvPolynomial.rename (Function.update u i₀ b) :
    MvPolynomial σ k →ₐ[k] MvPolynomial τ k).toRingHom] A where
  toFun m := m.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The level of the path object over a submodule of `A` stable under `H`. -/
def level (L : Submodule (MvPolynomial τ k) A) (hL : ∀ a ∈ L, H a ∈ L) :
    Submodule (MvPolynomial σ k) (PathObject u i₀ b H) where
  carrier := {m | m.1 ∈ L ∧ m.2.1 ∈ L ∧ m.2.2 ∈ L}
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, L.add_mem ha.2.1 hb.2.1, L.add_mem ha.2.2 hb.2.2⟩
  zero_mem' := ⟨L.zero_mem, L.zero_mem, L.zero_mem⟩
  smul_mem' _ _ hm := ⟨L.smul_mem _ hm.1, L.smul_mem _ hm.2.1,
    L.sub_mem (L.smul_mem _ hm.2.2) (hL _ (L.smul_mem _ hm.2.1))⟩

/-- The differential `D (x, z, w) = (∂x, ∂z, x - z - ∂w)` of the path object, for a homotopy
`H` between the variables `u i₀` and `b`. -/
def d (dA : A →ₗ[MvPolynomial τ k] A)
    (hH : ∀ a, dA (H a) + H (dA a) =
      (X b : MvPolynomial τ k) • a - (X (u i₀) : MvPolynomial τ k) • a) :
    PathObject u i₀ b H →ₗ[MvPolynomial σ k] PathObject u i₀ b H where
  toFun m := ((dA m.1, dA m.2.1, m.1 - m.2.1 - dA m.2.2) : A × A × A)
  map_add' m m' := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact map_add dA _ _
    · exact map_add dA _ _
    · change m.1 + m'.1 - (m.2.1 + m'.2.1) - dA (m.2.2 + m'.2.2) =
        m.1 - m.2.1 - dA m.2.2 + (m'.1 - m'.2.1 - dA m'.2.2)
      rw [map_add]
      abel
  map_smul' p m := by
    rw [RingHom.id_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change dA (rename u p • m.1) = rename u p • dA m.1
      exact map_smul dA _ _
    · change dA (rename (Function.update u i₀ b) p • m.2.1) =
        rename (Function.update u i₀ b) p • dA m.2.1
      exact map_smul dA _ _
    · change rename u p • m.1 - rename (Function.update u i₀ b) p • m.2.1 -
          dA (rename u p • m.2.2 - H (dividedDiff u i₀ b p • m.2.1)) =
        rename u p • (m.1 - m.2.1 - dA m.2.2) - H (dividedDiff u i₀ b p • dA m.2.1)
      have h1 := hH (dividedDiff u i₀ b p • m.2.1)
      have h2 : (X b : MvPolynomial τ k) • dividedDiff u i₀ b p • m.2.1 -
          (X (u i₀) : MvPolynomial τ k) • dividedDiff u i₀ b p • m.2.1 =
          rename (Function.update u i₀ b) p • m.2.1 - rename u p • m.2.1 := by
        rw [← sub_smul, ← sub_smul, ← mul_smul, sub_mul_dividedDiff]
      rw [h2, map_smul dA] at h1
      rw [map_sub, map_smul, smul_sub, smul_sub]
      have h3 : dA (H (dividedDiff u i₀ b p • m.2.1)) =
          rename (Function.update u i₀ b) p • m.2.1 - rename u p • m.2.1 -
            H (dividedDiff u i₀ b p • dA m.2.1) := by
        rw [← h1]
        abel
      rw [h3]
      abel

end PathObject

end PathObject

/-! ### The roof -/

section Roof

variable {k : Type u} [CommRing k] {σ τ : Type w} {ι : Type w'} [DecidableEq σ]
  {A : Type v} [AddCommGroup A] [Module (MvPolynomial τ k) A]

/-- **Changing one variable by a homotopy.**  Let `A` be a filtered complex over `k[τ]` for the
weights `gA`, and `u : σ → τ` with `gA (u i) = g i`.  If `b` is a variable of weight `g i₀` and
`H` is a `k[τ]`-linear map with `d ∘ H + H ∘ d = U_b - U_(u i₀)` that lowers the grading by one
and carries the level `s` into the level `s - g i₀`, then `A` over `k[σ]` through `u` and `A`
over `k[σ]` through `u` changed at `i₀` to `b` are quasi-isomorphic filtered complexes. -/
theorem FilteredQuasiIsomorphicAlong.of_homotopy_update {g : σ → ι → ℚ} {gA : τ → ι → ℚ}
    {gradeA : ℤ → AddSubgroup A} {levelA : (ι → ℚ) → Submodule (MvPolynomial τ k) A}
    {dA : A →ₗ[MvPolynomial τ k] A} (hA : IsFilteredComplex gA gradeA levelA dA)
    (u : σ → τ) (i₀ : σ) (b : τ) (hg : ∀ i, gA (u i) = g i) (hb : gA b = g i₀)
    (H : A →ₗ[MvPolynomial τ k] A)
    (hH : ∀ a, dA (H a) + H (dA a) =
      (MvPolynomial.X b : MvPolynomial τ k) • a - (MvPolynomial.X (u i₀) : MvPolynomial τ k) • a)
    (hHgrade : ∀ (e : ℤ) (a : A), a ∈ gradeA e → H a ∈ gradeA (e - 1))
    (hHlevel : ∀ (s : ι → ℚ) (a : A), a ∈ levelA s → H a ∈ levelA (s - g i₀)) :
    FilteredQuasiIsomorphicAlong g u (Function.update u i₀ b) gradeA levelA dA gradeA levelA
      dA := by
  have hg0 : ∀ i, 0 ≤ g i := fun i => by rw [← hg i]; exact hA.weight_nonneg _
  have hgu : ∀ i, gA (Function.update u i₀ b i) = g i := fun i => by
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self, hb]
    · rw [Function.update_of_ne hi, hg]
  have hHL : ∀ s, ∀ a ∈ levelA s, H a ∈ levelA s := fun s a ha =>
    hA.level_mono _ _ (sub_le_self s (hg0 i₀)) (hHlevel s a ha)
  have hdd : ∀ a, dA (dA a) = 0 := fun a => LinearMap.congr_fun hA.d_comp_d a
  let gradeP : ℤ → AddSubgroup (PathObject u i₀ b H) := fun e =>
    ((gradeA e).prod ((gradeA e).prod (gradeA (e + 1))) : AddSubgroup (A × A × A))
  let levelP : (ι → ℚ) → Submodule (MvPolynomial σ k) (PathObject u i₀ b H) := fun s =>
    PathObject.level u i₀ b H (levelA s) (hHL s)
  have hmemG : ∀ (e : ℤ) (m : PathObject u i₀ b H),
      m ∈ gradeP e ↔ m.1 ∈ gradeA e ∧ m.2.1 ∈ gradeA e ∧ m.2.2 ∈ gradeA (e + 1) :=
    fun e m => Iff.rfl
  have hmemL : ∀ (s : ι → ℚ) (m : PathObject u i₀ b H),
      m ∈ levelP s ↔ m.1 ∈ levelA s ∧ m.2.1 ∈ levelA s ∧ m.2.2 ∈ levelA s := fun s m => Iff.rfl
  have hC : ∀ (a : k) (m : PathObject u i₀ b H), (C a : MvPolynomial σ k) • m =
      (((C a : MvPolynomial τ k) • m.1, (C a : MvPolynomial τ k) • m.2.1,
        (C a : MvPolynomial τ k) • m.2.2) : A × A × A) := fun a m => by
    rw [PathObject.smul_def, rename_C, rename_C, dividedDiff_C, zero_smul, map_zero, sub_zero]
  have hX : ∀ (i : σ) (m : PathObject u i₀ b H), (X i : MvPolynomial σ k) • m =
      (((X (u i) : MvPolynomial τ k) • m.1,
        (X (Function.update u i₀ b i) : MvPolynomial τ k) • m.2.1,
        (X (u i) : MvPolynomial τ k) • m.2.2 - H ((if i = i₀ then (1 : MvPolynomial τ k) else 0) •
          m.2.1)) : A × A × A) := fun i m => by
    rw [PathObject.smul_def, rename_X, rename_X, dividedDiff_X]
  have hP : IsFilteredComplex g gradeP levelP (PathObject.d u i₀ b H dA hH) := by
    refine ⟨hg0, ?_, ?_, ?_, ?_, ?_, ?_, fun s m hm => ?_, ?_, ?_, ?_⟩
    · exact GradedModule.isInternal_prod hA.grade_isInternal
        (GradedModule.isInternal_prod hA.grade_isInternal
          (GradedModule.isInternal_comp_equiv (Equiv.addRight (1 : ℤ)) hA.grade_isInternal))
    · intro a e m hm
      have hm' := (hmemG e m).1 hm
      rw [hC]
      exact (hmemG e _).2 ⟨hA.C_smul_mem_grade a e _ hm'.1, hA.C_smul_mem_grade a e _ hm'.2.1,
        hA.C_smul_mem_grade a _ _ hm'.2.2⟩
    · intro i e m hm
      have hm := (hmemG e m).1 hm
      rw [hX]
      refine (hmemG (e - 2) _).2
        ⟨hA.X_smul_mem_grade _ e _ hm.1, hA.X_smul_mem_grade _ e _ hm.2.1, ?_⟩
      have h1 := hA.X_smul_mem_grade (u i) _ _ hm.2.2
      have he : e + 1 - 2 = e - 2 + 1 := by ring
      rw [he] at h1
      refine (gradeA (e - 2 + 1)).sub_mem h1 ?_
      split_ifs
      · rw [one_smul]
        have h2 := hHgrade e _ hm.2.1
        have he' : e - 1 = e - 2 + 1 := by ring
        rw [he'] at h2
        exact h2
      · rw [zero_smul, map_zero]
        exact (gradeA (e - 2 + 1)).zero_mem
    · intro s t hst m hm
      have hm := (hmemL s m).1 hm
      exact (hmemL t m).2 ⟨hA.level_mono s t hst hm.1, hA.level_mono s t hst hm.2.1,
        hA.level_mono s t hst hm.2.2⟩
    · intro i s m hm
      have hm := (hmemL s m).1 hm
      rw [hX]
      refine (hmemL (s - g i) _).2 ?_
      have h1 := hA.X_smul_mem_level (u i) s _ hm.1
      have h2 := hA.X_smul_mem_level (Function.update u i₀ b i) s _ hm.2.1
      have h3 := hA.X_smul_mem_level (u i) s _ hm.2.2
      rw [hg] at h1 h3
      rw [hgu] at h2
      refine ⟨h1, h2, (levelA (s - g i)).sub_mem h3 ?_⟩
      split_ifs with hi
      · subst hi
        rw [one_smul]
        exact hHlevel s _ hm.2.1
      · rw [zero_smul, map_zero]
        exact (levelA (s - g i)).zero_mem
    · obtain ⟨s₀, hs₀⟩ := hA.exists_level_eq_top
      refine ⟨s₀, fun s hs => ?_⟩
      rw [eq_top_iff]
      intro m _
      refine (hmemL s m).2 ?_
      rw [hs₀ s hs]
      exact ⟨Submodule.mem_top, Submodule.mem_top, Submodule.mem_top⟩
    · have h1 := hA.level_le_iSup_inf_grade s
      exact prod_le_iSup_inf_prod (Equiv.refl ℤ) h1 (prod_le_iSup_inf_prod (Equiv.refl ℤ) h1
        (h1.trans ((Equiv.addRight (1 : ℤ)).iSup_comp
          (g := fun e => (levelA s).toAddSubgroup ⊓ gradeA e)).ge)) hm
    · intro s m hm
      have hm := (hmemL s m).1 hm
      exact (hmemL s _).2 ⟨hA.d_mem_level s _ hm.1, hA.d_mem_level s _ hm.2.1,
        (levelA s).sub_mem ((levelA s).sub_mem hm.1 hm.2.1) (hA.d_mem_level s _ hm.2.2)⟩
    · intro e m hm
      have hm := (hmemG e m).1 hm
      refine (hmemG (e - 1) _).2 ⟨hA.d_mem_grade e _ hm.1, hA.d_mem_grade e _ hm.2.1, ?_⟩
      have h1 := hA.d_mem_grade _ _ hm.2.2
      have he : e + 1 - 1 = e - 1 + 1 := by ring
      rw [he] at h1
      have h2 : m.1 - m.2.1 ∈ gradeA (e - 1 + 1) := by
        rw [sub_add_cancel]
        exact (gradeA e).sub_mem hm.1 hm.2.1
      exact (gradeA (e - 1 + 1)).sub_mem h2 h1
    · refine LinearMap.ext fun m => Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact hdd m.1
      · exact hdd m.2.1
      · change dA m.1 - dA m.2.1 - dA (m.1 - m.2.1 - dA m.2.2) = 0
        rw [map_sub, map_sub, hdd]
        abel
  refine ⟨PathObject u i₀ b H, inferInstance, inferInstance, gradeP, levelP,
    PathObject.d u i₀ b H dA hH, hP, ⟨PathObject.fst u i₀ b H, ?_⟩,
    ⟨PathObject.snd u i₀ b H, ?_⟩⟩
  · refine ⟨fun e m hm => ((hmemG e m).1 hm).1, fun s m hm => ((hmemL s m).1 hm).1,
      fun m => rfl, fun s => ⟨?_, ?_⟩⟩
    · rintro m hm hdm ⟨a, ha, hda⟩
      have hm := (hmemL s m).1 hm
      have h3 : m.1 - m.2.1 - dA m.2.2 = 0 := congrArg (fun q : A × A × A => q.2.2) hdm
      have hda' : dA a = m.1 := hda
      refine ⟨((a, a - m.2.2, 0) : A × A × A), (hmemL s _).2 ⟨ha, (levelA s).sub_mem ha hm.2.2,
        (levelA s).zero_mem⟩, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · exact hda'
      · change dA (a - m.2.2) = m.2.1
        rw [map_sub, hda']
        rw [sub_eq_zero] at h3
        rw [← h3]
        abel
      · change a - (a - m.2.2) - dA 0 = m.2.2
        rw [map_zero]
        abel
    · intro a ha hda
      refine ⟨((a, a, 0) : A × A × A), (hmemL s _).2 ⟨ha, ha, (levelA s).zero_mem⟩,
        Prod.ext ?_ (Prod.ext ?_ ?_), 0, (levelA s).zero_mem, ?_⟩
      · exact hda
      · exact hda
      · change a - a - dA 0 = 0
        rw [map_zero]
        abel
      · change dA 0 = a - a
        rw [map_zero, sub_self]
  · refine ⟨fun e m hm => ((hmemG e m).1 hm).2.1, fun s m hm => ((hmemL s m).1 hm).2.1,
      fun m => rfl, fun s => ⟨?_, ?_⟩⟩
    · rintro m hm hdm ⟨a, ha, hda⟩
      have hm := (hmemL s m).1 hm
      have h3 : m.1 - m.2.1 - dA m.2.2 = 0 := congrArg (fun q : A × A × A => q.2.2) hdm
      have hda' : dA a = m.2.1 := hda
      refine ⟨((a + m.2.2, a, 0) : A × A × A), (hmemL s _).2 ⟨(levelA s).add_mem ha hm.2.2, ha,
        (levelA s).zero_mem⟩, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · change dA (a + m.2.2) = m.1
        rw [map_add, hda']
        rw [sub_eq_zero] at h3
        rw [← h3]
        abel
      · exact hda'
      · change a + m.2.2 - a - dA 0 = m.2.2
        rw [map_zero]
        abel
    · intro a ha hda
      refine ⟨((a, a, 0) : A × A × A), (hmemL s _).2 ⟨ha, ha, (levelA s).zero_mem⟩,
        Prod.ext ?_ (Prod.ext ?_ ?_), 0, (levelA s).zero_mem, ?_⟩
      · exact hda
      · exact hda
      · change a - a - dA 0 = 0
        rw [map_zero]
        abel
      · change dA 0 = a - a
        rw [map_zero, sub_self]

end Roof

end Grid
