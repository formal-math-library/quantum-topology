/-
The polynomial representation of the Khovanov–Lauda–Rouquier algebras of a factorised matrix `Q`.
-/
import Canon.KLR.OrientedDatum
import Canon.Lemmas.KLR.PolynomialRep
import Mathlib.Algebra.Ring.GeomSum

/-!
# Polynomial representations from factors of `Q`

Let `F c d` be polynomials in two variables with `Q c d (u, v) = F d c (u, v) * F c d (v, u)` for
`c ≠ d`.  Then `R(ν)` acts on the sum over the sequences of the polynomial rings in `|ν|` variables:
a crossing of different colours `c`, `d` multiplies by `F c d` after exchanging the variables, a
crossing of equal colours is the divided difference.  The matrix of a quiver factors in this way,
with `F c d = (u - v) ^ (number of arrows from c to d)`.

## Main definitions and results

* `KLRAlgebra.IsFactorisation`: the condition on `F`.
* `KLRAlgebra.factorRep`: the representation, with its values on the generators.
* `KLRAlgebra.isFactorisation_orientedDatum`: the factors of the matrix of a quiver.
-/

universe u v w

open MvPolynomial

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

/-- The divided difference of a polynomial in two variables, multiplied by the difference of the
variables. -/
theorem sub_mul_divDiff {B : Type*} [CommRing B] [Algebra k B] (p : MvPolynomial (Fin 2) k)
    (x y z : B) :
    (x - z) * divDiff p 1 x y z = aeval ![x, y] p - aeval ![z, y] p := by
  simp only [aeval_def, eval₂_eq', Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [divDiff, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_smul_comm, Algebra.smul_def, ← mul_sub]
  congr 1
  rw [← sub_mul, ← geom_sum₂_mul x z (m 0), ← Finset.sum_mul]
  simp only [one_mul]
  ring

/-- The value of a polynomial in two variables in a commutative algebra. -/
theorem evalTwo_one_eq_aeval {B : Type*} [CommRing B] [Algebra k B] (p : MvPolynomial (Fin 2) k)
    (x y : B) : evalTwo p 1 x y = aeval ![x, y] p := by
  simp only [evalTwo, aeval_def, eval₂_eq', Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, Algebra.smul_def]

/-- The polynomials `F` factor the entries of `Q` off the diagonal. -/
def IsFactorisation (Q F : I → I → MvPolynomial (Fin 2) k) : Prop :=
  ∀ c d, c ≠ d → Q c d = F d c * rename (Equiv.swap 0 1) (F c d)

section Colour

variable (F : I → I → MvPolynomial (Fin 2) k) {σ : Type*}

/-- The factor of a crossing of strands of different colours at the variables `x`, `y`. -/
noncomputable def crossFactor (c d : I) (x y : MvPolynomial σ k) : MvPolynomial σ k :=
  aeval ![x, y] (F c d)

/-- Renaming the variables carries a factor to the factor of the renamed variables. -/
theorem rename_crossFactor (e : σ → σ) (c d : I) (x y : MvPolynomial σ k) :
    rename e (crossFactor F c d x y) = crossFactor F c d (rename e x) (rename e y) := by
  rw [crossFactor, ← AlgHom.comp_apply, comp_aeval, crossFactor]
  congr 2
  funext i
  fin_cases i <;> rfl

variable [DecidableEq σ]

open Classical in
/-- The operator of a crossing of neighbouring strands of colours `c`, `d`. -/
noncomputable def factorOp (c d : I) (p q : σ) : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  if c = d then Soergel.demazure p q
  else (LinearMap.mulLeft k (crossFactor F c d (X p) (X q))).comp
    (rename (Equiv.swap p q)).toLinearMap

/-- A crossing of equal colours is the divided difference. -/
theorem factorOp_self (c : I) (p q : σ) (g : MvPolynomial σ k) :
    factorOp F c c p q g = Soergel.demazure p q g := by
  unfold factorOp
  rw [if_pos rfl]

/-- A crossing of different colours exchanges the variables and multiplies by the factor. -/
theorem factorOp_of_ne {c d : I} (h : c ≠ d) (p q : σ) (g : MvPolynomial σ k) :
    factorOp F c d p q g = crossFactor F c d (X p) (X q) * rename (Equiv.swap p q) g := by
  unfold factorOp
  rw [if_neg h]
  rfl

variable {F} {Q : I → I → MvPolynomial (Fin 2) k}

omit [DecidableEq σ] in
/-- The entries of `Q` at two variables are products of factors. -/
theorem IsFactorisation.aeval_eq (hF : IsFactorisation Q F) {c d : I} (h : c ≠ d)
    (x y : MvPolynomial σ k) :
    aeval ![x, y] (Q c d) = crossFactor F d c x y * crossFactor F c d y x := by
  rw [hF c d h, map_mul, aeval_rename, crossFactor, crossFactor]
  congr 3
  funext i
  fin_cases i <;> rfl

/-- A double crossing of different colours multiplies by the entry of `Q`. -/
theorem factorOp_factorOp_of_ne (hF : IsFactorisation Q F) {c d : I}
    (h : c ≠ d) (p q : σ) (g : MvPolynomial σ k) :
    factorOp F d c p q (factorOp F c d p q g) = aeval ![X p, X q] (Q c d) * g := by
  rw [factorOp_of_ne F h, factorOp_of_ne F h.symm, map_mul, rename_crossFactor, rename_X,
    rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, Soergel.rename_swap_rename_swap,
    ← mul_assoc, hF.aeval_eq h]

variable (F)

/-- A double crossing of equal colours vanishes. -/
theorem factorOp_factorOp_self (c : I) {p q : σ} (hpq : p ≠ q) (g : MvPolynomial σ k) :
    factorOp F c c p q (factorOp F c c p q g) = 0 := by
  rw [factorOp_self, factorOp_self, Soergel.demazure_demazure hpq]

/-- Crossings of disjoint pairs of strands commute. -/
theorem factorOp_comm_of_disjoint (c d c' d' : I) {p q r s : σ} (hpq : p ≠ q) (hrs : r ≠ s)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (g : MvPolynomial σ k) :
    factorOp F c d p q (factorOp F c' d' r s g) = factorOp F c' d' r s (factorOp F c d p q g) := by
  have inv1 : rename (Equiv.swap p q) (crossFactor F c' d' (X r) (X s) : MvPolynomial σ k) =
      crossFactor F c' d' (X r) (X s) := by
    rw [rename_crossFactor, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm,
      Equiv.swap_apply_of_ne_of_ne hps.symm hqs.symm]
  have inv2 : rename (Equiv.swap r s) (crossFactor F c d (X p) (X q) : MvPolynomial σ k) =
      crossFactor F c d (X p) (X q) := by
    rw [rename_crossFactor, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hpr hps,
      Equiv.swap_apply_of_ne_of_ne hqr hqs]
  by_cases h : c = d
  · subst h
    by_cases h' : c' = d'
    · subst h'
      simp only [factorOp_self]
      exact Soergel.demazure_comm_of_disjoint hpq hrs hpr hps hqr hqs g
    · simp only [factorOp_self, factorOp_of_ne F h']
      rw [Soergel.demazure_invariant_mul hpq inv1,
        Soergel.rename_swap_demazure_of_disjoint hpq hpr.symm hqr.symm hps.symm hqs.symm]
  · by_cases h' : c' = d'
    · subst h'
      simp only [factorOp_self, factorOp_of_ne F h]
      rw [Soergel.demazure_invariant_mul hrs inv2,
        Soergel.rename_swap_demazure_of_disjoint hrs hpr hps hqr hqs]
    · simp only [factorOp_of_ne F h, factorOp_of_ne F h', map_mul, inv1, inv2]
      rw [Soergel.rename_swap_comm_of_disjoint hpr hps hqr hqs]
      ring

/-- A crossing commutes with the variable of a third strand. -/
theorem factorOp_X_mul_of_ne (c d : I) {p q r : σ} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (g : MvPolynomial σ k) : factorOp F c d p q (X r * g) = X r * factorOp F c d p q g := by
  have inv : rename (Equiv.swap p q) (X r : MvPolynomial σ k) = X r := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hrp hrq]
  by_cases h : c = d
  · subst h
    simp only [factorOp_self]
    exact Soergel.demazure_invariant_mul hpq inv g
  · simp only [factorOp_of_ne F h, map_mul, inv]
    ring

/-- A crossing of different colours carries the left variable to the right one. -/
theorem factorOp_X_left_mul_of_ne {c d : I} (h : c ≠ d) (p q : σ) (g : MvPolynomial σ k) :
    factorOp F c d p q (X p * g) = X q * factorOp F c d p q g := by
  simp only [factorOp_of_ne F h, map_mul, rename_X, Equiv.swap_apply_left]
  ring

/-- A crossing of different colours carries the right variable to the left one. -/
theorem factorOp_X_right_mul_of_ne {c d : I} (h : c ≠ d) (p q : σ) (g : MvPolynomial σ k) :
    factorOp F c d p q (X q * g) = X p * factorOp F c d p q g := by
  simp only [factorOp_of_ne F h, map_mul, rename_X, Equiv.swap_apply_right]
  ring

/-- The nilHecke relation for the left variable. -/
theorem factorOp_X_left_mul_self (c : I) {p q : σ} (hpq : p ≠ q) (g : MvPolynomial σ k) :
    factorOp F c c p q (X p * g) = X q * factorOp F c c p q g + g := by
  simp only [factorOp_self]
  rw [Soergel.demazure_mul hpq, Soergel.demazure_X_left hpq, rename_X, Equiv.swap_apply_left]
  ring

/-- The nilHecke relation for the right variable. -/
theorem factorOp_X_right_mul_self (c : I) {p q : σ} (hpq : p ≠ q) (g : MvPolynomial σ k) :
    factorOp F c c p q (X q * g) + g = X p * factorOp F c c p q g := by
  simp only [factorOp_self]
  rw [Soergel.demazure_mul hpq, Soergel.demazure_X_right hpq, rename_X, Equiv.swap_apply_right]
  ring

/-- The braid relation for strands coloured `c c d` with `c ≠ d`. -/
theorem factorOp_braid_left {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {c d : I}
    (h : c ≠ d) (g : MvPolynomial σ k) :
    factorOp F c d x y (factorOp F c d y z (factorOp F c c x y g)) =
      factorOp F c c y z (factorOp F c d x y (factorOp F c d y z g)) := by
  have s1y : rename (Equiv.swap x y) (X y : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_right]
  have s1z : rename (Equiv.swap x y) (X z : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
  have s2x : rename (Equiv.swap y z) (X x : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxy hxz]
  have s2y : rename (Equiv.swap y z) (X y : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_left]
  have s2z : rename (Equiv.swap y z) (X z : MvPolynomial σ k) = X y := by
    rw [rename_X, Equiv.swap_apply_right]
  have inv : rename (Equiv.swap y z)
      (crossFactor F c d (X x) (X y) * crossFactor F c d (X x) (X z) : MvPolynomial σ k) =
      crossFactor F c d (X x) (X y) * crossFactor F c d (X x) (X z) := by
    rw [map_mul, rename_crossFactor, rename_crossFactor, s2x, s2y, s2z, mul_comm]
  simp only [factorOp_self, factorOp_of_ne F h, map_mul, rename_crossFactor, s1y, s1z]
  rw [← mul_assoc, ← mul_assoc, Soergel.demazure_invariant_mul hyz inv,
    Soergel.rename_equiv_demazure (Equiv.swap y z) hxy, Equiv.swap_apply_of_ne_of_ne hxy hxz,
    Equiv.swap_apply_left, Soergel.rename_equiv_demazure (Equiv.swap x y) hxz,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]

/-- The braid relation for strands coloured `c d d` with `c ≠ d`. -/
theorem factorOp_braid_right {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {c d : I}
    (h : c ≠ d) (g : MvPolynomial σ k) :
    factorOp F d d x y (factorOp F c d y z (factorOp F c d x y g)) =
      factorOp F c d y z (factorOp F c d x y (factorOp F d d y z g)) := by
  have s1x : rename (Equiv.swap x y) (X x : MvPolynomial σ k) = X y := by
    rw [rename_X, Equiv.swap_apply_left]
  have s1y : rename (Equiv.swap x y) (X y : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_right]
  have s1z : rename (Equiv.swap x y) (X z : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
  have s2x : rename (Equiv.swap y z) (X x : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxy hxz]
  have s2y : rename (Equiv.swap y z) (X y : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_left]
  have inv : rename (Equiv.swap x y)
      (crossFactor F c d (X y) (X z) * crossFactor F c d (X x) (X z) : MvPolynomial σ k) =
      crossFactor F c d (X y) (X z) * crossFactor F c d (X x) (X z) := by
    rw [map_mul, rename_crossFactor, rename_crossFactor, s1x, s1y, s1z, mul_comm]
  simp only [factorOp_self, factorOp_of_ne F h, map_mul, rename_crossFactor, s2x, s2y]
  rw [← mul_assoc, ← mul_assoc, Soergel.demazure_invariant_mul hxy inv,
    Soergel.rename_equiv_demazure (Equiv.swap x y) hyz, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
    Soergel.rename_equiv_demazure (Equiv.swap y z) hxz, Equiv.swap_apply_of_ne_of_ne hxy hxz,
    Equiv.swap_apply_right]

/-- The braid relation for strands coloured `p q r`, unless `p = r ≠ q`. -/
theorem factorOp_braid {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {p q r : I}
    (h : ¬ (p = r ∧ p ≠ q)) (g : MvPolynomial σ k) :
    factorOp F q r x y (factorOp F p r y z (factorOp F p q x y g)) =
      factorOp F p q y z (factorOp F p r x y (factorOp F q r y z g)) := by
  by_cases hpq : p = q
  · subst hpq
    by_cases hpr : p = r
    · subst hpr
      simp only [factorOp_self]
      exact Soergel.demazure_braid hxy hxz hyz g
    · exact factorOp_braid_left F hxy hxz hyz hpr g
  · by_cases hqr : q = r
    · subst hqr
      exact factorOp_braid_right F hxy hxz hyz hpq g
    · have hpr : p ≠ r := fun h' => h ⟨h', hpq⟩
      have s1x : rename (Equiv.swap x y) (X x : MvPolynomial σ k) = X y := by
        rw [rename_X, Equiv.swap_apply_left]
      have s1y : rename (Equiv.swap x y) (X y : MvPolynomial σ k) = X x := by
        rw [rename_X, Equiv.swap_apply_right]
      have s1z : rename (Equiv.swap x y) (X z : MvPolynomial σ k) = X z := by
        rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
      have s2x : rename (Equiv.swap y z) (X x : MvPolynomial σ k) = X x := by
        rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxy hxz]
      have s2y : rename (Equiv.swap y z) (X y : MvPolynomial σ k) = X z := by
        rw [rename_X, Equiv.swap_apply_left]
      have s2z : rename (Equiv.swap y z) (X z : MvPolynomial σ k) = X y := by
        rw [rename_X, Equiv.swap_apply_right]
      simp only [factorOp_of_ne F hpq, factorOp_of_ne F hqr, factorOp_of_ne F hpr, map_mul,
        rename_crossFactor, s1x, s1y, s1z, s2x, s2y, s2z]
      rw [Soergel.rename_swap_braid hxz hyz, Soergel.rename_swap_braid' hxy hxz]
      ring

variable {F}

/-- The braid relation for strands coloured `p q p` with `p ≠ q`, with its correction. -/
theorem factorOp_braid_of_eq (hF : IsFactorisation Q F) {x y z : σ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {p q : I} (hpq : p ≠ q) (g : MvPolynomial σ k) :
    factorOp F q p x y (factorOp F p p y z (factorOp F p q x y g)) =
      factorOp F p q y z (factorOp F p p x y (factorOp F q p y z g)) +
        divDiff (Q p q) 1 (X x) (X y) (X z) * g := by
  have s1x : rename (Equiv.swap x y) (X x : MvPolynomial σ k) = X y := by
    rw [rename_X, Equiv.swap_apply_left]
  have s1y : rename (Equiv.swap x y) (X y : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_right]
  have s2y : rename (Equiv.swap y z) (X y : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_left]
  have s2z : rename (Equiv.swap y z) (X z : MvPolynomial σ k) = X y := by
    rw [rename_X, Equiv.swap_apply_right]
  simp only [factorOp_self, factorOp_of_ne F hpq, factorOp_of_ne F hpq.symm]
  rw [Soergel.rename_equiv_demazure (Equiv.swap x y) hyz, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
    Soergel.rename_equiv_demazure (Equiv.swap y z) hxy, Equiv.swap_apply_of_ne_of_ne hxy hxz,
    Equiv.swap_apply_left]
  simp only [map_mul, rename_crossFactor, s1x, s1y, s2y, s2z, Soergel.rename_swap_rename_swap]
  have h1 : ∀ u v : MvPolynomial σ k, (X x - X z) * Soergel.demazure x z (u * v) =
      u * v - rename (Equiv.swap x z) u * rename (Equiv.swap x z) v := fun u v => by
    rw [Soergel.demazure_spec, map_mul]
  refine (Soergel.isRegular_X_sub_X hxz).left ?_
  change (X x - X z) * _ = (X x - X z) * _
  rw [mul_add, mul_left_comm, h1, mul_left_comm, h1, ← mul_assoc (X x - X z), sub_mul_divDiff,
    hF.aeval_eq hpq, hF.aeval_eq hpq, rename_crossFactor, rename_crossFactor, rename_X, rename_X,
    rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hxy.symm hyz]
  ring

end Colour

section Rep

variable (F : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

/-- The operator of the crossing of the strands `a`, `a + 1` of the sequence `i`. -/
noncomputable def factorCrossOp (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    MvPolynomial (Fin (Multiset.card ν)) k →ₗ[k] MvPolynomial (Fin (Multiset.card ν)) k :=
  factorOp F (i (lo a)) (i (hi a)) (lo a) (hi a)

/-- The operator of the crossings of the strands `a`, `a + 1` on families of polynomials. -/
noncomputable def polFactorCross (a : Fin (Multiset.card ν - 1)) :
    Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :=
  LinearMap.pi fun j => (factorCrossOp F a (j.swap a)).comp (LinearMap.proj (j.swap a))

/-- The entries of the image under a crossing. -/
theorem polFactorCross_apply (a : Fin (Multiset.card ν - 1))
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν) :
    polFactorCross F a f j = factorCrossOp F a (j.swap a) (f (j.swap a)) := rfl

open Classical in
/-- A crossing carries the summand of `i` to that of `s_a i`. -/
theorem polFactorCross_single (a : Fin (Multiset.card ν - 1)) (i : Seq ν)
    (g : MvPolynomial (Fin (Multiset.card ν)) k) :
    polFactorCross F a (Pi.single i g) = Pi.single (i.swap a) (factorCrossOp F a i g) := by
  funext j
  rw [polFactorCross_apply]
  by_cases h : j = i.swap a
  · subst h
    rw [Seq.swap_swap, Pi.single_eq_same, Pi.single_eq_same]
  · have h' : j.swap a ≠ i := fun h' => h (by rw [← h', Seq.swap_swap])
    rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h, map_zero]

/-- The multiplications by polynomials on families of polynomials. -/
noncomputable def polMul : MvPolynomial (Fin (Multiset.card ν)) k →ₐ[k]
    Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :=
  Algebra.lsmul k k _

/-- The multiplication by a variable is the operator of a dot. -/
theorem polMul_X (a : Fin (Multiset.card ν)) : polMul (ν := ν) (X a : MvPolynomial _ k) =
    polDot a := rfl

open Classical in
/-- A value of a polynomial at the operators of dots, cut by an idempotent. -/
theorem polIdem_mul_polMul (i : Seq ν) (p : MvPolynomial (Fin (Multiset.card ν)) k)
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :
    (polIdem i * polMul p : Module.End k _) f = Pi.single i (p * f i) := rfl

variable {F} {Q : I → I → MvPolynomial (Fin 2) k}

/-- The operators of the crossings of three neighbouring strands in the braid relation. -/
theorem factorCrossOp_braid_aux {a b : Fin (Multiset.card ν - 1)} (hab : b.1 = a.1 + 1)
    (i : Seq ν) :
    factorCrossOp F b (i.swap a) = factorOp F (i (lo a)) (i (hi b)) (hi a) (hi b) ∧
    factorCrossOp F a ((i.swap a).swap b) = factorOp F (i (hi a)) (i (hi b)) (lo a) (hi a) ∧
    factorCrossOp F b i = factorOp F (i (hi a)) (i (hi b)) (hi a) (hi b) ∧
    factorCrossOp F a (i.swap b) = factorOp F (i (lo a)) (i (hi b)) (lo a) (hi a) ∧
    factorCrossOp F b ((i.swap b).swap a) =
      factorOp F (i (lo a)) (i (hi a)) (hi a) (hi b) := by
  have hb : lo b = hi a := Fin.ext (by simp [hab])
  have h12 : lo a ≠ hi a := lo_ne_hi a
  have h13 : lo a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [lo_val, hi_val] at this
    omega
  have h23 : hi a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [hi_val] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [factorCrossOp, hb, Equiv.swap_apply_of_ne_of_ne, h12, h13, h13.symm, h23.symm]

/-- The operators satisfy the defining relations of `R(ν)`. -/
theorem factorRep_rel (hF : IsFactorisation Q F) ⦃p q : FreeAlgebra k (Gen ν)⦄
    (h : Rel Q ν p q) :
    FreeAlgebra.lift k (genMap (polIdem (k := k)) polDot (polFactorCross F)) p =
      FreeAlgebra.lift k (genMap (polIdem (k := k)) polDot (polFactorCross F)) q := by
  classical
  have ne : ∀ {x y : Fin (Multiset.card ν)}, x.1 ≠ y.1 → x ≠ y :=
    fun h e => h (congrArg Fin.val e)
  have := genMap_rel Q (polIdem (k := k) (ν := ν)) polDot (polFactorCross F) 1
    polIdem_mul_self (fun _ _ h' => polIdem_mul_of_ne h') sum_polIdem polDot_mul_polIdem
    (fun a i => ?_) (fun a b i => by rw [polDot_comm])
    (fun a i h' => ?_) (fun a i h' => ?_) (fun a b i h' => ?_) (fun a b i h1 h2 => ?_)
    (fun a i h' => ?_) (fun a i h' => ?_) (fun a i h' => ?_) (fun a i h' => ?_)
    (fun a b i hab h' => ?_) (fun a b i hab h1 h2 => ?_) h
  · simpa using this
  · refine LinearMap.ext fun f => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, polIdem_apply, polIdem_apply,
      polFactorCross_single, polFactorCross_apply, Seq.swap_swap]
  · rw [← zero_mul (polIdem i)]
    refine mul_polIdem_ext fun g => ?_
    rw [Module.End.mul_apply, polFactorCross_single, polFactorCross_single, Seq.swap_swap,
      Seq.swap_eq_self h', LinearMap.zero_apply, factorCrossOp, h',
      factorOp_factorOp_self F _ (lo_ne_hi a), Pi.single_zero]
  · rw [evalTwo_eq_mul, ← map_one (polMul (k := k) (ν := ν)), ← polMul_X, ← polMul_X,
      ← map_evalTwo, evalTwo_one_eq_aeval]
    refine LinearMap.ext fun f => ?_
    rw [polIdem_mul_polMul, Module.End.mul_apply, Module.End.mul_apply, polIdem_apply,
      polFactorCross_single, polFactorCross_single, Seq.swap_swap, factorCrossOp, factorCrossOp,
      Seq.swap_apply_lo, Seq.swap_apply_hi, factorOp_factorOp_of_ne hF h']
  · have h1 : lo a ≠ lo b := ne (by simp only [lo_val]; omega)
    have h2 : lo a ≠ hi b := ne (by simp only [lo_val, hi_val]; omega)
    have h3 : hi a ≠ lo b := ne (by simp only [lo_val, hi_val]; omega)
    have h4 : hi a ≠ hi b := ne (by simp only [hi_val]; omega)
    refine mul_polIdem_ext fun g => ?_
    have e1 : factorCrossOp F a (i.swap b) = factorCrossOp F a i := by
      unfold factorCrossOp
      rw [Seq.swap_apply_of_ne i h1 h2, Seq.swap_apply_of_ne i h3 h4]
    have e2 : factorCrossOp F b (i.swap a) = factorCrossOp F b i := by
      unfold factorCrossOp
      rw [Seq.swap_apply_of_ne i h1.symm h3.symm, Seq.swap_apply_of_ne i h2.symm h4.symm]
    rw [Module.End.mul_apply, Module.End.mul_apply, polFactorCross_single, polFactorCross_single,
      polFactorCross_single, polFactorCross_single, Seq.swap_swap_far h' i, e1, e2]
    unfold factorCrossOp
    rw [factorOp_comm_of_disjoint F _ _ _ _ (lo_ne_hi a) (lo_ne_hi b) h1 h2 h3 h4]
  · refine mul_polIdem_ext fun g => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, polDot_single, polFactorCross_single,
      polFactorCross_single, polDot_single, factorCrossOp,
      factorOp_X_mul_of_ne F _ _ (lo_ne_hi a) h1 h2]
  · refine mul_polIdem_ext fun g => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, polDot_single, polFactorCross_single,
      polFactorCross_single, polDot_single, factorCrossOp, factorOp_X_left_mul_of_ne F h']
  · refine mul_polIdem_ext fun g => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, polDot_single, polFactorCross_single,
      polFactorCross_single, polDot_single, factorCrossOp, factorOp_X_right_mul_of_ne F h']
  · have e : polDot (hi a) * polFactorCross F a * polIdem i + polIdem i =
        (polDot (hi a) * polFactorCross F a + 1) * polIdem i := by rw [add_mul, one_mul]
    rw [e]
    refine mul_polIdem_ext fun g => ?_
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.one_apply,
      polDot_single, polFactorCross_single, polFactorCross_single, polDot_single,
      Seq.swap_eq_self h', ← Pi.single_add, factorCrossOp, h',
      factorOp_X_left_mul_self F _ (lo_ne_hi a)]
  · have e : polFactorCross F a * polDot (hi a) * polIdem i + polIdem i =
        (polFactorCross F a * polDot (hi a) + 1) * polIdem i := by rw [add_mul, one_mul]
    rw [e]
    refine mul_polIdem_ext fun g => ?_
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.one_apply,
      polDot_single, polFactorCross_single, polFactorCross_single, polDot_single,
      Seq.swap_eq_self h', ← Pi.single_add, factorCrossOp, h',
      factorOp_X_right_mul_self F _ (lo_ne_hi a)]
  · have h13 : lo a ≠ hi b := ne (by simp only [lo_val, hi_val]; omega)
    have h23 : hi a ≠ hi b := ne (by simp only [hi_val]; omega)
    obtain ⟨e1, e2, e3, e4, e5⟩ := factorCrossOp_braid_aux (F := F) hab i
    refine mul_polIdem_ext fun g => ?_
    simp only [Module.End.mul_apply, polFactorCross_single]
    rw [Seq.swap_braid hab i, e1, e2, e3, e4, e5, factorCrossOp,
      factorOp_braid F (lo_ne_hi a) h13 h23 h']
  · have h13 : lo a ≠ hi b := ne (by simp only [lo_val, hi_val]; omega)
    have h23 : hi a ≠ hi b := ne (by simp only [hi_val]; omega)
    obtain ⟨e1, e2, e3, e4, e5⟩ := factorCrossOp_braid_aux (F := F) hab i
    rw [divDiff_eq_mul, ← map_one (polMul (k := k) (ν := ν)), ← polMul_X, ← polMul_X, ← polMul_X,
      ← map_divDiff]
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.add_apply, polIdem_mul_polMul]
    simp only [Module.End.mul_apply, polIdem_apply, polFactorCross_single]
    rw [← Seq.swap_braid hab i,
      Seq.swap_swap_swap_eq_self hab h1, e1, e2, e3, e4, e5, factorCrossOp, ← h1,
      factorOp_braid_of_eq hF (lo_ne_hi a) h13 h23 h2, Pi.single_add]

/-- The polynomial representation of `R(ν)` attached to a factorisation of `Q`. -/
noncomputable def factorRep (hF : IsFactorisation Q F) :
    KLRAlgebra Q ν →ₐ[k] Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :=
  lift Q _ (factorRep_rel hF)

variable (hF : IsFactorisation Q F)

open Classical in
/-- The idempotent `1_i` projects to the summand of `i`. -/
theorem factorRep_idem_apply (i : Seq ν) (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :
    factorRep hF (idem Q i) f = Pi.single i (f i) := by
  simp [factorRep, genMap, polIdem_apply]

open Classical in
/-- The dot `x_{a,i}` multiplies the summand of `i` by the variable of the place `a`. -/
theorem factorRep_dot_apply (a : Fin (Multiset.card ν)) (i : Seq ν)
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :
    factorRep hF (dot Q a i) f = Pi.single i (X a * f i) := by
  simp [factorRep, genMap, polIdem_apply, polDot_single]

open Classical in
/-- The crossing `τ_{a,i}` carries the summand of `i` to that of `s_a i`. -/
theorem factorRep_cross_apply (a : Fin (Multiset.card ν - 1)) (i : Seq ν)
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :
    factorRep hF (cross Q a i) f = Pi.single (i.swap a) (factorCrossOp F a i (f i)) := by
  simp [factorRep, genMap, polIdem_apply, polFactorCross_single]

end Rep

/-- The factors of the matrix of a quiver: `(u - v)` to the number of arrows. -/
noncomputable def arrowFactor (Γ : Quiver.{w} I) (c d : I) : MvPolynomial (Fin 2) k :=
  (X 0 - X 1) ^ Nat.card (Γ.Hom c d)

/-- The matrix of a quiver is factorised by the powers of `u - v` to the numbers of arrows. -/
theorem isFactorisation_orientedDatum (Γ : Quiver.{w} I) :
    IsFactorisation (orientedDatum (k := k) Γ) (arrowFactor Γ) := by
  intro c d h
  rw [orientedDatum, if_neg h, arrowFactor, arrowFactor, map_pow, map_sub, rename_X, rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right, ← neg_sub (X 0) (X 1 : MvPolynomial (Fin 2) k),
    neg_pow (X 0 - X 1 : MvPolynomial (Fin 2) k), pow_add]
  ring

end KLRAlgebra
