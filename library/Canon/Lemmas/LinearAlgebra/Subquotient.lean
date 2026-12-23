/-
Subquotients of a module: a submodule modulo the part of another submodule that lies in it.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Subquotients of a module

For two submodules `Z` and `B` of a module `M`, `Submodule.Subquotient Z B` is the quotient of
`Z` by the part of `B` lying in `Z`.  With `Z` the cocycles and `B` the coboundaries of a cochain
complex it is the cohomology; the point of the definition is that statements about
representatives, which are elements of `M`, translate at once into statements about classes.

## Main definitions

* `Submodule.Subquotient Z B`: the quotient of `Z` by `B ⊓ Z`.
* `Submodule.Subquotient.mk hx`: the class of an element `x` of `Z`.
* `Submodule.Subquotient.map f hZ hB`: the map induced by a linear map `f` that sends `Z` into
  `Z'` and `B ⊓ Z` into `B'`.
* `Submodule.Subquotient.ofRel r …`: the linear map induced by an additive and homogeneous
  relation `r` between the elements of two modules which relates every element of `Z` to some
  element of `Z'` and the elements of `B ⊓ Z` only to elements of `B'`.

## Main statements

* `Submodule.Subquotient.aeval_map_mk`: a polynomial in an induced endomorphism acts on classes
  through the same polynomial in the endomorphism; `Submodule.Subquotient.pow_sub_one_map_mk`:
  the special case of the powers of `f - 1`.
* `Submodule.Subquotient.ofRel_injective`, `Submodule.Subquotient.ofRel_surjective`: criteria on
  representatives for the map induced by a relation to be injective or surjective.
-/

namespace Submodule

variable {R : Type*} [Ring R] {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M'']

/-- The **subquotient** of a module given by two submodules `Z` and `B`: the quotient of `Z` by
the part of `B` that lies in `Z`. -/
abbrev Subquotient (Z B : Submodule R M) : Type _ :=
  ↥Z ⧸ B.submoduleOf Z

namespace Subquotient

variable {Z B : Submodule R M} {Z' B' : Submodule R M'} {Z'' B'' : Submodule R M''}

/-- The class in the subquotient of an element of `Z`. -/
def mk {x : M} (hx : x ∈ Z) : Subquotient Z B :=
  Submodule.Quotient.mk ⟨x, hx⟩

/-- Every element of the subquotient is the class of an element of `Z`. -/
theorem exists_mk (c : Subquotient Z B) : ∃ (x : M) (hx : x ∈ Z), mk hx = c := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨x, hx, rfl⟩

/-- The class of an element of `Z` vanishes exactly if the element lies in `B`. -/
theorem mk_eq_zero_iff {x : M} (hx : x ∈ Z) : (mk hx : Subquotient Z B) = 0 ↔ x ∈ B :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_add {x y : M} (hx : x ∈ Z) (hy : y ∈ Z) :
    (mk (Z.add_mem hx hy) : Subquotient Z B) = mk hx + mk hy :=
  rfl

theorem mk_sub {x y : M} (hx : x ∈ Z) (hy : y ∈ Z) :
    (mk (Z.sub_mem hx hy) : Subquotient Z B) = mk hx - mk hy :=
  rfl

theorem mk_smul (r : R) {x : M} (hx : x ∈ Z) :
    (mk (Z.smul_mem r hx) : Subquotient Z B) = r • mk hx :=
  rfl

/-- Equal elements of `Z` have the same class. -/
theorem mk_congr {x y : M} (hx : x ∈ Z) (h : x = y) :
    (mk hx : Subquotient Z B) = mk (h ▸ hx) := by
  subst h
  rfl

/-- Two elements of `Z` have the same class exactly if their difference lies in `B`. -/
theorem mk_eq_mk_iff {x y : M} (hx : x ∈ Z) (hy : y ∈ Z) :
    (mk hx : Subquotient Z B) = mk hy ↔ x - y ∈ B := by
  rw [← sub_eq_zero, ← mk_sub hx hy, mk_eq_zero_iff]

/-! ### Maps induced by linear maps -/

/-- The map of subquotients induced by a linear map `f` that sends `Z` into `Z'` and the part of
`B` lying in `Z` into `B'`. -/
def map (f : M →ₗ[R] M') (hZ : ∀ x ∈ Z, f x ∈ Z') (hB : ∀ x ∈ Z, x ∈ B → f x ∈ B') :
    Subquotient Z B →ₗ[R] Subquotient Z' B' :=
  Submodule.mapQ _ _ (f.restrict hZ) fun x hx => hB x.1 x.2 hx

@[simp]
theorem map_mk (f : M →ₗ[R] M') (hZ : ∀ x ∈ Z, f x ∈ Z') (hB : ∀ x ∈ Z, x ∈ B → f x ∈ B')
    {x : M} (hx : x ∈ Z) : map f hZ hB (mk hx : Subquotient Z B) = mk (hZ x hx) :=
  rfl

/-- A submodule stable under an endomorphism `f` is stable under the powers of `f - 1`. -/
theorem pow_sub_one_apply_mem (f : Module.End R M) (hZ : ∀ x ∈ Z, f x ∈ Z) (m : ℕ) {x : M}
    (hx : x ∈ Z) : ((f - 1) ^ m) x ∈ Z := by
  induction m generalizing x with
  | zero => exact hx
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih (Z.sub_mem (hZ x hx) hx)

/-- **Powers of `f - 1` on classes.**  Let the endomorphism `f` of `M` preserve `Z` and the part
of `B` lying in `Z`, and let `F` be the induced endomorphism of the subquotient.  Then
`(F - 1) ^ m` sends the class of `x` to the class of `(f - 1) ^ m x`. -/
theorem pow_sub_one_map_mk (f : Module.End R M) (hZ : ∀ x ∈ Z, f x ∈ Z)
    (hB : ∀ x ∈ Z, x ∈ B → f x ∈ B) (m : ℕ) {x : M} (hx : x ∈ Z) :
    (((map f hZ hB : Module.End R (Subquotient Z B)) - 1) ^ m) (mk hx) =
      mk (pow_sub_one_apply_mem f hZ m hx) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have h1 : (((map f hZ hB : Module.End R (Subquotient Z B)) - 1) ^ (m + 1)) (mk hx) =
        (((map f hZ hB : Module.End R (Subquotient Z B)) - 1) ^ m)
          (mk (Z.sub_mem (hZ x hx) hx)) := by
      rw [pow_succ, Module.End.mul_apply]
      rfl
    rw [h1, ih]
    refine mk_congr _ ?_
    rw [pow_succ, Module.End.mul_apply]
    rfl

end Subquotient

end Submodule

namespace Submodule.Subquotient

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {Z B : Submodule R M}

open Polynomial

/-- A submodule stable under an endomorphism is stable under every polynomial in it. -/
theorem aeval_apply_mem (f : Module.End R M) (hZ : ∀ x ∈ Z, f x ∈ Z) (a : R[X]) {x : M}
    (hx : x ∈ Z) : aeval f a x ∈ Z := by
  induction a using Polynomial.induction_on generalizing x with
  | C r =>
    rw [aeval_C, Module.algebraMap_end_apply]
    exact Z.smul_mem r hx
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact Z.add_mem (hp hx) (hq hx)
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    exact ih (hZ x hx)

/-- **Polynomials in an induced endomorphism.**  Let the endomorphism `f` of `M` preserve `Z` and
the part of `B` lying in `Z`.  A polynomial in the induced endomorphism of the subquotient sends
the class of `x` to the class of the same polynomial in `f` applied to `x`. -/
theorem aeval_map_mk (f : Module.End R M) (hZ : ∀ x ∈ Z, f x ∈ Z)
    (hB : ∀ x ∈ Z, x ∈ B → f x ∈ B) (a : R[X]) {x : M} (hx : x ∈ Z) :
    aeval (map f hZ hB : Module.End R (Subquotient Z B)) a (mk hx) =
      mk (aeval_apply_mem f hZ a hx) := by
  induction a using Polynomial.induction_on generalizing x with
  | C r =>
    simp only [aeval_C, Module.algebraMap_end_apply]
    exact (mk_smul r hx).symm
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply]
    rw [hp hx, hq hx]
    exact (mk_add _ _).symm
  | monomial n r ih =>
    have h1 : aeval (map f hZ hB : Module.End R (Subquotient Z B)) (C r * X ^ (n + 1)) (mk hx) =
        aeval (map f hZ hB : Module.End R (Subquotient Z B)) (C r * X ^ n) (mk (hZ x hx)) := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply, map_mk]
    have h2 : aeval f (C r * X ^ (n + 1)) x = aeval f (C r * X ^ n) (f x) := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    rw [h1, ih (hZ x hx), mk_eq_mk_iff, h2, sub_self]
    exact B.zero_mem

end Submodule.Subquotient

namespace Submodule.Subquotient

variable {R : Type*} [Ring R] {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {Z B : Submodule R M} {Z' B' : Submodule R M'}

/-! ### Maps induced by relations -/

section OfRel

variable (r : M → M' → Prop)
  (hadd : ∀ x x' y y', r x y → r x' y' → r (x + x') (y + y'))
  (hsmul : ∀ (c : R) x y, r x y → r (c • x) (c • y))
  (htot : ∀ x ∈ Z, ∃ y ∈ Z', r x y)
  (hwd : ∀ x y, x ∈ Z → x ∈ B → y ∈ Z' → r x y → y ∈ B')

include hadd hsmul hwd in
/-- Two elements of `Z'` related to one element of `Z` have the same class. -/
theorem mk_eq_mk_of_rel {x : M} {y y' : M'} (hy : y ∈ Z') (hy' : y' ∈ Z')
    (h : r x y) (h' : r x y') : (mk hy : Subquotient Z' B') = mk hy' := by
  rw [mk_eq_mk_iff]
  have h1 : r (x + (-1 : R) • x) (y + (-1 : R) • y') := hadd _ _ _ _ h (hsmul (-1) _ _ h')
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h1
  exact hwd 0 (y - y') Z.zero_mem B.zero_mem (Z'.sub_mem hy hy') h1

/-- The linear map of subquotients **induced by a relation** `r` between the elements of two
modules: the class of `x` goes to the class of any `y` in `Z'` with `r x y`.  The relation has to
be additive and homogeneous, to relate every element of `Z` to some element of `Z'`, and to
relate the elements of `B` lying in `Z` only to elements of `B'`. -/
noncomputable def ofRel : Subquotient Z B →ₗ[R] Subquotient Z' B' :=
  Submodule.liftQ _
    { toFun := fun x => mk (htot x.1 x.2).choose_spec.1
      map_add' := fun x x' => by
        have hx := (htot x.1 x.2).choose_spec
        have hx' := (htot x'.1 x'.2).choose_spec
        have hs := (htot (x + x').1 (x + x').2).choose_spec
        rw [← mk_add]
        exact mk_eq_mk_of_rel r hadd hsmul hwd hs.1 (Z'.add_mem hx.1 hx'.1) hs.2
          (hadd _ _ _ _ hx.2 hx'.2)
      map_smul' := fun c x => by
        have hx := (htot x.1 x.2).choose_spec
        have hs := (htot (c • x).1 (c • x).2).choose_spec
        rw [RingHom.id_apply, ← mk_smul]
        exact mk_eq_mk_of_rel r hadd hsmul hwd hs.1 (Z'.smul_mem c hx.1) hs.2
          (hsmul c _ _ hx.2) }
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      have hy := (htot x.1 x.2).choose_spec
      exact (mk_eq_zero_iff _).2 (hwd x.1 _ x.2 hx hy.1 hy.2))

/-- The map induced by a relation sends the class of `x` to the class of every element of `Z'`
related to `x`. -/
theorem ofRel_mk {x : M} {y : M'} (hx : x ∈ Z) (hy : y ∈ Z') (h : r x y) :
    ofRel r hadd hsmul htot hwd (mk hx : Subquotient Z B) = mk hy := by
  have hs := (htot x hx).choose_spec
  exact mk_eq_mk_of_rel r hadd hsmul hwd hs.1 hy hs.2 h

/-- The map induced by a relation is injective if an element of `Z` related to an element of
`B'` lies in `B`. -/
theorem ofRel_injective (hinj : ∀ x y, x ∈ Z → y ∈ Z' → r x y → y ∈ B' → x ∈ B) :
    Function.Injective (ofRel (B := B) r hadd hsmul htot hwd) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨x, hx, rfl⟩ := exists_mk c
  obtain ⟨y, hy, hxy⟩ := htot x hx
  rw [ofRel_mk r hadd hsmul htot hwd hx hy hxy, mk_eq_zero_iff] at hc
  exact (mk_eq_zero_iff hx).2 (hinj x y hx hy hxy hc)

/-- The map induced by a relation is surjective if every element of `Z'` is related to an
element of `Z`. -/
theorem ofRel_surjective (hsurj : ∀ y ∈ Z', ∃ x ∈ Z, r x y) :
    Function.Surjective (ofRel (B := B) (B' := B') r hadd hsmul htot hwd) := by
  intro c
  obtain ⟨y, hy, rfl⟩ := exists_mk c
  obtain ⟨x, hx, hxy⟩ := hsurj y hy
  exact ⟨mk hx, ofRel_mk r hadd hsmul htot hwd hx hy hxy⟩

/-- The map induced by a relation commutes with the maps induced by linear maps `f` and `f'`
that preserve the relation. -/
theorem ofRel_map (f : M →ₗ[R] M) (hZ : ∀ x ∈ Z, f x ∈ Z) (hB : ∀ x ∈ Z, x ∈ B → f x ∈ B)
    (f' : M' →ₗ[R] M') (hZ' : ∀ x ∈ Z', f' x ∈ Z') (hB' : ∀ x ∈ Z', x ∈ B' → f' x ∈ B')
    (hr : ∀ x y, r x y → r (f x) (f' y)) (c : Subquotient Z B) :
    ofRel r hadd hsmul htot hwd (map f hZ hB c) =
      map f' hZ' hB' (ofRel r hadd hsmul htot hwd c) := by
  obtain ⟨x, hx, rfl⟩ := exists_mk c
  obtain ⟨y, hy, hxy⟩ := htot x hx
  rw [map_mk, ofRel_mk r hadd hsmul htot hwd hx hy hxy, map_mk,
    ofRel_mk r hadd hsmul htot hwd (hZ x hx) (hZ' y hy) (hr x y hxy)]

end OfRel

end Submodule.Subquotient
