import Canon.Lemmas.Hecke.Seminormal.CycleTraceFamily
import Canon.Published3.Hecke.GroupAlgebra

/-!
# The Hecke algebra at the parameter one

A proof of the library maps the Hecke algebra over a field with the relation `x² = (t - 1) x + t` at
`t = 1` to the group algebra of the symmetric group. This is the official map from the Hecke algebra
with the relation `x² = 1`; the two Hecke algebras are one, as `1 - 1 = 0`.

## Main definitions

* `Published3.Links.HeckeGroupAlgebra.atOne`: the identification of the two Hecke algebras.

## Main results

* `Published3.Links.HeckeGroupAlgebra.permAlgHom_eq`: the two maps agree.
-/

open HeckeAlgebraB

namespace Published3.Links.HeckeGroupAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- Hecke algebras with equal parameters are isomorphic, by an isomorphism that keeps the
generators. -/
theorem exists_algEquiv_T {a a' b b' : K} (ha : a = a') (hb : b = b') (n : ℕ) :
    ∃ e : HeckeAlgebraB K a b n ≃ₐ[K] HeckeAlgebraB K a' b' n, ∀ i, e (T a b i) = T a' b' i := by
  subst ha hb
  exact ⟨AlgEquiv.refl, fun i => rfl⟩

/-- The Hecke algebra with the relation `x² = (t - 1) x + t` at `t = 1` is the one with the relation
`x² = 1`. -/
noncomputable def atOne (K : Type*) [Field K] (n : ℕ) :
    HeckeAlgebraB K (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) n ≃ₐ[K] HeckeAlgebraB K 0 1 n :=
  (exists_algEquiv_T (sub_self (1 : K)) (rfl : (1 : K) = 1) n).choose

/-- The identification keeps the generators. -/
theorem atOne_T (i : Fin (n - 1)) : atOne K n (T _ _ i) = T 0 1 i :=
  (exists_algEquiv_T (sub_self (1 : K)) (rfl : (1 : K) = 1) n).choose_spec i

/-- **The map to the group algebra.** The map of the proof is the official one. -/
theorem permAlgHom_eq (x : HeckeAlgebraB K (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) n) :
    ContentRep.permAlgHom K n x = heckeToGroupAlgebra K n (atOne K n x) := by
  refine DFunLike.congr_fun (HeckeAlgebraB.algHom_ext _ _
    (g := (heckeToGroupAlgebra K n).comp (atOne K n).toAlgHom) fun i => ?_) x
  rw [ContentRep.permAlgHom_T]
  refine Eq.trans ?_ (congrArg (heckeToGroupAlgebra K n) (atOne_T i)).symm
  rw [heckeToGroupAlgebra, lift_T]
  rfl

end Published3.Links.HeckeGroupAlgebra
