import Canon.Bridge.Proofs.Braid.Group
import Canon.Hecke.BraidHom
import Canon.Lemmas.Hecke.Tower
import Canon.Other.Proofs.DiagramAlgebra.HeckeAlgebra

/-!
# The two presentations of the Hecke algebras of type `A`

`HeckeAlgebraB R a b n` and `Canon.HeckeAlgebra a b n` are presented by generators `T i` with the
same braid relations and the quadratic relation `T i * T i = a T i + b`.  They are isomorphic by an
isomorphism that keeps the generators.  It commutes with the standard maps of the two towers, so
that the two inductive limits are isomorphic as well, and with the homomorphisms from the braid
group.

## Main definitions

* `Published2.Links.HeckeAlgebra.algEquiv`: the isomorphism on `n` strands.
* `Published2.Links.HeckeAlgebra.limitEquiv`: the isomorphism of the inductive limits.

## Main statements

* `Published2.Links.HeckeAlgebra.algEquiv_ofLE`: the standard maps of the towers agree.
* `Published2.Links.HeckeAlgebra.algEquiv_ofBraid`: the homomorphisms from the braid group agree.
-/

namespace Published2.Links.HeckeAlgebra

variable {R : Type*} [CommRing R] (a b : R) (n : ℕ)

/-- The isomorphism between the two presentations of the Hecke algebra on `n` strands that keeps
the generators. -/
noncomputable def algEquiv : Canon.HeckeAlgebra a b n ≃ₐ[R] HeckeAlgebraB R a b n :=
  AlgEquiv.ofAlgHom
    (Canon.HeckeAlgebra.lift (HeckeAlgebraB.T a b)
      (fun i => by rw [HeckeAlgebraB.T_mul_self, Algebra.algebraMap_eq_smul_one])
      (fun i j h => HeckeAlgebraB.T_comm a b i j h)
      fun i j h => HeckeAlgebraB.T_braid a b i j h.symm)
    (HeckeAlgebraB.lift a b (Canon.HeckeAlgebra.T a b n)
      (fun i => by rw [Canon.HeckeAlgebra.T_mul_self, Algebra.algebraMap_eq_smul_one])
      (fun i j h => Canon.HeckeAlgebra.T_braid h.symm)
      fun i j h => Canon.HeckeAlgebra.T_comm h)
    (HeckeAlgebraB.algHom_ext a b fun i => by simp [HeckeAlgebraB.lift_T])
    (Canon.HeckeAlgebra.algHom_ext fun i => by simp [HeckeAlgebraB.lift_T])

variable {a b n}

/-- The isomorphism sends a generator to the generator with the same index. -/
@[simp]
theorem algEquiv_T (i : Fin (n - 1)) :
    algEquiv a b n (Canon.HeckeAlgebra.T a b n i) = HeckeAlgebraB.T a b i :=
  Canon.HeckeAlgebra.lift_T _ _ _ _ i

/-- The inverse isomorphism sends a generator to the generator with the same index. -/
@[simp]
theorem algEquiv_symm_T (i : Fin (n - 1)) :
    (algEquiv a b n).symm (HeckeAlgebraB.T a b i) = Canon.HeckeAlgebra.T a b n i :=
  HeckeAlgebraB.lift_T a b _ _ _ _ i

/-- The isomorphisms commute with the standard maps of the two towers. -/
theorem algEquiv_ofLE {m n : ℕ} (h : m ≤ n) (x : Canon.HeckeAlgebra a b m) :
    algEquiv a b n (Canon.HeckeAlgebra.ofLE h x) =
      HeckeAlgebraB.incl a b h (algEquiv a b m x) := by
  have key : (algEquiv a b n).toAlgHom.comp (Canon.HeckeAlgebra.ofLE h) =
      (HeckeAlgebraB.incl a b h).comp (algEquiv a b m).toAlgHom :=
    Canon.HeckeAlgebra.algHom_ext fun i => by simp [HeckeAlgebraB.incl_T]
  exact DFunLike.congr_fun key x

/-- The inverse isomorphisms commute with the standard maps of the two towers. -/
theorem algEquiv_symm_incl {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebraB R a b m) :
    (algEquiv a b n).symm (HeckeAlgebraB.incl a b h x) =
      Canon.HeckeAlgebra.ofLE h ((algEquiv a b m).symm x) := by
  rw [AlgEquiv.symm_apply_eq, algEquiv_ofLE, AlgEquiv.apply_symm_apply]

/-- For invertible `b` the canonical homomorphism from the braid group to the units of
`Canon.HeckeAlgebra` is the canonical homomorphism `HeckeAlgebraB.braidHom` from the braid group to
the Hecke algebra. -/
theorem algEquiv_ofBraid [Invertible b] (hb : IsUnit b) (β : Braid.BraidGroup n) :
    algEquiv a b n (Canon.HeckeAlgebra.ofBraid (a := a) hb (Bridge.Braid.groupEquiv n β)) =
      HeckeAlgebraB.braidHom a b n β := by
  have key : ((Units.map (algEquiv a b n).toRingHom.toMonoidHom).comp
      (Canon.HeckeAlgebra.ofBraid hb)).comp (Bridge.Braid.groupEquiv n).toMonoidHom =
      HeckeAlgebraB.braidUnitHom a b n := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    change algEquiv a b n (Canon.HeckeAlgebra.ofBraid (a := a) hb
      (Bridge.Braid.groupEquiv n (Braid.BraidGroup.σ i))) = _
    rw [Bridge.Braid.groupEquiv_σ, Canon.HeckeAlgebra.ofBraid_σ, algEquiv_T,
      HeckeAlgebraB.braidUnitHom, Braid.BraidGroup.lift_σ]
    rfl
  exact congrArg Units.val (DFunLike.congr_fun key β)

variable (a b) in
/-- The isomorphism between the inductive limits of the two towers of Hecke algebras. -/
noncomputable def limitEquiv : Canon.HeckeAlgebra.Limit a b ≃ₐ[R] HeckeAlgebraB.Limit R a b :=
  AlgEquiv.ofAlgHom
    (DirectLimit.Algebra.lift _ _ _
      (fun n => (HeckeAlgebraB.toLimit a b n).comp (algEquiv a b n).toAlgHom)
      fun _ _ h x => by simp [algEquiv_ofLE, HeckeAlgebraB.toLimit_incl])
    (DirectLimit.Algebra.lift _ _ _
      (fun n => (Canon.HeckeAlgebra.toLimit a b n).comp (algEquiv a b n).symm.toAlgHom)
      fun _ _ h x => by simp [algEquiv_symm_incl])
    (DirectLimit.Algebra.hom_ext _ fun n => AlgHom.ext fun x => by
      change HeckeAlgebraB.toLimit a b n (algEquiv a b n ((algEquiv a b n).symm x)) =
        HeckeAlgebraB.toLimit a b n x
      rw [AlgEquiv.apply_symm_apply])
    (DirectLimit.Algebra.hom_ext _ fun n => AlgHom.ext fun x => by
      change Canon.HeckeAlgebra.toLimit a b n ((algEquiv a b n).symm (algEquiv a b n x)) =
        Canon.HeckeAlgebra.toLimit a b n x
      rw [AlgEquiv.symm_apply_apply])

/-- The isomorphism of the limits restricts to the isomorphism on `n` strands. -/
@[simp]
theorem limitEquiv_toLimit (x : Canon.HeckeAlgebra a b n) :
    limitEquiv a b (Canon.HeckeAlgebra.toLimit a b n x) =
      HeckeAlgebraB.toLimit a b n (algEquiv a b n x) :=
  rfl

/-- The inverse isomorphism of the limits restricts to the inverse isomorphism on `n` strands. -/
@[simp]
theorem limitEquiv_symm_toLimit (x : HeckeAlgebraB R a b n) :
    (limitEquiv a b).symm (HeckeAlgebraB.toLimit a b n x) =
      Canon.HeckeAlgebra.toLimit a b n ((algEquiv a b n).symm x) :=
  rfl

end Published2.Links.HeckeAlgebra
