import Canon.Hecke.Algebra
import Canon.Lemmas.Links.Proofs.Braid.Words
import Canon.Other.Proofs.DiagramAlgebra.HeckeAlgebra
import Canon.RepresentationTheory.Hecke.TypeA
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The presentations of the Hecke algebra of type A

The library presents the Hecke algebra on `n` strands in three ways. `HeckeAlgebra R x z n` is the
quotient of the group algebra of the braid group by `x⁻¹ σ - x σ⁻¹ = z`. `Canon.HeckeAlgebra a b n`
and `HeckeAlgebraB R a b n` are the quotients of the free algebra by the braid relations and
`T ^ 2 = a T + b`.

The first and the second agree, with their generators, exactly when `a = x z` and `b = x ^ 2`. The
second and the third have the same defining relations for all `a` and `b`.

## Main definitions

* `Published.Links.Hecke.equiv`: the isomorphism from `HeckeAlgebra R x z n` to
  `Canon.HeckeAlgebra (x * z) (x ^ 2) n` that keeps the generators.

## Main results

* `Published.Links.Hecke.generator`: it carries the generators to the generators.
* `Published.Links.Hecke.relation`: the two sets of defining relations identify the same elements.
* `Published.Links.Hecke.exists_algEquiv_iff`: there is such an isomorphism for no other parameters.
* `Published.Links.Hecke.rel_eq`: the relations of the two quotients of the free algebra are equal.
-/

namespace Published.Links.Hecke

variable {R : Type*} [CommRing R]

section Equiv

variable (x : Rˣ) (z : R) (n : ℕ)

/-- The skein relation of `HeckeAlgebra R x z n` for the class of a generator and the class of its
inverse. -/
theorem smul_T_sub (i : Fin (n - 1)) :
    (↑x⁻¹ : R) • (HeckeAlgebra.T i : HeckeAlgebra R x z n) -
      (x : R) • HeckeAlgebra.ofBraid (BraidGroup.sigma i)⁻¹ = algebraMap R _ z := by
  have h := RingQuot.mkAlgHom_rel R
    (HeckeAlgebra.Rel.quadratic (Λ := R) (x := x) (z := z) (n := n) i)
  rw [map_sub, map_smul, map_smul, AlgHom.commutes] at h
  exact h

/-- The generators of `HeckeAlgebra R x z n` satisfy `T ^ 2 = x z T + x ^ 2`. -/
theorem T_mul_T (i : Fin (n - 1)) :
    (HeckeAlgebra.T i : HeckeAlgebra R x z n) * HeckeAlgebra.T i =
      ((x : R) * z) • HeckeAlgebra.T i + (x : R) ^ 2 • 1 := by
  have h := congrArg (fun y => (x : R) • (y * HeckeAlgebra.T i)) (smul_T_sub x z n i)
  have hinv : HeckeAlgebra.ofBraid (BraidGroup.sigma i)⁻¹ * HeckeAlgebra.T i =
      (1 : HeckeAlgebra R x z n) := by
    rw [← HeckeAlgebra.ofBraid_sigma, ← map_mul, inv_mul_cancel, map_one]
  simp only [sub_mul, smul_mul_assoc, hinv, smul_sub, smul_smul, Units.mul_inv, one_smul,
    ← Algebra.smul_def] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, pow_two]

/-- The map of algebras from `Canon.HeckeAlgebra (x * z) (x ^ 2) n` to `HeckeAlgebra R x z n` that
keeps the generators. -/
noncomputable def ofOther :
    Canon.HeckeAlgebra ((x : R) * z) ((x : R) ^ 2) n →ₐ[R] HeckeAlgebra R x z n :=
  Canon.HeckeAlgebra.lift HeckeAlgebra.T (T_mul_T x z n)
    (fun i j h => by
      simpa only [map_mul, HeckeAlgebra.ofBraid_sigma] using
        congrArg HeckeAlgebra.ofBraid (BraidGroup.sigma_commute_of_lt i j h).eq)
    fun i j h => by
      simpa only [map_mul, HeckeAlgebra.ofBraid_sigma] using
        congrArg HeckeAlgebra.ofBraid (BraidGroup.sigma_braid_of_succ i j h)

/-- The map `ofOther` keeps the generators. -/
theorem ofOther_T (i : Fin (n - 1)) :
    ofOther x z n (Canon.HeckeAlgebra.T _ _ n i) = HeckeAlgebra.T i :=
  Canon.HeckeAlgebra.lift_T _ _ _ _ i

/-- The homomorphism from the braid group to the units of `Canon.HeckeAlgebra (x * z) (x ^ 2) n`
that sends a generator to the generator with the same index. -/
noncomputable def braidUnits :
    BraidGroup n →* (Canon.HeckeAlgebra ((x : R) * z) ((x : R) ^ 2) n)ˣ :=
  (Canon.HeckeAlgebra.ofBraid (x.isUnit.pow 2)).comp (Braid.coxeterEquiv n).toMonoidHom

/-- The unit of a generator of the braid group is the generator with the same index. -/
theorem braidUnits_sigma (i : Fin (n - 1)) :
    (braidUnits x z n (BraidGroup.sigma i) :
        Canon.HeckeAlgebra ((x : R) * z) ((x : R) ^ 2) n) = Canon.HeckeAlgebra.T _ _ n i := by
  rw [braidUnits, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    Braid.coxeterEquiv_sigma, Canon.HeckeAlgebra.ofBraid_σ]

/-- The units of the generators satisfy the skein relation `x⁻¹ T - x T⁻¹ = z`. -/
theorem smul_braidUnits_sub (i : Fin (n - 1)) :
    (↑x⁻¹ : R) • (braidUnits x z n (BraidGroup.sigma i) :
        Canon.HeckeAlgebra ((x : R) * z) ((x : R) ^ 2) n) -
      (x : R) • ↑(braidUnits x z n (BraidGroup.sigma i))⁻¹ = algebraMap R _ z := by
  refine (braidUnits x z n (BraidGroup.sigma i)).isUnit.mul_right_cancel ?_
  rw [sub_mul, smul_mul_assoc, smul_mul_assoc, Units.inv_mul, braidUnits_sigma,
    Canon.HeckeAlgebra.T_mul_self, smul_add, smul_smul, smul_smul, ← mul_assoc, Units.inv_mul,
    one_mul, pow_two, ← mul_assoc, Units.inv_mul, one_mul, add_sub_cancel_right, Algebra.smul_def]

/-- The map of algebras from `HeckeAlgebra R x z n` to `Canon.HeckeAlgebra (x * z) (x ^ 2) n` that
keeps the generators. -/
noncomputable def toOther :
    HeckeAlgebra R x z n →ₐ[R] Canon.HeckeAlgebra ((x : R) * z) ((x : R) ^ 2) n :=
  RingQuot.liftAlgHom R
    ⟨MonoidAlgebra.lift R _ (BraidGroup n) ((Units.coeHom _).comp (braidUnits x z n)), by
      rintro _ _ ⟨i⟩
      simpa only [map_sub, map_smul, MonoidAlgebra.lift_of, AlgHom.commutes, MonoidHom.comp_apply,
        Units.coeHom_apply, map_inv] using smul_braidUnits_sub x z n i⟩

/-- The map `toOther` keeps the generators. -/
theorem toOther_T (i : Fin (n - 1)) :
    toOther x z n (HeckeAlgebra.T i) = Canon.HeckeAlgebra.T _ _ n i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans <| by
    rw [MonoidAlgebra.lift_of, MonoidHom.comp_apply, Units.coeHom_apply, braidUnits_sigma]

/-- Two maps out of `HeckeAlgebra R x z n` that agree on the generators are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : HeckeAlgebra R x z n →ₐ[R] A}
    (h : ∀ i : Fin (n - 1), f (HeckeAlgebra.T i) = g (HeckeAlgebra.T i)) : f = g := by
  have key : ((f : HeckeAlgebra R x z n →* A).comp HeckeAlgebra.ofBraid).toHomUnits =
      ((g : HeckeAlgebra R x z n →* A).comp HeckeAlgebra.ofBraid).toHomUnits :=
    PresentedGroup.ext fun i => Units.ext (h i)
  refine RingQuot.ringQuot_ext' R f g ((MonoidAlgebra.lift R A (BraidGroup n)).symm.injective ?_)
  exact MonoidHom.ext fun β => congrArg Units.val (DFunLike.congr_fun key β)

/-- The Hecke algebra `HeckeAlgebra R x z n`, with relation `x⁻¹ σ - x σ⁻¹ = z`, is the Hecke
algebra `Canon.HeckeAlgebra a b n`, with relation `T ^ 2 = a T + b`, for `a = x z` and
`b = x ^ 2`. -/
noncomputable def equiv :
    HeckeAlgebra R x z n ≃ₐ[R] Canon.HeckeAlgebra ((x : R) * z) ((x : R) ^ 2) n :=
  AlgEquiv.ofAlgHom (toOther x z n) (ofOther x z n)
    (Canon.HeckeAlgebra.algHom_ext fun i => by
      rw [AlgHom.comp_apply, ofOther_T, toOther_T, AlgHom.id_apply])
    (algHom_ext x z n fun i => by
      rw [AlgHom.comp_apply, toOther_T, ofOther_T, AlgHom.id_apply])

/-- The generator `Canon.HeckeAlgebra.T` of the Hecke algebra is the generator `HeckeAlgebra.T`
with the same index: the isomorphism `equiv` of the two Hecke algebras carries one to the other. -/
@[simp]
theorem generator (i : Fin (n - 1)) :
    equiv x z n (HeckeAlgebra.T i) = Canon.HeckeAlgebra.T ((x : R) * z) ((x : R) ^ 2) n i :=
  toOther_T x z n i

/-- The map from the free algebra to the group algebra of the braid group that sends each free
generator to the generator of the braid group with the same index. -/
noncomputable def freeToBraid (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra R (Fin (n - 1)) →ₐ[R] MonoidAlgebra R (BraidGroup n) :=
  FreeAlgebra.lift R fun i => MonoidAlgebra.of R _ (BraidGroup.sigma i)

/-- The isomorphism `equiv` carries the class of the value in the group algebra of the braid group
of an element of the free algebra to the class of that element. -/
theorem equiv_mk (p : FreeAlgebra R (Fin (n - 1))) :
    equiv x z n (HeckeAlgebra.mk (freeToBraid R n p)) =
      Canon.HeckeAlgebra.mk ((x : R) * z) ((x : R) ^ 2) n p := by
  have key : ((equiv x z n : HeckeAlgebra R x z n →ₐ[R] _).comp HeckeAlgebra.mk).comp
      (freeToBraid R n) = Canon.HeckeAlgebra.mk ((x : R) * z) ((x : R) ^ 2) n :=
    FreeAlgebra.hom_ext <| funext fun i =>
      (congrArg (fun y => equiv x z n (HeckeAlgebra.mk y)) (FreeAlgebra.lift_ι_apply _ i)).trans
        (generator x z n i)
  exact DFunLike.congr_fun key p

/-- The defining relations `Canon.HeckeAlgebra.Rel` of the Hecke algebra on the free algebra are
the defining relations `HeckeAlgebra.Rel` on the group algebra of the braid group: two elements of
the free algebra are equal modulo the first exactly when their values in the group algebra are
equal modulo the second. -/
theorem relation (p q : FreeAlgebra R (Fin (n - 1))) :
    RingQuot.mkAlgHom R (Canon.HeckeAlgebra.Rel ((x : R) * z) ((x : R) ^ 2) n) p =
        RingQuot.mkAlgHom R (Canon.HeckeAlgebra.Rel ((x : R) * z) ((x : R) ^ 2) n) q ↔
      RingQuot.mkAlgHom R (HeckeAlgebra.Rel R x z n) (freeToBraid R n p) =
        RingQuot.mkAlgHom R (HeckeAlgebra.Rel R x z n) (freeToBraid R n q) := by
  have h := (equiv x z n).injective.eq_iff (a := HeckeAlgebra.mk (freeToBraid R n p))
    (b := HeckeAlgebra.mk (freeToBraid R n q))
  rw [equiv_mk, equiv_mk] at h
  exact h

end Equiv

section Parameters

variable {a b : R} {n : ℕ}

/-- The map from the Hecke algebra to the two by two matrices that sends every generator to the
companion matrix of `X ^ 2 - a X - b`. -/
noncomputable def companion (a b : R) (n : ℕ) :
    Canon.HeckeAlgebra a b n →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  Canon.HeckeAlgebra.lift (fun _ => !![0, b; 1, a])
    (fun _ => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
    (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- The unit and a generator of the Hecke algebra are linearly independent. -/
theorem coeff_unique (i : Fin (n - 1)) {c d c' d' : R}
    (h : c • Canon.HeckeAlgebra.T a b n i + d • 1 =
      c' • Canon.HeckeAlgebra.T a b n i + d' • (1 : Canon.HeckeAlgebra a b n)) :
    c = c' ∧ d = d' := by
  have hM := congrArg (companion a b n) h
  simp only [map_add, map_smul, map_one, companion, Canon.HeckeAlgebra.lift_T] at hM
  exact ⟨by simpa using congrFun (congrFun hM 1) 0, by simpa using congrFun (congrFun hM 0) 0⟩

/-- The Hecke algebras `HeckeAlgebra R x z n` and `Canon.HeckeAlgebra a b n` on `n ≥ 2` strands are
isomorphic, by an isomorphism that keeps the generators, exactly when `a = x z` and `b = x ^ 2`. -/
theorem exists_algEquiv_iff (hn : 2 ≤ n) (x : Rˣ) (z : R) :
    (∃ e : HeckeAlgebra R x z n ≃ₐ[R] Canon.HeckeAlgebra a b n,
        ∀ i, e (HeckeAlgebra.T i) = Canon.HeckeAlgebra.T a b n i) ↔
      a = x * z ∧ b = x ^ 2 := by
  constructor
  · rintro ⟨e, he⟩
    have i : Fin (n - 1) := ⟨0, by omega⟩
    have h := congrArg e (T_mul_T x z n i)
    rw [map_mul, map_add, map_smul, map_smul, map_one, he, Canon.HeckeAlgebra.T_mul_self] at h
    exact coeff_unique i h
  · rintro ⟨rfl, rfl⟩
    exact ⟨equiv x z n, generator x z n⟩

/-- The defining relations `Canon.HeckeAlgebra.Rel` of the Hecke algebra are the defining relations
`HeckeAlgebraB.Rel`, for all parameters. -/
theorem rel_eq (a b : R) (n : ℕ) : Canon.HeckeAlgebra.Rel a b n = HeckeAlgebraB.Rel R a b n := by
  funext p q
  refine propext ⟨?_, ?_⟩
  · rintro (i | ⟨i, j, h⟩ | ⟨i, j, h⟩)
    · exact Or.inl ⟨i, rfl, by rw [Algebra.algebraMap_eq_smul_one]⟩
    · exact Or.inr (Or.inr ⟨i, j, h, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, j, h.symm, rfl, rfl⟩)
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · rw [Algebra.algebraMap_eq_smul_one]
      exact .quadratic i
    · exact .braid i j h.symm
    · exact .comm i j h

end Parameters

end Published.Links.Hecke
