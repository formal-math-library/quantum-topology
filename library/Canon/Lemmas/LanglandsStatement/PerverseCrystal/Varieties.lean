import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroShift
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Affine varieties as dg algebras in degree zero, and their rational points

An algebra in degree zero has itself as homology.  Over an algebraically closed field a nonzero
algebra of finite type has a rational point, and a domain of finite type with finitely many
rational points has dimension zero.  The algebra over which a point of a de Rham prestack lies is
the reduced homology of degree zero.

## Main results

* `CommDGAlgCat.zeroHomologyOfAlgebraEquiv`, `CommDGAlgCat.subsingleton_homologyModule_ofAlgebra`
* `DerivedGeometry.exists_algHom_of_isAlgClosed`, `DerivedGeometry.ringKrullDim_eq_zero_of_finite`
* `DerivedGeometry.reducedPiZeroEquiv`
* `DerivedGeometry.zeroHomologySquareZeroShiftEquiv`: the square-zero extension of `k` by `k` in
  degree one has `k` as homology of degree zero, and homology in degree one.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace CommDGAlgCat

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- An algebra in degree zero is its homology of degree zero. -/
def zeroHomologyOfAlgebraEquiv : (ofAlgebra k A).zeroHomology ≃ₐ[k] A :=
  have h : zeroBoundaries (ofAlgebra k A) = ⊥ :=
    eq_bot_iff.2 fun _ ⟨_, _, e⟩ => (Submodule.mem_bot _).2 (Subtype.ext (e.symm.trans rfl))
  (Ideal.quotientEquivAlgOfEq k h).trans ((AlgEquiv.quotientBot k _).trans
    (AlgEquiv.ofBijective (zeroCycles (ofAlgebra k A)).val
      ⟨Subtype.val_injective, fun a => ⟨⟨a, mem_degreeZeroDeg_zero a, rfl⟩, rfl⟩⟩))

/-- An algebra in degree zero has no other homology. -/
theorem subsingleton_homologyModule_ofAlgebra {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((ofAlgebra k A).homologyModule n) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  have : ∀ c : (ofAlgebra k A).homologyModule n, c.1 = 0 := fun ⟨c, z, hz, e⟩ => by
    change c = 0
    rw [← e, show z = 0 from Subtype.ext (eq_zero_of_mem_degreeZeroDeg hn hz), map_zero]
  rw [this a, this b]

end CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {R : Type u} [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R]

/-- The residue field of a maximal ideal of an algebra of finite type is the ground field. -/
theorem exists_algHom_ker_eq (m : Ideal R) [m.IsMaximal] :
    ∃ f : R →ₐ[k] k, RingHom.ker f = m := by
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType k (R ⧸ m) :=
    (inferInstance : Algebra.FiniteType k R).of_surjective (Ideal.Quotient.mkₐ k m)
      (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  have hb : Function.Bijective (Algebra.ofId k (R ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨((AlgEquiv.ofBijective _ hb).symm : (R ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext x
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff _ (AlgEquiv.ofBijective _ hb).symm.injective

/-- A nonzero algebra of finite type has a rational point. -/
theorem exists_algHom_of_isAlgClosed [Nontrivial R] : Nonempty (R →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  obtain ⟨f, -⟩ := exists_algHom_ker_eq (k := k) m
  exact ⟨f⟩

/-- A domain of finite type with finitely many rational points has dimension zero. -/
theorem ringKrullDim_eq_zero_of_finite [IsDomain R] [Finite (R →ₐ[k] k)] :
    ringKrullDim R = 0 := by
  classical
  let := Fintype.ofFinite (R →ₐ[k] k)
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have hle : (⨅ f : R →ₐ[k] k, RingHom.ker f) = ⊥ := by
    refine eq_bot_iff.2 ?_
    calc (⨅ f : R →ₐ[k] k, RingHom.ker f) ≤ Ideal.jacobson ⊥ := by
          refine le_sInf fun m hm => ?_
          have := hm.2
          obtain ⟨f, rfl⟩ := exists_algHom_ker_eq (k := k) m
          exact iInf_le _ f
      _ = ⊥ := IsJacobsonRing.out ‹_› Ideal.isPrime_bot.isRadical
  have hp : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  obtain ⟨f, -, hf⟩ : ∃ f ∈ (Finset.univ : Finset (R →ₐ[k] k)), RingHom.ker f ≤ ⊥ := by
    refine (Ideal.IsPrime.inf_le' hp).1 ?_
    rw [Finset.inf_univ_eq_iInf, hle]
  have hb : Function.Bijective f.toRingHom :=
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 (eq_bot_iff.2 hf),
      fun c => ⟨algebraMap k R c, AlgHom.commutes f c⟩⟩
  have hF : IsField R :=
    (RingEquiv.ofBijective f.toRingHom hb).toMulEquiv.isField (Field.toIsField k)
  exact ringKrullDim_eq_zero_of_isField hF

omit [IsAlgClosed k] [Algebra.FiniteType k R]

/-- Isomorphic algebras have isomorphic reduced quotients. -/
def nilradicalQuotientEquiv {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (e : A ≃ₐ[k] B) : (A ⧸ nilradical A) ≃ₐ[k] (B ⧸ nilradical B) :=
  Ideal.quotientEquivAlg _ _ e (Ideal.ext fun b => by
    rw [Ideal.mem_map_iff_of_surjective (e : A →+* B) e.surjective]
    exact ⟨fun hb => ⟨e.symm b, IsNilpotent.map (mem_nilradical.1 hb) e.symm, e.apply_symm_apply b⟩,
      fun ⟨a, ha, hab⟩ => hab ▸ IsNilpotent.map (mem_nilradical.1 ha) (e : A →+* B)⟩)

/-- The algebra of the point under a point of a de Rham prestack over a semifree algebra is its
reduced homology of degree zero. -/
def reducedPiZeroEquiv [CharZero k] (v : (DGAlgebra k) _⦋0⦌) :
    ((algebraOf v).1.zeroHomology ⧸ nilradical (algebraOf v).1.zeroHomology) ≃ₐ[k]
      ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ v)).obj 0 :=
  nilradicalQuotientEquiv (zeroHomologyEquiv v (0 : Fin 1))

/-- `k` extended by `k` in degree one has `k` as homology of degree zero. -/
def zeroHomologySquareZeroShiftEquiv (k : Type u) [Field k] :
    (squareZeroShift k k k 1).zeroHomology ≃ₐ[k] k :=
  have h : CommDGAlgCat.zeroBoundaries (squareZeroShift k k k 1) = ⊥ :=
    eq_bot_iff.2 fun _ ⟨_, _, e⟩ => (Submodule.mem_bot _).2 (Subtype.ext (e.symm.trans rfl))
  (Ideal.quotientEquivAlgOfEq k h).trans ((AlgEquiv.quotientBot k _).trans
    (AlgEquiv.ofBijective ((TrivSqZeroExt.fstHom k k k).comp
      (CommDGAlgCat.zeroCycles (squareZeroShift k k k 1)).val)
      ⟨fun a b e => Subtype.ext (TrivSqZeroExt.ext e
          ((a.2.1.2 zero_ne_one).trans (b.2.1.2 zero_ne_one).symm)),
        fun c => ⟨⟨TrivSqZeroExt.inl c, ⟨fun h => absurd rfl h, fun _ => rfl⟩, rfl⟩, rfl⟩⟩))

/-- `k` extended by `k` in degree one has homology in degree one. -/
theorem not_subsingleton_homologyModule_squareZeroShift (k : Type u) [Field k] :
    ¬ Subsingleton ((squareZeroShift k k k 1).homologyModule 1) := fun _ => by
  let z : TrivSqZeroExt k k := TrivSqZeroExt.inr 1
  have hz : z ∈ CommDGAlgCat.homogeneousCycles (squareZeroShift k k k 1) 1 :=
    ⟨⟨fun _ => rfl, fun h => absurd rfl h⟩, rfl⟩
  obtain ⟨b, -, e⟩ := (CommDGAlgCat.toHomologyModule_eq_zero_iff
    (A := squareZeroShift k k k 1) (q := 1) ⟨z, hz⟩).1
    (Subsingleton.elim _ _)
  exact one_ne_zero (α := k) (congrArg TrivSqZeroExt.snd (show z = 0 from e.symm.trans rfl))

end DerivedGeometry

end
