import Canon.AlgebraicGeometry.Group.MultiplicativeType
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# The group `μ_p` in characteristic `p`

Over a field `K` of characteristic `p` the group `μ_p` of `p`-th roots of unity, here
`diagonalizableGroup K fun _ : Fin 1 => p`, is a connected algebraic group with commuting points,
finitely many of them in every domain, yet it is not the trivial group. So `μ_p → 1` is a central
isogeny that is not an isomorphism, which is why the covering group of a central cover has to be
smooth.
-/

universe u

open CategoryTheory AlgebraicGeometry.FunctorOfPoints
open AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.MuP

variable (K : Type u) [Field K] (p : ℕ)

/-- In characteristic `p`, the `p`-th power of every element of the group algebra of `ℤ/p` is a
scalar. -/
theorem pow_mem_range_algebraMap [Fact p.Prime] [CharP K p]
    (x : MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p))) :
    x ^ p ∈ (algebraMap K (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p)))).range := by
  have hinj : Function.Injective
      (algebraMap K (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p)))) :=
    (algebraMap K (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p)))).injective
  have : CharP (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p))) p :=
    charP_of_injective_algebraMap hinj p
  have key : frobenius (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p))) p =
      (algebraMap K (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p)))).comp
        ((frobenius K p).comp
          (MonoidAlgebra.lift K K (Fin 1 → Multiplicative (ZMod p)) 1 : _ →ₐ[K] K).toRingHom) := by
    refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun m => ?_)
    · simp only [frobenius_def, MonoidAlgebra.single_pow, one_pow, AlgHom.toRingHom_eq_coe,
        RingHom.coe_comp, MonoidAlgebra.coe_algebraMap, Algebra.algebraMap_self, RingHom.coe_id,
        CompTriple.comp_eq, RingHom.coe_coe, Function.comp_apply, MonoidAlgebra.lift_single,
        MonoidHom.one_apply, smul_eq_mul, mul_one]
    · have hm : m ^ p = 1 := by
        funext i
        rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_toAdd (m i), ← ofAdd_nsmul, nsmul_eq_mul,
          ZMod.natCast_self, zero_mul, ofAdd_zero]
      simp only [frobenius_def, MonoidAlgebra.single_pow, hm, one_pow, AlgHom.toRingHom_eq_coe,
        RingHom.coe_comp, MonoidAlgebra.coe_algebraMap, Algebra.algebraMap_self, RingHom.coe_id,
        CompTriple.comp_eq, RingHom.coe_coe, Function.comp_apply, MonoidAlgebra.lift_single,
        MonoidHom.one_apply, smul_eq_mul, mul_one]
  exact ⟨_, (RingHom.congr_fun key x).symm⟩

/-- `μ_p` is an algebraic group: its ring of functions is the group algebra of `ℤ/p`. -/
theorem isAlgebraicGroup_mu [NeZero p] :
    IsAlgebraicGroup (diagonalizableGroup K fun _ : Fin 1 => p) :=
  Algebra.FiniteType.equiv
    (inferInstanceAs (Algebra.FiniteType K (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p)))))
    (CommAlgCat.algEquivOfIso
      (diagonalizableGroupCorepresentableBy K fun _ : Fin 1 => p).isoCoreprX)

/-- In characteristic `p` the group `μ_p` is connected: its ring of functions `K[x]/(x - 1)^p`
has the spectrum of `K`. -/
theorem isConnected_mu [Fact p.Prime] [CharP K p] :
    IsConnected (diagonalizableGroup K fun _ : Fin 1 => p) := by
  have h := PrimeSpectrum.isHomeomorph_comap
    (algebraMap K (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p))))
    (fun x => ⟨p, (Fact.out : p.Prime).pos, pow_mem_range_algebraMap K p x⟩)
    (((RingHom.injective_iff_ker_eq_bot _).mp
      (algebraMap K (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p)))).injective).trans_le bot_le)
  have : ConnectedSpace (PrimeSpectrum (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p)))) :=
    h.homeomorph.connectedSpace_iff.mpr inferInstance
  exact (PrimeSpectrum.homeomorphOfRingEquiv (CommAlgCat.algEquivOfIso
    (diagonalizableGroupCorepresentableBy K fun _ : Fin 1 => p).isoCoreprX).toRingEquiv
    ).connectedSpace_iff.mp this

/-- `μ_p` has finitely many points in a domain. -/
theorem finite_mu_obj [NeZero p] (R : CommAlgCat.{u} K) [IsDomain R] :
    Finite ((diagonalizableGroup K fun _ : Fin 1 => p).obj R) :=
  inferInstanceAs (Finite (∀ _ : Fin 1, rootsOfUnity p R))

/-- The points of a diagonalizable group commute. -/
theorem mu_obj_mul_comm {m : ℕ} (d : Fin m → ℕ) (R : CommAlgCat.{u} K)
    (a b : (diagonalizableGroup K d).obj R) : a * b = b * a :=
  mul_comm (G := ∀ i, rootsOfUnity (d i) R) a b

/-- `μ_p` is not the trivial group: over its own ring of functions it has a point other than
`1`. -/
theorem exists_mu_obj_ne_one [NeZero p] (hp : p ≠ 1) :
    ∃ (R : CommAlgCat.{u} K) (x : (diagonalizableGroup K fun _ : Fin 1 => p).obj R), x ≠ 1 := by
  have hg : (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1 := by
    funext i
    rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      ofAdd_zero]
  refine ⟨CommAlgCat.of K (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p))),
    (fun _ => rootsOfUnity.mkOfPowEq
      (MonoidAlgebra.of K (Fin 1 → Multiplicative (ZMod p)) fun _ => Multiplicative.ofAdd 1)
      (by rw [← map_pow, hg, map_one]) :
      ∀ _ : Fin 1, rootsOfUnity p (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p)))), fun h => ?_⟩
  have h1 : MonoidAlgebra.of K (Fin 1 → Multiplicative (ZMod p))
      (fun _ => Multiplicative.ofAdd 1) = 1 :=
    congrArg (fun y : ∀ _ : Fin 1,
      rootsOfUnity p (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p))) =>
      ((y 0 : (MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p)))ˣ) :
        MonoidAlgebra K (Fin 1 → Multiplicative (ZMod p)))) h
  have h2 : (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ZMod p)) = 1 :=
    MonoidAlgebra.of_injective (h1.trans (map_one _).symm)
  have h3 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective (congrFun h2 0)
  exact hp ((ZMod.one_eq_zero_iff).mp h3)

end AlgebraicGeometry.AffineGroupScheme.MuP
