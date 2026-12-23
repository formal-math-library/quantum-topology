import Mathlib.LinearAlgebra.Basis.Defs
import Canon.Lemmas.FormalHom.Intertwiner
import Canon.Lemmas.FormalHom.Sequence
import Canon.Lemmas.Hadic.FormalSeries
import Canon.Lemmas.Hadic.Sum
import Canon.Lie.EnvelopingTensorPower

/-!
# Coordinates of formal series of vectors, and intertwiners of actions of a Lie algebra

The coordinates in a basis of `V` identify the module `V[[ℏ]]` of formal series with
coefficients in `V` with the module of `0`-convergent families of power series of scalars.

A series of linear maps that intertwines the actions of the elements of a Lie algebra intertwines
the actions of its enveloping algebra.

## Main definitions

* `FormalHom.Series.coord b`: the coordinates of a formal series in a basis `b` of `V`.
* `FormalHom.Series.equivZeroConvergent b`: the identification given by the coordinates.
-/

open Finset

namespace FormalHom

variable {k : Type*} [CommRing k]
variable {V : Type*} [AddCommGroup V] [Module k V]

namespace Series

section Coordinates

variable {ι : Type*}

/-- The coordinates of a formal series of vectors in a basis `b` of `V`: the family of power
series of scalars whose member of index `i` has as coefficients the coordinates of index `i` of
the coefficients of the series. -/
noncomputable def coord (b : Module.Basis ι k V) :
    Series V →ₗ[PowerSeries k] (ι → PowerSeries k) where
  toFun v i := PowerSeries.mk fun n => b.repr (v.coeff n) i
  map_add' v w := by
    funext i
    ext n
    simp
  map_smul' c v := by
    funext i
    ext n
    simp [coeff_smul_apply, PowerSeries.coeff_mul]

theorem coeff_coord (b : Module.Basis ι k V) (v : Series V) (i : ι) (n : ℕ) :
    PowerSeries.coeff n (coord b v i) = b.repr (v.coeff n) i :=
  PowerSeries.coeff_mk n fun m => b.repr (v.coeff m) i

/-- The coordinates of a formal series of vectors form a `0`-convergent family: a coefficient
of the series has finitely many nonzero coordinates. -/
theorem isZeroConvergent_coord (b : Module.Basis ι k V) (v : Series V) :
    Hadic.IsZeroConvergent k (coord b v) := by
  classical
  intro n
  refine Set.Finite.subset
    ((Finset.range n).biUnion fun m => (b.repr (v.coeff m)).support).finite_toSet ?_
  intro i hi
  by_contra hmem
  refine hi (Hadic.exists_eq_X_pow_smul_iff.2 fun m hm => ?_)
  rw [coeff_coord]
  by_contra hne
  exact hmem (Finset.mem_coe.2 (Finset.mem_biUnion.2
    ⟨m, Finset.mem_range.2 hm, Finsupp.mem_support_iff.2 hne⟩))

/-- A formal series of vectors is determined by its coordinates. -/
theorem coord_injective (b : Module.Basis ι k V) : Function.Injective (coord b) := by
  intro v w h
  apply Series.ext
  funext n
  apply b.repr.injective
  ext i
  rw [← coeff_coord, ← coeff_coord, h]

/-- Every `0`-convergent family of power series of scalars is the family of coordinates of a
formal series of vectors. -/
theorem exists_coord_eq (b : Module.Basis ι k V) {a : ι → PowerSeries k}
    (ha : Hadic.IsZeroConvergent k a) : ∃ v : Series V, coord b v = a := by
  have hfin : ∀ n : ℕ, (Function.support fun i => PowerSeries.coeff n (a i)).Finite := by
    intro n
    refine Set.Finite.subset (ha (n + 1)) fun i hi hex => ?_
    exact hi (Hadic.exists_eq_X_pow_smul_iff.1 hex n (Nat.lt_succ_self n))
  refine ⟨mk fun n => b.repr.symm (Finsupp.ofSupportFinite _ (hfin n)), ?_⟩
  funext i
  ext n
  rw [coeff_coord, coeff_mk, LinearEquiv.apply_symm_apply]
  rfl

/-- The coordinates in a basis of `V` identify `V[[ℏ]]` with the module of `0`-convergent
families of power series of scalars on the index type of the basis. -/
noncomputable def equivZeroConvergent (b : Module.Basis ι k V) :
    Series V ≃ₗ[PowerSeries k] Hadic.zeroConvergentSubmodule k ι (PowerSeries k) :=
  LinearEquiv.ofBijective ((coord b).codRestrict _ (isZeroConvergent_coord b))
    ⟨fun v w h => coord_injective b (congrArg Subtype.val h), fun a => by
      obtain ⟨v, hv⟩ := exists_coord_eq b a.2
      exact ⟨v, Subtype.ext hv⟩⟩

/-- The constant series of a basis vector has the coordinate `1` at its index and `0`
elsewhere. -/
theorem coord_single [DecidableEq ι] (b : Module.Basis ι k V) (i : ι) :
    coord b (mk (Pi.single 0 (b i))) = Pi.single i 1 := by
  funext j
  ext n
  rw [coeff_coord]
  rcases n with _ | n
  · simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  · by_cases hij : j = i
    · subst hij
      simp [PowerSeries.coeff_one]
    · simp [hij]

end Coordinates

section Uniqueness

/-- Two ring homomorphisms from a ring of power series to the ring of `k[[ℏ]]`-linear
endomorphisms of `V[[ℏ]]` that send the variable to the multiplication by `ℏ` and agree on
constant series are equal. -/
theorem ringHom_ext_of_C {A : Type*} [Ring A]
    (F F' : PowerSeries A →+* Module.End (PowerSeries k) (Series V))
    (hF : F PowerSeries.X =
      algebraMap (PowerSeries k) (Module.End (PowerSeries k) (Series V)) PowerSeries.X)
    (hF' : F' PowerSeries.X =
      algebraMap (PowerSeries k) (Module.End (PowerSeries k) (Series V)) PowerSeries.X)
    (hC : ∀ a : A, F (PowerSeries.C a) = F' (PowerSeries.C a)) : F = F' := by
  let T : Module.End (PowerSeries k) (Series V) →+* Hadic.FormalSeries (Module.End k V) :=
    (Hadic.FormalSeries.toPowerSeries (S := Module.End k V)).symm.toRingHom.comp
      (endEquiv (k := k) (V := V)).symm.toRingHom
  have hT : T (algebraMap (PowerSeries k) (Module.End (PowerSeries k) (Series V))
      PowerSeries.X) =
      (PowerSeries.X : PowerSeries k) • (1 : Hadic.FormalSeries (Module.End k V)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    apply Hadic.FormalSeries.toPowerSeries.injective
    rw [Hadic.FormalSeries.algebraMap_apply]
    change Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.toPowerSeries.symm
      (endEquiv.symm (algebraMap (PowerSeries k) (Module.End (PowerSeries k) (Series V))
        PowerSeries.X))) = _
    rw [RingEquiv.apply_symm_apply, RingEquiv.symm_apply_eq, endEquiv_map_algebraMap]
  have h := Hadic.ringHom_ext_of_C_of_isHausdorff (PowerSeries.X : PowerSeries k)
    (T.comp F) (T.comp F')
    (by rw [RingHom.comp_apply, hF, hT]) (by rw [RingHom.comp_apply, hF', hT])
    (fun a => congrArg T (hC a))
  have hTinj : Function.Injective T :=
    (Hadic.FormalSeries.toPowerSeries (S := Module.End k V)).symm.injective.comp
      (endEquiv (k := k) (V := V)).symm.injective
  exact RingHom.ext fun p => hTinj (RingHom.congr_fun h p)

end Uniqueness

end Series

end FormalHom

namespace FormalHom

variable {k : Type*} [CommRing k]
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

section Lie

attribute [local instance] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra k g]

/-- If a series `f` of linear maps intertwines the actions `ρ x` and `ρ' x` of every element
`x` of a Lie algebra, it intertwines the actions of every element of the enveloping algebra. -/
theorem comp_ofSeries_lift (ρ : g →ₗ⁅k⁆ PowerSeries (Module.End k V))
    (ρ' : g →ₗ⁅k⁆ PowerSeries (Module.End k W)) (f : ℕ → (V →ₗ[k] W))
    (h : ∀ x : g, comp f (ofSeries (ρ x)) = comp (ofSeries (ρ' x)) f)
    (u : UniversalEnvelopingAlgebra k g) :
    comp f (ofSeries (UniversalEnvelopingAlgebra.lift k ρ u)) =
      comp (ofSeries (UniversalEnvelopingAlgebra.lift k ρ' u)) f := by
  let ψ : g →ₗ⁅k⁆ PowerSeries (Module.End k V) × PowerSeries (Module.End k W) :=
    { toFun := fun x => (ρ x, ρ' x)
      map_add' := fun x y => by rw [map_add, map_add, Prod.mk_add_mk]
      map_smul' := fun c x => by rw [map_smul, map_smul, RingHom.id_apply, Prod.smul_mk]
      map_lie' := fun {x y} => by
        rw [LieHom.map_lie, LieHom.map_lie, LieRing.of_associative_ring_bracket,
          LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
          Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.mk_sub_mk] }
  have h1 : UniversalEnvelopingAlgebra.lift k ψ u ∈ intertwiner f :=
    UniversalEnvelopingAlgebra.lift_mem_of_forall_mem ψ (intertwiner f) h u
  have hfst : (AlgHom.fst k (PowerSeries (Module.End k V)) (PowerSeries (Module.End k W))).comp
      (UniversalEnvelopingAlgebra.lift k ψ) = UniversalEnvelopingAlgebra.lift k ρ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    simp [ψ]
  have hsnd : (AlgHom.snd k (PowerSeries (Module.End k V)) (PowerSeries (Module.End k W))).comp
      (UniversalEnvelopingAlgebra.lift k ψ) = UniversalEnvelopingAlgebra.lift k ρ' := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    simp [ψ]
  rw [← hfst, ← hsnd]
  exact h1

end Lie

end FormalHom
