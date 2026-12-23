/-
The maps of the cabling system in gl₂ homology are unique.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.Factorisation
import Canon.Lasagna.SphereProduct.Proofs.CablingSystem

/-!
# The cabling directed system of `gl₂` homology is a functor

A map of the cabling system is made from annuli with dots, which may be chosen.  In `gl₂`
Khovanov–Rozansky homology the choice does not matter: there is one dot, all dotted annuli born
along a component act alike, and annuli along different components commute.  So from each cable to
each cable with further pairs of parallels there is exactly one map.

## Main results

* `FurtherNotions.CablingFunctor.existsUnique_isAnnulusMap`: one map for each component.
* `FurtherNotions.CablingFunctor.nonempty_unique_cablingSystem`: one system for each class.
* `FurtherNotions.CablingFunctor.mk_injective`: where no two parallels can be exchanged, nothing is
  identified.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

noncomputable section

namespace FurtherNotions.CablingFunctor

universe v w

attribute [local instance] optionOrder

section Operators

variable {R : Type w} [CommRing R] {N m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Theory.{v} R N}
  {T : Knot.Tube L} {k k' : (Fin m → ℕ) × (Fin m → ℕ)}

/-- Every dotted annulus induces the chosen map. -/
theorem eq_born (O : CablingOperators A T) {i : Fin m}
    {f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (addPair k i)} (hf : IsAnnulusMap i f) :
    f = O.born i k := by
  obtain ⟨E, x, hx, hE, h⟩ := hf
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_)
  have e := (h d v).trans (O.eq_born i k E x hx hE d v)
  rw [← DirectSum.lof_eq_of R] at e
  exact e

/-- A map of the system is a composite of the chosen maps. -/
theorem exists_iterateUp (O : CablingOperators A T)
    {f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k'} (hf : IsAnnulusComposite f) :
    ∃ r : Fin m → ℕ, k'.1 = k.1 + r ∧
      ∀ v, O.iterateUp r (DirectSum.of _ k v) = DirectSum.of _ k' (f v) := by
  induction hf with
  | refl => exact ⟨0, by simp, fun v => by rw [O.iterateUp_zero]; rfl⟩
  | @annulus l' i f g _ hg ih =>
    obtain ⟨r, hr, h⟩ := ih
    refine ⟨r + Pi.single i 1, by simp [addPair, hr, add_assoc], fun v => ?_⟩
    rw [O.iterateUp_add_single, Module.End.mul_apply, h, raiseMap_of, ← eq_born O hg]
    rfl

/-- A map of the system is determined by its ends. -/
theorem isCablingMap_unique (O : CablingOperators A T)
    {f g : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k'} (hf : IsAnnulusComposite f)
    (hg : IsAnnulusComposite g) : f = g := by
  obtain ⟨r, hr, h⟩ := exists_iterateUp O hf
  obtain ⟨s, hs, h'⟩ := exists_iterateUp O hg
  obtain rfl : r = s := add_left_cancel (hr.symm.trans hs)
  exact LinearMap.ext fun v => DirectSum.of_injective (β := fun l => SymmetrizedCable A T l) _
    ((h v).symm.trans (h' v))

/-- Where no two parallels can be exchanged, the symmetrised group is the homology of the cable. -/
theorem mk_injective [Subsingleton (CablePerm k)] (h : A.FactorsThroughSymmetricGroups T k) :
    Function.Injective (SymmetrizedCable.mk A T k) := by
  obtain ⟨act, hact⟩ := h
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hspan : Submodule.span R (cableBraidRelators A T k) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨b, E, d, v, hE, rfl⟩
    rw [hact b E hE d v, Subsingleton.elim b.perm 1, map_one]
    exact sub_self _
  have hx' := (Submodule.Quotient.mk_eq_zero _).1 hx
  rwa [hspan, Submodule.mem_bot] at hx'

end Operators

variable {F : Type} [Field F] [CharZero F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Theory.{0} F 2}
  (hA : A.IsKhRTwo) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))

include hA

/-- **All dotted annuli born along a component induce one map** in `gl₂` homology. -/
theorem existsUnique_isAnnulusMap (i : Fin m) :
    ∃! f : SymmetrizedCable A T k →ₗ[F] SymmetrizedCable A T (addPair k i), IsAnnulusMap i f := by
  obtain ⟨O⟩ := nonempty_cablingOperators A T hA fun k => hA.factorsThroughSymmetricGroups T k
  exact ⟨O.born i k, O.isAnnulusMap_born i k, fun _ hf => eq_born O hf⟩

/-- **There is exactly one cabling directed system** in `gl₂` homology, at each class. -/
theorem nonempty_unique_cablingSystem (α : Fin m → ℤ) :
    Nonempty (Unique (CablingSystem A T α)) := by
  obtain ⟨O⟩ := nonempty_cablingOperators A T hA fun k => hA.factorsThroughSymmetricGroups T k
  exact Lasagna.nonempty_unique_cablingSystem (fun k i => ⟨_, O.isAnnulusMap_born i k⟩)
    (fun _ _ _ _ => isCablingMap_unique O) α

end FurtherNotions.CablingFunctor

end
