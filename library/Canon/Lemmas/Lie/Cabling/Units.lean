/-
Cabling maps on the invertible series over the tensor powers of an enveloping algebra.
-/
import Canon.Lemmas.Lie.Cabling.Series
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Cabling of invertible series

The cabling maps of the tensor powers of `U(g)`, applied coefficient by coefficient, act on the
invertible series; the permutations of the factors act on them by automorphisms
(`UniversalEnvelopingAlgebra.seriesPermAut`).
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

section Units

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-- A cabling map on the invertible series over the tensor powers of `U(g)`. -/
noncomputable def seriesPullU (f : κ → Option ι) :
    (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ →*
      (PowerSeries (⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g))ˣ :=
  Units.map (PowerSeries.map (pull k g f).toRingHom).toMonoidHom

/-- The cabling map on units is the cabling map on their series. -/
@[simp]
theorem val_seriesPullU (f : κ → Option ι)
    (x : (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ) :
    (seriesPullU k g f x).val = PowerSeries.map (pull k g f).toRingHom x.val := rfl

/-- Cabling a unit along `f` and then along `e` is cabling it along the composite map. -/
theorem seriesPullU_seriesPullU (f : κ → Option ι) (e : μ → Option κ) {c : μ → Option ι}
    (h : ∀ a, (e a).bind f = c a)
    (x : (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ) :
    seriesPullU k g e (seriesPullU k g f x) = seriesPullU k g c x :=
  Units.ext ((map_pull_map_pull k g f e x.val).trans
    (congrArg (fun c => PowerSeries.map (pull k g c).toRingHom x.val) (funext h)))

variable (ι) in
/-- The action of the permutations of the factors on the invertible series. -/
noncomputable def seriesPermAut :
    Equiv.Perm ι →* MulAut (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ where
  toFun τ :=
    { toFun := seriesPullU k g fun a => some (τ.symm a)
      invFun := seriesPullU k g fun a => some (τ a)
      left_inv := fun x => by
        rw [seriesPullU_seriesPullU k g _ _ (c := some) (fun a => by simp)]
        exact Units.ext (map_pull_some k g x.val)
      right_inv := fun x => by
        rw [seriesPullU_seriesPullU k g _ _ (c := some) (fun a => by simp)]
        exact Units.ext (map_pull_some k g x.val)
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun x => Units.ext (map_pull_some k g x.val)
  map_mul' σ τ := MulEquiv.ext fun x =>
    (seriesPullU_seriesPullU k g (fun a => some (τ.symm a)) (fun a => some (σ.symm a))
      (fun _ => rfl) x).symm

/-- A permutation applied to a unit cabled along `f` is the unit cabled along `f'` when `f'` is
`f` composed with the inverse permutation. -/
theorem seriesPermAut_seriesPullU (τ : Equiv.Perm κ) (f f' : κ → Option ι)
    (h : ∀ a, f (τ.symm a) = f' a)
    (x : (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ) :
    seriesPermAut k g κ τ (seriesPullU k g f x) = seriesPullU k g f' x :=
  seriesPullU_seriesPullU k g f _ h x

/-- Units cabled along partial maps with disjoint supports commute. -/
theorem commute_seriesPullU_of_disjoint (f : μ → Option ι) (e : μ → Option κ)
    (h : ∀ a, f a = none ∨ e a = none)
    (y : (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ)
    (x : (PowerSeries (⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g))ˣ) :
    Commute (seriesPullU k g f y) (seriesPullU k g e x) :=
  Units.ext (commute_map_pull_map_pull_of_disjoint k g f e h y.val x.val)

/-- A unit cabled along `f` commutes with every unit with invariant coefficients placed on
factors that all lie over one factor of `f`. -/
theorem commute_seriesPullU_of_fibre (f : μ → Option ι) (e : μ → Option κ) (j : ι)
    (h : ∀ a, e a ≠ none → f a = some j)
    (y : (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ)
    {x : (PowerSeries (⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g))ˣ}
    (hx : ∀ n, PowerSeries.coeff n x.val ∈ invariantsOn k g κ) :
    Commute (seriesPullU k g f y) (seriesPullU k g e x) :=
  Units.ext (commute_map_pull_map_pull_of_fibre k g f e j h y.val hx)

end Units

end UniversalEnvelopingAlgebra
