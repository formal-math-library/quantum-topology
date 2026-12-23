/-
Invariant series acting on topologically free modules, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.TopologicallyFreeBraiding
import Canon.Published2.DrinfeldCategory.InvariantAction

/-!
# Invariant series acting on topologically free modules

The topologically free modules of a Lie algebra `g` with free coefficients are the same in the
proofs and officially, and so are the morphisms, which are series of linear maps.  Four isomorphisms
of such modules agree as well: the action of an invertible invariant series in `U(g)^{⊗ n}[[ℏ]]` on
a module, its case of a tensor product of two modules, the comparison map of an invariant twist, and
the flip.

## Main definitions

* `Published2.Links.TopologicallyFree.homEquiv`: the morphisms.

## Main results

* `Published2.Links.TopologicallyFree.toOfficial_tensor`: the tensor products.
* `Published2.Links.TopologicallyFree.homEquiv_invariantIso`: the action of an invariant series.
* `Published2.Links.TopologicallyFree.series_pairIso`,
  `Published2.Links.TopologicallyFree.series_twistIso`,
  `Published2.Links.TopologicallyFree.series_flipIso`: the isomorphisms of tensor products.
-/

universe u

open CategoryTheory PowerSeries
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Published2.Links.TopologicallyFree

open Canon.FiniteType Canon.FiniteType.EnvelopingPower Canon.FiniteType.TopologicallyFreeModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The sum of an element of `g` over all places is the diagonal map. -/
theorem sum_leg (n : ℕ) (x : g) :
    ∑ i, leg (k := k) i x = UniversalEnvelopingAlgebra.diag k g n x :=
  (UniversalEnvelopingAlgebra.legSum_apply k g n Finset.univ x).symm

variable {X Y : TopologicallyFreeModule k g} [Module.Free k X.space] [Module.Free k Y.space]

/-- The coefficients of a tensor product are free. -/
instance free_tensor : Module.Free k (tensor X Y).space :=
  inferInstanceAs (Module.Free k (X.space ⊗[k] Y.space))

/-- The action of `g` on an official module. -/
theorem ρ_toOfficial (x : g) : (toOfficial X).ρ x = X.action x :=
  TopologicallyFreeLieModule.ρ_ofFormalAction_apply _ _ x

/-- The action of `g` on an official module, as series of linear maps. -/
theorem ofSeries_ρ (x : g) : FormalHom.ofSeries ((toOfficial X).ρ x) = X.actionSeries x :=
  congrArg FormalHom.ofSeries (ρ_toOfficial x)

/-- The morphisms of topologically free modules are the same series of linear maps. -/
def homEquiv : (X ⟶ Y) ≃ (toOfficial X ⟶ toOfficial Y) where
  toFun f := ⟨f.series, fun x => by
    rw [ofSeries_ρ, ofSeries_ρ]
    exact f.comm x⟩
  invFun f := ⟨f.1, fun x => by
    have h := f.2 x
    rw [ofSeries_ρ, ofSeries_ρ] at h
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (X Y) in
/-- The tensor products of topologically free modules are the same. -/
theorem toOfficial_tensor :
    toOfficial (tensor X Y) = (toOfficial X).tensorObj (toOfficial Y) := by
  refine congrArg (TopologicallyFreeLieModule.ofFormalAction (tensor X Y).space)
    (LieHom.ext fun x => Eq.trans ?_ ((TopologicallyFreeLieModule.tensorObj_ρ_apply
      (toOfficial X) (toOfficial Y) x).symm.trans (LieHom.congr_fun
        (TopologicallyFreeLieModule.tensorObj_ρ (toOfficial X) (toOfficial Y)) x)))
  rw [ρ_toOfficial, ρ_toOfficial]
  rfl

/-- The condition that `g` acts on a module through the diagonal of an action of `U(g)^{⊗ n}` is the
same. -/
theorem actionSeries_eq_iff {n : ℕ}
    (a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k X.space)) :
    (∀ x, X.actionSeries x = actSeries a (PowerSeries.C (∑ i, leg i x))) ↔
      ∀ x, a (UniversalEnvelopingAlgebra.diag k g n x) = (toOfficial X).ρ x := by
  refine forall_congr' fun x => ?_
  rw [BraidedPair.actSeries_C, sum_leg, ← ofSeries_ρ]
  exact ⟨fun h => PowerSeries.ext fun N => (congrFun h N).symm, fun h => congrArg _ h.symm⟩

/-- **The action of an invariant series.** An invertible series in `U(g)^{⊗ n}[[ℏ]]` with invariant
coefficients acts on a module by the same automorphism in the proofs and officially, for every
action of `U(g)^{⊗ n}` through whose diagonal `g` acts. -/
theorem homEquiv_invariantIso {n : ℕ}
    (a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k X.space))
    (ha : ∀ x, X.actionSeries x = actSeries a (PowerSeries.C (∑ i, leg i x)))
    (Ψ : (PowerSeries (EnvelopingPower k g n))ˣ) (hΨ : ∀ i, IsInvariant (coeff i Ψ.val)) :
    homEquiv (BraidedPair.invariantIso X a ha Ψ hΨ).hom =
      (DrinfeldCategory.invariantIso (toOfficial X) a ((actionSeries_eq_iff a).1 ha) Ψ
        fun i => isInvariant_iff.1 (hΨ i)).hom :=
  Subtype.ext (funext fun N => (PowerSeries.coeff_extend _ _ N).symm)

variable (X Y)

/-- **The action of an invariant series on a tensor product** of two modules is given by the same
series of linear maps in the proofs and officially. -/
theorem series_pairIso (Ψ : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (hΨ : ∀ i, IsInvariant (coeff i Ψ.val)) :
    (BraidedPair.pairIso X Y Ψ hΨ).hom.series =
      (DrinfeldCategory.pairIso (toOfficial X) (toOfficial Y) Ψ
        fun i => isInvariant_iff.1 (hΨ i)).hom.1 := by
  funext N
  refine Eq.trans ?_ (PowerSeries.coeff_extend _ _ N).symm
  change actSeries (pairAction X Y) Ψ.val N = _
  rw [pairAction_eq_act₂]
  rfl

/-- **The flip** of two modules is given by the same series of linear maps in the proofs and
officially. -/
theorem series_flipIso :
    (BraidedPair.flipIso X Y).hom.series =
      (DrinfeldCategory.flipIso (toOfficial X) (toOfficial Y)).hom.1 :=
  rfl

/-- **The comparison map of an invariant twist** `F`, the action of `F⁻¹` on a tensor product of two
modules, is given by the same series of linear maps in the proofs and officially, over every field
of characteristic zero, where the proofs define it. -/
theorem series_twistIso {k : Type u} [Field k] [CharZero k] {g : Type u} [LieRing g]
    [LieAlgebra k g] (X Y : TopologicallyFreeModule k g)
    {F : (PowerSeries (EnvelopingPower k g 2))ˣ} (hF : IsInvariantSeries F.val) :
    (BraidedPair.twistIso X Y hF).hom.series =
      (DrinfeldCategory.twistIso (toOfficial X) (toOfficial Y) F
        fun i => isInvariant_iff.1 (hF i)).hom.1 := by
  funext N
  refine Eq.trans ?_ (PowerSeries.coeff_extend _ _ N).symm
  change actSeries (pairAction X Y) F⁻¹.val N = _
  rw [pairAction_eq_act₂]
  rfl

end Published2.Links.TopologicallyFree
