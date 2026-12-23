/-
Homomorphisms from the formal series over an enveloping algebra to complete algebras.
-/
import Canon.Lemmas.Hadic.FormalSeriesLift
import Canon.Lemmas.Lie.Hopf.Antipode
import Canon.Lie.EnvelopingTensorPower

/-!
# Homomorphisms out of `U(g)[[h]]`

For a Lie algebra `g` over a commutative ring `k`, homomorphisms of algebras over `k⟦X⟧` from
the algebra `U(g)[[h]]` of formal series to a complete algebra `N` correspond to the maps
`g → N` that are linear over the constants and carry brackets to commutators:

* `UniversalEnvelopingAlgebra.formalSeries_algHom_ext`: two homomorphisms to a separated
  algebra that agree on the constant series of the elements of `g` are equal;
* `UniversalEnvelopingAlgebra.exists_algHom_formalSeries_of_lie`: a map `g → N` of this kind
  extends to `U(g)[[h]]`.

The file also records that endomorphisms of `g` with commuting images induce endomorphisms of
`U(g)` and of `U(g)[[h]]` with commuting images, and that a homomorphism out of `U(g)[[h]]`
that sends `h` to a multiple of `X` kills the eigenvectors of `ad h` with invertible eigenvalue
(`UniversalEnvelopingAlgebra.formalSeries_algHom_const_ι_eq_zero`).
-/

open PowerSeries

attribute [local instance] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The constant series of a bracket of elements of `g` is the commutator of the constant
series. -/
theorem const_ι_lie (x y : g) :
    (Hadic.FormalSeries.const (ι k ⁅x, y⁆) :
        Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) =
      Hadic.FormalSeries.const (ι k x) * Hadic.FormalSeries.const (ι k y) -
        Hadic.FormalSeries.const (ι k y) * Hadic.FormalSeries.const (ι k x) := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]

/-- The constant series of a scalar of `k` is the image of the constant power series. -/
theorem const_algebraMap (c : k) :
    (Hadic.FormalSeries.const (algebraMap k (UniversalEnvelopingAlgebra k g) c) :
        Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) =
      algebraMap k⟦X⟧ (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) (C c) := by
  apply Hadic.FormalSeries.toPowerSeries.injective
  rw [Hadic.FormalSeries.toPowerSeries_const, Hadic.FormalSeries.algebraMap_apply, map_C]

section Hom

variable {N : Type*} [Ring N] [Algebra k⟦X⟧ N]

/-- Two homomorphisms of algebras over `k⟦X⟧` from `U(g)[[h]]` to a separated algebra that
agree on the constant series of the elements of `g` are equal. -/
theorem formalSeries_algHom_ext [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N]
    {Φ Ψ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] N}
    (h : ∀ x : g, Φ (Hadic.FormalSeries.const (ι k x)) = Ψ (Hadic.FormalSeries.const (ι k x))) :
    Φ = Ψ := by
  refine Hadic.FormalSeries.algHom_ext fun a => ?_
  induction a using induction_on with
  | algebraMap c => rw [const_algebraMap, AlgHom.commutes, AlgHom.commutes]
  | ι x => exact h x
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- A map `l` from `g` to a complete algebra `N` over `k⟦X⟧` that is additive, linear over the
constants and carries brackets to commutators extends to a homomorphism of algebras over
`k⟦X⟧` from `U(g)[[h]]` to `N`: the constant series of `x` goes to `l x`. -/
theorem exists_algHom_formalSeries_of_lie [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) N]
    (l : g →+ N) (hsmul : ∀ (c : k) (x : g), l (c • x) = (C c : k⟦X⟧) • l x)
    (hlie : ∀ x y : g, l ⁅x, y⁆ = l x * l y - l y * l x) :
    ∃ Φ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] N,
      ∀ x : g, Φ (Hadic.FormalSeries.const (ι k x)) = l x := by
  let _ : Algebra k N := Algebra.compHom N (C : k →+* k⟦X⟧)
  let f : g →ₗ⁅k⁆ N :=
    { toFun := l
      map_add' := map_add l
      map_smul' := fun c x => hsmul c x
      map_lie' := fun {x y} => hlie x y }
  have hf : ∀ c : k, (lift k f : UniversalEnvelopingAlgebra k g →+* N)
      (algebraMap k (UniversalEnvelopingAlgebra k g) c) = algebraMap k⟦X⟧ N (C c) := fun c =>
    (AlgHom.commutes (lift k f) c).trans rfl
  exact ⟨Hadic.FormalSeries.liftHom _ hf, fun x =>
    (Hadic.FormalSeries.liftHom_const _ hf _).trans (lift_ι_apply k f x)⟩

/-- A homomorphism of algebras over `k⟦X⟧` from `U(g)[[h]]` to a separated algebra that sends
the constant series of `h` to a multiple of `X` kills the constant series of every eigenvector
`e` of `ad h` whose eigenvalue is a unit: `⁅h, e⁆ = u • e` gives
`θ(h) θ(e) - θ(e) θ(h) = u θ(e)`. -/
theorem formalSeries_algHom_const_ι_eq_zero [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N]
    (θ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] N) {h e : g} {u : k}
    (hu : IsUnit u) (hhe : ⁅h, e⁆ = u • e) {a : N}
    (ha : θ (Hadic.FormalSeries.const (ι k h)) = (X : k⟦X⟧) • a) :
    θ (Hadic.FormalSeries.const (ι k e)) = 0 := by
  have key : θ (Hadic.FormalSeries.const (ι k ⁅h, e⁆)) =
      θ (Hadic.FormalSeries.const (ι k h)) * θ (Hadic.FormalSeries.const (ι k e)) -
        θ (Hadic.FormalSeries.const (ι k e)) * θ (Hadic.FormalSeries.const (ι k h)) := by
    rw [const_ι_lie, map_sub, map_mul, map_mul]
  refine Hadic.eq_zero_of_smul_mul_sub_eq_smul (X : k⟦X⟧) (hu.map (C : k →+* k⟦X⟧)) (a := a) ?_
  rw [← ha, ← key, hhe, map_smul (ι k), Hadic.FormalSeries.const_smul, map_smul]

end Hom

section Commute

variable {g' : Type*} [LieRing g'] [LieAlgebra k g']

/-- Homomorphisms `φ`, `φ'` from `g'` to `g` with `⁅φ x, φ' y⁆ = 0` for all `x`, `y` induce
homomorphisms of enveloping algebras with commuting values. -/
theorem commute_lift_ι_comp (φ φ' : g' →ₗ⁅k⁆ g) (h : ∀ x y, ⁅φ x, φ' y⁆ = 0)
    (a b : UniversalEnvelopingAlgebra k g') :
    Commute (lift k ((ι k).comp φ) a) (lift k ((ι k).comp φ') b) := by
  refine lift_commute _ _ (fun x y => ?_) a b
  have h1 : ι k ⁅φ x, φ' y⁆ = 0 := by rw [h, map_zero]
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_eq_zero] at h1
  exact h1

/-- Homomorphisms `φ`, `φ'` from `g'` to `g` with `⁅φ x, φ' y⁆ = 0` for all `x`, `y` induce
homomorphisms of the algebras of formal series over the enveloping algebras with commuting
values. -/
theorem commute_formalSeries_map (φ φ' : g' →ₗ⁅k⁆ g) (h : ∀ x y, ⁅φ x, φ' y⁆ = 0)
    (a b : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g')) :
    Commute (Hadic.FormalSeries.map (lift k ((ι k).comp φ)) a)
      (Hadic.FormalSeries.map (lift k ((ι k).comp φ')) b) :=
  Hadic.FormalSeries.commute_map_map _ _ (commute_lift_ι_comp φ φ' h) a b

/-- The map of formal series induced by a homomorphism `φ` of Lie algebras carries the constant
series of `x` to the constant series of `φ x`. -/
theorem formalSeries_map_const_ι (φ : g' →ₗ⁅k⁆ g) (x : g') :
    Hadic.FormalSeries.map (lift k ((ι k).comp φ)) (Hadic.FormalSeries.const (ι k x)) =
      Hadic.FormalSeries.const (ι k (φ x)) := by
  rw [Hadic.FormalSeries.map_const, lift_ι_apply]
  rfl

end Commute

end UniversalEnvelopingAlgebra
