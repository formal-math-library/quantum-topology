/-
The functor of primitive elements is full.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingMaps
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitiveFunctor

/-!
# The functor of primitive elements is full

Let `B` be a bimonoid on `U(g)⟦ħ⟧` that reduces to `U(g)` modulo `ħ`.  It has the universal property
of the enveloping algebra of its Lie algebra of primitive elements: every morphism of Lie algebras
from the primitive elements to a monoid extends to `B`.  So morphisms of co-Poisson deformations of
enveloping algebras are the same as morphisms of Lie bialgebras between the primitive elements.

## Main results

* `FurtherTheorems.EtingofKazhdan.IsEnvelopingModH.exists_lift`: the universal property.
-/

universe u v

open CategoryTheory MonoidalCategory FormalHom
open FormalHom.SeriesModule (envObj)
open scoped TensorProduct MonObj

namespace FurtherTheorems.EtingofKazhdan

section Constant

variable {k : Type u} [CommRing k] {V W A : SeriesModule.{u, v} k}

/-- The constant term of a formal series. -/
def constTerm (x : (seriesRealisation k).obj V) : (constantRealisation k).obj V :=
  Series.coeff (V := V.carrier) x 0

/-- The constant term of a constant series. -/
@[simp]
theorem constTerm_constElt (v : V.carrier) : constTerm (constElt V v) = v := by
  change (Pi.single 0 v : ℕ → V.carrier) 0 = v
  exact Pi.single_eq_same _ _

/-- The constant term of the value of a morphism. -/
@[simp]
theorem constTerm_map (f : V ⟶ W) (x : (seriesRealisation k).obj V) :
    constTerm ((seriesRealisation k).map f x) = (constantRealisation k).map f (constTerm x) :=
  applySeries_zero _ _

/-- The constant term of a tensor product. -/
@[simp]
theorem constTerm_pair (x : (seriesRealisation k).obj V) (y : (seriesRealisation k).obj W) :
    constTerm ((seriesRealisation k).pair x y) =
      (constantRealisation k).pair (constTerm x) (constTerm y) :=
  (Series.coeff_tmul (k := k) (V := V.carrier) (W := W.carrier) x y 0).trans (by
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    rfl)

variable [MonObj A]

/-- The constant term of a product. -/
theorem constTerm_mul (x y : (seriesRealisation k).obj A) :
    constTerm (x * y) = constTerm x * constTerm y := by
  rw [Realisation.mul_def, constTerm_map, constTerm_pair, Realisation.mul_def]

/-- The constant term of the unit. -/
theorem constTerm_one : constTerm (1 : (seriesRealisation k).obj A) = 1 := by
  rw [Realisation.one_def, constTerm_map, Realisation.one_def]
  exact congrArg _ (constTerm_constElt (V := 𝟙_ (SeriesModule.{u, v} k)) _)

end Constant

section Lift

variable {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g] [BimonObj (envObj k g)]

/-- The constant term of a power in a deformation of `U(g)`. -/
theorem IsEnvelopingModH.constTerm_pow (h : IsEnvelopingModH k g)
    {x : (seriesRealisation k).obj (envObj k g)} {u : UniversalEnvelopingAlgebra k g}
    (hx : constTerm x = u) (m : ℕ) : constTerm (x ^ m) = u ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, constTerm_one, Realisation.one_def]
    exact h.one
  | succ m ih =>
    rw [pow_succ, pow_succ, constTerm_mul, Realisation.mul_def, ih, hx]
    exact LinearMap.congr_fun h.mul _

variable [Algebra ℚ k] {V B : SeriesModule.{u, v} k} [LieBialgObj V] [MonObj B]

/-- **The universal property of a deformation of `U(g)`.**  A morphism from the Lie algebra `V` to a
monoid that turns the bracket into the commutator extends to a morphism of monoids, if the inclusion
of `V` reduces to that of `g` in `U(g)`. -/
theorem IsEnvelopingModH.exists_lift (h : IsEnvelopingModH k g) (e : V.carrier ≃ₗ[k] g)
    {i : V ⟶ envObj k g} (hi : IsLieHom i)
    (hie : ∀ v, i.series 0 v = UniversalEnvelopingAlgebra.ι k (e v)) {f : V ⟶ B} (hf : IsLieHom f) :
    ∃ F : envObj k g ⟶ B, IsMonHom F ∧ i ≫ F = f := by
  obtain ⟨U, m, P, π, hπ⟩ : ∃ (U : SeriesModule.{u, v} k) (_ : MonObj U) (P : Enveloping V U)
      (π : UniversalEnvelopingAlgebra k g ≃ₗ[k] U.carrier), ∀ v m,
        (seriesRealisation k).map P.incl (constElt V v) ^ m =
          constElt U (π (UniversalEnvelopingAlgebra.ι k (e v) ^ m)) := by
    obtain ⟨m, P, -, hP⟩ := exists_enveloping (k := k) e
    exact ⟨envObj k g, m, P, LinearEquiv.refl k _, hP⟩
  obtain ⟨G, _, hG⟩ := P.exists_lift hi
  obtain ⟨F, _, hF⟩ := P.exists_lift hf
  have h1 : G.series 0 ∘ₗ π.toLinearMap = LinearMap.id := by
    refine LinearMap.ext_on_range (v := fun p : g × ℕ => UniversalEnvelopingAlgebra.ι k p.1 ^ p.2)
      (UniversalEnvelopingAlgebra.span_range_ι_pow k g) ?_
    rintro ⟨x, n⟩
    obtain ⟨v, rfl⟩ := e.surjective x
    have h2 := congrArg (fun x => constTerm ((seriesRealisation k).algHom G x)) (hπ v n)
    simp only [map_pow, Realisation.algHom_apply] at h2
    rw [← Realisation.map_comp, hG, h.constTerm_pow (u := UniversalEnvelopingAlgebra.ι k (e v))
      (by rw [constTerm_map, constTerm_constElt]; exact hie v), constTerm_map,
      constTerm_constElt] at h2
    exact h2.symm
  have : IsIso G := SeriesModule.isIso_of_bijective _ <| by
    have h2 : ⇑(G.series 0) = π.symm := funext fun x => by
      obtain ⟨y, rfl⟩ := π.surjective x
      exact (LinearMap.congr_fun h1 y).trans (π.symm_apply_apply y).symm
    rw [h2]
    exact π.symm.bijective
  have : IsMonHom (inv G) := inferInstanceAs (IsMonHom (asIso G).inv)
  refine ⟨inv G ≫ F, inferInstance, ?_⟩
  rw [← hG, Category.assoc, IsIso.hom_inv_id_assoc, hF]

end Lift

instance (k : Type u) [Field k] [CharZero k] : (primitiveFunctor.{u, v} k).Full :=
  full_primitiveFunctor fun A _ _ hf => by
    have := DivisionRing.toRatAlgebra (R := k)
    exact A.isEnvelopingModH.exists_lift (V := A.lieObj) ULift.moduleEquiv
      A.primitivePart.bracket_incl A.incl_series_zero hf

end FurtherTheorems.EtingofKazhdan
