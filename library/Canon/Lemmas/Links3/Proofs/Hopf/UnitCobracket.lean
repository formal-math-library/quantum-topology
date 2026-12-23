/-
The skew part of a comultiplication to second order.
-/
import Canon.Lemmas.RingTheory.InfinitesimalTranslation
import Canon.Published3.Hopf.CotangentCobracket

/-!
# The cobracket at the unit of an affine group

The proofs take the skew part of the second order part of a comultiplication with respect to any
linear map `π` of the functions that satisfies the product rule at the unit.  Such a map is the
differential at the unit, followed by a linear map `φ` of the cotangent space, and the skew part is
the image under `φ ⊗ φ` of the Lie cobracket of the differential.

## Main results

* `Published3.Links.UnitCobracket.cobracketOf_unitDifferential`: the case of the differential.
* `Published3.Links.UnitCobracket.existsUnique_cobracketOf_eq`: the general case.
-/

namespace Published3.Links.UnitCobracket

open InfinitesimalTranslation TensorProduct

variable {k H V : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]

/-- A map with the product rule at the unit kills the constants. -/
theorem map_algebraMap_eq_zero {π : H →ₗ[k] V}
    (hπ : ∀ f g, π (f * g) = Bialgebra.counitAlgHom k H f • π g +
      Bialgebra.counitAlgHom k H g • π f) (c : k) : π (algebraMap k H c) = 0 := by
  have h := hπ 1 1
  rw [mul_one, map_one (Bialgebra.counitAlgHom k H), one_smul, left_eq_add] at h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

/-- **The skew part of the comultiplication** to second order is the Lie cobracket of the
differential. -/
theorem cobracketOf_unitDifferential (f : H) :
    cobracketOf (unitDifferential k H) (Bialgebra.comulAlgHom k H) f =
      cotangentCobracket k H (unitDifferential k H f) := by
  have h1 := map_algebraMap_eq_zero (unitDifferential_mul k H)
  have h : map (unitDifferential k H) (unitDifferential k H)
      (Coalgebra.comul (f - algebraMap k H (Coalgebra.counit f))) =
      map (unitDifferential k H) (unitDifferential k H) (Coalgebra.comul f) := by
    rw [map_sub, map_sub, Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply,
      map_tmul, h1, zero_tmul, sub_zero]
  exact (congrArg (fun z => z - TensorProduct.comm k _ _ z) h).symm

/-- Every cotangent vector at the unit is a differential. -/
theorem surjective_unitDifferential : Function.Surjective (unitDifferential k H) := fun x => by
  obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ x
  refine ⟨f, congrArg (RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent (Subtype.ext ?_)⟩
  exact (congrArg _ (congrArg (algebraMap k H) f.2)).trans (by rw [map_zero]; exact sub_zero _)

/-- A map with the product rule at the unit is the differential, followed by a linear map. -/
theorem exists_comp_unitDifferential_eq {π : H →ₗ[k] V}
    (hπ : ∀ f g, π (f * g) = Bialgebra.counitAlgHom k H f • π g +
      Bialgebra.counitAlgHom k H g • π f) :
    ∃ φ : UnitCotangent k H →ₗ[k] V, φ ∘ₗ unitDifferential k H = π := by
  have h0 : ∀ f : RingHom.ker (Bialgebra.counitAlgHom k H),
      Bialgebra.counitAlgHom k H f = 0 := fun f => f.2
  refine ⟨Ideal.Cotangent.lift
    (π ∘ₗ ((RingHom.ker (Bialgebra.counitAlgHom k H)).restrictScalars k).subtype) fun f g =>
      (hπ f g).trans (by rw [h0, h0, zero_smul, zero_smul, add_zero]), LinearMap.ext fun f => ?_⟩
  refine (map_sub π f _).trans ?_
  exact (congrArg _ (map_algebraMap_eq_zero hπ _)).trans (sub_zero _)

/-- **The skew part with respect to any map** with the product rule at the unit is the image of the
Lie cobracket. -/
theorem existsUnique_cobracketOf_eq {π : H →ₗ[k] V}
    (hπ : ∀ f g, π (f * g) = Bialgebra.counitAlgHom k H f • π g +
      Bialgebra.counitAlgHom k H g • π f) :
    ∃! φ : UnitCotangent k H →ₗ[k] V, φ ∘ₗ unitDifferential k H = π ∧
      ∀ f, cobracketOf π (Bialgebra.comulAlgHom k H) f =
        map φ φ (cotangentCobracket k H (unitDifferential k H f)) := by
  obtain ⟨φ, rfl⟩ := exists_comp_unitDifferential_eq hπ
  refine ⟨φ, ⟨rfl, fun f => ?_⟩, fun φ' h => LinearMap.ext fun x => ?_⟩
  · rw [← cobracketOf_unitDifferential, cobracketOf_apply, cobracketOf_apply, map_sub, map_comm,
      quadraticPart, map_comp]
    rfl
  · obtain ⟨f, rfl⟩ := surjective_unitDifferential x
    exact LinearMap.congr_fun h.1 f

end Published3.Links.UnitCobracket
