import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.LineClosure
import Mathlib.RingTheory.IsTensorProduct

/-!
# Generic fibres of smooth algebras

A smooth algebra over a normal domain is integrally closed in its generic fibre. So the closure of a
line in the algebra is the closure of the line in the generic fibre. We also collect what we need
about base changes.

## Main results

* `isIntegrallyClosedIn_of_isPushout`: smooth algebras are integrally closed in the generic fibre.
* `map_lineClosure`: the closure of a line.
* `exists_isPushout_of_isPushout`: base changes in steps.
-/

open Polynomial TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- An extension in which `B` is integrally closed has the same closure of a line. -/
theorem map_lineClosure {V B : Type*} (F : Type*) [CommRing V] [CommRing B] [CommRing F]
    [Algebra V B] [Algebra V F] [Algebra B F] [IsScalarTower V B F] [IsIntegrallyClosedIn B F]
    (t : B) :
    (lineClosure V t).map (IsScalarTower.toAlgHom V B F) = lineClosure V (algebraMap B F t) := by
  have hr : Set.range (algebraMap (Algebra.adjoin V {t}) F) =
      Set.range (algebraMap (Algebra.adjoin V {algebraMap B F t}) F) := by
    have h := AlgHom.map_adjoin_singleton (IsScalarTower.toAlgHom V B F) t
    rw [Subalgebra.setRange_algebraMap, ← IsScalarTower.coe_toAlgHom' V B F, ← h,
      Subalgebra.coe_map]
    exact Set.ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨x, x.2, hx⟩, fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, hy⟩⟩
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨b, hb, rfl⟩
    exact isIntegral_of_range_subset
      (IsIntegral.map (IsScalarTower.toAlgHom (Algebra.adjoin V {t}) B F) hb) hr.le
  · have hy' : IsIntegral (Algebra.adjoin V {t}) y := isIntegral_of_range_subset hy hr.ge
    obtain ⟨b, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 (hy'.tower_top (A := B))
    exact ⟨b, (isIntegral_algebraMap_iff (IsIntegralClosure.algebraMap_injective B B F)).1 hy', rfl⟩

/-- A smooth algebra over a normal domain is integrally closed in its generic fibre. -/
theorem isIntegrallyClosedIn_of_isPushout (V Q B F : Type*) [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [Field Q] [Algebra V Q] [IsFractionRing V Q] [CommRing B] [Algebra V B]
    [Algebra.Smooth V B] [CommRing F] [Algebra V F] [Algebra Q F] [IsScalarTower V Q F]
    [Algebra B F] [IsScalarTower V B F] [Algebra.IsPushout V Q B F] : IsIntegrallyClosedIn B F := by
  let e := Algebra.IsPushout.equiv V Q B F
  have he (b : B) : e (1 ⊗ₜ b) = algebraMap B F b := by
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  refine isIntegrallyClosedIn_iff.2 ⟨fun b c h ↦ ?_, fun {x} hx ↦ ?_⟩
  · rw [← he, ← he] at h
    exact Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective V Q)
      (e.injective h)
  · obtain ⟨z, hz⟩ := StatementNotions.EtaleCohomology.exists_one_tmul_eq_of_isIntegralElem
      (R := V) (S := B) (F := Q) (v := e.symm x) (by
        obtain ⟨p, hp, h⟩ := hx
        refine ⟨p, hp, e.injective ?_⟩
        rw [map_zero, ← h]
        refine (hom_eval₂ p _ (e : Q ⊗[V] B →+* F) _).trans ?_
        congr 1
        · exact RingHom.ext he
        · exact e.apply_symm_apply x)
    exact ⟨z, by rw [← he, hz, e.apply_symm_apply]⟩

/-- An algebra is étale over its base if it is a generic fibre. -/
theorem formallyEtale_of_isPushout (V Q B F : Type*) [CommRing V] [CommRing Q] [Algebra V Q]
    [IsFractionRing V Q] [CommRing B] [Algebra V B] [CommRing F] [Algebra V F] [Algebra Q F]
    [IsScalarTower V Q F] [Algebra B F] [IsScalarTower V B F] [h : Algebra.IsPushout V Q B F] :
    Algebra.FormallyEtale B F := by
  have : Algebra.FormallyEtale V Q := .of_isLocalization (nonZeroDivisors V)
  have := h.symm
  exact .of_equiv (Algebra.IsPushout.equiv V B Q F)

/-- Base changes of étale algebras are étale. -/
theorem etale_of_isPushout (S S' E B : Type*) [CommRing S] [CommRing S'] [CommRing E] [CommRing B]
    [Algebra S S'] [Algebra S E] [Algebra S B] [Algebra S' B] [Algebra E B] [IsScalarTower S S' B]
    [IsScalarTower S E B] [Algebra.IsPushout S S' E B] [Algebra.Etale S E] : Algebra.Etale S' B :=
  .of_equiv (Algebra.IsPushout.equiv S S' E B)

/-- A base change of `E` to `Q` is one of every base change of `E` to a ring between. -/
theorem exists_isPushout_of_isPushout {S S' Q E B F : Type*} [CommRing S] [CommRing S'] [CommRing Q]
    [CommRing E] [CommRing B] [CommRing F] [Algebra S S'] [Algebra S' Q] [Algebra S Q]
    [IsScalarTower S S' Q] [Algebra S E] [Algebra S B] [Algebra S' B] [Algebra E B]
    [IsScalarTower S S' B] [IsScalarTower S E B] [Algebra.IsPushout S S' E B] [Algebra S F]
    [Algebra S' F] [Algebra Q F] [Algebra E F] [IsScalarTower S Q F] [IsScalarTower S' Q F]
    [IsScalarTower S E F] [Algebra.IsPushout S Q E F] : ∃ (_ : Algebra B F)
      (_ : IsScalarTower S' B F), Algebra.IsPushout S' Q B F := by
  have : IsScalarTower S S' F := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply S Q F, IsScalarTower.algebraMap_apply S S' Q,
      ← IsScalarTower.algebraMap_apply S' Q F]
  let i := IsScalarTower.toAlgHom S S' F
  let j := IsScalarTower.toAlgHom S E F
  let f : B →ₐ[S] F := Algebra.pushoutDesc B i j fun _ _ ↦ mul_comm _ _
  let := f.toAlgebra
  have : IsScalarTower S' B F := .of_algebraMap_eq fun x ↦
    (Algebra.pushoutDesc_left B i j (fun _ _ ↦ mul_comm _ _) x).symm
  have : IsScalarTower E B F := .of_algebraMap_eq fun x ↦
    (Algebra.pushoutDesc_right B i j (fun _ _ ↦ mul_comm _ _) x).symm
  have : IsScalarTower S B F := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  exact ⟨inferInstance, inferInstance, (Algebra.IsPushout.comp_iff S S' E B).1 inferInstance⟩

attribute [local instance] Polynomial.algebra in
/-- Rational functions over the field of fractions of `V` are fractions of polynomials over `V`. -/
theorem isFractionRing_polynomial (V K Q : Type*) [CommRing V] [IsDomain V] [Field K] [Algebra V K]
    [IsFractionRing V K] [Field Q] [Algebra K[X] Q] [IsFractionRing K[X] Q] [Algebra V[X] Q]
    [IsScalarTower V[X] K[X] Q] : IsFractionRing V[X] Q := by
  have := Polynomial.isLocalization (nonZeroDivisors V) K
  have h := IsLocalization.localization_localization_isLocalization_of_has_all_units
    ((nonZeroDivisors V).map C) (nonZeroDivisors K[X]) Q fun x hx ↦ hx.mem_nonZeroDivisors
  have hM : (nonZeroDivisors K[X]).comap (algebraMap V[X] K[X]) = nonZeroDivisors V[X] := by
    ext p
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, mem_nonZeroDivisors_iff_ne_zero]
    exact Polynomial.map_ne_zero_iff (IsFractionRing.injective V K)
  rwa [hM] at h

end ComparisonTheorems.GeometricCanonicalBasis
