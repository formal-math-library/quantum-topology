import Canon.FoamCategories.Webster.Decategorification

/-!
# The Reshetikhin–Turaev map of a diagram

The map of a diagram is that of the graphical calculus for every braiding that Lusztig's
construction describes and every ribbon twist with the values of the ribbon element: there is one
such pair. The map of a diagram of a link multiplies by the invariant of the link.

## Main results

* `FurtherNotions.Webster.eq_rtMap_iff`, `FurtherNotions.Webster.eq_linkInvariant_iff`
-/

open CategoryTheory FoamCat.Webster KLR QuantumGroup RibbonDiagramB

open scoped LaurentPolynomial TensorProduct

namespace FurtherNotions.Webster

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)

/-- **The Reshetikhin–Turaev map of a diagram involves no choice**: a linear map is this map exactly
when it is the map that the graphical calculus gives to the tangle for every braiding with the
values of the `R`-matrix on highest weight vectors and every ribbon twist with the values of the
ribbon element. -/
theorem eq_rtMap_iff {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    (T : Diagram r s) (f : Completion col r →ₗ[QSeries] Completion col s) :
    f = rtMap col T ↔ ∀ (_ : BraidedCategory (FreeLusztigRep (.simplyConnected C hC hN) _ S.q))
      (θ : 𝟭 (FreeLusztigRep (.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) ≅ 𝟭 _)
      (_ : FreeLusztigRep.IsRMatrixBraiding S.datum) (hθ : FreeLusztigRep.IsRibbonTwist S.datum θ),
      f = LinearMap.baseChange QSeries ((TensorCat.RibbonStructure.mk θ hθ.1).tangleCalculus.map
        (T.tangleClass col.obj)).hom.1 := by
  let hu := S.datum.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent S.qRoot_eq
  refine ⟨?_, fun h => h _ _ hu.exists.choose_spec.1 hu.exists.choose_spec.2⟩
  rintro rfl R θ hR hθ
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hu.unique (y₁ := (R, θ)) ⟨hR, hθ⟩ hu.exists.choose_spec)
  rfl

/-- **The invariant of a link is the scalar by which its Reshetikhin–Turaev map multiplies.** -/
theorem eq_linkInvariant_iff {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s) (x : QSeries) :
    x = linkInvariant col L ↔ ∀ a : QSeries,
      rtMap col L (a ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col r) =
        ((x * a) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col s) := by
  have key (a : QSeries) : rtMap col L (a ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col r) =
      ((linkInvariant col L * a) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹]) : Completion col s) := by
    let p : ℤ[T;T⁻¹] := rtHom col L (1 : ℤ[T;T⁻¹])
    show (a ⊗ₜ[ℤ[T;T⁻¹]] p : QSeries ⊗[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) =
      (algebraMap ℤ[T;T⁻¹] QSeries p * a) ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹])
    rw [← Algebra.smul_def, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  refine ⟨fun h a => h ▸ key a, fun h => ?_⟩
  have h1 := (h 1).symm.trans (key 1)
  rw [mul_one, mul_one] at h1
  exact (TensorProduct.rid ℤ[T;T⁻¹] QSeries).symm.injective h1

end FurtherNotions.Webster
