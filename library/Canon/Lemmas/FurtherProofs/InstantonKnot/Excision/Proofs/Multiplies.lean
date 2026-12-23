/-
The top summand of a crosswise gluing is a tensor product.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Diffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Proofs.PastDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Proofs.PastInjective
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Proofs.PastMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.ExcisionModel
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# Excision

If two manifolds are cut along surfaces and glued crosswise, the top summand of the result is the
tensor product of those of the two manifolds.  The map is injective there, and the dimensions are
equal.

## Main result

* `FurtherProofs.InstantonKnot.Excision.multiplies`
-/

open scoped Manifold TensorProduct
open Set Module InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A bilinear map which is injective on a tensor product of subspaces is onto a subspace that is
not larger. -/
private theorem bijOn_lift {A P B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup P]
    [Module ℂ P] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B] {m : A →ₗ[ℂ] P →ₗ[ℂ] B}
    {S : Submodule ℂ A} {S' : Submodule ℂ P} {U : Submodule ℂ B}
    (hi : InjOn (TensorProduct.lift m) (Submodule.map₂ (TensorProduct.mk ℂ A P) S S'))
    (hm : ∀ x ∈ S, ∀ y ∈ S', m x y ∈ U) (hU : finrank ℂ U ≤ finrank ℂ S * finrank ℂ S') :
    BijOn (TensorProduct.lift m) (Submodule.map₂ (TensorProduct.mk ℂ A P) S S') U := by
  have h1 : Submodule.map₂ (TensorProduct.mk ℂ A P) S S' =
      LinearMap.range (TensorProduct.mapIncl S S') := (TensorProduct.range_mapIncl S S').symm
  have h2 : Function.Injective (TensorProduct.lift m ∘ₗ TensorProduct.mapIncl S S') := by
    refine fun x y h => TensorProduct.map_injective_of_flat_flat _ _ S.injective_subtype
      S'.injective_subtype (hi ?_ ?_ h) <;>
    exact h1 ▸ LinearMap.mem_range_self _ _
  have h3 : (Submodule.map₂ (TensorProduct.mk ℂ A P) S S').map (TensorProduct.lift m) ≤ U := by
    rw [Submodule.map_le_iff_le_comap]
    exact Submodule.map₂_le.2 hm
  have h4 := Submodule.eq_of_le_of_finrank_le h3 (by
    rw [h1, ← LinearMap.range_comp, LinearMap.finrank_range_of_inj h2, finrank_tensorProduct]
    exact hU)
  exact ⟨fun x hx => h3 (Submodule.mem_map_of_mem hx), hi, h4.ge⟩

/-- The map of an excision of slices. -/
private theorem Excision.exists_map (F : Values) (L : OperatorLaws) {A P B : FloerSlice}
    (E : Excision A.marked P.marked B.marked)
    (hE : ∀ {K : Marked} {θ : K.Y → ℂ}, IsOddSurface K.curve θ E.genus → IsProduct E.S θ →
      ∀ {a : FloerData K.orientation K.curve} (d : OrientationData a),
        finrank ℂ (topEigenspace (d.muOfMap θ) d.muPoint E.genus) ≤ 1) :
    ∃ m : A.homology →ₗ[ℂ] P.homology →ₗ[ℂ] B.homology,
      (∀ {θ₁ θ₂ θ}, IsCircleMap θ₁ → IsCircleMap θ₂ → IsCircleMap θ → E.Fits θ₁ θ₂ θ → ∀ x y,
        B.orientation.muOfMap θ (m x y) =
          m (A.orientation.muOfMap θ₁ x) y + m x (P.orientation.muOfMap θ₂ y)) ∧
      BijOn (TensorProduct.lift m) (Submodule.map₂ (TensorProduct.mk ℂ _ _) E.topLeft E.topRight)
        E.top ∧
      ∃ s, ∀ p q, ∀ x ∈ A.part p, ∀ y ∈ P.part q, m x y ∈ B.part (p + q + s) := by
  have h := E.exists_isModel L
  obtain ⟨C, e, h⟩ := h
  have J := C.nonempty_join.some
  have r := (SliceCrossing.nonempty_timeCut J).some
  have hW := r.exists_isPast
  obtain ⟨W, hW⟩ := hW
  have hm := h.exists_bilinear F L hW
  obtain ⟨m, hm, hmu, htop, hs⟩ := hm
  exact ⟨m, hmu, bijOn_lift (h.injOn F L hE hW hm) (fun x hx y _ => htop x hx y)
    (h.finrank_top_le F L hE), hs⟩

/-- **Excision**: the top summand of a crosswise gluing is the tensor product of those of its two
pieces. -/
theorem Excision.multiplies (F : Values) (L : OperatorLaws) {A P B : Marked} (E : Excision A P B)
    (hd : ∀ {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a)
      (x y : a.CriticalClass), ∃ p, d.HasParityDifference x y p)
    (hE : ∀ {K : Marked} {θ : K.Y → ℂ}, IsOddSurface K.curve θ E.genus → IsProduct E.S θ →
      ∀ {a : FloerData K.orientation K.curve} (d : OrientationData a),
        finrank ℂ (topEigenspace (d.muOfMap θ) d.muPoint E.genus) ≤ 1) : E.Multiplies := by
  intro a₁ d₁ a₂ d₂ a d
  obtain ⟨ε₁, h₁⟩ := L.exists_isParity d₁
  obtain ⟨ε₂, h₂⟩ := L.exists_isParity d₂
  obtain ⟨ε, h₀⟩ := L.exists_isParity d
  have hF (K : Marked) := SurgeryFrame.nonempty_orientedFrame K.orientation
  obtain ⟨m, hm, hm', s, hs⟩ := exists_map F L (A := .ofData d₁ h₁ (hF A))
    (P := .ofData d₂ h₂ (hF P)) (B := .ofData d h₀ (hF B)) E hE
  refine ⟨m, hm, hm', fun η₁ η₂ η k₁ k₂ k => ?_⟩
  obtain ⟨u₁, hu₁⟩ := exists_eq_add_of_isParity (hd d₁) k₁ h₁
  obtain ⟨u₂, hu₂⟩ := exists_eq_add_of_isParity (hd d₂) k₂ h₂
  obtain ⟨u, hu⟩ := exists_eq_add_of_isParity (hd d) k h₀
  refine ⟨u₁ + u₂ + s - u, fun p q x hx y hy => ?_⟩
  rw [parityPart_eq hu₁] at hx
  rw [parityPart_eq hu₂] at hy
  rw [parityPart_eq hu, show p + q + (u₁ + u₂ + s - u) + u = p + u₁ + (q + u₂) + s by ring]
  exact hs _ _ x hx y hy

end FurtherProofs.InstantonKnot
