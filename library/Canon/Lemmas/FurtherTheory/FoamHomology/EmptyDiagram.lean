/-
The foam homology of the empty diagram.
-/
import Canon.Lemmas.FoamCategories.CrossinglessChains
import Canon.Lemmas.FoamCategories.Lasagna.DiamondSpan

/-!
# The foam homology of the empty diagram

Over every ring of coefficients the homology of the empty diagram is free of rank one, in the
bidegree `(0, 0)`.

## Main results

* `FurtherTheory.FoamHomology.specialHomology_empty_equiv`: the bidegree `(0, 0)`.
* `FurtherTheory.FoamHomology.specialHomology_empty_subsingleton`: the others.
-/

open GlFoam GlFoam.Witness FoamCat
open scoped TensorProduct

namespace FurtherTheory.FoamHomology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (N : ℕ) (k : Type) [CommRing k]

/-- A functional on the chains of the empty diagram at zero with the value `1` on some chain of
degree `0`. -/
private theorem exists_functional :
    ∃ F : emptyDiagram.SpecialChain N ℤ k 0 →ₗ[k] k,
      ∃ v ∈ emptyDiagram.specialPart N ℤ k 0 0, F v = 1 := by
  obtain ⟨x, hx, ψ, hψ⟩ := Crossingless.exists_unit_functional N
  refine ⟨LinearMap.liftBaseChange k ((Int.castAddHom k).comp ψ).toIntLinearMap,
    (1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk x, Submodule.tmul_mem_baseChange_of_mem _ ⟨x, hx, rfl⟩, ?_⟩
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  show ((ψ (Submodule.Quotient.mk x) : ℤ) : k) = 1
  rw [hψ, Int.cast_one]

/-- In the bidegree `(0, 0)` the homology of the empty diagram is free of rank one. -/
theorem specialHomology_empty_equiv :
    Nonempty ((emptyDiagram.specialHomology N ℤ k 0 0 : Type) ≃ₗ[k] k) := by
  obtain ⟨e⟩ := Crossingless.nonempty_homology_crossingless N k emptyDiagram rfl 0 0
  obtain ⟨F, v, hv, hF⟩ := exists_functional N k
  obtain ⟨u, hu⟩ := Crossingless.exists_specialPart_empty_le N k
  have hspan : ∀ x ∈ emptyDiagram.specialPart N ℤ k 0 0, ∃ a : k, a • u = x := fun x hx =>
    Submodule.mem_span_singleton.1 (by simpa using hu 0 hx)
  obtain ⟨b, rfl⟩ := hspan v hv
  rw [map_smul, smul_eq_mul] at hF
  refine ⟨e.trans (LinearEquiv.ofBijective (F.comp (Submodule.subtype _)) ⟨?_, fun c => ?_⟩)⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    obtain ⟨a, ha⟩ := hspan x.1 x.2
    have h0 : a * F u = 0 := by
      have : F x.1 = 0 := hx
      rwa [← ha, map_smul, smul_eq_mul] at this
    have : a = 0 := by linear_combination b * h0 - a * hF
    rw [← ha, this, zero_smul]
    rfl
  · refine ⟨c • ⟨b • u, hv⟩, ?_⟩
    show F (c • b • u) = c
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hF, mul_one]

/-- In every other bidegree it is zero. -/
theorem specialHomology_empty_subsingleton {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    Subsingleton (emptyDiagram.specialHomology N ℤ k p.1 p.2 : Type) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨e⟩ := Crossingless.nonempty_homology_crossingless N k emptyDiagram rfl i j
  by_cases hi : i = 0
  · subst hi
    obtain ⟨u, hu⟩ := Crossingless.exists_specialPart_empty_le N k
    have h : emptyDiagram.specialPart N ℤ k 0 j = ⊥ := by
      simpa [show j ≠ 0 from fun h => hp (by rw [h])] using hu j
    exact (e.trans (LinearEquiv.ofEq _ _ h)).toEquiv.subsingleton
  · have := Crossingless.chain_subsingleton N ℤ emptyDiagram rfl hi
    have : Subsingleton (emptyDiagram.ReducedChain N ℤ i) :=
      (Submodule.Quotient.mk_surjective _).subsingleton
    exact e.toEquiv.subsingleton

end FurtherTheory.FoamHomology
