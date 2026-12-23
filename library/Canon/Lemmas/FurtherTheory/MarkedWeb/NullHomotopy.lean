import Canon.Lemmas.FurtherTheory.FoamCategories.MarkedWebHomotopy

/-!
# Null-homotopic maps are morphisms

A null-homotopic map is linear over the ring of the boundary, and between webs whose potentials
agree in that ring it is a morphism.
-/

open MvPolynomial

namespace FurtherTheory.MarkedWeb

open FoamCat FoamCat.MarkedWeb

variable {B : Type} {col : B → ℕ} {W W' : FoamCat.MarkedWeb B col} {k : Type} [CommRing k]
  {N : ℕ} {j : ℤ}

/-- A null-homotopic map is linear over the ring of the boundary. -/
theorem isBoundaryLinear_of_isNullHomotopic {f : W.Space k →ₗ[k] W'.Space k}
    (hf : IsNullHomotopic N f j) : IsBoundaryLinear f := by
  obtain ⟨h, hh, -, rfl⟩ := hf
  intro p x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    map_smul, hh p, smul_add]

/-- If both factorizations have one potential in the ring of the boundary, a null-homotopic map
is a morphism. -/
theorem isMorphism_of_isNullHomotopic {w : MvPolynomial W.BoundaryVar k}
    (hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w)
    (hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w)
    {f : W.Space k →ₗ[k] W'.Space k} (hf : IsNullHomotopic N f j) : IsMorphism N f j := by
  refine ⟨isBoundaryLinear_of_isNullHomotopic hf,
    FurtherTheory.isHomogeneous_of_isNullHomotopic hf, ?_⟩
  obtain ⟨h, hh, -, rfl⟩ := hf
  refine LinearMap.ext fun x => ?_
  have hd : ∀ y, W.differential k N (W.differential k N y) = W.boundaryInclusion k w • y :=
    fun y => hW ▸
      FoamCat.Koszul.linearCombination_linearCombination (W.rowLeft k N) (W.rowRight k) y
  have hd' : ∀ y, W'.differential k N (W'.differential k N y) =
      W'.boundaryInclusion k w • y := fun y =>
    hW' ▸ FoamCat.Koszul.linearCombination_linearCombination (W'.rowLeft k N) (W'.rowRight k) y
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.restrictScalars_apply, map_add,
    hd, hd', hh w]
  abel

end FurtherTheory.MarkedWeb
