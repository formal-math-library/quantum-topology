/-
Lemmas only: hat grid homology over the integers determines that over every ring.
-/
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.Grid.PrimeCoefficients
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.SupportedExtension

/-!
# Grid homology over every ring

The hat complex of a grid diagram with signs has finitely many generators in every bidegree, and
its differential over a ring has the entries of the integral one.  So a finite complex that has the
integral hat groups in every bidegree, up to a shift, has over every ring the groups of the grid.

## Main results

* `FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv_gridHomology_of_int`.
-/

open Function Finsupp

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {G₀ : Type*} [Finite G₀] {N : G₀ → ℤ × ℤ} {δ : (G₀ →₀ ℤ) →ₗ[ℤ] (G₀ →₀ ℤ)}
  {R : Type*} [CommRing R] {δR : (G₀ →₀ R) →ₗ[R] (G₀ →₀ R)}

/-- The generators of one bidegree of the hat complex of a grid. -/
def hatGenerators {n : ℕ} (E : Grid.Diagram n) (i : Fin n) (b : ℤ × ℤ) :
    Set (Equiv.Perm (Fin n) × (Fin n → ℕ)) :=
  {g | (∀ j ∈ ({i} : Finset (Fin n)), g.2 j = 0) ∧ E.generatorDegree g = (b.1, fun _ => (b.2 : ℚ))}

/-- The hat complex of a grid is a complex. -/
theorem isComplex_hatGenerators {n : ℕ} (E : Grid.Diagram n) (S : Grid.SignAssignment n)
    (i : Fin n) : IsComplex (E.gridBoundary ℤ S.sign {i})
      (fun b => supported ℤ ℤ (hatGenerators E i b)) (1, 0) where
  map_mem := by
    rintro _ b rfl v hv
    refine E.gridBoundary_mem_gradedPiece ℤ S.sign {i} (d := b.1) (s := fun _ => (b.2 : ℚ)) ?_
    simpa [hatGenerators, Grid.Diagram.gradedPiece] using hv
  sq _ v _ := LinearMap.congr_fun (E.gridBoundary_comp_gridBoundary ℤ S.sign {i}) v

/-- **Over every ring.**  A finite complex with the integral hat groups of a grid in every
bidegree, up to a shift, has those over every ring. -/
theorem nonempty_supportedHomology_linearEquiv_gridHomology_of_int
    (hδ : IsComplex δ (fun b => supported ℤ ℤ {x | N x = b}) (1, 0))
    (hR : ∀ x y, δR (single x 1) y = ((δ (single x 1) y : ℤ) : R)) {n : ℕ} {E : Grid.Diagram n}
    (S : Grid.SignAssignment n) (i : Fin n) {c : ℤ × ℤ}
    (h : ∀ b : ℤ × ℤ, Nonempty (supportedHomology δ {x | N x = b + c} {x | N x = b + c + (1, 0)} ≃+
      E.gridHomology ℤ S.sign {i} b.1 fun _ => (b.2 : ℚ))) (b : ℤ × ℤ) :
    Nonempty (supportedHomology δR {x | N x = b + c} {x | N x = b + c + (1, 0)} ≃ₗ[R]
      E.gridHomology R S.sign {i} b.1 fun _ => (b.2 : ℚ)) := by
  have hshift : ∀ b : ℤ × ℤ, {x | N x = b + c + (1, 0)} = {x | N x = b + (1, 0) + c} := fun b => by
    rw [add_right_comm]
  have hgrid : ∀ b : ℤ × ℤ, hatGenerators E i (b + (1, 0)) = {g |
      (∀ j ∈ ({i} : Finset (Fin n)), g.2 j = 0) ∧
        E.generatorDegree g = (b.1 + 1, fun _ => (b.2 : ℚ))} := fun b => by simp [hatGenerators]
  have hδ' : IsComplex δ (fun b => supported ℤ ℤ {x | N x = b + c}) (1, 0) := {
    map_mem := by
      rintro _ b rfl v hv
      exact hδ.map_mem _ (b + c) (add_right_comm _ _ _) v hv
    sq := fun b v hv => hδ.sq (b + c) v hv }
  have key := nonempty_supportedHomology_linearEquiv (R := R) (e := ((1, 0) : ℤ × ℤ))
    (T := fun b : ℤ × ℤ => {x | N x = b + c}) (T' := hatGenerators E i) (d := δ)
    (d' := E.gridBoundary ℤ S.sign {i}) (δ := δR) (δ' := E.gridBoundary R S.sign {i})
    (fun b => Set.toFinite _)
    (fun b => (E.finite_setOf_generatorDegree_eq b.1 fun _ => (b.2 : ℚ)).subset fun g hg => hg.2)
    hδ' (isComplex_hatGenerators E S i) (by simpa using hR) (fun x y => ?_) (fun b => ?_) b
  · rw [hshift]
    have e := key.some
    rw [hgrid] at e
    exact ⟨e⟩
  · have h := DFunLike.congr_fun (E.mapRange_gridBoundary_castAddHom R S {i} (single x 1)) y
    simpa using h.symm
  · have e : supportedHomology δ {x | N x = b + c} {x | N x = b + c + (1, 0)} ≃ₗ[ℤ]
        E.gridHomology ℤ S.sign {i} b.1 fun _ => (b.2 : ℚ) := (h b).some.toIntLinearEquiv
    rw [hshift] at e
    rw [hgrid]
    exact ⟨e⟩

end FurtherNotions.SignedKnotFloer

end
