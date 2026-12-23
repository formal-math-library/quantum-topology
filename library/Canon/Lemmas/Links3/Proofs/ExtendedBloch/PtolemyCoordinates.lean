import Canon.Lemmas.ExtendedBloch.CuspVectors
import Canon.Lemmas.ExtendedBloch.Decorated.StrongDecoration
import Canon.Ptolemy.Decoration

/-!
# Ptolemy coordinates as determinants of vectors up to sign

A coset of the upper unitriangular matrices in `SL(2, ℂ)` has a first column. The proofs take this
column up to sign and compute determinants of representing vectors. These determinants are the
Ptolemy coordinates of a decorated representation in `SL(2, ℂ)`, up to the signs of the vectors.

## Main results

* `Published3.Links.PtolemyCoordinates.hasCoordinates_iff`: numbers are the Ptolemy coordinates if
  and only if they agree with the determinants of the proofs up to these signs.
-/

noncomputable section

open DecoratedSimplex
open scoped MatrixGroups

namespace Published3.Links.PtolemyCoordinates

/-- The middle of an edge of a tetrahedron, as an integral point. -/
def middle (i j : Fin 4) (h : i ≠ j) : Ptolemy.Index 2 :=
  Ptolemy.SubsimplexIndex.point ⟨0, by simp⟩ i j h

/-- Every integral point other than a vertex is the middle of an edge. -/
theorem exists_eq_middle (p : Ptolemy.Index 2) : ∃ i j, ∃ h : i < j, p = middle i j h.ne := by
  have hlt : ∀ k, p.1 k < 2 := fun k => lt_of_le_of_ne ((Finset.single_le_sum
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans p.2.1.le) (p.2.2 k)
  obtain ⟨i, j, h, hp⟩ := (by decide : ∀ q : Fin 4 → Fin 2, ∑ k, (q k : ℕ) = 2 →
    ∃ i j, i < j ∧ ∀ k, (q k : ℕ) = 0 + (if k = i then 1 else 0) + if k = j then 1 else 0)
    (fun k => ⟨p.1 k, hlt k⟩) p.2.1
  exact ⟨i, j, h, Subtype.ext (funext hp)⟩

/-- The matrix of the first columns. -/
theorem columnsMatrix_middle (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin 4} (h : i < j) :
    Ptolemy.columnsMatrix A (middle i j h.ne).1 (middle i j h.ne).2.1 =
      !![A i 0 0, A j 0 0; A i 1 0, A j 1 0] := by
  ext r k
  fin_cases i <;> fin_cases j <;>
    first | exact absurd h (by decide) | fin_cases r <;> fin_cases k <;> rfl

variable {Y : Type*} [TopologicalSpace Y] {τ : Type*} {g : TetrahedralGluing τ}
  {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y}

/-- **The determinants of vectors up to sign.** Numbers are the Ptolemy coordinates of a decorated
representation in `SL(2, ℂ)` if and only if they are the determinants of the vectors that represent
the first columns up to sign, with the signs `r i` of these vectors taken into account. -/
theorem hasCoordinates_iff (d : Ptolemy.DecoratedRepresentation g ι y₀ 2)
    (c : τ → Ptolemy.Index 2 → ℂ) :
    d.HasCoordinates c ↔ ∀ t ξ (A : Fin 4 → SL(2, ℂ)),
      (∀ i, (A i : SL(2, ℂ) ⧸ Ptolemy.unipotentSubgroup 2) = d.coset t ξ i) →
        ∀ r : Fin 4 → ℂ, (∀ i, (SignedVec.cusp (A i)).rep = r i • (A i 0 0, A i 1 0)) →
          ∀ i j (h : i < j), StrongFlattening.repDet (fun i => SignedVec.cusp (A i)) i j =
            r i * r j * c t (middle i j h.ne) := by
  have key : ∀ (A : Fin 4 → SL(2, ℂ)) (r : Fin 4 → ℂ),
      (∀ i, (SignedVec.cusp (A i)).rep = r i • (A i 0 0, A i 1 0)) → ∀ i j (h : i < j),
        StrongFlattening.repDet (fun i => SignedVec.cusp (A i)) i j = r i * r j *
          (Ptolemy.columnsMatrix (fun i => (A i).1) _ (middle i j h.ne).2.1).det := by
    intro A r hr i j h
    rw [columnsMatrix_middle _ h, StrongFlattening.repDet, if_pos h.le, hr, hr, area_smul_smul,
      CrossRatioCocycle.area, Matrix.det_fin_two_of]
    ring
  constructor
  · intro hc t ξ A hA r hr i j h
    rw [hc t ξ A hA, key A r hr i j h]
  · intro hc t ξ A hA p
    obtain ⟨i, j, h, rfl⟩ := exists_eq_middle p
    have hex : ∀ i, ∃ r : ℂ, r ≠ 0 ∧ (SignedVec.cusp (A i)).rep = r • (A i 0 0, A i 1 0) := by
      intro i
      obtain ⟨r, hr, h⟩ := SignedVec.rep_mk _ (act_ne_zero (A i) (v := (1, 0)) (by simp))
      refine ⟨r, by rcases hr with rfl | rfl <;> simp, h.trans ?_⟩
      simp [act]
    choose r hr0 hr using hex
    have h1 := hc t ξ A hA r hr i j h
    rw [key A r hr i j h] at h1
    exact (mul_left_cancel₀ (mul_ne_zero (hr0 i) (hr0 j)) h1).symm

end Published3.Links.PtolemyCoordinates
