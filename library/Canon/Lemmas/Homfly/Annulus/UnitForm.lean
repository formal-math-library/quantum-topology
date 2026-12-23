/-
The linear form with the value one on every link in the annulus.
-/
import Canon.Homfly.AistonMorton
import Canon.Homfly.AnnulusClosureMap
import Canon.Lemmas.Homfly.RowStabilizer

/-!
# The linear form with the value one on every link

For `v = x` and `z = x⁻¹ - x` the form with the value `1` on every framed link respects all the
relations of the skein of the annulus.  Composed with the closure it is the character with the
value `1` on every braid of each Hecke algebra.

## Main results

* `Homfly.Annulus.exists_unitForm`: the form and the characters.
* `Homfly.map_aistonMortonElement_of_row`, `Homfly.map_aistonMortonElement_of_column`: the
  character on the element of Aiston and Morton of a single row, or of a single column.
-/

open YoungDiagram Finset

namespace Homfly

variable {R : Type*} [CommRing R]

namespace Annulus

/-- For `v = x` and `z = x⁻¹ - x` a form is `1` on every closed braid and composed with the closure
it is a character. -/
theorem exists_unitForm (x v : Rˣ) (z : R) (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) :
    ∃ φ : ClosedSkein region x v z →ₗ[R] R,
      (∀ {n : ℕ} (β : Braid.BraidGroup n), φ (braidClosure x v z β) = 1) ∧
      ∀ n : ℕ, ∃ F : SkeinAlgebra R (↑x⁻¹ : R) z n →ₐ[R] R,
        (∀ β, F (SkeinAlgebra.ofBraid _ _ β) = 1) ∧ ∀ e, φ (closure x v z n e) = F e := by
  have hle : Submodule.span R
      (skeinRelators (thickening region) (IsSurfaceTangle region ∅ ∅) x v z ∪
        circleRelators region v z) ≤
      LinearMap.ker (Finsupp.linearCombination R fun _ => (1 : R)) := by
    refine Submodule.span_le.2 ?_
    rintro w ((⟨φ, Tp, Tm, Tz, -, -, -, -, -, -, rfl⟩ | ⟨φ, T, T', -, -, -, -, rfl⟩) |
      ⟨φ, T, T', -, -, -, -, rfl⟩) <;> simp [hz, hv]
  let φ : ClosedSkein region x v z →ₗ[R] R := Submodule.liftQ _ _ hle
  have hb : ∀ {n : ℕ} (β : Braid.BraidGroup n), φ (braidClosure x v z β) = 1 := fun β =>
    (Submodule.liftQ_apply _ _ _).trans (by simp)
  refine ⟨φ, hb, fun n => ?_⟩
  let G : MonoidAlgebra R (Braid.BraidGroup n) →ₐ[R] R := MonoidAlgebra.lift R R _ 1
  have hG : ∀ a b, skeinRel R (↑x⁻¹ : R) z n a b → G a = G b := by
    rintro a b ⟨i, rfl, rfl⟩
    simp [G, hz]
  let F : SkeinAlgebra R (↑x⁻¹ : R) z n →ₐ[R] R := RingQuot.liftAlgHom R ⟨G, hG⟩
  have hF : ∀ β, F (SkeinAlgebra.ofBraid _ _ β) = 1 := fun β =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R G hG _).trans (by simp [G])
  refine ⟨F, hF, fun e => ?_⟩
  let m : MonoidAlgebra R (Braid.BraidGroup n) →ₐ[R] SkeinAlgebra R (↑x⁻¹ : R) z n :=
    RingQuot.mkAlgHom R _
  obtain ⟨a, rfl⟩ : ∃ a, m a = e := RingQuot.mkAlgHom_surjective R _ e
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single β c =>
    rw [show MonoidAlgebra.single β c = c • MonoidAlgebra.of R _ β by simp, map_smul, map_smul,
      map_smul, map_smul]
    exact congrArg (c • ·)
      (((congrArg φ (closure_ofBraid x v z n β)).trans (hb β)).trans (hF β).symm)

end Annulus

open scoped Classical in
/-- A character that is `1` on braids takes the element of Aiston and Morton to the product of
the two weighted counts of stabilisers. -/
theorem map_aistonMortonElement (x s : Rˣ) (μ : YoungDiagram)
    (F : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card →ₐ[R] R)
    (hF : ∀ β, F (SkeinAlgebra.ofBraid _ _ β) = 1) :
    F (aistonMortonElement x s μ) =
      (∑ π ∈ Finset.univ.filter (fun π => π ∈ μ.transpose.rowStabilizer (card_cells_transpose μ)),
        (-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π) *
      ∑ π ∈ Finset.univ.filter (fun π => π ∈ μ.rowStabilizer (rfl : μ.cells.card = μ.cells.card)),
        (↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π := by
  let m : MonoidAlgebra R (Braid.BraidGroup μ.cells.card) →ₐ[R]
      SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card := RingQuot.mkAlgHom R _
  have hs : ∀ β c, F (m (MonoidAlgebra.single β c)) = c := fun β c => by
    rw [show MonoidAlgebra.single β c = c • MonoidAlgebra.of R _ β by simp, map_smul, map_smul]
    exact (congrArg (c • ·) (hF β)).trans (mul_one c)
  show F (m _) = _
  simp only [aistonMortonSum, rowSum, map_mul, map_sum, hs, mul_one, one_mul]

/-- The character on the symmetriser of a single row. -/
theorem map_aistonMortonElement_of_row (x s : Rˣ) (μ : YoungDiagram) (hμ : ∀ c ∈ μ, c.1 = 0)
    (F : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card →ₐ[R] R)
    (hF : ∀ β, F (SkeinAlgebra.ofBraid _ _ β) = 1) :
    F (aistonMortonElement x s μ) =
      ∑ π : Equiv.Perm (Fin μ.cells.card), (↑(x⁻¹ * s) : R) ^ Garside.Perm.invCount π := by
  classical
  rw [map_aistonMortonElement x s μ F hF, filter_rowStabilizer_of_row _ hμ,
    filter_rowStabilizer_of_column _ fun c hc => hμ c.swap (by simpa [mem_transpose] using hc),
    Finset.sum_singleton, Garside.Perm.invCount_one, pow_zero, one_mul]

/-- The character on the antisymmetriser of a single column. -/
theorem map_aistonMortonElement_of_column (x s : Rˣ) (μ : YoungDiagram) (hμ : ∀ c ∈ μ, c.2 = 0)
    (F : SkeinAlgebra R (↑x⁻¹ : R) ((s : R) - ↑s⁻¹) μ.cells.card →ₐ[R] R)
    (hF : ∀ β, F (SkeinAlgebra.ofBraid _ _ β) = 1) :
    F (aistonMortonElement x s μ) =
      ∑ π : Equiv.Perm (Fin μ.cells.card), (-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π := by
  classical
  rw [map_aistonMortonElement x s μ F hF, filter_rowStabilizer_of_column _ hμ,
    filter_rowStabilizer_of_row _ fun c hc => hμ c.swap (by simpa [mem_transpose] using hc),
    Finset.sum_singleton, Garside.Perm.invCount_one, pow_zero, mul_one]

end Homfly
