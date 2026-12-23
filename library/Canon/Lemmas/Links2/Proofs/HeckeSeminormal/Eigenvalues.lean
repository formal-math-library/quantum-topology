/-
Elements of Hecke algebras that act as scalars on the simple modules.
-/
import Canon.Lemmas.LMOV.Congruence.Theta
import Canon.Lemmas.Links2.Proofs.HeckeSeminormal.Character
import Canon.Published2.HeckeSeminormal.Eigenvalues

/-!
# Eigenvalues of elements of Hecke algebras

In the proofs an element `y` of a Hecke algebra has the value `ω ν` at a Young diagram `ν` if
multiplication by `y` multiplies the character of `ν` by `ω ν`. Officially `y` has the eigenvalue
`ω ν` if it acts on the simple module of `ν` as this scalar. The two notions agree.

## Main result

* `Published2.Links.HeckeSeminormal.hasValue_iff_hasEigenvalues`
-/

noncomputable section

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
open Published2.HeckeSeminormal

namespace Published2.Links.HeckeSeminormal

/-- The images of the elements over a ring span the Hecke algebra over a field. -/
theorem span_range_mapUnit {R K : Type*} [CommRing R] [Field K] (f : R →+* K) (t : Rˣ) (n : ℕ) :
    Submodule.span K (Set.range (mapUnit f t n)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [Algebra.algebraMap_eq_smul_one, ← map_one (mapUnit f t n)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  | gen i => exact Submodule.subset_span ⟨_, mapUnit_T f t i⟩
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | mul x y hx hy =>
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a * b, map_mul _ a b⟩

/-- Every matrix is the value of the seminormal representation at some element. -/
theorem representation_surjective {R : Type*} [CommRing R] {t : Rˣ} (ht : Admissible t) {n : ℕ}
    {μ : YoungDiagram} : Function.Surjective (representation ht n μ) := by
  classical
  refine AlgHom.range_eq_top _ |>.1 (eq_top_iff.2 fun M _ => ?_)
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun U _ => Subalgebra.sum_mem _ fun V _ => ?_
  have h : Matrix.single U V (1 : R) ∈ (representation ht n μ).range := by
    refine ⟨rev _ _ (matUnit ht V.1 U.1), ?_⟩
    ext U' V'
    refine (representation_apply ht _ U' V').trans ?_
    rw [rev_rev, seminormalRep_matUnit ht (V.2.trans U.2.symm)]
    simp only [Matrix.single_apply, Subtype.ext_iff, and_comm]
  simpa using Subalgebra.smul_mem _ h (M U V)

/-- **The values are the official eigenvalues**: an element `y` over a ring `R` has the values `ω`
in the sense of the proofs, for a homomorphism `f` from `R` to a field, exactly if its image over
the field has the eigenvalues `f ∘ ω`. -/
theorem hasValue_iff_hasEigenvalues {R K : Type*} [CommRing R] [Field K] [DecidableEq YoungDiagram]
    {s : Rˣ} {f : R →+* K} {ht : Admissible (Units.map (f : R →* K) (s ^ 2))} {m : ℕ}
    {y : LMOV.Congruence.Hk s (m + 1)} {ω : YoungDiagram → R} :
    LMOV.Congruence.HasValue s f ht y ω ↔
      HasEigenvalues ht (mapUnit f (s ^ 2) (m + 1) y) fun ν => f (ω ν) := by
  refine forall_congr' fun ν => ?_
  have h (x) : Matrix.blockTrace (seminormalRep ht (m + 1) x) Std.shape ν =
      (representation ht (m + 1) ν x).trace :=
    LinearMap.congr_fun (blockTraceMap_eq_character ht) x
  simp only [h]
  simp only [map_mul]
  constructor
  · intro hy
    by_cases hν : ν.card = m + 1
    · refine Matrix.ext_iff_trace_mul_right.2 fun M => ?_
      obtain ⟨x, rfl⟩ := representation_surjective ht M
      have hx : x ∈ Submodule.span K (Set.range (mapUnit f (s ^ 2) (m + 1))) := by
        rw [span_range_mapUnit]
        trivial
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        rw [hy hν, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.trace_smul,
          smul_eq_mul]
      | zero => rw [map_zero, mul_zero, mul_zero]
      | add x y _ _ hx hy =>
        rw [map_add, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, hx, hy]
      | smul r x _ hx =>
        rw [map_smul, mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, hx]
    · ext U
      exact absurd (U.2 ▸ Std.card_shape U.1) hν
  · intro hy _ g
    rw [hy, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]

end Published2.Links.HeckeSeminormal
