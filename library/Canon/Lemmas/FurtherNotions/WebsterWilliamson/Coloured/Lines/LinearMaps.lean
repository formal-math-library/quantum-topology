import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedStack
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Minors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ProjectorStack

/-!
# The lines on which a map from a vector bundle does not vanish

A map from a vector bundle on a quotient stack to another one is a matrix at every point, up to the
choice of a basis in the target. The lines on which it does not vanish are an open substack of the
lines in the vector bundle.

## Main definitions

* `WebsterWilliamson.QuotientStack.VectorBundle.Matrices ι' V`: maps from a vector bundle.
* `WebsterWilliamson.QuotientStack.VectorBundle.Matrices.nonzeroPart τ`: the lines.

## Main results

* `Matrix.mulVec_eq_zero_iff_of_isUnit`: the vectors that a matrix over a field kills.
* `WebsterWilliamson.QuotientStack.VectorBundle.Matrices.mem_nonzeroPart_iff`
-/

open Matrix

noncomputable section

namespace Matrix

/-- If an invertible block has the size of the rank, then a matrix kills the vectors that its rows
in the block kill. -/
theorem mulVec_eq_zero_iff_of_isUnit {K m n : Type*} [Field K] [Finite m] [Fintype n]
    {M : Matrix m n K} {a : ℕ} {r : Fin a → m} {s : Fin a → n} (h : IsUnit (M.submatrix r s))
    (ha : M.rank ≤ a) (v : n → K) : M.submatrix r id *ᵥ v = 0 ↔ M *ᵥ v = 0 := by
  refine ⟨fun hv ↦ funext fun i ↦ ?_, fun hv ↦ funext fun i ↦ congr($hv (r i))⟩
  let c := (fun l ↦ M i (s l)) ᵥ* (M.submatrix r s).adjugate
  have key (j : n) : (M.submatrix r s).det * M i j = (c ᵥ* M.submatrix r id) j :=
    (sub_eq_zero.1 (borderedMinor_eq_zero h ha i j)).trans (dotProduct_mulVec _ _ _)
  refine ((isUnit_iff_isUnit_det _).1 h).mul_right_eq_zero.1 ?_
  calc (M.submatrix r s).det * (M *ᵥ v) i = (c ᵥ* M.submatrix r id) ⬝ᵥ v :=
        Finset.mul_sum .. |>.trans (Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, key])
    _ = 0 := by rw [← dotProduct_mulVec, hv, dotProduct_zero]

section Ideal

variable {m n A B : Type*} [CommRing A] [CommRing B]

/-- The ideal that the entries of a matrix generate. -/
def spanEntries (M : Matrix m n A) : Ideal A :=
  .span (Set.range fun p : m × n ↦ M p.1 p.2)

theorem map_spanEntries (f : A →+* B) (M : Matrix m n A) :
    M.spanEntries.map f = (M.map f).spanEntries := by
  rw [spanEntries, Ideal.map_span, ← Set.range_comp]
  rfl

theorem spanEntries_mul_mul_le [Fintype m] [Fintype n] (g : Matrix m m A) (M : Matrix m n A)
    (h : Matrix n n A) : (g * M * h).spanEntries ≤ M.spanEntries := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine Ideal.sum_mem _ fun a _ ↦ Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun b _ ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(b, a), rfl⟩))

end Ideal

section Field

variable {K m n : Type*} [Field K] {M : Matrix m n K}

theorem spanEntries_eq_top_iff : M.spanEntries = ⊤ ↔ M ≠ 0 := by
  have h : M.spanEntries = ⊥ ↔ M = 0 := by
    simp only [spanEntries, Ideal.span_eq_bot, Set.forall_mem_range, Prod.forall, ← Matrix.ext_iff,
      Matrix.zero_apply]
  rw [ne_eq, ← h]
  exact ⟨fun h₁ h₂ ↦ bot_ne_top (h₂.symm.trans h₁), (Ideal.eq_bot_or_top _).resolve_left⟩

theorem vecMulVec_ne_zero_iff [Fintype n] {v : m → K} {w u : n → K} (h : w ⬝ᵥ u = 1) :
    vecMulVec v w ≠ 0 ↔ v ≠ 0 := by
  refine not_congr ⟨fun h' ↦ ?_, fun h' ↦ by simp [h']⟩
  have := congrArg (· *ᵥ u) h'
  simpa [vecMulVec_mulVec, h] using this

theorem exists_dotProduct_eq_one_iff [Fintype n] {v : n → K} : (∃ w, w ⬝ᵥ v = 1) ↔ v ≠ 0 := by
  classical
  refine ⟨fun ⟨w, hw⟩ hv ↦ by simp [hv] at hw, fun hv ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact ⟨Pi.single i (v i)⁻¹, by simpa using inv_mul_cancel₀ hi⟩

end Field

end Matrix

namespace WebsterWilliamson.QuotientStack.VectorBundle

variable {k : Type} [CommRing k] {S : QuotientStack k} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] (V : VectorBundle S ι)

variable (ι') in
/-- Linear maps from a vector bundle, up to the choice of a basis in the target. -/
structure Matrices where
  /-- The matrix at a point. -/
  value {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) : Matrix ι' ι A
  map_value {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (x : S.Points A) : (value x).map f = value (mapPoint f x)
  exists_value_smul {A : Type} [CommRing A] [Algebra k A] (g : S.Group A) (x : S.Points A) :
    ∃ h : Matrix ι' ι' A, value (g • x) * (V.value A g).1 = h * value x

variable {V} (τ : V.Matrices ι')

/-- The equations of the lines on which a linear map vanishes. -/
def Matrices.equations : Equations V.projectors where
  ideal {A} _ _ x := (τ.value x.1 * (x.2 : LineProjector ι A).matrix).spanEntries
  map_ideal {A B} _ _ _ _ f x := by
    obtain ⟨x, P⟩ : S.Points A × LineProjector ι A := x
    have h : (τ.value x * P.matrix).map f =
        τ.value (mapPoint f x) * (P.map f.toRingHom).matrix :=
      (Matrix.map_mul (f := f.toRingHom)).trans (congrArg (· * _) (τ.map_value f x))
    exact (map_spanEntries f.toRingHom _).trans (congrArg spanEntries h)
  ideal_smul_le {A} _ _ g x := by
    obtain ⟨x, P⟩ : S.Points A × LineProjector ι A := x
    let g : S.Group A := g
    obtain ⟨h, hh⟩ := τ.exists_value_smul g x
    have h₁ : τ.value (g • x) * (V.value A g • P).matrix =
        h * (τ.value x * P.matrix) * ((V.value A g)⁻¹).1 := by
      rw [LineProjector.matrix_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hh, Matrix.mul_assoc h]
    exact (congrArg spanEntries h₁).trans_le (spanEntries_mul_mul_le _ _ _)

/-- The lines on which a linear map does not vanish. -/
def Matrices.nonzeroPart : OpenPart V.lines :=
  FurtherNotions.WebsterWilliamson.openPreimage V.toProjectors τ.equations.openPart

/-- A line over a field is in the open part if the map does not kill it. -/
theorem Matrices.mem_nonzeroPart_iff {L : Type} [Field L] [Algebra k L] (x : S.Points L)
    (q : LinePair ι L) : ((x, q) : V.lines.Points L) ∈ τ.nonzeroPart.1 L ↔
      τ.value x *ᵥ q.vector ≠ 0 := by
  rw [← vecMulVec_ne_zero_iff q.form_vector, ← spanEntries_eq_top_iff, ← mul_vecMulVec]
  exact .rfl

end WebsterWilliamson.QuotientStack.VectorBundle
