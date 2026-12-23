/-
The matrices of combinations of sl2 foams between drawn ladders.
-/
import Canon.Lemmas.FoamCategories.Sl2.DualFoams.Basic
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LadderFamilies

/-!
# Matrices of combinations of foams between ladders

A combination of elementary foams between two ladders has values on coloured ladders.  If the
ladders are drawn in two webs that agree outside, the colourings of the webs are families of two
heights, and the values form a matrix on these.  Composites go to products of matrices.

* `FoamCat.Sl2.cellMatrix`: the matrix.
* `FoamCat.Sl2.cellMatrix_mul`: composites.
* `FoamCat.Sl2.cellMatrix_eq_zero`: foams that vanish have the matrix zero.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {p q r : Rows m} {H₀ H H' : ℤ × ℤ →₀ ℤ} {c c' : Cell m}

/-- Families that are equal outside a ladder. -/
theorem IsOutside.symm {L : ℕ} {a b : Fin 2 → ℤ × ℤ →₀ ℤ} (h : IsOutside m L a b) :
    IsOutside m L b a := fun x i j hij => (h x i j hij).symm

/-- Being equal outside a ladder is transitive. -/
theorem IsOutside.trans {L : ℕ} {a b c : Fin 2 → ℤ × ℤ →₀ ℤ} (h : IsOutside m L a b)
    (h' : IsOutside m L b c) : IsOutside m L a c := fun x i j hij =>
  (h' x i j hij).trans (h x i j hij)

/-- The two pigments have different variables. -/
theorem dotVar_ne (hφ : φ (X 0) ≠ φ (X 1)) : dotVar φ false ≠ dotVar φ true :=
  fun h => hφ (neg_injective h)

open Classical in
/-- The matrix on families of heights of a combination of elementary foams between the ladders `p`
and `q`: its values on the coloured ladders, up to the factors of the coloured rungs. -/
def cellMatrix (φ : MvPolynomial (Fin 2) ℤ →+* K) (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ) :
    Cell m →ₗ[ℤ] Matrix (HeightFamily H₀ 2) (HeightFamily H 2) K where
  toFun c := .of fun b₀ b => if IsOutside m p.length b₀.1 b.1 then
    rowGauge (φ (X 0) - φ (X 1)) b₀.1 p 0 *
      Colouring.evaluation (dotVar φ) c (single (rowPath b₀.1 p 0) 1) (rowPath b.1 q 0) /
        rowGauge (φ (X 0) - φ (X 1)) b.1 q 0 else 0
  map_add' c c' := by
    ext b₀ b
    simp only [Matrix.add_apply, Matrix.of_apply]
    split_ifs
    · simp only [Colouring.evaluation, map_add, LinearMap.add_apply, Finsupp.add_apply]
      ring
    · simp
  map_smul' n c := by
    ext b₀ b
    simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
    split_ifs
    · rw [evaluation_zsmul, Finsupp.smul_apply, smul_eq_mul, zsmul_eq_mul]
      ring
    · simp

open Classical in
/-- The entries of the matrix. -/
theorem cellMatrix_apply (b₀ : HeightFamily H₀ 2) (b : HeightFamily H 2) :
    cellMatrix φ p q H₀ H c b₀ b = if IsOutside m p.length b₀.1 b.1 then
      rowGauge (φ (X 0) - φ (X 1)) b₀.1 p 0 *
        Colouring.evaluation (dotVar φ) c (single (rowPath b₀.1 p 0) 1) (rowPath b.1 q 0) /
          rowGauge (φ (X 0) - φ (X 1)) b.1 q 0 else 0 := rfl

open Classical in
/-- The value of a combination of elementary foams on the coloured ladder of a family. -/
theorem evaluation_rowPath (hφ : φ (X 0) ≠ φ (X 1)) (hp : Shows ℓ p H₀) (hq : Shows ℓ q H)
    (hpq : q.length = p.length) (h : AgreeOutside m p.length H₀ H)
    (hc : c ∈ foamCells (some ℓ) p.reduceOption q.reduceOption) (b₀ : HeightFamily H₀ 2) :
    Colouring.evaluation (dotVar φ) c (single (rowPath b₀.1 p 0) 1) =
      ∑ b : HeightFamily H 2 with IsOutside m p.length b₀.1 b.1, single (rowPath b.1 q 0)
        (Colouring.evaluation (dotVar φ) c (single (rowPath b₀.1 p 0) 1) (rowPath b.1 q 0)) := by
  ext t
  rw [Finsupp.finsetSum_apply]
  by_cases ht : Colouring.evaluation (dotVar φ) c (single (rowPath b₀.1 p 0) 1) t = 0
  · rw [ht, Finset.sum_eq_zero fun b _ => ?_]
    rw [Finsupp.single_apply]
    split_ifs with e
    · rw [e, ht]
    · rfl
  obtain ⟨h₁, h₂, h₃⟩ := ends_of_evaluation_ne_zero (dotVar_ne hφ) hc (isPath_rowPath hp b₀) ht
  obtain ⟨e₀, e₁⟩ := ends_rowPath hp b₀
  obtain ⟨b, hb, rfl⟩ := exists_family_of_isPath hp hq hpq (hpq ▸ h) b₀ h₁ (h₂.trans e₀)
    (h₃.trans (hpq ▸ e₁))
  rw [hpq] at hb
  rw [Finset.sum_eq_single b, Finsupp.single_eq_same]
  · intro a ha hab
    rw [Finsupp.single_eq_of_ne]
    exact fun e => hab (eq_of_rowPath_eq hq (by
      rw [hpq]; exact hb.symm.trans (Finset.mem_filter.1 ha).2) e.symm)
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) h

/-- **Composites** have the products of the matrices. -/
theorem cellMatrix_mul (hφ : φ (X 0) ≠ φ (X 1)) (hp : Shows ℓ p H₀) (hq : Shows ℓ q H)
    (hpq : q.length = p.length) (h : AgreeOutside m p.length H₀ H)
    (hc : c ∈ foamCells (some ℓ) p.reduceOption q.reduceOption) :
    cellMatrix φ p q H₀ H c * cellMatrix φ q r H H' c' = cellMatrix φ p r H₀ H' (c * c') := by
  classical
  ext b₀ b'
  rw [Matrix.mul_apply]
  by_cases hout : IsOutside m p.length b₀.1 b'.1
  · rw [cellMatrix_apply, if_pos hout, evaluation_mul, evaluation_rowPath hφ hp hq hpq h hc b₀,
      map_sum, Finsupp.finsetSum_apply, Finset.mul_sum, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cellMatrix_apply, cellMatrix_apply]
    split_ifs with h₁ h₂
    · have := rowGauge_ne_zero (sub_ne_zero.2 hφ) b.1 q 0
      rw [← Finsupp.smul_single_one _ (Colouring.evaluation _ c _ _), map_smul,
        Finsupp.smul_apply, smul_eq_mul]
      field_simp
    · exact absurd (hpq ▸ h₁.symm.trans hout) h₂
    · exact zero_mul _
    · exact zero_mul _
  · rw [cellMatrix_apply, if_neg hout]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [cellMatrix_apply, cellMatrix_apply]
    split_ifs with h₁ h₂
    · exact absurd (h₁.trans (hpq ▸ h₂)) hout
    all_goals simp

/-- **The identity** has the unit matrix. -/
theorem cellMatrix_one (hφ : φ (X 0) ≠ φ (X 1)) (hp : Shows ℓ p H) :
    cellMatrix φ p p H H 1 = 1 := by
  classical
  ext b₀ b
  rw [cellMatrix_apply, Colouring.evaluation, pathOp_one, LinearMap.id_apply]
  by_cases e : b₀ = b
  · subst e
    rw [if_pos (show IsOutside m p.length b₀.1 b₀.1 from fun _ _ _ _ => rfl), Matrix.one_apply_eq,
      Finsupp.single_eq_same, mul_one, div_self (rowGauge_ne_zero (sub_ne_zero.2 hφ) _ _ _)]
  · rw [Matrix.one_apply_ne e]
    split_ifs with h
    · rw [Finsupp.single_eq_of_ne fun e' => e (eq_of_rowPath_eq hp h e').symm, mul_zero, zero_div]
    · rfl

/-- What vanishes as a foam has the matrix zero. -/
theorem cellMatrix_eq_zero [FoamRelations m] (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    (hp : Shows ℓ p H₀) (hc : c ∈ foamCells (some ℓ) p.reduceOption q.reduceOption)
    (h : c ∈ foamIdeal (some ℓ) p.reduceOption q.reduceOption) : cellMatrix φ p q H₀ H c = 0 := by
  ext b₀ b
  rw [cellMatrix_apply, evaluation_eq_zero_of_mem (dotVar_ne hφ) ?_ hc h (isPath_rowPath hp b₀)]
  · simp
  · change -φ (X 0) + -φ (X 1) = 0
    rw [← neg_add, h0, neg_zero]

end FoamCat.Sl2
