/-
The cell of the trinion of SL₃ as a localised polynomial algebra.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellAdjoin
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Chart

/-!
# The cell of the trinion of `SL₃`

Where the corner `t` of the tensor is invertible the functions on the trinion are the polynomials
in the twenty-two coordinates of the cell, with `t` inverted.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.exists_cellChart`: the isomorphism.
* `GarsideBaxter.MooreTachikawa.SlThree.exists_cellPolynomial`: every function times a power of
  `t` is a polynomial in the coordinates of the cell.
* `GarsideBaxter.MooreTachikawa.SlThree.existsUnique_cellPoint`: a point on the cell for every
  assignment of values with a unit at `t`.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The corner of the tensor is not nilpotent. -/
theorem not_isNilpotent_coord_cellVar_t : ¬IsNilpotent (coord (cellVar .t)) := by
  intro h
  have h1 := h.map (orbitEval 1 ![0, 1, -1] (by simp [Fin.sum_univ_three]))
  simp [cellVar, orbitPoint, Fin.sum_univ_three] at h1

/-- The coordinates of the cell and the inverse of the corner generate the localisation. -/
theorem adjoin_cell :
    Algebra.adjoin ℂ (insert (IsLocalization.Away.invSelf (coord (cellVar .t)))
      (Set.range fun i ↦ algebraMap PantsFunctions (Localization.Away (coord (cellVar .t)))
        (coord (cellVar i)))) = ⊤ := by
  set t := coord (cellVar .t)
  set S := Algebra.adjoin ℂ (insert (IsLocalization.Away.invSelf t)
    (Set.range fun i ↦ algebraMap PantsFunctions (Localization.Away t) (coord (cellVar i))))
  have hA : ∀ a : PantsFunctions, algebraMap PantsFunctions (Localization.Away t) a ∈ S := by
    intro a
    let ι : PantsFunctions →ₐ[ℂ] Localization.Away t :=
      IsScalarTower.toAlgHom ℂ PantsFunctions (Localization.Away t)
    have hr : IsLocalization.Away.invSelf t * ι t = 1 :=
      (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf t)
    have h : Algebra.adjoin ℂ (Set.range coord) ≤ S.comap ι :=
      Algebra.adjoin_le <| Set.range_subset_iff.2 fun v ↦ mem_adjoin_cell ι hr v
    exact h (adjoin_range_coord ▸ Algebra.mem_top)
  refine eq_top_iff.2 fun z _ ↦ ?_
  obtain ⟨⟨a, y⟩, hz⟩ := IsLocalization.surj (Submonoid.powers t) z
  obtain ⟨_, n, rfl⟩ := y
  have h1 : z = algebraMap PantsFunctions _ a * IsLocalization.Away.invSelf t ^ n := by
    rw [← hz, map_pow, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  exact h1 ▸ mul_mem (hA a) (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n)

variable {P : PoissonAlgebra ℂ PantsFunctions}
  (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y))
include hP

/-- The matrix of the brackets of the coordinates of the cell has trivial kernel on it. -/
theorem eq_zero_of_sum_mul_cellBracket (d : CellVar → Localization.Away (coord (cellVar .t)))
    (hd : ∀ k, ∑ i, d i * algebraMap PantsFunctions _
      (P.bracket (coord (cellVar k)) (coord (cellVar i))) = 0) : d = 0 := by
  refine eq_zero_of_sum_mul_bracketTable
    ((IsScalarTower.toAlgHom ℂ PantsFunctions _).comp (Ideal.Quotient.mkₐ ℂ pantsIdeal))
    (IsLocalization.Away.algebraMap_isUnit (coord (cellVar .t))) fun k ↦ ?_
  have := hd k
  simp only [hP] at this
  exact this

/-- The functions on the cell are the polynomials in its coordinates with `t` inverted. -/
theorem exists_cellChart :
    ∃ e : Localization.Away (X .t : MvPolynomial CellVar ℂ) ≃ₐ[ℂ]
        Localization.Away (coord (cellVar .t)),
      ∀ f, e (algebraMap (MvPolynomial CellVar ℂ) (Localization.Away (X CellVar.t)) f) =
        algebraMap PantsFunctions (Localization.Away (coord (cellVar .t)))
          (aeval (coord ∘ cellVar) f) :=
  exists_chart P (coord ∘ cellVar) (eq_zero_of_sum_mul_cellBracket hP) (aeval_X _ _) adjoin_cell
    not_isNilpotent_coord_cellVar_t

/-- Up to a power of `t` a function on the trinion is a polynomial in the coordinates of the
cell. -/
theorem exists_cellPolynomial (f : PantsFunctions) :
    ∃ (G : MvPolynomial CellVar ℂ) (N : ℕ),
      coord (cellVar .t) ^ N * f = aeval (coord ∘ cellVar) G := by
  obtain ⟨e, he⟩ := exists_cellChart hP
  let t := coord (cellVar .t)
  obtain ⟨z, hz⟩ := e.surjective (algebraMap PantsFunctions (Localization.Away t) f)
  obtain ⟨⟨G, ⟨_, n, rfl⟩⟩, hG⟩ :=
    IsLocalization.surj (Submonoid.powers (X .t : MvPolynomial CellVar ℂ)) z
  have h := congrArg e hG
  rw [map_mul, hz] at h
  erw [he, he, ← map_mul] at h
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers t) _).1 h
  refine ⟨X .t ^ m * G, m + n, ?_⟩
  simp only [map_pow, aeval_X, Function.comp_apply] at hm
  simp only [map_mul, map_pow, aeval_X, Function.comp_apply, pow_add, mul_assoc]
  exact ((congrArg _ (mul_comm _ f)).trans hm)

/-- Every assignment of values with a unit at `t` is a point of the trinion. -/
theorem existsUnique_cellPoint {K : Type} [CommRing K] [Algebra ℂ K] (x : CellVar → K)
    (hx : IsUnit (x .t)) :
    ∃! φ : PantsFunctions →ₐ[ℂ] K, ∀ i, φ (coord (cellVar i)) = x i :=
  existsUnique_chartPoint P (coord ∘ cellVar) (eq_zero_of_sum_mul_cellBracket hP) (aeval_X _ _)
    adjoin_cell not_isNilpotent_coord_cellVar_t x (by rwa [aeval_X])

end GarsideBaxter.MooreTachikawa.SlThree
