import Canon.Lemmas.FurtherTheory.Webster.SeriesCompletion
import Canon.Lemmas.FloerLinks.Webster.EulerShift

/-!
# The completed modules of rows

The extension of scalars to series in `q^(-1/D)` is the completion in the topology in which the
powers of `q^(-1/D)` tend to zero. The rank of the completed module of a row is the product of the
ranks of the modules of the ends.

## Main results

* `FurtherTheory.WebsterCompletion.exists_filtration_series`: the completion.
* `FurtherTheory.WebsterCompletion.finrank_completion`: the rank.
-/

open CategoryTheory FoamCat.Webster KLR QuantumGroup RibbonDiagramB

open scoped LaurentPolynomial TensorProduct

namespace FurtherTheory.WebsterCompletion

/-- The coefficient of a Laurent polynomial in `q^(1/D)` at `q^(-j/D)`. -/
theorem coeff_algebraMap (p : ℤ[T;T⁻¹]) (j : ℤ) :
    QSeries.coeff (algebraMap ℤ[T;T⁻¹] QSeries p) j = p.coeff (-j) := by
  show HahnSeries.coeff (QSeries.ofPolynomial p) j = _
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq]
    rfl
  | C_mul_T n a =>
    have h : QSeries.ofPolynomial (LaurentPolynomial.T n) = HahnSeries.single (-n) (1 : ℤ) :=
      FloerLinks.Webster.algebraMap_T_eq_single n
    rw [map_mul, h, QSeries.ofPolynomial, LaurentPolynomial.eval₂_C, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, HahnSeries.coeff_single, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hj : j = -n
    · simp [hj]
    · simp [hj, show n ≠ -j by omega]

/-- For a module with a finite basis `b` the extension of scalars to the series in `q^(-1/D)` is
the completion in the topology in which the powers of `q^(-1/D)` tend to zero: there are
neighbourhoods `U N` of zero, moved on by the multiplication with `q^(-1/D)`, which on the module
are the spans of the `q^(-j/D) b i`, `j ≥ N`; the module is dense, and every sequence whose steps
tend to zero has exactly one limit. -/
theorem exists_filtration_series {V ι : Type*} [AddCommGroup V] [Module ℤ[T;T⁻¹] V] [Finite ι]
    (b : Module.Basis ι ℤ[T;T⁻¹] V) :
    ∃ U : ℕ → AddSubgroup (QSeries ⊗[ℤ[T;T⁻¹]] V),
      (∀ N v, (1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] v ∈ U N ↔
        ∀ i, ∀ j < (N : ℤ), (b.repr v i).coeff (-j) = 0) ∧
      (∀ N x, QSeries.single 1 1 • x ∈ U (N + 1) ↔ x ∈ U N) ∧
      (∀ N x, ∃ v, x - (1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] v ∈ U N) ∧
      ∀ x : ℕ → QSeries ⊗[ℤ[T;T⁻¹]] V, (∀ N, x (N + 1) - x N ∈ U N) → ∃! y, ∀ N, y - x N ∈ U N := by
  have hT : algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T (-1)) = QSeries.single 1 1 :=
    FloerLinks.Webster.algebraMap_T_eq_single (-1)
  have hmul : ∀ (f : QSeries) (j : ℤ),
      QSeries.coeff (algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T (-1)) * f) (j + 1) =
        QSeries.coeff f j := fun f j => by
    rw [hT]
    exact (HahnSeries.coeff_single_mul_add (r := (1 : ℤ)) (x := (f : LaurentSeries ℤ))).trans
      (one_mul _)
  have h := exists_filtration (K := QSeries)
    { toFun := QSeries.coeff
      map_zero' := rfl
      map_add' := fun _ _ => rfl } HahnSeries.coeff_injective coeff_algebraMap hmul
    (fun f => ⟨HahnSeries.order (f : LaurentSeries ℤ), fun j hj =>
      HahnSeries.coeff_eq_zero_of_lt_order hj⟩)
    (fun g m hg => ⟨(⟨g, (BddBelow.isWF ⟨m, fun j hj =>
      le_of_not_gt fun h => Function.mem_support.1 hj (hg j h)⟩).isPWO⟩ : LaurentSeries ℤ), rfl⟩) b
  rwa [hT] at h

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I}

omit [DecidableEq I] in
/-- The rank of the tensor product of a row is the product of the ranks of its entries. -/
theorem finrank_obj_listRow {q : ℤ[T;T⁻¹]ˣ}
    (L : List (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q × Bool)) :
    Module.finrank ℤ[T;T⁻¹] (RibbonDiagramB.obj (listRow L)).obj.V =
      (L.map fun e => Module.finrank ℤ[T;T⁻¹] e.1.obj.V).prod := by
  have hs : ∀ e : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q × Bool,
      Module.finrank ℤ[T;T⁻¹] (RibbonDiagramB.obj (FreeMonoidalCategory.of e)).obj.V =
        Module.finrank ℤ[T;T⁻¹] e.1.obj.V := by
    rintro ⟨X, _ | _⟩
    · have := X.property.1
      have := X.property.2
      exact (Module.finrank_linearMap ℤ[T;T⁻¹] ℤ[T;T⁻¹] X.obj.V ℤ[T;T⁻¹]).trans
        (by rw [Module.finrank_self, mul_one])
    · rfl
  induction L with
  | nil => exact Module.finrank_self _
  | cons a L ih =>
    cases L with
    | nil => exact (hs a).trans (mul_one _).symm
    | cons b L =>
      rw [List.map_cons, List.prod_cons, ← ih, ← hs a]
      have := (RibbonDiagramB.obj (FreeMonoidalCategory.of a)).property.1
      have := (RibbonDiagramB.obj (FreeMonoidalCategory.of a)).property.2
      have := (RibbonDiagramB.obj (listRow (b :: L))).property.1
      have := (RibbonDiagramB.obj (listRow (b :: L))).property.2
      exact Module.finrank_tensorProduct

/-- The rank of the completed module of a row is the product of the ranks of the modules of its
ends. -/
theorem finrank_completion {S : STData C hC hN w} (col : Colouring C hC hN S.q w) {n : ℕ}
    (r : Fin n → (I → ℕ) × Bool) :
    Module.finrank QSeries (Completion col r) =
      ∏ a, Module.finrank ℤ[T;T⁻¹] (col.obj (r a).1).obj.V := by
  have : Nontrivial QSeries := inferInstanceAs (Nontrivial (LaurentSeries ℤ))
  have := (RibbonDiagramB.obj (rowObj col.obj r)).property.1
  have := (RibbonDiagramB.obj (rowObj col.obj r)).property.2
  refine Module.finrank_baseChange.trans ((finrank_obj_listRow _).trans ?_)
  rw [rowList, List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp Fin.revPerm fun a => Module.finrank ℤ[T;T⁻¹] (col.obj (r a).1).obj.V

end FurtherTheory.WebsterCompletion
