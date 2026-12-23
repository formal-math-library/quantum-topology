/-
Lemmas only: the completed module of a row and the specialised lattice of its labels.
-/
import Canon.Lemmas.FloerLinks.Webster.RowModel
import Canon.Lemmas.FloerLinks.Webster.WordVectors
import Canon.Lemmas.RootSystem.FiniteType
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Bases of the completed module of a row

Over the Laurent series in `q^(-1/D)` the differences `q^m - 1` are units.  So the vectors of the
triples span the completed module of a row, and bases of Lusztig's forms of the labels give a
basis of it in which the vector of a triple has the specialised coordinates of its standard
vector.

## Main results

* `FloerLinks.Webster.isUnit_algebraMap_pow_sub_one`
* `FloerLinks.Webster.span_projectiveVector_eq_top`: the vectors of the triples span.
* `FloerLinks.Webster.exists_completionBasis`: the basis.
-/

universe u

open FoamCat.Webster KLR KLR.CupCap QuantumGroup QuantumGroup.RestrictedUq
open QuantumGroup.IntegrableModule

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} (S : STData C hC hN w)

/-- The parameter is the power of the variable by the determinant of the Cartan matrix. -/
theorem stData_q_eq_T : (S.q : ℤ[T;T⁻¹]) = LaurentPolynomial.T C.index := by
  have h : ∀ a : ℤ, ((S.datum.qRoot ^ a : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [zpow_add_one, Units.val_mul, ih, S.qRoot_eq, LaurentPolynomial.T_add]
    | pred a ih =>
      rw [zpow_sub_one, Units.val_mul, ih, LaurentPolynomial.T_sub]
      congr 1
      exact Units.inv_eq_of_mul_eq_one_right (by
        rw [S.qRoot_eq, ← LaurentPolynomial.T_add]; simp)
  rw [← h, ← S.denom_eq, S.datum.qRoot_zpow]

/-- The differences `q^m - 1` are units among the Laurent series in `q^(-1/D)`. -/
theorem isUnit_algebraMap_pow_sub_one (m : ℕ) (hm : m ≠ 0) :
    IsUnit (algebraMap ℤ[T;T⁻¹] QSeries (((S.q ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) - 1)) := by
  set a : ℤ := m * C.index
  have ha : 0 < a := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) (C.index_pos hC)
  let h1 : LaurentSeries ℤ := HahnSeries.single (-a) 1
  let h2 : LaurentSeries ℤ := 1 - HahnSeries.single a 1
  have hval : (algebraMap ℤ[T;T⁻¹] QSeries (((S.q ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) - 1) :
      LaurentSeries ℤ) = h1 * h2 := by
    rw [map_sub, map_one, Units.val_pow_eq_pow_val, stData_q_eq_T, LaurentPolynomial.T_pow]
    show QSeries.ofPolynomial (LaurentPolynomial.T a) - 1 = _
    rw [QSeries.ofPolynomial, LaurentPolynomial.eval₂_T, mul_sub, mul_one,
      HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]
    congr 1
    obtain ⟨j, hj⟩ : ∃ j : ℕ, a = j := ⟨a.toNat, by omega⟩
    rw [hj, zpow_natCast, Units.val_pow_eq_pow_val]
    simp [h1, hj, HahnSeries.single_pow]
  have h1u : IsUnit h1 := IsUnit.of_mul_eq_one (HahnSeries.single a 1) (by
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one])
  have h2u : IsUnit h2 := HahnSeries.isUnit_of_orderTop_pos (by
    rw [sub_sub_cancel_left, HahnSeries.orderTop_neg, HahnSeries.orderTop_single one_ne_zero]
    exact_mod_cast ha)
  exact hval ▸ h1u.mul h2u

variable {S} (col : Colouring C hC hN S.q w) {n : ℕ} (r : Fin n → (I → ℕ) × Bool)

/-- The vector of a triple is that of its words. -/
theorem projectiveVector_eq_rowWordVec {ν : Multiset I} (t : StendhalTriple (labels C w r) ν)
    (h0 : kappaOrCard t 0 = 0) :
    projectiveVector col r t = rowWordVec col r fun m : Fin n => blacksAfter t m := by
  unfold projectiveVector
  exact (if_pos h0).trans rfl

/-- **The vectors of the triples span the completed module.** -/
theorem span_projectiveVector_eq_top :
    Submodule.span QSeries (Set.range fun p : Σ ν, StendhalTriple (labels C w r) ν =>
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r p.2 : Completion col r)) = ⊤ := by
  have h := span_rowWordVec_eq_top col QSeries (isUnit_algebraMap_pow_sub_one S) r
  refine top_le_iff.1 (h.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨b, rfl⟩
  obtain ⟨ν, t, h0, hb⟩ := exists_triple_blacksAfter (labels C w r) b
  refine Submodule.subset_span ⟨⟨ν, t⟩, ?_⟩
  show (1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t = _
  rw [projectiveVector_eq_rowWordVec col r t h0, show (fun m : Fin n => blacksAfter t m) = b from
    funext hb]

/-- **The basis of the completed module**: given bases of Lusztig's forms of the labels, the
vector of a triple has in it the specialised coordinates of its standard vector. -/
theorem exists_completionBasis {N : Fin n → ℕ}
    (e : ∀ m, Module.Basis (Fin (N m)) (RatFunc ℚ) (RootForm C (labels C w r m)))
    (deg : ∀ m, Fin (N m) → I →₀ ℕ)
    (he : ∀ m s, e m s ∈ RootForm.weightSpace C (labels C w r m) (deg m s))
    (hspan : ∀ m, Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range (e m)) =
      RootForm.integralForm C (labels C w r m)) :
    ∃ B : Module.Basis (∀ m, Fin (N m)) QSeries (Completion col r),
      ∀ {ν : Multiset I} (t : StendhalTriple (labels C w r) ν)
        (c : (∀ m, Fin (N m)) → laurentSubalgebra ℤ ℚ),
        (∀ J, (Basis.piTensorProduct e).repr
          (Carrier.standardVector C (labels C w r) t) J = c J) →
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) =
          ∑ J, algebraMap ℤ[T;T⁻¹] QSeries (specializationHom ℤ[T;T⁻¹] S.q (c J)) • B J := by
  classical
  have : Nontrivial QSeries := inferInstanceAs (Nontrivial (LaurentSeries ℤ))
  obtain ⟨β, hcard, hβ, -, hvec⟩ := isLatticeModel_row col QSeries
    (isUnit_algebraMap_pow_sub_one S) r N e deg he hspan
  let v : (∀ m, Fin (N m)) → QSeries ⊗[ℤ[T;T⁻¹]] (RibbonDiagramB.obj (rowObj col.obj r)).obj.V :=
    fun J => (1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] β J
  have hli : LinearIndependent QSeries v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hβ.ge
      (hcard.symm.trans Module.finrank_baseChange.symm)
  let B : Module.Basis (∀ m, Fin (N m)) QSeries (Completion col r) := Module.Basis.mk hli hβ.ge
  have hB : ∀ J, B J = ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] β J : Completion col r) :=
    fun J => Module.Basis.mk_apply hli hβ.ge J
  refine ⟨B, fun {ν} t c hc => ?_⟩
  by_cases h0 : kappaOrCard t 0 = 0
  · have h1 := (hvec fun m : Fin n => blacksAfter t m).symm.trans
      (specTensor_eq (e := e) S.q β (c := c)
        (z := wordVector C (labels C w r) fun m : Fin n => blacksAfter t m) fun J => by
          rw [← standardVector_eq_wordVector C t h0]
          exact hc J)
    rw [projectiveVector_eq_rowWordVec col r t h0, h1]
    refine (TensorProduct.tmul_sum _ _ _).trans (Finset.sum_congr rfl fun J _ => ?_)
    rw [hB]
    exact (TensorProduct.tmul_smul _ _ _).trans (algebraMap_smul _ _ _).symm
  · rw [standardVector_eq_zero C t h0] at hc
    have hc0 : ∀ J, c J = 0 := fun J => Subtype.ext (by
      rw [← hc J, map_zero]
      rfl)
    have hp : projectiveVector col r t = 0 := by
      unfold projectiveVector
      exact if_neg h0
    rw [hp, Finset.sum_eq_zero fun J _ => by rw [hc0 J, map_zero, map_zero, zero_smul]]
    exact TensorProduct.tmul_zero _ _

end FloerLinks.Webster
