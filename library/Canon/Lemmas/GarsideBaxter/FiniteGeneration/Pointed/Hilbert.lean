import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Powers
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The graded dimension of the Nichols algebra

For a finite Nichols algebra the dimensions of the pieces of each degree form an element of the
group ring of the lattice of degrees.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.hilbert`: the dimensions of the pieces.
* `GarsideBaxter.FiniteGeneration.Pointed.geomSum`: `1 + t + ⋯ + t ^ (N - 1)`.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.hilbert_apply`, `finrank_nullQuotient`: its coefficients
  and their sum.
* `GarsideBaxter.FiniteGeneration.Pointed.coeff_hilbert_pow`: the powers of a generator.
-/

noncomputable section

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] {q : ι → ι → k}

variable (q) in
/-- The dimensions of the pieces, as a formal sum. -/
def hilbert : AddMonoidAlgebra ℤ (ι → ℤ) :=
  ∑ᶠ v : ι → ℤ, AddMonoidAlgebra.single v (Module.finrank k (piece q v) : ℤ)

/-- `1 + t + ⋯ + t ^ (N - 1)` at a degree. -/
def geomSum (v : ι → ℤ) (N : ℕ) : AddMonoidAlgebra ℤ (ι → ℤ) :=
  ∑ n ∈ Finset.range N, AddMonoidAlgebra.single ((n : ℤ) • v) 1

variable [Module.Finite k (NullQuotient q)]

variable (q) in
/-- The Hilbert series is the sum over the degrees with a non-zero piece. -/
theorem hilbert_eq_sum : hilbert q = ∑ v ∈ (finite_ne_bot q).toFinset,
    AddMonoidAlgebra.single v (Module.finrank k (piece q v) : ℤ) :=
  finsum_eq_sum_of_support_subset _ fun v hv => by
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h
    rw [Function.mem_support] at hv
    apply hv
    rw [Submodule.finrank_eq_zero.2 h, Nat.cast_zero, AddMonoidAlgebra.single_zero]

/-- The coefficients are the dimensions of the pieces. -/
theorem hilbert_apply (v : ι → ℤ) :
    (hilbert q).coeff v = Module.finrank k (piece q v) := by
  classical
  rw [hilbert_eq_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    rw [Submodule.finrank_eq_zero.2 h, Nat.cast_zero]

/-- The sum of the coefficients is the dimension. -/
theorem finrank_nullQuotient : (Module.finrank k (NullQuotient q) : ℤ) =
    ∑ v ∈ (finite_ne_bot q).toFinset, (hilbert q).coeff v := by
  classical
  let S := (finite_ne_bot q).toFinset
  have htop : ⨆ v : ↥S, piece q v = ⊤ := by
    refine eq_top_iff.2 ((iSup_piece q).ge.trans (iSup_le fun v => ?_))
    by_cases h : piece q v = ⊥
    · simp [h]
    · exact le_iSup (fun v : ↥S => piece q v) ⟨v, by simpa [S] using h⟩
  have hind : iSupIndep fun v : ↥S => piece q v :=
    (iSupIndep_piece q).comp Subtype.val_injective
  have e := (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun v : ↥S => piece q v)
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨hind, htop⟩)).finrank_eq
  have : ∀ v : ↥S, Module.Free k (piece q (v : ι → ℤ)) := fun v =>
    @Module.Free.of_divisionRing k _ _ (Submodule.addCommGroup _) _
  rw [Module.finrank_directSum] at e
  rw [← e, Nat.cast_sum, Finset.sum_coe_sort S fun v => (Module.finrank k (piece q v) : ℤ)]
  exact Finset.sum_congr rfl fun v _ => (hilbert_apply v).symm

omit [Module.Finite k (NullQuotient q)] in
/-- The pieces at the multiples of a simple degree are spanned by the powers of the
generator. -/
theorem piece_smul_single (i : ι) (n : ℕ) :
    piece q ((n : ℤ) • Pi.single i 1) = k ∙ nullMk q (FreeAlgebra.ι k i) ^ n := by
  have h : {w : List ι | wordDegree w = (n : ℤ) • Pi.single i 1} = {List.replicate n i} := by
    ext w
    constructor
    · intro hw
      have hc : ∀ j, (w.count j : ℤ) = if j = i then (n : ℤ) else 0 := fun j => by
        have := congrFun hw j
        by_cases hj : j = i <;> simpa [wordDegree, hj] using this
      have hall : ∀ j ∈ w, j = i := fun j hj => by
        by_contra hne
        have := hc j
        rw [if_neg hne, Nat.cast_eq_zero, List.count_eq_zero] at this
        exact this hj
      refine List.eq_replicate_iff.2 ⟨?_, hall⟩
      have hi := hc i
      rw [if_pos rfl, Nat.cast_inj] at hi
      rw [← hi, List.count_eq_length.2 fun j hj => (hall j hj).symm]
    · rintro rfl
      exact wordDegree_replicate i n
  rw [piece, freePiece, h, Set.image_singleton, Submodule.map_span, Set.image_singleton,
    wordProd_replicate]
  simp

/-- The powers of a generator below the order of its diagonal entry give one dimension each. -/
theorem coeff_hilbert_pow [CharZero k] (i : ι) {n : ℕ} (hn : n < orderOf (q i i)) :
    (hilbert q).coeff ((n : ℤ) • Pi.single i 1) = 1 := by
  rw [hilbert_apply, piece_smul_single, finrank_span_singleton, Nat.cast_one]
  exact fun h => hn.not_ge (nullMk_ι_pow_eq_zero_iff_orderOf_le.1 h)

/-- The constant term is one. -/
theorem coeff_hilbert_zero [CharZero k] : (hilbert q).coeff 0 = 1 := by
  have h : piece q 0 = k ∙ (1 : NullQuotient q) := by
    have hw : {w : List ι | wordDegree w = 0} = {[]} := by
      ext w
      refine ⟨fun hw => ?_, fun hw => by rw [Set.mem_singleton_iff.1 hw]; exact wordDegree_nil⟩
      exact List.eq_nil_iff_forall_not_mem.2 fun j hj => by
        have := congrFun hw j
        simp [wordDegree, List.count_eq_zero] at this
        exact this hj
    rw [piece, freePiece, hw, Set.image_singleton, Submodule.map_span, Set.image_singleton]
    simp
  rw [hilbert_apply, h, finrank_span_singleton, Nat.cast_one]
  intro h1
  have h2 := nullMk_eq_zero_iff.1 ((map_one (nullMk q)).trans h1) []
  simp [rightDWord_nil] at h2

end GarsideBaxter.FiniteGeneration.Pointed
