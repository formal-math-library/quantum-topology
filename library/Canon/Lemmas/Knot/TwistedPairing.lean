/-
Calculus of twisted cochains and twisted intersection numbers.
-/
import Canon.Knot.TwistedIntersectionMatrix
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Reindex
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Twisted cochains and twisted intersection numbers

For a cocycle `a` with values in `ℤ/m × ℤ` the monomials of its values on edges trivialise the
coefficient system on each simplex.  This gives the identities behind the twisted intersection
form: the twisted coboundary squares to zero, the twisted product of a cocycle and a coboundary is
a coboundary, and the product is hermitian up to the coboundary of a twisted cup-one product.

## Main results

* `Knot.IsTwistedIntersectionMatrix.monomial_add`: monomials multiply.
* `Knot.IsTwistedIntersectionMatrix.twistedPairing_twistedCoboundary_left`, `_right`: coboundaries
  pair to zero with cocycles on a relative cycle.
* `Knot.IsTwistedIntersectionMatrix.conjugate_twistedPairing`: the pairing is hermitian.
-/

noncomputable section

namespace Knot.IsTwistedIntersectionMatrix

open scoped LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex

variable {m : ℕ}

/-! ### Monomials and the involution -/

/-- The monomial of zero is one. -/
theorem monomial_zero : monomial (0 : ZMod m × ℤ) = 1 := by
  simp [monomial]

/-- The monomial of a sum is the product of the monomials. -/
theorem monomial_add (x y : ZMod m × ℤ) : monomial (x + y) = monomial x * monomial y := by
  simp only [monomial, Prod.fst_add, Prod.snd_add, LaurentPolynomial.T_add]
  rw [mul_mul_mul_comm, ← map_mul LaurentPolynomial.C]
  congr 2
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have : NeZero m := ⟨hm⟩
    have key : ∀ z : ZMod m,
        Complex.exp (2 * Real.pi * Complex.I * z.val / m) = ZMod.stdAddChar z := fun z => by
      have h := ZMod.stdAddChar_coe (N := m) (z.val : ℤ)
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
      exact h.symm
    rw [key, key, key, AddChar.map_add_eq_mul]

/-- The monomials of opposite elements are inverse. -/
theorem monomial_neg_mul (x : ZMod m × ℤ) : monomial (-x) * monomial x = 1 := by
  rw [← monomial_add, neg_add_cancel, monomial_zero]

/-- The involution as a homomorphism of rings. -/
def conjugateHom : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹] :=
  (LaurentPolynomial.invert (R := ℂ)).toRingEquiv.toRingHom.comp
    (AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ))

/-- The homomorphism is the involution. -/
theorem conjugateHom_apply (f : ℂ[T;T⁻¹]) : conjugateHom f = conjugate f := rfl

/-- The involution is additive. -/
theorem conjugate_add (f g : ℂ[T;T⁻¹]) : conjugate (f + g) = conjugate f + conjugate g :=
  map_add conjugateHom f g

/-- The involution fixes zero. -/
theorem conjugate_zero : conjugate 0 = 0 :=
  map_zero conjugateHom

/-- The involution respects differences. -/
theorem conjugate_sub (f g : ℂ[T;T⁻¹]) : conjugate (f - g) = conjugate f - conjugate g :=
  map_sub conjugateHom f g

/-- The involution respects integral multiples. -/
theorem conjugate_zsmul (j : ℤ) (f : ℂ[T;T⁻¹]) : conjugate (j • f) = j • conjugate f :=
  map_zsmul conjugateHom j f

/-- The involution is multiplicative. -/
theorem conjugate_mul (f g : ℂ[T;T⁻¹]) : conjugate (f * g) = conjugate f * conjugate g :=
  map_mul conjugateHom f g

/-- The involution conjugates constants. -/
theorem conjugate_C (c : ℂ) :
    conjugate (LaurentPolynomial.C c) = LaurentPolynomial.C (starRingEnd ℂ c) := by
  rw [conjugate, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single,
    LaurentPolynomial.single_eq_C, LaurentPolynomial.invert_C]

/-- The involution inverts the variable. -/
theorem conjugate_T (k : ℤ) : conjugate (LaurentPolynomial.T k) = LaurentPolynomial.T (-k) := by
  rw [conjugate, LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]
  exact LaurentPolynomial.invert_T k

/-- The conjugate of a monomial is the monomial of the opposite element. -/
theorem conjugate_monomial (x : ZMod m × ℤ) : conjugate (monomial x) = monomial (-x) := by
  have h1 : conjugate (monomial x) * monomial x = 1 := by
    rw [monomial, conjugate_mul, conjugate_C, conjugate_T, mul_mul_mul_comm, ← map_mul,
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one,
      ← Complex.exp_conj, ← Complex.exp_add]
    simp [map_ofNat, Complex.conj_ofReal, neg_div]
  calc conjugate (monomial x)
      = conjugate (monomial x) * (monomial x * monomial (-x)) := by
        rw [mul_comm (monomial x) (monomial (-x)), monomial_neg_mul, mul_one]
    _ = monomial (-x) := by rw [← mul_assoc, h1, one_mul]

/-- The involution squares to the identity. -/
theorem conjugate_conjugate (f : ℂ[T;T⁻¹]) : conjugate (conjugate f) = f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [conjugate_add, conjugate_add, hf, hg]
  | C_mul_T n a =>
    rw [conjugate_mul, conjugate_mul, conjugate_C, conjugate_C, conjugate_T, conjugate_T,
      neg_neg, starRingEnd_self_apply]

/-! ### Low degrees -/

variable {X : Type} [TopologicalSpace X] (a : singularCochain X (ZMod m × ℤ) 1)

/-- The twisted coboundary of a `1`-cochain on a triangle. -/
theorem twistedCoboundary_one (η : singularCochain X ℂ[T;T⁻¹] 1) {n : ℕ}
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (f : Fin 3 → Fin (n + 1)) :
    twistedCoboundary a η (reindex f ρ) =
      monomial (a (reindex ![f 0, f 1] ρ)) * η (reindex ![f 1, f 2] ρ) -
        η (reindex ![f 0, f 2] ρ) + η (reindex ![f 0, f 1] ρ) := by
  simp only [twistedCoboundary, δ_eq_reindex, map_eq_reindex, reindex_reindex]
  rw [Fin.sum_univ_succ, Fin.sum_univ_one]
  have e0 : f ∘ (frontFace 1 2).toOrderHom = ![f 0, f 1] := by
    funext i; fin_cases i <;> rfl
  have e1 : f ∘ (0 : Fin 3).succAbove = ![f 1, f 2] := by funext i; fin_cases i <;> rfl
  have e2 : f ∘ (Fin.succ 0 : Fin 3).succAbove = ![f 0, f 2] := by
    funext i; fin_cases i <;> rfl
  have e3 : f ∘ ((Fin.succ 0).succ : Fin 3).succAbove = ![f 0, f 1] := by
    funext i; fin_cases i <;> rfl
  rw [e0, e1, e2, e3]
  simp
  ring

/-- The twisted coboundary of a `2`-cochain on a tetrahedron. -/
theorem twistedCoboundary_two (φ : singularCochain X ℂ[T;T⁻¹] 2) {n : ℕ}
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (f : Fin 4 → Fin (n + 1)) :
    twistedCoboundary a φ (reindex f ρ) =
      monomial (a (reindex ![f 0, f 1] ρ)) * φ (reindex ![f 1, f 2, f 3] ρ) -
        φ (reindex ![f 0, f 2, f 3] ρ) + φ (reindex ![f 0, f 1, f 3] ρ) -
          φ (reindex ![f 0, f 1, f 2] ρ) := by
  simp only [twistedCoboundary, δ_eq_reindex, map_eq_reindex, reindex_reindex]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  have e0 : f ∘ (frontFace 1 3).toOrderHom = ![f 0, f 1] := by
    funext i; fin_cases i <;> rfl
  have e1 : f ∘ (0 : Fin 4).succAbove = ![f 1, f 2, f 3] := by funext i; fin_cases i <;> rfl
  have e2 : f ∘ (Fin.succ 0 : Fin 4).succAbove = ![f 0, f 2, f 3] := by
    funext i; fin_cases i <;> rfl
  have e3 : f ∘ ((Fin.succ 0).succ : Fin 4).succAbove = ![f 0, f 1, f 3] := by
    funext i; fin_cases i <;> rfl
  have e4 : f ∘ ((Fin.succ 0).succ.succ : Fin 4).succAbove = ![f 0, f 1, f 2] := by
    funext i; fin_cases i <;> rfl
  rw [e0, e1, e2, e3, e4]
  simp
  ring

/-- The intersection number on one simplex. -/
theorem twistedPairing_single (φ ψ : singularCochain X ℂ[T;T⁻¹] 2)
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋4⦌) (j : ℤ) :
    twistedPairing a (Finsupp.single ρ j) φ ψ =
      j • (φ (reindex ![0, 1, 2] ρ) *
        conjugate (monomial (a (reindex ![0, 2] ρ)) * ψ (reindex ![2, 3, 4] ρ))) := by
  rw [twistedPairing, Finsupp.linearCombination_single]
  simp only [δ_eq_reindex, map_eq_reindex, reindex_reindex]
  have e0 : ((frontFace 2 4).toOrderHom : Fin 3 → Fin 5) = ![0, 1, 2] := by
    funext i; fin_cases i <;> rfl
  have e1 : ((frontFace 2 4).toOrderHom : Fin 3 → Fin 5) ∘ (1 : Fin 3).succAbove = ![0, 2] := by
    funext i; fin_cases i <;> rfl
  have e2 : ((backFace 2 4).toOrderHom : Fin 3 → Fin 5) = ![2, 3, 4] := by
    funext i; fin_cases i <;> rfl
  rw [← e0, ← e1, ← e2]

variable {a}

/-- The values of a cocycle on the edges among the vertices of a simplex are differences. -/
theorem cocycle_edge (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) {n : ℕ}
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (o i j : Fin (n + 1)) :
    a (reindex ![i, j] ρ) = a (reindex ![o, j] ρ) - a (reindex ![o, i] ρ) := by
  have h := congrFun (mem_singularCocycles_iff.1 ha) (reindex ![o, i, j] ρ)
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three] at h
  simp only [δ_eq_reindex, reindex_reindex] at h
  have e0 : ![o, i, j] ∘ (0 : Fin 3).succAbove = ![i, j] := by funext k; fin_cases k <;> rfl
  have e1 : ![o, i, j] ∘ (1 : Fin 3).succAbove = ![o, j] := by funext k; fin_cases k <;> rfl
  have e2 : ![o, i, j] ∘ (2 : Fin 3).succAbove = ![o, i] := by funext k; fin_cases k <;> rfl
  rw [e0, e1, e2] at h
  simp at h
  rw [eq_sub_iff_add_eq, ← sub_eq_zero]
  rw [← h]
  abel

/-- **The trivialisation on a simplex**: the monomial of an edge is the ratio of the monomials of
the edges from the first vertex. -/
theorem monomial_edge (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) {n : ℕ}
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i j : Fin (n + 1)) :
    monomial (a (reindex ![i, j] ρ)) =
      monomial (-a (reindex ![0, i] ρ)) * monomial (a (reindex ![0, j] ρ)) := by
  rw [cocycle_edge ha ρ 0 i j, ← monomial_add, neg_add_eq_sub]

/-- The monomial of the degenerate edge at the first vertex is one. -/
theorem monomial_edge_self (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) {n : ℕ}
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    monomial (a (reindex ![0, 0] ρ)) = 1 := by
  rw [cocycle_edge ha ρ 0 0 0, sub_self, monomial_zero]

/-- The twisted coboundary squares to zero. -/
theorem twistedCoboundary_twistedCoboundary (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (η : singularCochain X ℂ[T;T⁻¹] 1) :
    twistedCoboundary a (twistedCoboundary a η) = 0 := by
  funext τ
  have h02 := monomial_edge ha τ 1 2
  rw [← reindex_id τ, twistedCoboundary_two]
  simp only [twistedCoboundary_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
  rw [h02]
  linear_combination (monomial (a (reindex ![0, 2] τ)) * η (reindex ![2, 3] τ)) *
    monomial_neg_mul (a (reindex ![0, 1] τ))

/-- A cochain whose coboundary is the integrand of a chain evaluates it to zero on a relative
cycle. -/
theorem linearCombination_eq_zero_of_coboundary {S : Set X} {w : singularCochain X ℂ[T;T⁻¹] 3}
    (hw : w ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 3) {z : singularChain X 4}
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) :
    Finsupp.linearCombination ℤ (singularCoboundary ℤ X ℂ[T;T⁻¹] 3 w) z = 0 := by
  rw [linearCombination_singularCoboundary_eq]
  exact linearCombination_eq_zero_of_mem_relativeCochains hw hz

/-- The intersection number is the value of the chain on its integrand. -/
theorem twistedPairing_eq_linearCombination (φ ψ : singularCochain X ℂ[T;T⁻¹] 2)
    (z : singularChain X 4) :
    twistedPairing a z φ ψ = Finsupp.linearCombination ℤ
      (fun ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋4⦌ =>
        twistedPairing a (Finsupp.single ρ 1) φ ψ) z := by
  simp only [twistedPairing, Finsupp.linearCombination_single, one_smul]

/-- The alternating sum of a `3`-cochain over the faces of a `4`-simplex. -/
theorem singularCoboundary_three (w : singularCochain X ℂ[T;T⁻¹] 3)
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋4⦌) :
    singularCoboundary ℤ X ℂ[T;T⁻¹] 3 w ρ =
      w (reindex ![1, 2, 3, 4] ρ) - w (reindex ![0, 2, 3, 4] ρ) + w (reindex ![0, 1, 3, 4] ρ) -
        w (reindex ![0, 1, 2, 4] ρ) + w (reindex ![0, 1, 2, 3] ρ) := by
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_five]
  simp only [δ_eq_reindex]
  have e0 : (0 : Fin 5).succAbove = ![1, 2, 3, 4] := by funext k; fin_cases k <;> rfl
  have e1 : (1 : Fin 5).succAbove = ![0, 2, 3, 4] := by funext k; fin_cases k <;> rfl
  have e2 : (2 : Fin 5).succAbove = ![0, 1, 3, 4] := by funext k; fin_cases k <;> rfl
  have e3 : (3 : Fin 5).succAbove = ![0, 1, 2, 4] := by funext k; fin_cases k <;> rfl
  have e4 : (4 : Fin 5).succAbove = ![0, 1, 2, 3] := by funext k; fin_cases k <;> rfl
  rw [e0, e1, e2, e3, e4]
  norm_num
  ring

/-- A function of three vertices composed with the vertices of a face. -/
theorem reindex_vec {n : ℕ} (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (p : Fin 4 → Fin (n + 1)) (i j k : Fin 4) :
    reindex ![i, j, k] (reindex p ρ) = reindex ![p i, p j, p k] ρ := by
  rw [reindex_reindex]
  congr 1
  funext l
  fin_cases l <;> rfl

/-- A function of two vertices composed with the vertices of a face. -/
theorem reindex_pair {n : ℕ} (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (p : Fin 4 → Fin (n + 1)) (i j : Fin 4) :
    reindex ![i, j] (reindex p ρ) = reindex ![p i, p j] ρ := by
  rw [reindex_reindex]
  congr 1
  funext l
  fin_cases l <;> rfl

/-- The vertices of a face that lies in `S`. -/
theorem forall_toMap_reindex_mem {S : Set X} {k n : ℕ}
    {ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (h : ∀ s, toMap ρ s ∈ S)
    (f : Fin (k + 1) → Fin (n + 1)) (s : stdSimplex ℝ (Fin (k + 1))) :
    toMap (reindex f ρ) s ∈ S := by
  rw [reindex, toMap_ofMap]
  exact h _

/-- The trivialised cocycle equation of a twisted cocycle on a simplex. -/
theorem trivialised_cocycle
    {φ : singularCochain X ℂ[T;T⁻¹] 2} (hφ : twistedCoboundary a φ = 0) {n : ℕ}
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i j k : Fin (n + 1)) :
    monomial (a (reindex ![0, i] ρ)) * φ (reindex ![i, j, k] ρ) =
      φ (reindex ![0, j, k] ρ) - φ (reindex ![0, i, k] ρ) + φ (reindex ![0, i, j] ρ) := by
  have h := congrFun hφ (reindex ![0, i, j, k] ρ)
  rw [twistedCoboundary_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at h
  linear_combination h

variable {S : Set X} {z : singularChain X 4}

/-- The value of a relative twisted coboundary is independent: it pairs to zero with a cocycle on
the left. -/
theorem twistedPairing_twistedCoboundary_left (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    {η : singularCochain X ℂ[T;T⁻¹] 1} (hη : η ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 1)
    {ψ : singularCochain X ℂ[T;T⁻¹] 2} (hψ : twistedCoboundary a ψ = 0) :
    twistedPairing a z (twistedCoboundary a η) ψ = 0 := by
  let w : singularCochain X ℂ[T;T⁻¹] 3 := fun τ =>
    η (reindex ![0, 1] τ) *
      conjugate (monomial (a (reindex ![0, 1] τ)) * ψ (reindex ![1, 2, 3] τ))
  have hw : w ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 3 :=
    mem_relativeCochains_iff_forall.2 fun τ hτ => by
      simp only [w, mem_relativeCochains_iff_forall.1 hη _ (forall_toMap_reindex_mem hτ _),
        zero_mul]
  rw [twistedPairing_eq_linearCombination, ← linearCombination_eq_zero_of_coboundary hw hz]
  congr 1
  congr 1
  funext ρ
  rw [twistedPairing_single, one_smul, singularCoboundary_three, twistedCoboundary_one]
  simp only [w, reindex_vec, reindex_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  have e12 := monomial_edge ha ρ 1 2
  have c := congrArg conjugate (trivialised_cocycle hψ ρ 1 2 3)
  have c' := congrArg conjugate (trivialised_cocycle hψ ρ 1 2 4)
  have d := congrArg conjugate (trivialised_cocycle hψ ρ 1 3 4)
  have f := congrArg conjugate (trivialised_cocycle hψ ρ 2 3 4)
  simp only [← conjugateHom_apply, map_mul, map_add, map_sub] at c c' d f ⊢
  simp only [conjugateHom_apply] at c c' d f ⊢
  rw [e12]
  simp only [conjugate_mul, conjugate_monomial, neg_neg] at *
  linear_combination (η (reindex ![0, 1] ρ)) * (c' - c - d + f)

/-- A coboundary pairs to zero with a cocycle on the right. -/
theorem twistedPairing_twistedCoboundary_right (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    {φ : singularCochain X ℂ[T;T⁻¹] 2} (hφS : φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 2)
    (hφ : twistedCoboundary a φ = 0) (η : singularCochain X ℂ[T;T⁻¹] 1) :
    twistedPairing a z φ (twistedCoboundary a η) = 0 := by
  let w : singularCochain X ℂ[T;T⁻¹] 3 := fun τ =>
    φ (reindex ![0, 1, 2] τ) *
      conjugate (monomial (a (reindex ![0, 2] τ)) * η (reindex ![2, 3] τ))
  have hw : w ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 3 :=
    mem_relativeCochains_iff_forall.2 fun τ hτ => by
      simp only [w, mem_relativeCochains_iff_forall.1 hφS _ (forall_toMap_reindex_mem hτ _),
        zero_mul]
  rw [twistedPairing_eq_linearCombination, ← linearCombination_eq_zero_of_coboundary hw hz]
  congr 1
  congr 1
  funext ρ
  rw [twistedPairing_single, one_smul, singularCoboundary_three, twistedCoboundary_one]
  simp only [w, reindex_vec, reindex_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  have c := trivialised_cocycle hφ ρ 1 2 3
  rw [monomial_edge ha ρ 2 3, monomial_edge ha ρ 1 3]
  simp only [conjugate_mul, conjugate_add, conjugate_sub, conjugate_monomial, neg_neg]
  linear_combination
    (-(monomial (-a (reindex ![0, 3] ρ)) * conjugate (η (reindex ![3, 4] ρ)))) * c +
      (φ (reindex ![0, 1, 2] ρ) * monomial (-a (reindex ![0, 3] ρ)) *
        conjugate (η (reindex ![3, 4] ρ))) * monomial_neg_mul (a (reindex ![0, 2] ρ))

/-- **The twisted intersection numbers are hermitian** on a relative cycle. -/
theorem conjugate_twistedPairing (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    {φ ψ : singularCochain X ℂ[T;T⁻¹] 2} (hφS : φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 2)
    (hφ : twistedCoboundary a φ = 0) (hψ : twistedCoboundary a ψ = 0) :
    conjugate (twistedPairing a z ψ φ) = twistedPairing a z φ ψ := by
  let w : singularCochain X ℂ[T;T⁻¹] 3 := fun τ =>
    φ (reindex ![0, 1, 3] τ) *
        conjugate (monomial (a (reindex ![0, 1] τ)) * ψ (reindex ![1, 2, 3] τ)) -
      φ (reindex ![0, 2, 3] τ) * conjugate (ψ (reindex ![0, 1, 2] τ))
  have hw : w ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 3 :=
    mem_relativeCochains_iff_forall.2 fun τ hτ => by
      simp only [w, mem_relativeCochains_iff_forall.1 hφS _ (forall_toMap_reindex_mem hτ _),
        zero_mul, sub_zero]
  have key : twistedPairing a z φ ψ - conjugate (twistedPairing a z ψ φ) =
      Finsupp.linearCombination ℤ (singularCoboundary ℤ X ℂ[T;T⁻¹] 3 w) z := by
    clear hz
    induction z using Finsupp.induction_linear with
    | zero => simp [twistedPairing, ← conjugateHom_apply]
    | add f g hf hg =>
      simp only [twistedPairing, ← conjugateHom_apply, map_add] at hf hg ⊢
      rw [← hf, ← hg]
      abel
    | single ρ j =>
      rw [twistedPairing_single, twistedPairing_single, Finsupp.linearCombination_single,
        conjugate_zsmul, ← smul_sub, singularCoboundary_three]
      congr 1
      simp only [w, reindex_vec, reindex_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      have q123 := congrArg conjugate (trivialised_cocycle hψ ρ 1 2 3)
      have q234 := congrArg conjugate (trivialised_cocycle hψ ρ 2 3 4)
      have q124 := congrArg conjugate (trivialised_cocycle hψ ρ 1 2 4)
      have q134 := congrArg conjugate (trivialised_cocycle hψ ρ 1 3 4)
      have p134 := trivialised_cocycle hφ ρ 1 3 4
      have p124 := trivialised_cocycle hφ ρ 1 2 4
      have p234 := trivialised_cocycle hφ ρ 2 3 4
      rw [monomial_edge ha ρ 1 2]
      simp only [conjugate_mul, conjugate_add, conjugate_sub, conjugate_monomial,
        conjugate_conjugate, neg_neg] at q123 q234 q124 q134 ⊢
      linear_combination
        (-conjugate (ψ (reindex ![0, 1, 2] ρ))) * p234 +
          φ (reindex ![0, 1, 4] ρ) * (q234 - q134 + q124 - q123) +
          φ (reindex ![0, 3, 4] ρ) * q123 -
          (monomial (-a (reindex ![0, 2] ρ)) * conjugate (ψ (reindex ![2, 3, 4] ρ))) * p124 +
          (monomial (-a (reindex ![0, 1] ρ)) * conjugate (ψ (reindex ![1, 2, 3] ρ))) * p134 -
          (φ (reindex ![1, 3, 4] ρ) * conjugate (ψ (reindex ![1, 2, 3] ρ))) *
            monomial_neg_mul (a (reindex ![0, 1] ρ))
  rw [linearCombination_eq_zero_of_coboundary hw hz, sub_eq_zero] at key
  exact key.symm

end Knot.IsTwistedIntersectionMatrix

end
