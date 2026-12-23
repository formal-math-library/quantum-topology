/-
Lemmas on the blocked differential of the associated graded grid complexes.
-/
import Canon.Grid.Homology
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.Grid.UnknotTwo
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# The blocked differential and the bigrading

For a grid diagram `G`, the differential `G.blockedBoundary k S Z` of the associated graded grid
complex in which the variables of the columns in `Z` are set to zero is evaluated on the
generators, and shown to be homogeneous of bidegree `(-1, 0)`: it maps the span of the generators
of bidegree `(d + 1, s)` into the span of the generators of bidegree `(d, s)`.  Its homology in
one bidegree, `G.blockedHomology k S Z d s`, is the grid homology `G.gridHomology k S Z d s` for
the signs `S` that can serve over `k`.

The last section evaluates the endomorphism counting the empty rectangles without `X` on the free
module on the grid states over the polynomial ring, in general as a double sum over columns and
for the diagram of the unknot of grid number two on its two states.
-/

namespace Grid

variable {n : ℕ}

/-- The 2-chain of a rectangle takes non-negative values. -/
theorem RectB.chain_nonneg (r : RectB n) (p : Fin n × Fin n) : 0 ≤ r.chain p := by
  unfold RectB.chain
  split_ifs <;> simp

namespace Diagram

variable (G : Diagram n)

/-- The exponent contributed by a rectangle at a column is the multiplicity of the `O` of that
column in the rectangle. -/
theorem rectExponent_cast (r : RectB n) (i : Fin n) :
    ((G.rectExponent r i : ℕ) : ℤ) = r.chain (i, G.O i) :=
  Int.toNat_of_nonneg (r.chain_nonneg _)

/-- A rectangle that does not contain the `O` of a column contributes no exponent there. -/
theorem rectExponent_eq_zero {r : RectB n} {i : Fin n} (h : r.chain (i, G.O i) = 0) :
    G.rectExponent r i = 0 := by
  unfold rectExponent
  rw [h]
  rfl

/-- The generator `x`, without any variable, has the Maslov grading and the Alexander
multi-grading of the grid state `x`. -/
theorem generatorDegree_zero (x : Equiv.Perm (Fin n)) :
    G.generatorDegree (x, 0) = (G.maslov x, G.alexander x) := by
  simp [generatorDegree]

/-- Crossing an empty rectangle that contains no `X`, and recording the `O`s that it contains in
the exponents, lowers the Maslov grading by one and keeps the Alexander multi-grading. -/
theorem generatorDegree_tgt (r : EmptyRectB n) (hX : ∀ i, r.rect.chain (i, G.X i) = 0)
    (m : Fin n → ℕ) :
    G.generatorDegree (r.tgt, m + G.rectExponent r.rect) =
      G.generatorDegree (r.src, m) + (-1, 0) := by
  refine Prod.ext ?_ (funext fun c => ?_)
  · simp only [generatorDegree, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, Prod.fst_add,
      rectExponent_cast]
    have h := G.maslov_src r
    linarith
  · simp only [generatorDegree, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, Prod.snd_add,
      Pi.zero_apply, add_zero]
    have h := G.alexander_src_sub_tgt r c
    have h1 : ∑ i ∈ G.columns c, ((G.rectExponent r.rect i : ℕ) : ℚ) =
        ((∑ i ∈ G.columns c, r.rect.chain (i, G.O i) : ℤ) : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← G.rectExponent_cast r.rect i]
      simp
    have h2 : ∑ i ∈ G.columns c, (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) =
        - ∑ i ∈ G.columns c, r.rect.chain (i, G.O i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_eq_zero (fun i _ => hX i), zero_sub]
    rw [h2] at h
    rw [h1]
    push_cast at h ⊢
    linarith

variable (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))

/-- The blocked differential on a generator: the sum over the empty rectangles starting at its
grid state that contain no `X` and no `O` of a column in `Z`. -/
theorem blockedBoundary_single (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (a : k) :
    G.blockedBoundary k S Z (Finsupp.single g a) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
        r.src = g.1 ∧ (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i ∈ Z, r.rect.chain (i, G.O i) = 0),
        Finsupp.single (r.tgt, g.2 + G.rectExponent r.rect) (a * ((S r : ℤ) : k)) := by
  unfold blockedBoundary
  rw [Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul]

/-- The blocked differential is homogeneous of bidegree `(-1, 0)`, and keeps the exponents of
the variables of the columns in `Z` equal to zero. -/
theorem blockedBoundary_mem_gradedPiece {d : ℤ} {s : G.Component → ℚ}
    {v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k} (hv : v ∈ G.gradedPiece k Z (d + 1) s) :
    G.blockedBoundary k S Z v ∈ G.gradedPiece k Z d s := by
  unfold gradedPiece at hv ⊢
  rw [Finsupp.supported_eq_span_single] at hv
  refine Submodule.span_induction (p := fun v _ => G.blockedBoundary k S Z v ∈ _) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨g, ⟨hgZ, hg⟩, rfl⟩
    rw [blockedBoundary_single]
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨hsrc, hX, hO⟩ := (Finset.mem_filter.1 hr).2
    refine Finsupp.single_mem_supported k _ ⟨fun i hi => ?_, ?_⟩
    · simp [hgZ i hi, G.rectExponent_eq_zero (hO i hi)]
    · rw [G.generatorDegree_tgt r hX, hsrc, hg]
      simp
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ a hx

/-- For signs that can serve over `k`, the differential of the associated graded grid complex is
the signed count of rectangles. -/
theorem gridBoundary_eq (hS : IsSignFunction k S) :
    G.gridBoundary k S Z = G.blockedBoundary k S Z := by
  unfold gridBoundary
  exact if_pos hS

/-- For signs that cannot serve over `k`, the differential of the associated graded grid complex
is zero. -/
theorem gridBoundary_eq_zero (hS : ¬ IsSignFunction k S) : G.gridBoundary k S Z = 0 := by
  unfold gridBoundary
  exact if_neg hS

/-- The differential of the associated graded grid complex lowers the Maslov grading by one and
preserves the Alexander multi-grading, for all signs. -/
theorem gridBoundary_mem_gradedPiece {d : ℤ} {s : G.Component → ℚ}
    {v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k} (hv : v ∈ G.gradedPiece k Z (d + 1) s) :
    G.gridBoundary k S Z v ∈ G.gradedPiece k Z d s := by
  unfold gridBoundary
  split_ifs
  · exact G.blockedBoundary_mem_gradedPiece k S Z hv
  · rw [LinearMap.zero_apply]
    exact Submodule.zero_mem _

/-- The cycles of bidegree `(d, s)` of the signed count of rectangles `G.blockedBoundary k S Z`
modulo the images of the elements of bidegree `(d + 1, s)`, for arbitrary signs `S`.  For signs
that can serve over `k` this is the grid homology `G.gridHomology k S Z d s`. -/
noncomputable def blockedHomology (d : ℤ) (s : G.Component → ℚ) : ModuleCat k :=
  ModuleCat.of k (cyclesModBoundaries (G.blockedBoundary k S Z) (G.gradedPiece k Z d s)
    (G.gradedPiece k Z (d + 1) s))

/-- For signs that can serve over `k`, grid homology is the homology of the signed count of
rectangles. -/
theorem gridHomology_eq (hS : IsSignFunction k S) (d : ℤ) (s : G.Component → ℚ) :
    G.gridHomology k S Z d s = G.blockedHomology k S Z d s := by
  unfold gridHomology blockedHomology
  rw [G.gridBoundary_eq k S Z hS]

/-- For signs that cannot serve over `k`, the differential is zero and grid homology in bidegree
`(d, s)` is the module of the chains of that bidegree. -/
theorem nonempty_gridHomology_linearEquiv_gradedPiece (hS : ¬ IsSignFunction k S) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S Z d s ≃ₗ[k] G.gradedPiece k Z d s) := by
  unfold gridHomology
  rw [G.gridBoundary_eq_zero k S Z hS]
  have h1 : LinearMap.ker (0 : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)) ⊓ G.gradedPiece k Z d s =
      G.gradedPiece k Z d s := by
    rw [LinearMap.ker_zero, top_inf_eq]
  have h2 : ((G.gradedPiece k Z (d + 1) s).map
      (0 : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
        ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k))).comap
      (LinearMap.ker (0 : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
        ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)) ⊓ G.gradedPiece k Z d s).subtype = ⊥ := by
    rw [Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ h2).trans (LinearEquiv.ofEq _ _ h1)⟩

end Diagram

/-- Over a ring in which `2 = 0` every function can serve as signs. -/
theorem isSignFunction_of_two_eq_zero {k : Type*} [CommRing k] (h : (2 : k) = 0)
    (S : EmptyRectB n → ℤˣ) : IsSignFunction k S :=
  Or.inl h

/-- The sign function of a sign assignment can serve as signs over every ring. -/
theorem SignAssignment.isSignFunction (T : SignAssignment n) (k : Type*) [CommRing k] :
    IsSignFunction k T.sign :=
  Or.inr ⟨T, rfl⟩

end Grid

namespace Grid

variable {n : ℕ}

/-- **The rectangle-counting endomorphism over the polynomial ring on a grid state.**  On the free
module on the grid states over the polynomial ring, consider the endomorphism sending a state `x`
to the sum, over the empty rectangles `r` from `x` that contain no marking of the kind `X`, of
`S r` times the product of the variables of the markings `O` in `r` times the state `r.tgt`.  Its
value on `x` is a double sum over the columns `a`, `b` of the left and right sides of the
rectangle. -/
theorem linearCombination_sum_emptyRect_poly_single (k : Type*) [CommRing k]
    (O X : Equiv.Perm (Fin n)) (S : EmptyRectB n → ℤˣ) (x : Equiv.Perm (Fin n)) :
    Finsupp.linearCombination (MvPolynomial (Fin n) k) (fun x : Equiv.Perm (Fin n) =>
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
          r.src = x ∧ ∀ i, r.rect.chain (i, X i) = 0),
          Finsupp.single r.tgt ((((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
            ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
              (r.rect.chain (i, O i)).toNat)) (Finsupp.single x 1) =
      ∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
          (∀ i, ¬ (InArc a b i ∧ InArc (x a) (x b) (X i)))
        then Finsupp.single (x * Equiv.swap a b)
          (colSign (MvPolynomial (Fin n) k) S x a b *
            ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
              (if InArc a b i ∧ InArc (x a) (x b) (O i) then 1 else 0))
        else 0 := by
  rw [Finsupp.linearCombination_single, one_smul]
  refine EmptyRectB.sum_filter_src x _ _ _ _ ?_ ?_
  · intro a b hab h
    simp only [EmptyRectB.chain_ofCols]
    simp
  · intro a b hab h
    rw [colSign_ofCols (MvPolynomial (Fin n) k) S x a b hab h]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [EmptyRectB.chain_ofCols]
    split_ifs <;> rfl

end Grid

namespace Grid

namespace Diagram

/-- The rectangle-counting endomorphism over the polynomial ring of `Grid.Diagram.unknotTwo`
vanishes on the transposition: the two rectangles leaving that state are the cells of the two
`X`s. -/
theorem unknotTwo_linearCombination_poly_swap (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ) :
    Finsupp.linearCombination (MvPolynomial (Fin 2) k) (fun x : Equiv.Perm (Fin 2) =>
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB 2 =>
          r.src = x ∧ ∀ i, r.rect.chain (i, unknotTwo.X i) = 0),
          Finsupp.single r.tgt ((((S r : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) *
            ∏ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) k) ^
              (r.rect.chain (i, unknotTwo.O i)).toNat))
        (Finsupp.single (Equiv.swap 0 1) 1) = 0 := by
  have hx : ∀ a b : Fin 2, a ≠ b → ¬ ∀ i : Fin 2, ¬ (InArc a b i ∧
      InArc ((Equiv.swap (0 : Fin 2) 1) a) ((Equiv.swap (0 : Fin 2) 1) b) (unknotTwo.X i)) := by
    decide
  rw [linearCombination_sum_emptyRect_poly_single]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg ?_
  rintro ⟨hab, -, h⟩
  exact hx a b hab h

/-- The rectangle-counting endomorphism over the polynomial ring of `Grid.Diagram.unknotTwo` on
the identity state: the two rectangles leaving that state are the cells of the two `O`s; both
lead to the transposition, and each carries the variable of its `O`. -/
theorem unknotTwo_linearCombination_poly_one (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ) :
    Finsupp.linearCombination (MvPolynomial (Fin 2) k) (fun x : Equiv.Perm (Fin 2) =>
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB 2 =>
          r.src = x ∧ ∀ i, r.rect.chain (i, unknotTwo.X i) = 0),
          Finsupp.single r.tgt ((((S r : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) *
            ∏ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) k) ^
              (r.rect.chain (i, unknotTwo.O i)).toNat))
        (Finsupp.single 1 1) =
      Finsupp.single (Equiv.swap 0 1)
        (colSign (MvPolynomial (Fin 2) k) S 1 0 1 * MvPolynomial.X 0 +
          colSign (MvPolynomial (Fin 2) k) S 1 1 0 * MvPolynomial.X 1) := by
  have e : ∀ a b i : Fin 2, (InArc a b i ∧
      InArc ((1 : Equiv.Perm (Fin 2)) a) ((1 : Equiv.Perm (Fin 2)) b) (unknotTwo.O i)) ↔
      (a ≠ b ∧ i = a) := by decide
  have hx : ∀ a b i : Fin 2, ¬ (InArc a b i ∧
      InArc ((1 : Equiv.Perm (Fin 2)) a) ((1 : Equiv.Perm (Fin 2)) b) (unknotTwo.X i)) := by
    decide
  have he : ∀ a b : Fin 2, (a ≠ b ∧ ∀ i, InOpenArc a b i →
      ¬ InOpenArc ((1 : Equiv.Perm (Fin 2)) a) ((1 : Equiv.Perm (Fin 2)) b)
        ((1 : Equiv.Perm (Fin 2)) i)) ↔ a ≠ b := by decide
  have hs : ∀ a b : Fin 2, a ≠ b →
      (1 : Equiv.Perm (Fin 2)) * Equiv.swap a b = Equiv.swap 0 1 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [linearCombination_sum_emptyRect_poly_single]
  simp only [e, hx, ← and_assoc, he]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, ne_eq, not_true_eq_false, false_and, if_false,
    not_false_eq_true, true_and, if_true, and_true, zero_add, add_zero, h01, h10, pow_one,
    pow_zero, mul_one, one_mul, Fin.isValue, implies_true]
  rw [Equiv.swap_comm (1 : Fin 2) 0]
  rw [← Finsupp.single_add]

end Diagram

end Grid

namespace Grid

/-- An endomorphism, linear over a commutative ring `R`, of the free module on the two grid states
of size two that kills the transposition and sends the identity state to `f` times the
transposition sends `c` to `c 1 * f` times the transposition. -/
theorem linearMap_perm_fin_two_apply {R : Type*} [CommRing R]
    (D : (Equiv.Perm (Fin 2) →₀ R) →ₗ[R] (Equiv.Perm (Fin 2) →₀ R)) (f : R)
    (h1 : D (Finsupp.single 1 1) = Finsupp.single (Equiv.swap 0 1) f)
    (h2 : D (Finsupp.single (Equiv.swap 0 1) 1) = 0) (c : Equiv.Perm (Fin 2) →₀ R) :
    D c = Finsupp.single (Equiv.swap 0 1) (c 1 * f) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, hc, hc', Finsupp.add_apply, add_mul, Finsupp.single_add]
  | single x a =>
    have hsmul : (Finsupp.single x a : Equiv.Perm (Fin 2) →₀ R) = a • Finsupp.single x 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rcases perm_fin_two x with rfl | rfl
    · rw [hsmul, map_smul, h1, Finsupp.smul_single, smul_eq_mul, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.single_eq_same]
    · have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
      rw [hsmul, map_smul, h2, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_of_ne hne.symm, zero_mul, Finsupp.single_zero]

end Grid
