/-
Non-torsion classes of the minus grid homology over the field with two elements.
-/
import Canon.Grid.MinusHomology
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.HomologyCertificate
import Canon.Lemmas.Grid.TrefoilFive
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Rat.Floor

/-!
# Non-torsion classes of the minus grid homology

Let `G` be a grid diagram.  The grid state `G.X`, formed by the lower left corners of the squares
marked `X`, is a cycle of the associated graded grid complex
(`Grid.Diagram.gradedDifferential_single_X`): every rectangle leaving it contains an `X`.

Over the field with two elements, suppose that every grid state is joined to `G.X` by an even
number of empty rectangles without `X`.  Then the coefficient of `G.X`, evaluated at
`U_0 = ⋯ = U_(n-1) = 1`, vanishes on boundaries (`Grid.Diagram.coeffAtOne_gradedDifferential`),
so no multiple of the class of `G.X` by a monomial in the variables is zero.  If moreover `G` is
a diagram of a knot and the Alexander function is largest at `G.X`, then the Alexander grading
of `G.X` is the greatest Alexander grading of a bihomogeneous class that is killed by no power of
a variable (`Grid.Diagram.isGreatest_nonTorsion_of_table`).  This applies to the diagram of the
unknot of grid number two (`Grid.Diagram.unknotTwo_isGreatest_nonTorsion`, value `0`), to a
diagram of the unknot of grid number three (`Grid.Diagram.unknotThree_isGreatest_nonTorsion`,
value `0`) and to the diagram of a trefoil of grid number five
(`Grid.Diagram.trefoilFive_isGreatest_nonTorsion`, value `1`).
-/

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n)

/-- The grid state formed by the lower left corners of the squares marked `X` is a cycle of the
associated graded grid complex: every rectangle leaving it contains the `X` of its left
column. -/
theorem gradedDifferential_single_X (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) :
    G.gradedDifferential k S (Finsupp.single G.X 1) = 0 := by
  unfold gradedDifferential
  rw [Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_eq_zero fun r hr => ?_
  exfalso
  obtain ⟨hsrc, hX⟩ := (Finset.mem_filter.1 hr).2
  have h1 := hX r.rect.left
  rw [RectB.chain_apply, ← hsrc, r.src_left] at h1
  have h2 : arcInd r.rect.left r.rect.right r.rect.left = 1 :=
    if_pos (inArc_left r.rect.left_ne_right)
  have h3 : arcInd r.rect.bottom r.rect.top r.rect.bottom = 1 :=
    if_pos (inArc_left r.rect.bottom_ne_top)
  rw [h2, h3] at h1
  norm_num at h1

/-- The coefficient of the grid state `x₀` in a chain of the associated graded grid complex,
evaluated at `U_0 = ⋯ = U_(n-1) = 1`. -/
noncomputable def coeffAtOne (k : Type*) [CommRing k] (x₀ : Equiv.Perm (Fin n)) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →+ k :=
  (MvPolynomial.eval fun _ : Fin n => (1 : k)).toAddMonoidHom.comp (Finsupp.applyAddHom x₀)

/-- `Grid.Diagram.coeffAtOne` on a chain. -/
theorem coeffAtOne_apply (k : Type*) [CommRing k] (x₀ : Equiv.Perm (Fin n))
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    coeffAtOne k x₀ c = MvPolynomial.eval (fun _ : Fin n => (1 : k)) (c x₀) := rfl

/-- `Grid.Diagram.coeffAtOne` turns the multiplication by a polynomial into the multiplication by
its value at `U_0 = ⋯ = U_(n-1) = 1`. -/
theorem coeffAtOne_smul (k : Type*) [CommRing k] (x₀ : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) k) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    coeffAtOne k x₀ (p • c) =
      MvPolynomial.eval (fun _ : Fin n => (1 : k)) p * coeffAtOne k x₀ c := by
  rw [coeffAtOne_apply, coeffAtOne_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]

/-- Over the field with two elements, the coefficient of `x₀` at `U = 1` in the differential of a
grid state `y`: the number modulo two of the empty rectangles without `X` from `y` to `x₀`, as a
sum over the columns of their left and right sides. -/
theorem coeffAtOne_gradedDifferential_single (x₀ y : Equiv.Perm (Fin n)) :
    coeffAtOne (ZMod 2) x₀
        (G.gradedDifferential (ZMod 2) (fun _ => 1) (Finsupp.single y 1)) =
      ∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
          (∀ i, ¬ (InArc a b i ∧ InArc (y a) (y b) (G.X i)))
        then (if y * Equiv.swap a b = x₀ then (1 : ZMod 2) else 0) else 0 := by
  unfold gradedDifferential
  rw [Finsupp.linearCombination_single, one_smul, map_sum]
  refine EmptyRectB.sum_filter_src y _ _ _ _ ?_ ?_
  · intro a b hab h
    simp only [EmptyRectB.chain_ofCols]
    simp
  · intro a b hab h
    rw [coeffAtOne_apply, Finsupp.single_apply]
    have ht : (EmptyRectB.ofCols y a b hab h).tgt = y * Equiv.swap a b := rfl
    rw [ht]
    split_ifs
    · simp
    · simp

/-- Over the field with two elements, if every grid state is joined to `x₀` by an even number of
empty rectangles without `X`, the coefficient of `x₀` at `U = 1` vanishes on boundaries. -/
theorem coeffAtOne_gradedDifferential (x₀ : Equiv.Perm (Fin n))
    (heven : ∀ y : Equiv.Perm (Fin n),
      (∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
          (∀ i, ¬ (InArc a b i ∧ InArc (y a) (y b) (G.X i)))
        then (if y * Equiv.swap a b = x₀ then (1 : ZMod 2) else 0) else 0) = 0)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    coeffAtOne (ZMod 2) x₀ (G.gradedDifferential (ZMod 2) (fun _ => 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single y p =>
    have hp : (Finsupp.single y p : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) =
        p • Finsupp.single y 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hp, map_smul, coeffAtOne_smul, coeffAtOne_gradedDifferential_single, heven y, mul_zero]

/-- The Alexander gradings of the bihomogeneous classes of the minus grid homology over the field
with two elements that are killed by no power of a variable are bounded above: such a grading is
at most the Alexander grading of a grid state. -/
theorem bddAbove_nonTorsion (i₀ : Fin n) :
    BddAbove {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ (i : Fin n) (m : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0} := by
  obtain ⟨B, hB⟩ :=
    (Set.finite_range fun x : Equiv.Perm (Fin n) => G.alexander x (G.comp i₀)).bddAbove
  refine ⟨Int.ceil B, ?_⟩
  rintro a ⟨d, ξ, hξ, hnt⟩
  by_contra hlt
  have hbot := G.minusHomologyPiece_eq_bot_of_forall_ne (ZMod 2) (fun _ => 1) d
    (fun _ => (a : ℚ)) fun x m hdeg => by
      have h2 := congrFun (congrArg Prod.snd hdeg) (G.comp i₀)
      have h3 : (0 : ℚ) ≤ ∑ i ∈ G.columns (G.comp i₀), (m i : ℚ) :=
        Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      have h4 : (a : ℚ) ≤ G.alexander x (G.comp i₀) := by
        simp only [generatorDegree] at h2
        linarith
      have h5 : (a : ℚ) ≤ ((Int.ceil B : ℤ) : ℚ) := (h4.trans (hB ⟨x, rfl⟩)).trans (Int.le_ceil B)
      exact hlt (Int.cast_le.1 h5)
  rw [hbot, AddSubgroup.mem_bot] at hξ
  refine hnt i₀ 0 ?_
  rw [hξ, smul_zero]

/-- **The greatest Alexander grading of a non-torsion class.**  Let `G` be a grid diagram of a
knot whose Maslov and Alexander functions are given by the integer-valued tables `tM`, `tA`.
Suppose that the Alexander function is largest at the grid state `G.X`, and that every grid state
is joined to `G.X` by an even number of empty rectangles without `X`.  Then `tA G.X` is the
greatest of the integers `a` such that the minus grid homology of `G` over the field with two
elements has a class of some bidegree `(d, a)` that is killed by no power of any variable. -/
theorem isGreatest_nonTorsion_of_table (i₀ : Fin n) (tM tA : Equiv.Perm (Fin n) → ℤ)
    (hM : ∀ x, G.maslov x = tM x) (hA : ∀ x c, G.alexander x c = tA x)
    (hcol : ∀ c, G.columns c = Finset.univ) (hmax : ∀ x, tA x ≤ tA G.X)
    (heven : ∀ y : Equiv.Perm (Fin n),
      (∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧
          (∀ i, ¬ (InArc a b i ∧ InArc (y a) (y b) (G.X i)))
        then (if y * Equiv.swap a b = G.X then (1 : ZMod 2) else 0) else 0) = 0) :
    IsGreatest {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ (i : Fin n) (m : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0} (tA G.X) := by
  have : Nonempty G.Component := ⟨G.comp i₀⟩
  have hD : G.minusDifferential (ZMod 2) (fun _ => 1) =
      G.gradedDifferential (ZMod 2) fun _ => 1 :=
    G.minusDifferential_eq (ZMod 2) _ (isSignFunction_of_two_eq_zero (by decide) _)
  unfold minusHomologyPiece minusHomology
  rw [hD]
  constructor
  · have hcycle : (Finsupp.single G.X 1 : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ∈
        LinearMap.ker (G.gradedDifferential (ZMod 2) fun _ => 1) :=
      LinearMap.mem_ker.2 (G.gradedDifferential_single_X (ZMod 2) _)
    have hdeg : G.generatorDegree (G.X, fun i => (0 : Fin n →₀ ℕ) i) =
        (tM G.X, fun _ => ((tA G.X : ℤ) : ℚ)) :=
      (G.generatorDegree_eq_iff_of_table tM tA hM hA hcol _ _ _ _).2 ⟨by simp, by simp⟩
    refine ⟨tM G.X, (Submodule.Quotient.mk ⟨Finsupp.single G.X 1, hcycle⟩ :
      endHomology (G.gradedDifferential (ZMod 2) fun _ => 1)), ?_, ?_⟩
    · exact mk_mem_endHomologyClasses (G.gradedDifferential (ZMod 2) fun _ => 1)
        (G.bigradedPiece (ZMod 2) (tM G.X) fun _ => ((tA G.X : ℤ) : ℚ)).toAddSubgroup
        ⟨Finsupp.single G.X 1, hcycle⟩
        (Submodule.subset_span ⟨G.X, 0, hdeg, by simp⟩)
    · intro i m h0
      change (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m •
        (Submodule.Quotient.mk ⟨Finsupp.single G.X 1, hcycle⟩ :
          endHomology (G.gradedDifferential (ZMod 2) fun _ => 1)) = 0 at h0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
      obtain ⟨c, hc⟩ := h0
      rw [Submodule.subtype_apply, Submodule.coe_smul] at hc
      have h1 := G.coeffAtOne_gradedDifferential G.X heven c
      rw [hc, coeffAtOne_smul, coeffAtOne_apply, Finsupp.single_eq_same] at h1
      simp at h1
  · rintro a ⟨d, ξ, hξ, hnt⟩
    by_contra hlt
    have hlt' : tA G.X < a := not_le.1 hlt
    have hbot := G.endHomologyClasses_bigradedPiece_eq_bot (ZMod 2)
      (G.gradedDifferential (ZMod 2) fun _ => 1) d
      (fun _ => (a : ℚ)) fun x m =>
        G.generatorDegree_ne_of_table tM tA hM hA hcol d a
          (fun x h0 => absurd h0 (by have := hmax x; omega)) (x, m)
    dsimp only [BigradedHomology.piece] at hξ
    rw [hbot, AddSubgroup.mem_bot] at hξ
    refine hnt i₀ 0 ?_
    rw [hξ, smul_zero]

/-- The integer-valued table of the Maslov and of the Alexander function of
`Grid.Diagram.unknotTwo`: `-1` at the identity state and `0` at the transposition. -/
def unknotTwoTable (x : Equiv.Perm (Fin 2)) : ℤ := if x = 1 then -1 else 0

set_option maxRecDepth 100000 in
/-- The Maslov function of `Grid.Diagram.unknotTwo` is given by its table. -/
theorem unknotTwo_maslov (x : Equiv.Perm (Fin 2)) : unknotTwo.maslov x = unknotTwoTable x := by
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
/-- The Alexander function of `Grid.Diagram.unknotTwo` is given by its table. -/
theorem unknotTwo_alexander (x : Equiv.Perm (Fin 2)) (c : unknotTwo.Component) :
    unknotTwo.alexander x c = unknotTwoTable x := by
  revert x c
  decide +kernel

set_option maxRecDepth 100000 in
/-- For the grid diagram of the unknot of grid number two, `0` is the greatest Alexander grading
of a bihomogeneous class of the minus grid homology over the field with two elements that is
killed by no power of a variable. -/
theorem unknotTwo_isGreatest_nonTorsion :
    IsGreatest {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ unknotTwo.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ (i : Fin 2) (m : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) ^ m • ξ ≠ 0} 0 :=
  unknotTwo.isGreatest_nonTorsion_of_table 0 unknotTwoTable unknotTwoTable unknotTwo_maslov
    unknotTwo_alexander unknotTwo_columns (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- For the grid diagram of a trefoil of grid number five, `1` is the greatest Alexander grading
of a bihomogeneous class of the minus grid homology over the field with two elements that is
killed by no power of a variable. -/
theorem trefoilFive_isGreatest_nonTorsion :
    IsGreatest {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ trefoilFive.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ (i : Fin 5) (m : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin 5) (ZMod 2)) ^ m • ξ ≠ 0} 1 :=
  trefoilFive.isGreatest_nonTorsion_of_table 0 trefoilFiveMaslov trefoilFiveAlexander
    trefoilFive_maslov trefoilFive_alexander trefoilFive_columns (by decide +kernel)
    (by decide +kernel)

/-- The grid diagram of grid number three with the `O` of column `i` in row `i` and its `X` in
row `i + 2` modulo `3`: a diagram of the unknot, obtained from `Grid.Diagram.unknotTwo` by a
stabilization. -/
def unknotThree : Diagram 3 := ⟨1, ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by decide⟩

set_option maxRecDepth 100000 in
/-- For the grid diagram of the unknot of grid number three, `0` is the greatest Alexander grading
of a bihomogeneous class of the minus grid homology over the field with two elements that is
killed by no power of a variable. -/
theorem unknotThree_isGreatest_nonTorsion :
    IsGreatest {a : ℤ | ∃ d : ℤ,
      ∃ ξ ∈ unknotThree.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ),
        ∀ (i : Fin 3) (m : ℕ),
          (MvPolynomial.X i : MvPolynomial (Fin 3) (ZMod 2)) ^ m • ξ ≠ 0} 0 := by
  have h := unknotThree.isGreatest_nonTorsion_of_table 0 unknotThree.maslov
    (fun x => ⌊unknotThree.alexander x (unknotThree.comp 0)⌋) (fun _ => rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h0 : ⌊unknotThree.alexander unknotThree.X (unknotThree.comp 0)⌋ = 0 := by decide +kernel
  rwa [h0] at h

end Diagram

end Grid
