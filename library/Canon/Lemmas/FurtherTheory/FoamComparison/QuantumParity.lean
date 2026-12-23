/-
The parity of coloured homology in even rank.
-/
import Canon.FoamCategories.ColouredHomology
import Canon.Lemmas.FurtherTheory.FoamComparison.WebDegrees

/-!
# Parity and quantum degree

For even `n` the quantum degree of a basis element of a factorization is congruent to its parity.
So if only strands of equal colours cross, the coloured `sl_n` homology of a diagram lives in the
quantum degrees congruent to the parity.

* `FurtherTheory.FoamComparison.subsingleton_colouredKRHomology_of_even`: **the congruence**.
* `FurtherTheory.FoamComparison.nonempty_colouredKRHomology_equiv_of_even`: so an equivalence of
  both parities together is one of each.
-/

open MvPolynomial FoamCat FoamCat.ColouredKR

noncomputable section

namespace FurtherTheory.FoamComparison

variable {k : Type} {n : ℕ}

/-- The degree modulo `2` of a basis element of the factorization of a web, for even `n`. -/
theorem intCast_basisDegree (hn : Even n) {B : Type} {col : B → ℕ} (W : MarkedWeb B col)
    (g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) :
    ((basisDegree W n g : ℤ) : ZMod 2) = W.shift + g.1.card := by
  rw [basisDegree, Int.cast_add, intCast_genDegree, (ZMod.natCast_eq_zero_iff_even).2 hn, zero_add,
    one_mul]
  exact add_eq_left.2 (intCast_weight_varDegree (c := fun s : W.Inner => W.colInner s) g.2)

/-- For even `n` the quantum degrees of an arc have its parities. -/
theorem intCast_qDegree_arc [CommRing k] (hn : Even n) {P : Type} {colP : P → ℕ} (A : Arc colP)
    (g : (A.factor k n).Gen) :
    (((A.factor k n).qDegree g : ℤ) : ZMod 2) = (A.factor k n).parity g := by
  refine (intCast_basisDegree hn _ g).trans ((congrArg (· + _) ?_).trans (zero_add _))
  simp [MarkedWeb.shift, arcWeb, MarkedWeb.pairProductSum]

/-- For even `n` so do those of a crossing of two strands of one colour. -/
theorem intCast_qDegree_crossing [CommRing k] (hn : Even n) {P : Type} {colP : P → ℕ} {a b : ℕ}
    (hab : a = b) (positive : Bool)
    (χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (φ : Fin 4 → P) (hφ : ∀ i, colP (φ i) = cornerColour a b i)
    (g : (Factor.ofCrossing n a b positive χ φ hφ).Gen) :
    (((Factor.ofCrossing n a b positive χ φ hφ).qDegree g : ℤ) : ZMod 2) =
      (Factor.ofCrossing n a b positive χ φ hφ).parity g := by
  subst hab
  obtain ⟨t, g⟩ := g
  have hsign : ((signOf positive : ℤ) : ZMod 2) = 1 := by cases positive <;> decide
  have key : ∀ x y z : ZMod 2,
      -(x * (y - x) + y * x) + z + 1 * (y * (0 + 1 - y) - (y - x)) = z + y := by decide
  simp only [Factor.ofCrossing, Factor.qDegree, Factor.parity, commonColour, if_true]
  push_cast
  rw [intCast_basisDegree hn, shift_crossingWeb_self, hsign]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff_even).2 hn]
  exact key _ _ _

/-- If the quantum degrees of the factors tell their parities, so do those of the homology. -/
theorem subsingleton_totalHomology_of_parity [CommRing k] {S : Type} {c : S → ℕ} {m : ℕ}
    (F : Fin m → Factor k (Σ s, Fin (c s)))
    (hF : ∀ l g, (((F l).qDegree g : ℤ) : ZMod 2) = (F l).parity g) {ε : ZMod 2} (i : ℤ) {j : ℤ}
    (h : (j : ZMod 2) ≠ ε) : Subsingleton (totalHomology F MarkedWeb.varDegree ε i j) := by
  have hzero : ∀ x ∈ totalPiece F MarkedWeb.varDegree ε i j, x = 0 := fun x hx =>
    Finsupp.ext fun g => by
      by_contra hne
      obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 hne
      have e := congrArg (Int.cast : ℤ → ZMod 2) ((hx g).2 hu)
      rw [intCast_weight_varDegree, Int.cast_sub, Int.cast_sum,
        Finset.sum_congr rfl fun l _ => hF l (g l), (not_imp_comm.1 (hx g).1 hne).1] at e
      exact h (sub_eq_zero.1 e.symm)
  have hu : ∀ z : totalHomology F MarkedWeb.varDegree ε i j, z.1 = 0 := fun z => by
    obtain ⟨y, hy, e⟩ := z.2
    rw [← e, hzero y hy.1.1, map_zero]
  exact ⟨fun u v => Subtype.ext ((hu u).trans (hu v).symm)⟩

/-- **For even `n` the quantum degree tells the parity**: if only strands of equal colours cross,
the homology in parity `ε` lives in quantum degrees congruent to `ε`. -/
theorem subsingleton_colouredKRHomology_of_even [Field k] [CharZero k] (hn : Even n)
    (D : LinkDiagram n) (hD : ∀ C ∈ crossings D, C.1 = C.2.1) {ε : ZMod 2} (i : ℤ) {j : ℤ}
    (h : (j : ZMod 2) ≠ ε) : Subsingleton (colouredKRHomology k D ε i j) := by
  refine subsingleton_totalHomology_of_parity _ (fun l g => ?_) i h
  rcases List.mem_append.1 (List.getElem_mem l.isLt) with hF | hF
  · obtain ⟨A, -, e⟩ := List.mem_map.1 hF
    revert g
    rw [← e]
    exact intCast_qDegree_arc hn A
  · obtain ⟨C, hC, e⟩ := List.mem_map.1 hF
    revert g
    rw [← e]
    exact intCast_qDegree_crossing hn (hD C hC) _ _ _ _

/-- For even `n`, two diagrams in which only strands of equal colours cross have the same homology
in each parity if they have it in both together. -/
theorem nonempty_colouredKRHomology_equiv_of_even [Field k] [CharZero k] (hn : Even n)
    {D D' : LinkDiagram n} (hD : ∀ C ∈ crossings D, C.1 = C.2.1)
    (hD' : ∀ C ∈ crossings D', C.1 = C.2.1) {i j : ℤ}
    (e : (colouredKRHomology k D 0 i j × colouredKRHomology k D 1 i j) ≃ₗ[k]
      colouredKRHomology k D' 0 i j × colouredKRHomology k D' 1 i j) (ε : ZMod 2) :
    Nonempty (colouredKRHomology k D ε i j ≃ₗ[k] colouredKRHomology k D' ε i j) := by
  have h := fun {δ : ZMod 2} (hδ : (j : ZMod 2) ≠ δ) =>
    And.intro (subsingleton_colouredKRHomology_of_even (k := k) hn D hD i hδ)
      (subsingleton_colouredKRHomology_of_even (k := k) hn D' hD' i hδ)
  by_cases hj : (j : ZMod 2) = ε
  · obtain rfl | rfl := (show ∀ ε : ZMod 2, ε = 0 ∨ ε = 1 by decide) ε
    · obtain ⟨h₁, h₂⟩ := h (δ := 1) (by rw [hj]; decide)
      let _ := uniqueOfSubsingleton (0 : colouredKRHomology k D 1 i j)
      let _ := uniqueOfSubsingleton (0 : colouredKRHomology k D' 1 i j)
      exact ⟨LinearEquiv.prodUnique.symm.trans (e.trans LinearEquiv.prodUnique)⟩
    · obtain ⟨h₁, h₂⟩ := h (δ := 0) (by rw [hj]; decide)
      let _ := uniqueOfSubsingleton (0 : colouredKRHomology k D 0 i j)
      let _ := uniqueOfSubsingleton (0 : colouredKRHomology k D' 0 i j)
      exact ⟨LinearEquiv.uniqueProd.symm.trans (e.trans LinearEquiv.uniqueProd)⟩
  · obtain ⟨h₁, h₂⟩ := h hj
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end FurtherTheory.FoamComparison

end
