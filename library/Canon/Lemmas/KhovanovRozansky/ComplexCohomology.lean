/-
The cohomology of an object of the homotopy category of complexes of graded factorizations, and
its values for the complexes of closed diagrams without crossings.
-/
import Canon.KhovanovRozansky.Complex
import Canon.Lemmas.KhovanovRozansky.ClosedDiagram
import Canon.Lemmas.Tangle.LinkCode
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Cohomology of complexes of factorizations up to homotopy

An object of the homotopy category of complexes over the homotopy category of graded
factorizations has cohomology spaces: the cohomology of the factorizations in a parity and a
degree turns it into a complex of rational vector spaces up to homotopy, which has homology.
These spaces are invariants of the isomorphism class of the object.  They are computed here for
the objects isomorphic to the complex of a closed diagram without crossings, with no closed
component or with one.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

/-- The cohomology in cohomological degree `i` of an object `X` of the homotopy category of
complexes over the homotopy category of graded factorizations, after the cohomology of the
factorizations in the parity `e` and the degree `j` has turned it into a complex of rational
vector spaces up to homotopy. -/
noncomputable def complexCohomology {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    (X : HomotopyCategory (hmfAll ι n w) (ComplexShape.up ℤ)) (e : ZMod 2) (i j : ℤ) :
    ModuleCat ℚ :=
  (HomotopyCategory.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) i).obj
    (((cohomologyFunctor (ι := ι) (n := n) (w := w) e j).mapHomotopyCategory
      (ComplexShape.up ℤ)).obj X)

/-- The cohomology of an object isomorphic to the class of a complex `K` is the homology of the
complex of rational vector spaces obtained from `K`. -/
theorem nonempty_complexCohomology_linearEquiv {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    {X : HomotopyCategory (hmfAll ι n w) (ComplexShape.up ℤ)}
    {K : CochainComplex (hmfAll ι n w) ℤ}
    (φ : X ≅ (HomotopyCategory.quotient _ _).obj K) (e : ZMod 2) (i j : ℤ) :
    Nonempty (complexCohomology X e i j ≃ₗ[ℚ]
      (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology i) :=
  ⟨((HomotopyCategory.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) i).mapIso
      (((cohomologyFunctor e j).mapHomotopyCategory (ComplexShape.up ℤ)).mapIso φ ≪≫
        ((cohomologyFunctor e j).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K) ≪≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat ℚ) (ComplexShape.up ℤ)
      i).app _).toLinearEquiv⟩

/-- Two tangle diagram codes without end points and without crossings that have the same number
of closed components are equal. -/
theorem eq_of_numCrossings_eq_zero (D D' : TangleB.PD 0 0) (hc : D.numCrossings = 0)
    (hc' : D'.numCrossings = 0) (hl : D.loops = D'.loops) : D = D' := by
  obtain ⟨N, e, h1, h2, ov, l⟩ := D
  obtain ⟨N', e', h1', h2', ov', l'⟩ := D'
  obtain rfl : N = 0 := hc
  obtain rfl : N' = 0 := hc'
  obtain rfl : l = l' := hl
  have he : e = e' := by
    funext w
    rcases w with d | p
    · exact d.1.elim0
    · exact isEmptyElim p
  have hov : ov = ov' := funext fun c => c.elim0
  subst he
  subst hov
  rfl

/-- A code without end points, crossings and closed components has one marking only. -/
theorem marking_eq_minimal (D : TangleB.PD 0 0) (hc : D.numCrossings = 0) (hl : D.loops = 0)
    (m : Marking D) : m = Marking.minimal D := by
  obtain ⟨N, e, h1, h2, ov, l, pl⟩ := D
  obtain rfl : N = 0 := hc
  obtain rfl : l = 0 := hl
  obtain ⟨mk, k1, k2, lm⟩ := m
  have hmk : mk = (Marking.minimal (⟨0, e, h1, h2, ov, 0, pl⟩ : TangleB.PD 0 0)).marks := by
    funext d
    rcases d with d | p
    · exact d.1.elim0
    · exact isEmptyElim p
  have hlm : lm = (Marking.minimal (⟨0, e, h1, h2, ov, 0, pl⟩ : TangleB.PD 0 0)).loopMarks :=
    funext fun i => i.elim0
  subst hmk
  subst hlm
  rfl

/-- A code without end points, crossings and closed components has one orientation only. -/
theorem orientation_eq (D : TangleB.PD 0 0) (hc : D.numCrossings = 0) (hl : D.loops = 0)
    (o o' : D.Orientation) : o = o' := by
  obtain ⟨N, e, h1, h2, ov, l⟩ := D
  obtain rfl : N = 0 := hc
  obtain rfl : l = 0 := hl
  obtain ⟨f, k1, k2, ld⟩ := o
  obtain ⟨f', k1', k2', ld'⟩ := o'
  have hf : f = f' := by
    funext d
    rcases d with d | p
    · exact d.1.elim0
    · exact isEmptyElim p
  have hld : ld = ld' := funext fun i => i.elim0
  subst hf
  subst hld
  rfl

/-- Two marked oriented diagrams without end points, crossings and closed components have the
same complex: there is one such diagram only. -/
theorem nonempty_iso_complex_of_loops_eq_zero (n : ℕ) (D D' : TangleB.PD 0 0)
    (o : D.Orientation) (o' : D'.Orientation) (m : Marking D) (m' : Marking D')
    (ε : Fin 0 ⊕ Fin 0 → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)
    (hε' : ∀ p, o'.out (Sum.inr p) = ε p) (hc : D.numCrossings = 0) (hl : D.loops = 0)
    (hc' : D'.numCrossings = 0) (hl' : D'.loops = 0) :
    Nonempty ((HomotopyCategory.quotient _ _).obj (complex n D' o' m' ε hε') ≅
      (HomotopyCategory.quotient _ _).obj (complex n D o m ε hε)) := by
  obtain rfl := eq_of_numCrossings_eq_zero D D' hc hc' (hl.trans hl'.symm)
  obtain rfl := marking_eq_minimal D hc hl m
  obtain rfl := marking_eq_minimal D hc hl m'
  obtain rfl := orientation_eq D hc hl o o'
  exact ⟨Iso.refl _⟩

/-- An object isomorphic to the complex of a diagram without end points, crossings and closed
components, for any `n`: its cohomology has dimension one in cohomological degree `0`, even
parity and degree `0`, and vanishes elsewhere.  The link diagram code `D₀` without crossings and
closed components is the one of which `D` is the tangle diagram code. -/
theorem finrank_complexCohomology_of_loops_eq_zero (n : ℕ) (D₀ : Diagram.PD)
    (h₀ : D₀.numCrossings = 0) (hl₀ : D₀.loops = 0) (D : TangleB.PD 0 0)
    (o : D.Orientation) (m : Marking D) (ε : Fin 0 ⊕ Fin 0 → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) (hc : D.numCrossings = 0) (hl : D.loops = 0)
    {X : HomotopyCategory (hmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n ε)) (ComplexShape.up ℤ)}
    (φ : X ≅ (HomotopyCategory.quotient _ _).obj (complex n D o m ε hε)) (e : ZMod 2) (i j : ℤ) :
    Module.finrank ℚ (complexCohomology X e i j) = if i = 0 ∧ e = 0 ∧ j = 0 then 1 else 0 := by
  obtain ⟨ψ⟩ := nonempty_complexCohomology_linearEquiv φ e i j
  rw [ψ.finrank_eq]
  obtain rfl := marking_eq_minimal D hc hl m
  obtain rfl := eq_of_numCrossings_eq_zero D (TangleB.PD.ofLinkCode D₀) hc h₀ (hl.trans hl₀.symm)
  exact (finite_and_finrank_homology_complex_of_loops_eq_zero D₀ o h₀ hl₀ n ε hε e j _ rfl i).2

/-- An object isomorphic to the complex of a diagram without end points and crossings with one
closed component and no mark, for any `n`: its cohomology has dimension one in cohomological
degree `0`, odd parity and each of the degrees `1 - n, 3 - n, …, n - 1`, and vanishes elsewhere.
The link diagram code `D₀` without crossings and with one closed component is the one of which `D`
is the tangle diagram code. -/
theorem finrank_complexCohomology_of_loops_eq_one (n : ℕ) (D₀ : Diagram.PD)
    (h₀ : D₀.numCrossings = 0) (hl₀ : D₀.loops = 1) (D : TangleB.PD 0 0)
    (o : D.Orientation) (ε : Fin 0 ⊕ Fin 0 → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) (hc : D.numCrossings = 0) (hl : D.loops = 1)
    {X : HomotopyCategory (hmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n ε)) (ComplexShape.up ℤ)}
    (φ : X ≅ (HomotopyCategory.quotient _ _).obj (complex n D o (Marking.minimal D) ε hε))
    (e : ZMod 2) (i j : ℤ) :
    Module.finrank ℚ (complexCohomology X e i j)
      = if i = 0 ∧ e = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  obtain ⟨ψ⟩ := nonempty_complexCohomology_linearEquiv φ e i j
  rw [ψ.finrank_eq]
  obtain rfl := eq_of_numCrossings_eq_zero D (TangleB.PD.ofLinkCode D₀) hc h₀ (hl.trans hl₀.symm)
  exact (finite_and_finrank_homology_complex_of_loops_eq_one D₀ o h₀ hl₀ n ε hε e j _ rfl i).2

end KhovanovRozansky
