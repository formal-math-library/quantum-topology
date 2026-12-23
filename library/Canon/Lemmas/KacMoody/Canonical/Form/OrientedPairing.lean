/-
The values of the Hom pairing on products of the `F_i`, for an orientation of a Dynkin graph.
-/
import Canon.KLR.OrientedDatum
import Canon.Lemmas.KacMoody.Canonical.Form.DownDimension
import Canon.Lemmas.KacMoody.Canonical.Form.UPairing

/-!
# The pairing of the products of the `F_i`

For an orientation of a graph of finite type the graded dimensions modulo bubbles between the
1-morphisms of two products of the `F_i` are the values of Lusztig's form, as soon as the bent
arrows of Rouquier's category `B` are independent modulo bubbles. This is the hypothesis on the
products of the `F_i` of `KacMoody.U.isHomPairing_pullbackPairing`.

* `KacMoody.U.word_negWord_val`: the letters of a product of the `F_i`.
* `KacMoody.U.finrank_hBar_negWord_eq_coeff_form`: the values.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory
open scoped RatFunc

namespace KacMoody.U

section Letters

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]

/-- The 1-morphism of a product of the `F_i` is the word of these letters. -/
theorem word_negWord_val (u : List I) (lam mu : X)
    (hu : lam + QuantumGroup.Udot.wtDiv α (u.map fun i => ((-1 : ℤˣ), i, 1)) = mu) :
    (word k α h Q c (u.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hu).1 = Spanning.Fword u := by
  show plainWord (u.map fun i => ((-1 : ℤˣ), i, 1)) = _
  simp [plainWord, Spanning.Fword, List.flatMap_map, ← List.map_eq_flatMap]

end Letters

variable {I : Type u} [Fintype I] [DecidableEq I] (D : Digraph I)
  [Fact (D.toSimpleGraphStrict = ⊥)] {X : Type v} [AddCommGroup X] {k : Type w} [Field k]
  {α : I → X} {h : I → X →+ ℤ} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h
    (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c)]

/-- For an orientation of a graph of finite type, if no bent arrow of `B` but zero is divisible
by bubbles, the graded dimensions modulo bubbles between products of the `F_i` are Lusztig's
form. -/
theorem finrank_hBar_negWord_eq_coeff_form
    (hfin : (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType)
    (hα : ∀ i j, h i (α j) = (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).cartan i j)
    (hQ0 : ∀ i, KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![(KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).pairing i i,
        (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).pairing j j]
      (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i j)
      (-(2 * (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).pairing i j)))
    (hQs : ∀ s t, KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ t s =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ s t))
    (ht : ∀ i j, i ≠ j →
      IsUnit ((KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩ i j).coeff
        (Finsupp.single 0
          (-(KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).cartan i j).toNat)))
    (hinj :
      letI := grading k α h _ c (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive) hα hQ0 hQ
      ∀ (lam mu : X)
        (f g : obj k α h (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c lam ⟶
          obj k α h (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c mu)
        (u v : List I) (hf : f.1 = Spanning.Fword u) (hg : g.1 = Spanning.Fword v) (n : ℤ),
      ∀ t ∈ halfDegree (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩)
          (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive).pairing v.reverse u.reverse n,
        downLift hQ0 hQs f g hf hg t ∈ Grading.divisible f g 1 n → t = 0)
    (lam mu : X) (w w' : List I)
    (hw : lam + QuantumGroup.Udot.wtDiv α (w.map fun i => ((-1 : ℤˣ), i, 1)) = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (w'.map fun i => ((-1 : ℤˣ), i, 1)) = mu) (n : ℤ) :
    letI := grading k α h _ c (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive) hα hQ0 hQ
    (Module.finrank k (Grading.HBar (k := k) (smul_mem_grading_deg
          (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive) hα hQ0 hQ)
        (word k α h (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c
          (w.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw)
        (word k α h (KLRAlgebra.orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) c
          (w'.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw') n) : ℚ) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (QuantumGroup.LusztigFree.form (KLRAlgebra.graphCartanDatum D.toSimpleGraphInclusive)
          (QuantumGroup.LusztigFree.word w) (QuantumGroup.LusztigFree.word w'))).coeff n :=
  finrank_hBar_eq_coeff_form D hfin hα hQ0 hQ hQs ht _ _ (word_negWord_val w lam mu hw)
    (word_negWord_val w' lam mu hw') n
    (hinj lam mu _ _ w w' (word_negWord_val w lam mu hw) (word_negWord_val w' lam mu hw') n)

end KacMoody.U
