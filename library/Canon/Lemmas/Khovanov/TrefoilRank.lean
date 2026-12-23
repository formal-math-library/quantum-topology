/-
Knots with the Khovanov homology of a trefoil have small reduced Khovanov homology.
-/
import Canon.Lemmas.Algebra.FinrankAdditive
import Canon.Lemmas.FloerAnalysis.BDC.MirrorRank
import Canon.Lemmas.Khovanov.LeftTrefoilTable
import Canon.Lemmas.Khovanov.ReducedRank

/-!
# The rank step of trefoil detection

Over two elements the Khovanov homology of either trefoil has total dimension six.  A knot with
the bigraded Khovanov homology of a trefoil over two elements therefore has reduced Khovanov
homology of total dimension three modulo two and at most three over the rationals; this is the
input to the rank inequality with knot Floer homology.

## Main results

* `KhovanovB.finrank_directSum_homology_of_trefoil`: the total dimension six.
* `KhovanovB.finrank_directSum_reducedHomology_rat_le_three`: the rank bound over `ℚ`.
-/

open scoped Manifold DirectSum

namespace KhovanovB

open Diagram Diagram.Example

/-- Bidegree-wise isomorphic homologies have equal total dimension. -/
theorem finrank_directSum_homology_congr {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (h : ∀ i j : ℤ, Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) :
    Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, homology (ZMod 2) D o b.1 b.2) =
      Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, homology (ZMod 2) D' o' b.1 b.2) :=
  (DFinsupp.mapRange.linearEquiv fun b : ℤ × ℤ => (h b.1 b.2).some).finrank_eq

/-- The standard diagram of the left-handed trefoil has total dimension six over two elements. -/
theorem finrank_directSum_homology_leftTrefoilCode :
    Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ,
      homology (ZMod 2) (trefoilCode true) (trefoilCodeOrientation true) b.1 b.2) = 6 := by
  have hfin : ∀ b : ℤ × ℤ, Module.Finite (ZMod 2)
      (homology (ZMod 2) (trefoilCode true) (trefoilCodeOrientation true) b.1 b.2) :=
    fun b => finiteDimensional_homology (ZMod 2) _ b.1 b.2
  rw [Module.finrank_directSum_of_subsingleton (R := ZMod 2) _
    ({(0, -1), (0, -3), (-2, -5), (-2, -7), (-3, -7), (-3, -9)} : Finset (ℤ × ℤ))
    fun b hb => Module.finrank_zero_iff.1
      ((finrank_homology_leftTrefoilCode b.1 b.2).trans (if_neg hb))]
  rw [Finset.sum_congr rfl fun b hb =>
    (finrank_homology_leftTrefoilCode b.1 b.2).trans (if_pos hb)]
  rfl

/-- An oriented diagram of the left- or right-handed trefoil has total dimension six over two
elements. -/
theorem finrank_directSum_homology_of_trefoil {D : PD} {o : D.Orientation}
    (h : D.IsDiagramOfSphere o Knot.rightTrefoil.toSphere ∨
      D.IsDiagramOfSphere o Knot.leftTrefoil.toSphere) :
    Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, homology (ZMod 2) D o b.1 b.2) = 6 := by
  rw [← finrank_directSum_homology_leftTrefoilCode]
  rcases h with h | h
  · have hR := Diagram.PD.isDiagramOf_trefoilCode_leftTrefoil.mirror
    obtain ⟨L, hL, hDL⟩ := h
    obtain ⟨P, hP, L', hL', hPL⟩ := hR
    have hT : (trefoilCode true).mirror.IsDiagramOf _ L :=
      ⟨P, hP, L', ((Knot.Link.isotopic_toSphere_iff.1 hL).symm).trans hL', hPL⟩
    rw [finrank_directSum_homology_congr fun i j =>
      nonempty_homologyEquiv_of_planarChain (ZMod 2) (hDL.planarChain hT) i j]
    let c : (trefoilCode true).Crossing := (0 : Fin 3)
    let e : (trefoilCode true).Edge := (trefoilCode true).edgeOf (c, (0 : ZMod 4))
    let e' : (trefoilCode true).mirror.Edge :=
      (trefoilCode true).mirror.edgeOf (c, (0 : ZMod 4))
    rw [finrank_directSum_homology_eq_two_mul e', finrank_directSum_homology_eq_two_mul e,
      FloerAnalysis.BDC.finrank_reducedHomology_mirror e (trefoilCodeOrientation true)]
  · obtain ⟨L, hL, hDL⟩ := h
    obtain ⟨P, hP, L', hL', hPL⟩ := Diagram.PD.isDiagramOf_trefoilCode_leftTrefoil
    have hT : (trefoilCode true).IsDiagramOf (trefoilCodeOrientation true) L :=
      ⟨P, hP, L', ((Knot.Link.isotopic_toSphere_iff.1 hL).symm).trans hL', hPL⟩
    exact finrank_directSum_homology_congr fun i j =>
      nonempty_homologyEquiv_of_planarChain (ZMod 2) (hDL.planarChain hT) i j

/-- A diagram with the Khovanov homology of a trefoil over two elements, at any marked arc, has
rational reduced Khovanov homology of dimension at most three. -/
theorem finrank_directSum_reducedHomology_rat_le_three {D D' : PD} {o : D.Orientation}
    {o' : D'.Orientation} (p : D.Edge)
    (hT : D'.IsDiagramOfSphere o' Knot.rightTrefoil.toSphere ∨
      D'.IsDiagramOfSphere o' Knot.leftTrefoil.toSphere)
    (h : ∀ i j : ℤ, Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) :
    Module.finrank ℚ (⨁ b : ℤ × ℤ, reducedHomology ℚ D o p b.1 b.2) ≤ 3 := by
  have h1 := finrank_directSum_reducedHomology_rat_le_half p o
  have h2 := (finrank_directSum_homology_congr h).trans (finrank_directSum_homology_of_trefoil hT)
  omega

end KhovanovB
