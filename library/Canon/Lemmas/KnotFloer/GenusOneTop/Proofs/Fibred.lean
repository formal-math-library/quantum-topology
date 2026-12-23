/-
The top knot Floer group of a fibred knot of genus one is infinite cyclic.
-/
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.Classification
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.FibreLongitude
import Canon.Lemmas.KnotFloer.GenusOneTop.Presentations
import Canon.Lemmas.KnotFloer.GenusOneTop.SingleState
import Canon.Lemmas.TwistedAlexander.Detection.KnotFibre
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# Fibred knots of genus one

A fibre surface of a fibred knot has the genus of the knot, so a fibred knot of genus one is a
trefoil or the figure-eight knot.  Each has a grid diagram with one state of top Alexander
grading, so its knot Floer homology in that grading is infinite cyclic.

## Main results

* `Knot.IsFibreSurface.isOfType_genus`: a fibre surface has the genus of the knot;
* `KnotFloer.top_addEquiv_int_of_isFibred_of_genus_eq_one`: the top group.
-/

open scoped DirectSum Manifold
open Metric

namespace Knot

/-- A fibre surface of a knot of the 3-sphere has the genus of the knot. -/
theorem IsFibreSurface.isOfType_genus
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hF : IsFibreSurface K F) :
    Surface.IsOfType F (genus K) 1 0 := by
  obtain ⟨g, hg⟩ := hF.isSeifertSurface.exists_isOfType
  obtain ⟨x, μ, ℓ, ι, -, hι, hrange, -⟩ :=
    GenusOneFibred.exists_isPeripheralPair_surfaceRelator hF hg
  obtain ⟨S, _, s, hS, ⟨e⟩⟩ := hF.isFibred.exists_isOfType_mulEquiv_commutator x
  obtain ⟨r, ⟨a⟩, hr, -⟩ := hS.exists_addEquiv_abelianization s
  let b : FreeAbelianGroup (Fin g ⊕ Fin g) ≃+ (Fin r → ℤ) :=
    (MulEquiv.toAdditive (((MonoidHom.ofInjective hι).trans
      (MulEquiv.subgroupCongr hrange)).trans e.symm).abelianizationCongr).trans a
  have h := ((FreeAbelianGroup.equivFinsupp (Fin g ⊕ Fin g)).symm.trans
    b).toIntLinearEquiv.finrank_eq
  rw [Module.finrank_finsupp, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin,
    Module.finrank_pi, Fintype.card_fin] at h
  have := hr one_pos
  rwa [show genus K = g by omega]

end Knot

namespace KnotFloer

open Grid

/-- **The top group of a fibred knot of genus one.**  The hat grid homology over `ℤ` in Alexander
grading one of any diagram of a fibred knot of genus one is infinite cyclic. -/
theorem top_addEquiv_int_of_isFibred_of_genus_eq_one
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsFibred K) (hg : Knot.genus K = 1)
    {n : ℕ} (G : Diagram n) (hG : G.Presents K) (S : SignAssignment n) (i : Fin n) :
    Nonempty ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (1 : ℚ)) ≃+ ℤ) := by
  obtain ⟨F, hF⟩ := Knot.isFibred_iff_exists_isFibreSurface.1 hK
  have hF1 := hF.isOfType_genus
  rw [hg] at hF1
  rcases Knot.GenusOneFibred.isotopicB_trefoil_or_figureEight hF hF1 with h | h | h
  · obtain ⟨x₀, hd, hA₀, hA, h0⟩ := Diagram.rightTrefoilBraided_top
    obtain ⟨m, L, hL, hiso⟩ := Diagram.presents_rightTrefoilBraided
    exact Diagram.nonempty_directSum_one_addEquiv_int_of_single
      ⟨m, L, hL, hiso.trans h.symm⟩ hd hA₀ hA h0 G hG S i
  · obtain ⟨x₀, hd, hA₀, hA, h0⟩ := Diagram.leftTrefoilBraided_top
    obtain ⟨m, L, hL, hiso⟩ := Diagram.presents_leftTrefoilBraided
    exact Diagram.nonempty_directSum_one_addEquiv_int_of_single
      ⟨m, L, hL, hiso.trans h.symm⟩ hd hA₀ hA h0 G hG S i
  · obtain ⟨x₀, hd, hA₀, hA, h0⟩ := Diagram.figureEightBraided_top
    obtain ⟨m, L, hL, hiso⟩ := Diagram.presents_figureEightBraided
    exact Diagram.nonempty_directSum_one_addEquiv_int_of_single
      ⟨m, L, hL, hiso.trans h.symm⟩ hd hA₀ hA h0 G hG S i

end KnotFloer
