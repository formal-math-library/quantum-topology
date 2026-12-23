/-
The number of towers is subadditive in surgery triangles, so large surgeries determine it.
-/
import Canon.Lemmas.FloerTheory.LargeSurgery.TotalIndex.Proofs.Sphere
import Canon.Lemmas.FloerTheory.SlopeFillings.Rate
import Canon.Lemmas.FloerTheory.SurgeryChain.Proofs.Induction
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift

/-!
# Towers in surgery triangles

Along the tube twisted `a` times the surgeries with coefficients `a` and `a + 1` are those with
`0` and `1`, so with the manifold itself their total plus groups form an exact triangle, and the
towers of one are at most those of the other two.  If on large surgeries of every knot the towers
grow with the first homology, then, by the induction along knot surgeries, a rational homology
sphere has as many towers as its first homology has elements.

## Main results

* `FloerTheory.LargeSurgery.towerCount_triangle`
* `FloerTheory.LargeSurgery.towerCount_eq_firstHomologyOrder_of_large`
-/

open scoped Manifold ContDiff Polynomial
open Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.LargeSurgery

/-- **Subadditivity in a surgery triangle.** -/
theorem towerCount_triangle (Y N N' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace Y.carrier]
    {K : Knot.Link (𝓡 3) Y.carrier 1} {T : Knot.Tube K} {a : ℤ}
    (hN : IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation)
    (hN' : IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation) :
    towerCount N' ≤ towerCount Y + towerCount N := by
  have h₀ := (FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff (T := T) 0 a).2
    (by rwa [zero_add] : IsOrientedDehnSurgery Y.orientation T (fun _ => 0 + a) (fun _ => 1)
      N.orientation)
  have h₁ := (FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff (T := T) 1 a).2
    (by rwa [add_comm] : IsOrientedDehnSurgery Y.orientation T (fun _ => 1 + a) (fun _ => 1)
      N'.orientation)
  obtain ⟨hcN, hcN', -, ⟨⟨A, hA⟩, ⟨B, hB⟩, C, hC⟩, -, htri⟩ :=
    FloerAnalysis.Surgery.Plus.surgery_exact_triangle h₀ h₁
  obtain ⟨f, g, h, hfg, hgh, hhf⟩ := htri A B C hA hB hC
  have hle := variableIndex_le_add (variableHasFiniteIndex_totalPlus hA)
    (variableHasFiniteIndex_totalPlus hB) (variableHasFiniteIndex_totalPlus hC)
    (exists_pow_smul_eq_zero_totalPlus hB) hfg hgh hhf
  rwa [← towerCount_eq hA, ← towerCount_eq hB, ← towerCount_eq hC] at hle

/-- **As many towers as elements of the first homology**, for every rational homology sphere, if
this proportion holds on the large surgeries of every knot. -/
theorem towerCount_eq_firstHomologyOrder_of_large
    (hlarge : ∀ (Y : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
      (T : Knot.Tube K), IsRationalHomologySphere (𝓡 3) Y.carrier →
      T.PreservesOrientation Y.orientation →
      ∃ B : ℕ, ∀ a : ℤ, B ≤ a.natAbs → ∀ N : BordismB.ClosedOrientedManifold 3,
        IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation →
        IsRationalHomologySphere (𝓡 3) N.carrier →
        (firstHomologyOrder Y.carrier : ℤ) * towerCount N =
          firstHomologyOrder N.carrier * towerCount Y)
    {M : BordismB.ClosedOrientedManifold 3} (hM : IsRationalHomologySphere (𝓡 3) M.carrier) :
    towerCount M = firstHomologyOrder M.carrier := by
  refine SurgeryChain.induction_of_isRationalHomologySphere
    (P := fun M => towerCount M = firstHomologyOrder M.carrier) ?_ ?_ ?_ hM
  · have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    have := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
      (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv
    rw [towerCount_sphere, firstHomologyOrder, Nat.card_eq_one_iff_unique.2 ⟨this, ⟨0⟩⟩,
      Nat.cast_one]
  · intro M N h
    obtain ⟨φ, hφ⟩ := h
    have he : firstHomologyOrder M.carrier = firstHomologyOrder N.carrier :=
      Nat.card_congr ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of M.carrier)
          (Y := TopCat.of N.carrier) φ.toHomeomorph)).toLinearEquiv.toEquiv)
    rw [towerCount_congr M N ⟨φ, hφ⟩, he]
  · intro M N hM hN K T a hs
    have h := SlopeFillings.count_eq_of_knot_surgery towerCount towerCount_congr
      (fun Y N N' K T a hY _ _ hs hs' _ => by
        have := hY.2.2.2.2.1
        exact towerCount_triangle Y N N' hs hs') hlarge hM hN hs
    have := hM.2.2.2.2.2
    have := hN.2.2.2.2.2
    have hM0 : (firstHomologyOrder M.carrier : ℤ) ≠ 0 := Int.natCast_ne_zero.2 Nat.card_pos.ne'
    have hN0 : (firstHomologyOrder N.carrier : ℤ) ≠ 0 := Int.natCast_ne_zero.2 Nat.card_pos.ne'
    constructor
    · intro e
      rw [e] at h
      exact mul_left_cancel₀ hM0 (h.symm.trans (mul_comm _ _))
    · intro e
      rw [e] at h
      exact mul_left_cancel₀ hN0 (h.trans (mul_comm _ _))

end FloerTheory.LargeSurgery
