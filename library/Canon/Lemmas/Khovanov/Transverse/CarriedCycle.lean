/-
Cycles carried along a relabelling.
-/
import Canon.Lemmas.Khovanov.Transverse.ShiftedClass

/-!
# Cycles carried along a relabelling

A cycle of an oriented diagram, carried to a relabelled diagram with corresponding directions
with the signs of the order of the 1-smoothed crossings, is a cycle of the same bidegree.

## Main results

* `KhovanovB.exists_shiftedCycles_carried`: the carried cycle.
-/

namespace KhovanovB

open Diagram

universe u

variable {D D' : PD} {f : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The carried cycle of a cycle of some bidegree is one of the same bidegree. -/
theorem exists_shiftedCycles_carried {R : Type u} [CommRing R] (h : D.IsIsoVia D' f r)
    (o : D.Orientation) (o' : D'.Orientation) (ho : ∀ d, o'.out d = (h.mapOrientation o).out d)
    {i j : ℤ} (z : shiftedCycles R D o i j) :
    ∃ z' : shiftedCycles R D' o' i j, ∀ S, z'.1 (EnhancedState.isoEquiv h S) =
      ((CubeRelabel.reorderSign f S.state : ℤ) : R) * z.1 S := by
  set g : EnhancedState D' → R := fun S' =>
    ((CubeRelabel.reorderSign f ((EnhancedState.isoEquiv h).symm S').state : ℤ) : R) *
      z.1 ((EnhancedState.isoEquiv h).symm S') with hg
  have hgS : ∀ S, g (EnhancedState.isoEquiv h S) =
      ((CubeRelabel.reorderSign f S.state : ℤ) : R) * z.1 S := fun S => by
    simp only [hg, Equiv.symm_apply_apply]
  refine ⟨⟨g, ?_, fun S' hS' => ?_⟩, hgS⟩
  · refine funext fun T' => ?_
    obtain ⟨T, rfl⟩ := (EnhancedState.isoEquiv h).surjective T'
    have hinc : ∀ S, incidence D' (EnhancedState.isoEquiv h S) (EnhancedState.isoEquiv h T) =
        CubeRelabel.reorderSign f S.state * CubeRelabel.reorderSign f T.state *
          incidence D S T := fun S => by
      have hsig : ∀ x, EnhancedState.equivSigma D' (EnhancedState.isoEquiv h x) =
          PlanarCube.isoEquiv h (EnhancedState.equivSigma D x) := fun x => by
        simp [EnhancedState.isoEquiv]
      rw [incidence_eq_planarCube D.isPlanar, incidence_eq_planarCube D'.isPlanar, hsig, hsig]
      exact PlanarCube.incidence_isoEquiv h D.isPlanar _ _
    rw [differential_apply, ← Equiv.sum_comp (EnhancedState.isoEquiv h), Pi.zero_apply]
    have h0 := congrFun (LinearMap.mem_ker.1 z.2.1) T
    rw [differential_apply, Pi.zero_apply] at h0
    rw [← mul_zero ((CubeRelabel.reorderSign f T.state : ℤ) : R), ← h0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hsq : ((CubeRelabel.reorderSign f S.state : ℤ) : R) *
        ((CubeRelabel.reorderSign f S.state : ℤ) : R) = 1 := by
      rcases neg_one_pow_eq_or ℤ (CubeRelabel.inversions f S.state) with hs | hs <;>
        simp [CubeRelabel.reorderSign, hs]
    rw [hgS, hinc, Int.cast_mul, Int.cast_mul]
    calc ((CubeRelabel.reorderSign f S.state : ℤ) : R) * z.1 S *
          (((CubeRelabel.reorderSign f S.state : ℤ) : R) *
            ((CubeRelabel.reorderSign f T.state : ℤ) : R) * ((incidence D S T : ℤ) : R))
        = (((CubeRelabel.reorderSign f S.state : ℤ) : R) *
            ((CubeRelabel.reorderSign f S.state : ℤ) : R)) *
            (((CubeRelabel.reorderSign f T.state : ℤ) : R) *
              (z.1 S * ((incidence D S T : ℤ) : R))) := by ring
      _ = _ := by rw [hsq, one_mul]
  · obtain ⟨S, rfl⟩ := (EnhancedState.isoEquiv h).surjective S'
    rw [hgS] at hS'
    obtain ⟨h1, h2⟩ := z.2.2 S (fun h0 => hS' (by rw [h0, mul_zero]))
    obtain ⟨k1, k2⟩ := EnhancedState.height_qDegree_isoEquiv h S
    rw [k1, k2, card_filter_sign_of_isIsoVia h o o' ho, card_filter_sign_of_isIsoVia h o o' ho]
    exact ⟨h1, h2⟩

end KhovanovB
