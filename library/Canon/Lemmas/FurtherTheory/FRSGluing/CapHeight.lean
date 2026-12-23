/-
The height over the rims on the hemispheres of a cut surface.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutPieces
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# The height over the rims on a cut surface

On a surface cut along circles, the height over the rims of the points of the hemispheres, continued
by `0` to what is left of the old surface, is continuous.

## Main definitions

* `FurtherTheory.FRSGluing.CutPieces.capHeight`: this height.

## Main results

* `FurtherTheory.FRSGluing.CutPieces.continuous_capHeight`.
-/

open BordismB Manifold Set Filter
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FRSGluing

variable {M N : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier} {ε : ℝ}

theorem abs_height_eq {b : Bool} {u : S2} (h : 0 ≤ side b * height u) :
    |height u| = side b * height u := by
  rw [← abs_of_nonneg h, abs_mul]
  cases b <;> simp [side]

theorem height_le_one (u : S2) : |height u| ≤ 1 := by
  have h := DefectTQFT.RoundSheets.sqLength_spacePoint u
  simp only [sqLength] at h
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  show (DefectTQFT.RoundSheets.spacePoint u).2.2 * (DefectTQFT.RoundSheets.spacePoint u).2.2 ≤ 1
  nlinarith [sq_nonneg (DefectTQFT.RoundSheets.spacePoint u).1,
    sq_nonneg (DefectTQFT.RoundSheets.spacePoint u).2.1]

namespace CutPieces

variable (K : CutPieces f ε N)

/-- The height over the rims of a point of the hemispheres, `0` at the other points. -/
def capHeight (y : N.carrier) : ℝ :=
  sSup {h | ∃ i b u, 0 ≤ side b * height u ∧ K.cap i b u = y ∧ h = |height u|}

theorem capHeight_cap {i : ι} {b : Bool} {u : S2} (hu : 0 ≤ side b * height u) :
    K.capHeight (K.cap i b u) = |height u| := by
  rw [capHeight, show {h | ∃ j c v, 0 ≤ side c * height v ∧ K.cap j c v = K.cap i b u ∧
    h = |height v|} = {|height u|} from ?_, csSup_singleton]
  refine Set.ext fun h => ⟨?_, fun e => ⟨i, b, u, hu, rfl, e⟩⟩
  rintro ⟨j, c, v, hv, e, rfl⟩
  obtain ⟨-, -, rfl⟩ := K.cap_injective j i c b v (mem_polarCap_of_nonneg K.width.1 hv) u
    (mem_polarCap_of_nonneg K.width.1 hu) e
  rfl

theorem capHeight_rest {x : M.carrier} (hx : x ∉ equators f) : K.capHeight (K.rest x) = 0 := by
  rw [capHeight, show {h | ∃ j c v, 0 ≤ side c * height v ∧ K.cap j c v = K.rest x ∧
    h = |height v|} = ∅ from ?_, Real.sSup_empty]
  refine eq_empty_of_forall_notMem ?_
  rintro h ⟨j, c, v, hv, e, -⟩
  exact K.rest_ne_cap hx hv e.symm

theorem capHeight_cap_of_mem {i : ι} {b : Bool} {u : S2} (hu : u ∈ polarCap ε b) :
    K.capHeight (K.cap i b u) = max 0 (side b * height u) := by
  rcases lt_or_ge (side b * height u) 0 with h | h
  · rw [K.cap_eq_rest hu h, max_eq_left h.le]
    exact K.capHeight_rest (K.collar_notMem (abs_height_lt K.width.1 hu h.le)
      fun h0 => by simp [h0] at h)
  · rw [K.capHeight_cap h, max_eq_right h, abs_height_eq h]

theorem capHeight_nonneg (y : N.carrier) : 0 ≤ K.capHeight y := by
  rcases K.rest_or_cap y with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
  · exact (K.capHeight_rest hx).ge
  · exact (K.capHeight_cap hu).ge.trans' (abs_nonneg _)

theorem capHeight_le_one (y : N.carrier) : K.capHeight y ≤ 1 := by
  rcases K.rest_or_cap y with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
  · exact (K.capHeight_rest hx).le.trans zero_le_one
  · exact (K.capHeight_cap hu).le.trans (height_le_one u)

/-- **The height over the rims is continuous.** -/
theorem continuous_capHeight : Continuous K.capHeight := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases K.rest_or_cap y with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
  · rw [ContinuousAt, ← (K.isLocalDiffeomorphAt_rest hx).map_nhds_eq', tendsto_map'_iff,
      K.capHeight_rest hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [K.isClosed_equators.isOpen_compl.mem_nhds hx] with z hz
    exact (K.capHeight_rest hz).symm
  · have hu' := mem_polarCap_of_nonneg K.width.1 hu
    rw [ContinuousAt, ← (K.isLocalDiffeomorphAt_cap hu').map_nhds_eq', tendsto_map'_iff,
      K.capHeight_cap_of_mem hu']
    refine ((continuous_const.max (continuous_const.mul continuous_height)).tendsto u).congr' ?_
    filter_upwards [(isOpen_polarCap ε b).mem_nhds hu'] with z hz
    exact (K.capHeight_cap_of_mem hz).symm

end CutPieces

end FurtherTheory.FRSGluing

end
