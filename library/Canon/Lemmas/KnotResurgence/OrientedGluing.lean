/-
Oriented ideal triangulations and the orientation of the ambient manifold.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.FurtherTheory.KnotTriangulations.FaceSigns
import Canon.Lemmas.RelativeModular.StateSum.Basic.Numbering

/-!
# Oriented triangulations of subsets of oriented manifolds

A tetrahedron in an oriented 3-manifold has the local sign `1` or `-1`, by which the orientation
given by the numbering of its vertices differs from that of the manifold.  Across a glued face this
sign changes by minus the sign of the gluing map, so all gluing maps are odd exactly when the
orientations given by the numberings agree.

## Main results

* `TuraevViro.GluedTetrahedra.localSign_eq`: the local signs of two glued tetrahedra.
* `TuraevViro.GluedTetrahedra.isOrientedIdeal_iff_localSign_eq`: the oriented ideal triangulations
  are the ideal ones in which glued tetrahedra have the same local sign.
-/

noncomputable section

open FurtherTheory.TriangulationSigns Filter Ptolemy Topology
open scoped Manifold

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : Set M} {T : GluedTetrahedra ↥S}

/-- **Local signs across a face.**  The local signs `s` and `s'` of two glued tetrahedra in an
oriented 3-manifold differ by minus the sign of the gluing map of their common face. -/
theorem localSign_eq {f : T.Face} {s s' : ℤ}
    (h : o.HasLocalSign (pieceMap T (T.side (f, false)).1) centre s)
    (h' : o.HasLocalSign (pieceMap T (T.side (f, true)).1) centre s') :
    s = -(Equiv.Perm.sign (T.perm f) : ℤ) * s' := by
  set σ := T.perm f with hσ
  set a := (T.side (f, false)).2 with ha
  have hD : (reflectLinear σ a).det = ((-Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
    rw [det_reflectLinear, HTriangulation.det_reflectMatrix_eq_sign]
    simp
  have hne : (reflectLinear σ a).det ≠ 0 := by
    rw [hD]
    exact_mod_cast (-Equiv.Perm.sign σ).ne_zero
  let L := (reflectLinear σ a).toContinuousLinearEquivOfDetNeZero hne
  have eL : LinearMap.det L.toLinearEquiv.toLinearMap = ((-Equiv.Perm.sign σ : ℤˣ) : ℤ) := hD
  have hx : Continuous fun y => simplexPoint y a :=
    (continuous_apply a).comp continuous_simplexPoint
  -- the sign on the far side
  set q := nearFacePoint a (-(1 / 96)) with hq
  have hqN : q ∈ sideNhd a := nearFacePoint_mem_sideNhd (by norm_num) (by norm_num)
  have hqa : simplexPoint q a < 0 := by simp [hq, simplexPoint_nearFacePoint]
  have hfar := hasLocalSign_pieceMap T h' (reflectThrough_mem_coreNhd (σ := σ) hqN hqa)
  rw [reflectThrough_eq] at hfar
  have hsq : o.HasLocalSign (crossMap T f) q (((-Equiv.Perm.sign σ : ℤˣ) : ℤ) * s') := by
    refine (Manifold.Orientation.HasLocalSign.comp_linear_add L _ ?_ hfar).congr ?_
    · rcases Int.units_eq_one_or (-Equiv.Perm.sign σ) with hs | hs
      · exact Or.inl ⟨by rw [hs]; rfl, by rw [eL, hs]; norm_num⟩
      · exact Or.inr ⟨by rw [hs]; rfl, by rw [eL, hs]; norm_num⟩
    · filter_upwards [hx.continuousAt.eventually (gt_mem_nhds hqa)] with w hw
      rw [crossMap, ← ha, if_neg hw.not_ge, ← hσ, reflectThrough_eq w]
      rfl
  -- the sign on the near side
  set p := nearFacePoint a (1 / 96) with hp
  have hpN : p ∈ sideNhd a := nearFacePoint_mem_sideNhd (by norm_num) (by norm_num)
  have hpT : p ∈ coreNhd := fun i => by
    rw [hp, simplexPoint_nearFacePoint]
    dsimp only
    split_ifs <;> norm_num
  have hsp : o.HasLocalSign (crossMap T f) p s := by
    refine (hasLocalSign_pieceMap T h hpT).congr ?_
    filter_upwards [isOpen_coreNhd.mem_nhds hpT] with w hw
    rw [crossMap, if_pos (hw _).1.le]
  have hkey := hsp.unique isOpen_sideNhd (continuousOn_crossMap T f) (injOn_crossMap T f) hpN
    (hsq.of_isPreconnected (by norm_num) isOpen_sideNhd (continuousOn_crossMap T f)
      (injOn_crossMap T f) convex_sideNhd.isPreconnected subset_rfl hqN hpN)
  rw [hkey]
  simp

/-- **Oriented ideal triangulations.**  Let `T` be an ideal triangulation of a subset of an oriented
3-manifold and let `ε t` be the local sign of the tetrahedron `t`: whether the numbering of its
vertices gives the orientation of the manifold or the opposite one.  Then `T` is an oriented ideal
triangulation exactly when tetrahedra with a common face have the same sign. -/
theorem isOrientedIdeal_iff_localSign_eq (hT : ∀ t a, T.ideal t a) {ε : T.Tet → ℤ}
    (hε : ∀ t, o.HasLocalSign (pieceMap T t) centre (ε t)) :
    T.IsOrientedIdeal ↔ ∀ f, ε (T.side (f, false)).1 = ε (T.side (f, true)).1 := by
  refine ⟨fun h f => ?_, fun h => ⟨hT, fun f => ?_⟩⟩
  · rw [localSign_eq (hε _) (hε _), h.2 f]
    simp
  · have e := localSign_eq (f := f) (hε _) (hε _)
    rw [h f] at e
    rcases Int.units_eq_one_or (Equiv.Perm.sign (T.perm f)) with hs | hs
    · rw [hs] at e
      rcases (hε (T.side (f, true)).1).eq_one_or_neg_one with h1 | h1 <;> rw [h1] at e <;> simp at e
    · exact hs

end TuraevViro.GluedTetrahedra

end
