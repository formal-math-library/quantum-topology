/-
Piccirillo's knot is not slice and not concordant to the Conway knot.
-/
import Canon.Knot.ConwayKnot
import Canon.Knot.SliceKnot
import Canon.Knot.SphereMirror
import Canon.Lemmas.FurtherTheory.PiccirilloKnot.Invariant
import Canon.Lemmas.Knot.ConcordanceSum
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.Lee.ConwayCertificate
import Canon.Lemmas.Lee.KnotValues

/-!
# Piccirillo's knot is not slice and not concordant to the Conway knot

## Main results

* `FurtherTheory.rasmussenInvariant_add_sphereMirror_reverse`: the invariants of a knot and of the
  reverse of its mirror image are opposite.
* `FurtherTheory.not_isSlice_piccirilloKnot`, `FurtherTheory.not_concordant_conwayKnot`.
-/

open scoped Manifold

namespace FurtherTheory

open Diagram Knot

variable {K C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The invariants of a knot and of the reverse of its mirror image add up to zero. -/
theorem rasmussenInvariant_add_sphereMirror_reverse
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    rasmussenInvariant K + rasmussenInvariant K.sphereMirror.reverse = 0 := by
  obtain ⟨D, o, L, hK, hL⟩ := PD.exists_isDiagramOfSphere_link K
  have hmirror : K.sphereMirror.IsotopicB L.mirror.toSphere := by
    rw [Link.sphereMirror_eq_reflected, Braid.mirror_toSphere_eq_mapDiffeo]
    exact hK.mapDiffeo _
  obtain ⟨J, hJ⟩ := exists_isConnectedSum L L.mirror.reverse
  have h := IsSphereConnectedSum.rasmussenInvariant_eq
    (K₁ := L.toSphere) (K₂ := L.mirror.reverse.toSphere) (K := J.toSphere)
    ⟨L, L.mirror.reverse, J, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      Link.IsotopicB.refl _, hJ⟩
  rw [hJ.concordant_unknot_of_mirror_reverse.toSphere.rasmussenInvariant_eq,
    rasmussenInvariant_toSphere_unknot] at h
  have h1 : K.sphereMirror.reverse.IsotopicB L.mirror.reverse.toSphere := by
    rw [Link.toSphere_reverse]
    exact hmirror.reverse
  rw [hK.concordant.rasmussenInvariant_eq, h1.concordant.rasmussenInvariant_eq]
  linarith

/-- **Piccirillo's knot is not concordant to the Conway knot**, as `s ≤ 0` for the latter. -/
theorem not_concordant_conwayKnot (hK : IsPiccirilloKnot K) (hC : IsConwayKnot C) :
    ¬ Concordant K C := by
  intro h
  obtain ⟨o, L, hCL, hL⟩ := hC
  let o' : conwayKnotDiagram.mirror.Orientation :=
    ⟨fun d => !o.out d, fun d => congrArg _ (o.out_edge d), fun d => congrArg _ (o.out_opp d),
      o.loopDir⟩
  have hD : conwayKnotDiagram.mirror.IsDiagramOfSphere o' C.sphereMirror.reverse :=
    PD.IsDiagramOfSphere.reverse (o := (⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ :
      conwayKnotDiagram.mirror.Orientation))
      ⟨L.mirror, by rw [Link.sphereMirror_eq_reflected, Braid.mirror_toSphere_eq_mapDiffeo]
                    exact hCL.mapDiffeo _, hL.mirror⟩ fun _ => rfl
  have h0 : 0 ≤ rasmussenInvariant C.sphereMirror.reverse := by
    rw [rasmussenInvariant_eq_of_isDiagramOfSphere hD]
    exact zero_le_rasmussenS_mirror_conwayKnotDiagram _
  have hsum := rasmussenInvariant_add_sphereMirror_reverse C
  have h2 := two_le_rasmussenInvariant_piccirilloKnot hK
  rw [h.rasmussenInvariant_eq] at h2
  linarith

/-- **Piccirillo's knot is not slice**: its invariant is not zero. -/
theorem not_isSlice_piccirilloKnot (hK : IsPiccirilloKnot K) : ¬ IsSlice K := by
  intro h
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link K
  have hb := KhovanovB.abs_rasmussenS_le_of_isDiagramOfSphere hD
  have hg : sliceGenus K = 0 := h
  have h2 := two_le_rasmussenInvariant_piccirilloKnot hK
  rw [rasmussenInvariant_eq_of_isDiagramOfSphere hD] at h2
  rw [hg, Nat.cast_zero, mul_zero, abs_nonpos_iff] at hb
  omega

end FurtherTheory
