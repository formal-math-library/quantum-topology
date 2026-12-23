/-
The self-linking numbers of a family of bands of space, by the edges of the bands.
-/
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Basic
import Canon.Lemmas.Skein.CableFraming
import Canon.Lemmas.Skein.FramingPushoff

/-!
# Self-linking numbers of bands

The cores of a family of bands of space, with the derivative across them as normal field, form a
framed link.  Its self-linking numbers are the linking numbers of the two edges of the bands, and
these depend only on the sets swept out.

## Main results

* `FurtherNotions.PlumbingWRT.gaussLinking_edgeCurve_bandOfWidth_ofBands`: thin bands along the cores
  have the linking numbers of the given bands.
* `FurtherNotions.PlumbingWRT.hasSelfLinking_ofBands`: the self-linking numbers by the edges.
-/

open Skein GaussLinking Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PlumbingWRT

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The edges of thin bands along the cores of a family of bands are linked as the edges of the
given bands. -/
theorem gaussLinking_edgeCurve_bandOfWidth_ofBands (hb : IsBandFamily (𝓡 3) b) {w : ℝ}
    (hw : 0 < w) (hfam : IsBandFamily (𝓡 3) ((Knot.FramedLink.ofBands b hb).bandOfWidth w))
    (i : Fin n) :
    gaussLinking 1 (edgeCurve ((Knot.FramedLink.ofBands b hb).bandOfWidth w) i 1)
        (edgeCurve ((Knot.FramedLink.ofBands b hb).bandOfWidth w) i (-1)) =
      gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) := by
  have hb1 : IsBandFamily (𝓡 3) fun _ : Fin 1 => b i :=
    hb.reindex (σ := fun _ : Fin 1 => i) fun _ _ _ => Subsingleton.elim _ _
  have hf1 : IsBandFamily (𝓡 3)
      ((Knot.FramedLink.ofBands (fun _ : Fin 1 => b i) hb1).bandOfWidth w) :=
    hfam.reindex (σ := fun _ : Fin 1 => i) fun _ _ _ => Subsingleton.elim _ _
  let L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨bandSet fun _ : Fin 1 => b i, 1, _, hb1, rfl⟩
  have hiso := Quotient.exact ((Knot.FramedLink.skeinClass_eq _ hw hf1).symm.trans
    (Knot.FramedLink.skeinClass_ofBands _ hb1 (K := L) rfl))
  have e1 := FramedLink.framingIntegral_eq _ hf1 (Knot.FramedLink.coe_bandLink _ w hf1)
  have e2 := L.framingIntegral_eq hb1 rfl
  rw [FramedLink.IsotopicB.framing_eq hiso, ← e2, framingIntegral, framingIntegral,
    Fin.sum_univ_one, Fin.sum_univ_one] at e1
  exact e1

/-- **The self-linking numbers of a family of bands of space** are the linking numbers of the edges
of the bands. -/
theorem hasSelfLinking_ofBands (hb : IsBandFamily (𝓡 3) b) {g : Fin n → ℤ}
    (hg : ∀ i, gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) = 4 * Real.pi * g i) :
    HasSelfLinking (Knot.FramedLink.ofBands b hb) g := by
  obtain ⟨w, hw, hfam⟩ := (Knot.FramedLink.ofBands b hb).exists_pos_isBandFamily
  refine ⟨w, hw, fun ε hε hle i => ?_⟩
  rw [← Knot.FramedLink.gaussLinking_edgeCurve_bandOfWidth _ (hfam w hw le_rfl) hw hε hle i,
    gaussLinking_edgeCurve_bandOfWidth_ofBands hb hw (hfam w hw le_rfl), hg]

end FurtherNotions.PlumbingWRT
