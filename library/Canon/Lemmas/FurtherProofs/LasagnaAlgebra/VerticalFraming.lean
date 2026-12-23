/-
The framing number of a vertically framed drawn link.
-/
import Canon.Lasagna.KhovanovRozanskyTheory
import Canon.Lemmas.Lasagna.GlTwo.Framing.VerticalNumber
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.DrawnWrithe

/-!
# The framing number of a vertically framed drawn link

A link over a diagram, vertically framed and carried to the sphere without mirroring, links its
push-off along the framing as often as the writhe says, and for a drawn link that is the sum of
the signs of the drawn crossings.

## Main result

* `FurtherProofs.LasagnaAlgebra.framingNumber_eq_sum_crossingSign`.
-/

open scoped Manifold ContDiff
open Metric Set Function Knot Lasagna Lasagna.GlTwo

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

/-- **The framing number of a vertically framed link is the writhe of its diagram.** -/
theorem framingNumber_eq_writhe {n : ℕ} {D : _root_.Diagram.PlaneDiagram n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) {K : SphereLink}
    (hK : IsVerticalLink K L) : framingNumber K = D.writhe := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let P : FramedLoops K :=
    { n := n
      link := L.toSphere
      field := fun i t => tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨L i t, e⟩
      contMDiff_field := fun i => contMDiff_stereoVector_field (L.contDiff i) e
      periodic_field := fun i t => congrArg (fun x => tangentMap (𝓡 3) (𝓡 3) stereoInv
        (⟨x, e⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) (L.periodic i t)
      proj_field := fun _ _ => rfl
      field_ne := fun i t c h => by
        have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ) =
            mfderiv (𝓡 3) (𝓡 3) stereoInv (L i t) (deriv (L i) t) := by
          show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (stereoInv ∘ L i) t (1 : ℝ) = _
          rw [mfderiv_comp t (contMDiff_stereoInv.mdifferentiableAt (by simp))
            ((L.contDiff i).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
          rfl
        have hv := eq_of_heq ((Bundle.TotalSpace.mk.injEq ..).mp h).2
        change mfderiv (𝓡 3) (𝓡 3) stereoInv (L i t) e = _ at hv
        exact hD.vertical_ne_smul_deriv i t c (mfderiv_stereoInv_injective _
          (hv.trans ((congrArg (c • ·) hm).trans (map_smul _ c _).symm)))
      tangents_eq := hK.1
      framing_eq := hK.2 }
  obtain ⟨ε₀, hε₀, hw⟩ := exists_pos_sum_curvesLinking_vertical hD
  have hpos : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), 0 < x ∧ x < ε₀ :=
    (show ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), 0 < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε₀))
  obtain ⟨ε, ⟨hε, hlt⟩, -, hsum⟩ := (hpos.and (eventually_linkingSum_push_eq P)).exists
  have hvec : ∀ i t, P.vec i t = stereoVector _root_.Diagram.vertical (L i t) := fun i t =>
    mfderiv_coe_tangentMap_stereoInv e (L i t)
  obtain ⟨-, -, -, h⟩ := hw ε hε hlt (P.push ε) fun j t => by
    rw [← hvec j t]
    exact P.coe_push ε j t
  exact hsum.symm.trans h

/-- **A vertically framed drawn link has the sum of the signs of its crossings as framing
number.** -/
theorem framingNumber_eq_sum_crossingSign (X : FoamCat.DrawnLink) {K : SphereLink}
    (hK : IsVerticalLink K X.link) : framingNumber K = ∑ c, X.diagram.crossingSign c := by
  obtain ⟨P, hP⟩ := X.draws.2.1
  rw [framingNumber_eq_writhe hP hK, writhe_eq_sum_crossingSign X.draws hP]

end FurtherProofs.LasagnaAlgebra

end
