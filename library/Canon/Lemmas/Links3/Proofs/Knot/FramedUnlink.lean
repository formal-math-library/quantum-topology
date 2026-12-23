import Canon.Lemmas.Knot.FramedLinking
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Links3.Proofs.Knot.FramedLinks
import Canon.Other.Proofs.KnotPolynomial.KauffmanSkeinModule
import Canon.Published2.FramedUnlink.Basic

/-!
# The unlink with framing zero

A proof on the Kauffman skein module of the three-sphere uses the unlink of unit circles in a plane
with the normal field in this plane, `Canon.SpatialFramedLink.flatUnlink`. The official
`Published2.FramedUnlink.zeroFramedUnlink` has smaller circles and a field at right angles to the
plane. The two framed links are isotopic.

## Main results

* `isIsotopicVia_flatUnlink`
-/

open Knot Knot.FramedLink Published2.FramedUnlink Real
open scoped Manifold ContDiff

namespace Published3.Links.FramedUnlink

variable (n : ℕ)

/-- The unlink of the proof with period `2π`. -/
noncomputable abbrev flat : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  ofPeriodOneFramed (Canon.SpatialFramedLink.flatUnlink n) (Equiv.refl (Fin n))

/-- The circles of the unlink of the proof. -/
theorem toFun_flat (i : Fin n) (t : ℝ) :
    (flat n).toFun i t = !₂[3 * (i : ℝ) + cos t, sin t, 0] := by
  change Canon.Link.unitCircleAt i ((2 * π)⁻¹ * t) = _
  rw [Canon.Link.unitCircleAt, mul_inv_cancel_left₀ (by positivity)]

/-- The field of the unlink of the proof lies in the plane of the circles. -/
theorem framing_flat_two (i : Fin n) (t : ℝ) : (flat n).framing i t 2 = 0 := rfl

/-- The unlink of the proof with period `2π` is isotopic to the official one. -/
theorem isotopicB_flat : (flat n).IsotopicB (zeroFramedUnlink n) := by
  have hl : (flat n).toLink = unlink n := Link.ext fun i t => toFun_flat n i t
  refine isotopic_iff_toLink_and_linkingIntegral_eq.2
    ⟨hl ▸ unlink_isotopic_trivialLink n, 1, one_pos, fun ε h0 _ i => ?_⟩
  rw [linkingIntegral_pushoff_eq_zero_of_flat (flat n) i (fun t => by simp [toFun_flat])
    (framing_flat_two n i)]
  have h2 : ContDiff ℝ 2 ((zeroFramedUnlink n).toFun i) :=
    (contDiff_latticeCircle i).of_le ENat.LEInfty.out
  refine (linkingIntegral_eq_zero_of_apply_two_lt (a := ε / 2) h2
    (h2.add ((((zeroFramedUnlink n).contDiff_framing' i).of_le ENat.LEInfty.out).const_smul ε))
    (periodic_latticeCircle i) (periodic_pushoff _ i ε) (fun s => ?_) fun t => ?_).symm
  · have h : (zeroFramedUnlink n).toFun i s 2 = 0 := rfl
    rw [h]
    exact half_pos h0
  · have h : ((zeroFramedUnlink n).toFun i t + ε • (zeroFramedUnlink n).framing i t) 2 =
        0 + ε * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 := rfl
    rw [h]
    simpa using half_lt_self h0

/-- **The unlink with framing zero**: the framed link of the proof is isotopic to the official one,
with the components in the same order. -/
theorem isIsotopicVia_flatUnlink :
    (Canon.SpatialFramedLink.flatUnlink n).IsIsotopicVia (zeroFramedUnlink n).toPeriodOneFramed
      (Equiv.refl (Fin n)) := by
  have key {F G : Canon.SpatialFramedLink} (h : F = G) :
      ∀ (e : Fin F.numComponents ≃ Fin n) (e' : Fin G.numComponents ≃ Fin n), HEq e e' →
        F.IsIsotopicVia (zeroFramedUnlink n).toPeriodOneFramed e →
        G.IsIsotopicVia (zeroFramedUnlink n).toPeriodOneFramed e' := by
    subst h
    rintro e _ ⟨⟩
    exact id
  refine key (F := (flat n).toPeriodOneFramed) (G := .flatUnlink n)
    (FramedLinks.spatialFramedLink_ext rfl
      (fun i t => congrArg ((Canon.SpatialFramedLink.flatUnlink n).curve i) ?_)
      fun i t => congrArg ((Canon.SpatialFramedLink.flatUnlink n).framing i) ?_)
    (Equiv.refl (Fin n)) _ HEq.rfl (isotopicB_flat n).isIsotopicVia_toPeriodOneFramed <;>
  exact inv_mul_cancel_left₀ (by positivity) t

end Published3.Links.FramedUnlink
