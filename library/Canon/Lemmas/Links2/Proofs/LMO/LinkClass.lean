/-
The class of a framed link under `ι_n`: the relation of the proofs and the official function.
-/
import Canon.Lemmas.Links2.Proofs.LMO.Omega
import Canon.Published2.LMO.LinkClass

/-!
# The class `[ι_n(Ž(L))]` of a framed link in the two parts of the library

The official class `Published2.LMO.linkClass n L` is a function of a Morse link `L` with integer
framings.  In the proofs the class of a link framed by a vector field is given by the relation
`Canon.FiniteType.LMO.IsIotaValue`, which admits any Morse link isotopic to the given one.  The
relation holds exactly for the official class of such a Morse link.

## Main result

* `Published2.Links.LMO.isIotaValue_iff`: the class of a framed link in the sense of the proofs is
  the official class of any Morse link isotopic to it.
-/

open scoped Manifold

namespace Published2.Links.LMO

variable {k m : ℕ}

/-- **The classes `[ι_n(Ž(L))]` agree.**  For a framed link `F` of the proofs and a Morse link `L`
with integer framings isotopic to it, up to numbering and directions of the components, the only
class of `F` in the sense of the proofs is the image of the official class of `L` under the
isomorphism of the two truncated algebras of trivalent graphs.  By `exists_isMorse_isotopicB` there
is such a link `L` for every `F`. -/
theorem isIotaValue_iff (n : ℕ) {F : Canon.SpatialFramedLink} (e : Fin m ≃ Fin F.numComponents)
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.toLink.IsMorse)
    (h : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e))
    (w : Canon.FiniteType.TruncatedTrivalentAlgebra ℂ n) :
    Canon.FiniteType.LMO.IsIotaValue n F w ↔
      w = Jacobi.Space.truncatedEquiv ℂ n (Published2.LMO.linkClass n L) := by
  obtain ⟨L, f⟩ := L
  obtain ⟨v, hv, hf⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply L.toPeriodOne f
  have key : Canon.FiniteType.LMO.IsIotaValue n F
      (Jacobi.Space.truncatedEquiv ℂ n (Published2.LMO.linkClass n ⟨L, f⟩)) := by
    have hv' : Knot.IntFramedLink.ofPeriodOne ⟨L.toPeriodOne, v, hv⟩ (Equiv.refl (Fin k)) =
        ⟨L, f⟩ :=
      congrArg₂ Knot.IntFramedLink.mk (Knot.Link.ofPeriodOne_toPeriodOne L) (funext hf)
    obtain ⟨r, hr⟩ := (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB
      (F := ⟨L.toPeriodOne, v, hv⟩) (Equiv.refl (Fin k)) e).2 (by rwa [hv'])
    exact ((_root_.LMO.isIotaValue_iotaClass_modifiedIntegral n ⟨L, f⟩ v hv hL
      hf).reverseComponents r).of_isIsotopic hr
  exact ⟨fun hw => hw.unique key, fun hw => hw ▸ key⟩

end Published2.Links.LMO
