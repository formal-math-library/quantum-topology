/-
The two notions of the elements `Ω_n` of Le, Murakami and Ohtsuki agree.
-/
import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Bridge.Proofs.LMO.Omega

/-!
# The elements `Ω_n` in the two parts of the library

The official element `LMO.omega n L` is a function of a Morse link with integer framings; in the
proofs `Ω_n` is a relation between a link framed by a vector field and an element of the truncated
algebra of trivalent graphs.  The relation holds exactly for the official element of the Morse
representatives of the framed link.

## Main results

* `Published2.Links.LMO.isOmega_iff`: the value `Ω_n` of a framed link is the official element of
  any Morse link isotopic to it.
* `Published2.Links.LMO.exists_isMorse_isotopicB`: every framed link has such a representative.
-/

open scoped Manifold

namespace Published2.Links.LMO

variable {k m : ℕ}

/-- Every link of space framed by a vector field is isotopic to a Morse link with the same framing
numbers. -/
theorem exists_isMorse_isotopicB (F : Canon.SpatialFramedLink) (e : Fin m ≃ Fin F.numComponents) :
    ∃ L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      L.toLink.IsMorse ∧ L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e) := by
  obtain ⟨L, hL, h⟩ :=
    _root_.LMO.exists_isMorse_isotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere
  exact ⟨L, hL, Knot.IntFramedLink.isotopicB_toSphere.1 h.symm⟩

/-- **The elements `Ω_n` agree.**  For a framed link `F` of the proofs and a Morse link `L` with
integer framings isotopic to it, up to numbering and directions of the components, the values `Ω_n`
of `F` are exactly the image of the official element `Ω_n(L)` under the isomorphism of the two
truncated algebras of trivalent graphs. -/
theorem isOmega_iff (n : ℕ) {F : Canon.SpatialFramedLink} (e : Fin m ≃ Fin F.numComponents)
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.toLink.IsMorse)
    (h : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e))
    (x : Canon.FiniteType.TruncatedTrivalentAlgebra ℂ n) :
    Canon.FiniteType.LMO.IsOmega n F x ↔
      x = Jacobi.Space.truncatedEquiv ℂ n (_root_.LMO.omega n L) := by
  obtain ⟨L, f⟩ := L
  obtain ⟨v, hv, hf⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply L.toPeriodOne f
  have key : Canon.FiniteType.LMO.IsOmega n F
      (Jacobi.Space.truncatedEquiv ℂ n (_root_.LMO.omega n ⟨L, f⟩)) := by
    refine (_root_.LMO.isOmega_omega n (_root_.LMO.isIotaValue_iotaClass_modifiedIntegral n) hL
      hf).of_isIsotopicUnoriented
        ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB (Equiv.refl (Fin k)) e).2 ?_)
    have hv' : Knot.IntFramedLink.ofPeriodOne ⟨L.toPeriodOne, v, hv⟩ (Equiv.refl (Fin k)) =
        ⟨L, f⟩ :=
      congrArg₂ Knot.IntFramedLink.mk (Knot.Link.ofPeriodOne_toPeriodOne L) (funext hf)
    rwa [hv']
  exact ⟨fun hx => hx.unique key, fun hx => hx ▸ key⟩

end Published2.Links.LMO
