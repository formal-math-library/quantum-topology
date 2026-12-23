import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.Complement
import Canon.Knot.TameLink
import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Canon.Lemmas.Topology.Isotopy

/-!
# Smooth links of space

The links of `ℝ³` on which the ported proofs on surgery and coverings rest have curves of period
one and carry their number of components with them.  After the change of parameter `t ↦ t / 2π`
they are the official parametrized links with any number of components, and the complement, ambient
isotopy and the standard unlink correspond.

## Main results

* `Published2.Links.PortLink.linkEquiv`: the links of the two kinds correspond.
* `Published2.Links.PortLink.coe_complement`: the complements are equal.
* `Published2.Links.PortLink.isIsotopic_symm_iff`, `Published2.Links.PortLink.isIsotopic_iff`:
  ambient isotopy is the official equivalence of oriented links with unnumbered components.
* `Published2.Links.PortLink.orientedLinkAmbientIsotopic_of_isIsotopic`: it implies the official
  ambient isotopy by homeomorphisms.
* `Published2.Links.PortLink.isIsotopic_unlink_iff`: the links isotopic to the standard unlink are
  those equivalent to the official trivial link.
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Published2.Links.PortLink

/-- The links of period one of the ported proofs are those of the proofs from which they come. -/
def canonEquiv : Port.Link ≃ Canon.Link where
  toFun L := ⟨L.numComponents, L.curve, L.smooth, L.periodic, L.deriv_ne_zero, L.eq_imp⟩
  invFun L := ⟨L.numComponents, L.curve, L.smooth, L.periodic, L.deriv_ne_zero, L.eq_imp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A link of period one, with its number of components, is the same as an official parametrized
link of `ℝ³`: the component `i` of the official link is `t ↦ L.curve i (t / 2π)`. -/
def linkEquiv : Port.Link ≃ Σ n, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n where
  toFun L := ⟨L.numComponents, Knot.Link.ofPeriodOne (canonEquiv L) (Equiv.refl _)⟩
  invFun K := canonEquiv.symm K.2.toPeriodOne
  left_inv L := congrArg canonEquiv.symm (Knot.Link.toPeriodOne_ofPeriodOne (canonEquiv L))
  right_inv K := Sigma.ext rfl (heq_of_eq (Knot.Link.ofPeriodOne_toPeriodOne K.2))

/-- The curves of the official link. -/
theorem linkEquiv_apply (L : Port.Link) (i : Fin L.numComponents) (t : ℝ) :
    (linkEquiv L).2 i t = L.curve i ((2 * π)⁻¹ * t) := rfl

/-- The curves of the link of period one. -/
theorem linkEquiv_symm_curve {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : (linkEquiv.symm ⟨n, K⟩).curve i t = K i (2 * π * t) := rfl

/-- A link of period one covers the points of the corresponding official link. -/
theorem carrier_linkEquiv (L : Port.Link) : (linkEquiv L).2.carrier = L.image := by
  obtain ⟨⟨n, K⟩, rfl⟩ := linkEquiv.symm.surjective L
  rw [Equiv.apply_symm_apply]
  exact (Knot.Link.image_toPeriodOne K).symm

/-- The complement of a link of period one is the official complement of the corresponding
official link, for every link. -/
theorem coe_complement (L : Port.Link) :
    ((linkEquiv L).2.complement : Set (EuclideanSpace ℝ (Fin 3))) = L.complement :=
  congrArg compl (carrier_linkEquiv L)

/-- The two copies of ambient isotopy of links of period one agree. -/
theorem isIsotopic_canonEquiv_iff {L L' : Port.Link} :
    (canonEquiv L).IsIsotopic (canonEquiv L') ↔ L.IsIsotopic L' := by
  constructor
  · rintro ⟨e, ψ, h, H⟩
    exact ⟨e, ⟨ψ.toFun, ψ.invFun, ψ.smooth, ψ.smooth_inv, ψ.left_inv, ψ.right_inv, ψ.map_zero⟩,
      fun i => ⟨(h i).toFun, (h i).smooth, (h i).deriv_pos, (h i).map_add_one⟩, H⟩
  · rintro ⟨e, ψ, h, H⟩
    exact ⟨e, ⟨ψ.toFun, ψ.invFun, ψ.smooth, ψ.smooth_inv, ψ.left_inv, ψ.right_inv, ψ.map_zero⟩,
      fun i => ⟨(h i).toFun, (h i).smooth, (h i).deriv_pos, (h i).map_add_one⟩, H⟩

/-- Two official links with equally many components are equivalent as oriented links with
unnumbered components exactly when the corresponding links of period one are ambient isotopic. -/
theorem isIsotopic_symm_iff {n : ℕ} {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    (linkEquiv.symm ⟨n, K⟩).IsIsotopic (linkEquiv.symm ⟨n, K'⟩) ↔ K.Equivalent K' :=
  isIsotopic_canonEquiv_iff.symm.trans Knot.Link.isIsotopic_toPeriodOne_iff_equivalent

/-- Two links of period one are ambient isotopic exactly when they have equally many components
and the corresponding official links are equivalent as oriented links with unnumbered
components. -/
theorem isIsotopic_iff {L L' : Port.Link} :
    L.IsIsotopic L' ↔ ∃ (n : ℕ) (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      linkEquiv L = ⟨n, K⟩ ∧ linkEquiv L' = ⟨n, K'⟩ ∧ K.Equivalent K' := by
  constructor
  · intro h
    obtain ⟨⟨n, K⟩, rfl⟩ := linkEquiv.symm.surjective L
    obtain ⟨⟨m, K'⟩, rfl⟩ := linkEquiv.symm.surjective L'
    obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨h.choose⟩
    exact ⟨n, K, K', linkEquiv.apply_symm_apply _, linkEquiv.apply_symm_apply _,
      isIsotopic_symm_iff.1 h⟩
  · rintro ⟨n, K, K', hL, hL', h⟩
    rw [← linkEquiv.symm_apply_apply L, ← linkEquiv.symm_apply_apply L', hL, hL']
    exact isIsotopic_symm_iff.2 h

/-- If the links of period one that correspond to two official links are ambient isotopic, then the
official links are ambient isotopic by homeomorphisms, as oriented links. -/
theorem orientedLinkAmbientIsotopic_of_isIsotopic {n : ℕ}
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : (linkEquiv.symm ⟨n, K⟩).IsIsotopic (linkEquiv.symm ⟨n, K'⟩)) :
    Knot.OrientedLinkAmbientIsotopic K.toFun K'.toFun := by
  obtain ⟨e, ψ, r, H⟩ := h
  have hψ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ.toFun p.1 p.2 :=
    ψ.smooth.continuous
  have hψ' : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ.invFun p.1 p.2 :=
    ψ.smooth_inv.continuous
  let φ (u : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := ψ.toFun u
      invFun := ψ.invFun u
      left_inv := ψ.left_inv u
      right_inv := ψ.right_inv u
      continuous_toFun := hψ.comp (.prodMk_right u)
      continuous_invFun := hψ'.comp (.prodMk_right u) }
  refine ⟨φ 1, e, fun i => ((OrderIso.mulLeft₀ (2 * π)⁻¹ (by positivity)).trans
    (r i).toOrderIso).trans (OrderIso.mulLeft₀ (2 * π) (by positivity)), ?_, fun i t => ?_,
    fun i t => ?_⟩
  · exact Homeomorph.isotopic_iff.2 ⟨⟨fun p => ψ.toFun p.1 p.2,
      hψ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
      fun x => ψ.map_zero x, fun x => rfl, fun u => (φ u).isHomeomorph⟩
  · change 2 * π * (r i).toFun ((2 * π)⁻¹ * (t + 2 * π)) = 2 * π * (r i).toFun ((2 * π)⁻¹ * t) + _
    rw [mul_add, inv_mul_cancel₀ (by positivity), (r i).map_add_one, mul_add, mul_one]
  · have := H i ((2 * π)⁻¹ * t)
    rw [linkEquiv_symm_curve, mul_inv_cancel_left₀ (by positivity)] at this
    exact this

/-- The official link that corresponds to the standard unlink of period one consists of the same
unit circles; it is isotopic to the official trivial link, whose circles are smaller and closer to
each other. -/
theorem exists_linkEquiv_unlink (n : ℕ) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      linkEquiv (Port.Link.unlink n) = ⟨n, K⟩ ∧ K.IsotopicB (Knot.trivialLink n) := by
  refine ⟨Knot.unlink n, ?_, Knot.unlink_isotopic_trivialLink n⟩
  rw [← Equiv.eq_symm_apply]
  exact congrArg canonEquiv.symm (Knot.Link.toPeriodOne_unlink n).symm

/-- An official link is equivalent to the official trivial link exactly when the corresponding link
of period one is ambient isotopic to the standard unlink. -/
theorem isIsotopic_unlink_iff {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    (linkEquiv.symm ⟨n, K⟩).IsIsotopic (Port.Link.unlink n) ↔
      K.Equivalent (Knot.trivialLink n) := by
  obtain ⟨K', h, hK'⟩ := exists_linkEquiv_unlink n
  rw [← linkEquiv.symm_apply_apply (Port.Link.unlink n), h, isIsotopic_symm_iff]
  exact ⟨fun hK => hK.trans hK'.equivalent, fun hK => hK.trans hK'.symm.equivalent⟩

end Published2.Links.PortLink
