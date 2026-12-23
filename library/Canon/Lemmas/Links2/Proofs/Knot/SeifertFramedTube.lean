import Canon.Bridge.Proofs.Casson.ReciprocalSurgery

/-!
# Seifert-framed tubes of knots

The proofs on surgery with coefficient `1 / n` parametrise a tube of a knot in an oriented
3-manifold by `S¹ × ℂ`, and call it Seifert framed when its longitude is null-homologous in the
complement of the knot.  With the angle unrolled such a tube is an official tube `Knot.Tube` of a
link with one component, and it is Seifert framed exactly when that tube is zero-framed.

## Main results

* `Published2.Links.SeifertFramedTube.isSeifertFramedTube_iff_isZeroFramed`: for every oriented
  tube of the proofs.
* `Published2.Links.SeifertFramedTube.isSeifertFramedTube_iff`: the Seifert-framed tubes are the
  zero-framed orientation preserving official tubes of knots, read on the circle.
* `Published2.Links.SeifertFramedTube.isZeroFramed_iff`: for every orientation preserving official
  tube of a link.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.SeifertFramedTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- An orientation preserving official tube of a link is zero-framed exactly when the tube of each
component, read on the circle, is Seifert framed in the sense of the proofs. -/
theorem isZeroFramed_iff {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o) :
    T.IsZeroFramed ↔
      ∀ i, Canon.IsSeifertFramedTube o.toOther (range (L i)) (T.circleTube i) :=
  T.isZeroFramed_iff_isSeifertFramedTube hT

variable [T2Space M]

/-- Every oriented tube of the proofs, around any knot in any oriented 3-manifold, is Seifert framed
exactly when the official tube with the same points is zero-framed. -/
theorem isSeifertFramedTube_iff_isZeroFramed {o : Canon.ManifoldOrientation (𝓡 3) M} {K : Set M}
    {τ : Circle × ℂ → M} (hτ : Canon.IsOrientedTube o K τ) :
    Canon.IsSeifertFramedTube o K τ ↔ hτ.tube.IsZeroFramed := by
  rw [isZeroFramed_iff hτ.tube hτ.preservesOrientation_tube]
  simp only [hτ.range_link, hτ.circleTube_tube]
  exact ⟨fun h _ => h, fun h => h 0⟩

/-- The Seifert-framed tubes of the proofs are the official zero-framed tubes of knots: a map `τ` of
`S¹ × ℂ` is a Seifert-framed tube of the set `K` exactly when `K` consists of the points of a link
with one component and `τ` is an orientation preserving zero-framed tube of it, read on the
circle. -/
theorem isSeifertFramedTube_iff {o : Manifold.Orientation (𝓡 3) M} {K : Set M}
    {τ : Circle × ℂ → M} :
    Canon.IsSeifertFramedTube o.toOther K τ ↔
      ∃ (L : Knot.Link (𝓡 3) M 1) (T : Knot.Tube L), L.carrier = K ∧ T.circleTube 0 = τ ∧
        T.PreservesOrientation o ∧ T.IsZeroFramed := by
  constructor
  · intro h
    exact ⟨h.1.link, h.1.tube, h.1.carrier_link, h.1.circleTube_tube 0,
      h.1.preservesOrientation_tube, (isSeifertFramedTube_iff_isZeroFramed h.1).1 h⟩
  · rintro ⟨L, T, rfl, rfl, ho, hT⟩
    have h := (isZeroFramed_iff T ho).1 hT 0
    rwa [show range (L 0) = L.carrier from (iSup_unique (f := fun i => range (L i))).symm] at h

end Published2.Links.SeifertFramedTube
