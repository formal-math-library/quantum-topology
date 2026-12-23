/-
Coloured Khovanov homology of framed links, computed along any tube.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.ColouredValues
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Sublink
import Canon.Lemmas.KhovanovStudies.ColouredUnique.Choices
import Canon.Lemmas.FurtherNotions.CableSpaces
import Canon.Models.FurtherNotions.ColouredUnique.Change

/-!
# Coloured homology along any tube

The homology of a coloured framed link is defined by some tube of space that presents the link and
some cabling functor along it.  All tubes and all cabling functors give the same.

## Main results

* `FoamCat.KirbyColour.isColouredKhR_iff_forall_nonempty_iso`: the homology of a coloured link.
* `FoamCat.KirbyColour.isColouredKhR_powers_iff`: powers of the core as colours give the homology of
  the cable.
* `FoamCat.KirbyColour.isKirbySatelliteKhR_iff_forall_nonempty_iso`: the Kirby-coloured homology.
* `FoamCat.KirbyColour.isKirbySatelliteKhR_iff_colimit`: it is the colimit over the cables.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Manifold

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {A : Lasagna.Theory.{0} k 2}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube K}
  {Φ : MultilinearFunctor k n}
  {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

/-- **The homology of a coloured link** is the value of any cabling functor along any tube that
presents the link with its framing. -/
theorem isColouredKhR_iff_forall_nonempty_iso (hK : K.toSphere.IsotopicB L.toLink)
    (hT : ∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i)
    (hΦ : IsKhovanovCablingFunctor A T Φ) (hΨ : IsColourExtension Φ.toFunctor Ψ)
    {X : Fin n → AnnularColour k} {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} :
    IsColouredKhR A L X H ↔ ∀ p, Nonempty (H p ≅ Ψ.obj X p) := by
  refine ⟨?_, fun hp => ⟨K, T, hK, hT, Φ, Ψ, hΦ, hΦ.actsByCobordisms, hΨ, hp⟩⟩
  rintro ⟨K', T', hK', hT', Φ', Ψ', -, hΦ', hΨ', hp⟩ p
  have h : IsKhovanovCablingFunctor A T' Φ :=
    ⟨hΦ.isFoamKhRAlgebra, exists_isCableIso_congr (fun t m p => by simp [cableDegree])
      (hΦ.toCablingFunctor.of_linkingNumber_eq (Knot.Link.isotopic_toSphere_iff.1
        (hK.trans hK'.symm)) fun i => (hT i).trans (hT' i).symm).exists_cableIso⟩
  obtain ⟨e⟩ := KhovanovStudies.nonempty_iso_value_of_actsByCobordisms h hΦ' hΨ hΨ' X p
  exact ⟨(hp p).some ≪≫ e.symm⟩

/-- **Powers of the core as colours give the homology of cables**: with the `m i`-th power of the
core on its `i`-th component, raised by `t i`, a framed link has the homology of its cable with
`m i` parallel strands of alternating orientations, raised by the sum of the `t i`. -/
theorem isColouredKhR_powers_iff (hA : IsFoamKhRAlgebra A) (hK : K.toSphere.IsotopicB L.toLink)
    (hT : ∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i) {t : Fin n → ℤ} {m : Fin n → ℕ}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} :
    IsColouredKhR A L (fun i => (colourEmbedding k).obj (powers k t m i)) H ↔
      ∀ h q, Nonempty (H (h, q + ∑ i, t i) ≅ A.space (framedCable T m) (h, q)) := by
  have key {H} (hH : IsColouredKhR A L (fun i => (colourEmbedding k).obj (powers k t m i)) H)
      (h q : ℤ) : Nonempty (H (h, q + ∑ i, t i) ≅ A.space (framedCable T m) (h, q)) := by
    obtain ⟨K', T', hK', hT', Φ, Ψ, hΦ, -, hΨ, hp⟩ := hH
    obtain ⟨r⟩ := hΨ.restriction
    obtain ⟨η, -⟩ := hΦ.exists_cableIso
    have e := η t m (h, q + ∑ i, t i)
    rw [show shiftedDegree t (h, q + ∑ i, t i) = (h, q) by simp [shiftedDegree]] at e
    obtain ⟨e'⟩ := FurtherNotions.KirbyColour.nonempty_space_framedCable_equiv A
      (Knot.Link.isotopic_toSphere_iff.1 (hK'.trans hK.symm)) T' T
      (fun i => (hT' i).trans (hT i).symm) m (h, q)
    exact ⟨(hp _).some ≪≫ (GradedObject.eval _).mapIso (r.app (powers k t m)) ≪≫
      (e.trans e').toModuleIso⟩
  refine ⟨key, fun hH => ?_⟩
  obtain ⟨H₀, h₀⟩ := exists_isColouredKhR hA L fun i => (colourEmbedding k).obj (powers k t m i)
  obtain ⟨K', T', hK', hT', Φ, Ψ, hΦ, hc, hΨ, hp⟩ := id h₀
  refine ⟨K', T', hK', hT', Φ, Ψ, hΦ, hc, hΨ, fun p => ⟨?_ ≪≫ (hp p).some⟩⟩
  have e := (hH p.1 (p.2 - ∑ i, t i)).some ≪≫ (key h₀ p.1 (p.2 - ∑ i, t i)).some.symm
  rwa [sub_add_cancel] at e

/-- **The Kirby-coloured Khovanov homology** of a framed link is the value of any cabling functor
along any tube that presents the link, with one strand on the components in `L₁` and the Kirby
colour on the others. -/
theorem isKirbySatelliteKhR_iff_forall_nonempty_iso (hK : K.toSphere.IsotopicB L.toLink)
    (hT : ∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i)
    (hΦ : IsKhovanovCablingFunctor A T Φ) (hΨ : IsColourExtension Φ.toFunctor Ψ)
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)} :
    IsKirbySatelliteKhR A L H L₁ ↔ ∀ p, Nonempty (H p ≅ Ψ.obj (fun i => if i ∈ L₁ then
      (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1) else kirbyColour k) p) :=
  isColouredKhR_iff_forall_nonempty_iso hK hT hΦ hΨ

/-- **The Kirby-coloured Khovanov homology is the colimit of the homologies of the cables**, for
every cabling functor along every tube that presents the link.  In each bidegree it is the product
over the parities of the components that are odd on `L₁`; for each of them the cables have one
strand on the components in `L₁`, two strands more at each step on the others, and their homology
is symmetrised there. -/
theorem isKirbySatelliteKhR_iff_colimit (hK : K.toSphere.IsotopicB L.toLink)
    (hT : ∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i)
    (hΦ : IsKhovanovCablingFunctor A T Φ)
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)} :
    IsKirbySatelliteKhR A L H L₁ ↔ ∀ p, Nonempty (H p ≃ₗ[k]
      ((a : {a : Fin n → Fin 2 // IsSublinkParity L₁ a}) →
        ↑(colimit (Functor.pi' (sublinkSystem k L₁ a.1) ⋙ summandValue Φ p)))) := by
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear Φ
  rw [isKirbySatelliteKhR_iff_forall_nonempty_iso hK hT hΦ hΨ]
  refine forall_congr' fun p => ?_
  obtain ⟨E⟩ := nonempty_sublinkValue_equiv_colimit hΨ p L₁
  exact ⟨fun ⟨e⟩ => ⟨e.toLinearEquiv.trans E⟩, fun ⟨e⟩ => ⟨(e.trans E.symm).toModuleIso⟩⟩

end FoamCat.KirbyColour
