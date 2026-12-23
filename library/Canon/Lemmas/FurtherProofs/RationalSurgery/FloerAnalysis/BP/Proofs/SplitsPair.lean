/-
A pair of basepoints is split off after one stabilisation.
-/
import Canon.Lemmas.FloerAnalysis.BP.FrameClear
import Canon.Lemmas.FloerAnalysis.BP.FrameOfStabilisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.LowerRound
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.UpperRound

/-!
# Splitting off a pair

A diagram with several basepoints, one further point in every piece, and a basepoint with two
different partners is stabilised; moves that keep the surface then lead to a free stabilisation
of a diagram with one basepoint fewer.

## Main results

* `FloerAnalysis.BP.two_le_d_of_isStabilisation`: a stabilised diagram has two lower circles.
* `FloerAnalysis.BP.exists_stabilisation_splitsPair`: the stabilisation and the moves.
-/

open Set Function Relation
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery

/-- A stabilised diagram has at least two circles of each kind: the new one and the image of an
old one. -/
theorem two_le_d_of_isStabilisation {D D' : PointedDiagram} {Z : Set D.Surface}
    {Z' : Set D'.Surface} (h : PointedDiagram.IsStabilisation D Z D' Z') : 2 ≤ D'.d := by
  obtain ⟨p, a, b, c, f, hp, -, hsrc, htgt, -, -, -, hl, -⟩ := h
  have i : Fin D.d := ⟨0, D.d_pos⟩
  obtain ⟨j, hj⟩ : range (f ∘ D.lower i) ∈ range (range ∘ D'.lower) :=
    hl ▸ Or.inr ⟨i, rfl⟩
  have hne : j ≠ a := by
    rintro rfl
    have hx : D.lower i 1 ∈ f.source := by
      rw [hsrc]
      intro e
      exact hp (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, 1, e⟩))))
    have ht := f.map_source hx
    rw [htgt] at ht
    exact ht (Or.inl ((show range (D'.lower j) = range (f ∘ D.lower i) from hj).symm ▸ ⟨1, rfl⟩))
  exact Fintype.card_fin D'.d ▸ Fintype.one_lt_card_iff.2 ⟨j, a, hne⟩

/-- **Splitting off a pair.**  A stabilisation and plain steps lead to the free stabilisation of
a diagram with one basepoint fewer. -/
theorem exists_stabilisation_splitsPair (D : PointedDiagram) (Z : Set D.Surface)
    (hZ : IsFurtherPoints D Z) (hl : HasPointEach D.lower Z) (hu : HasPointEach D.upper Z)
    (hk : 2 ≤ D.k) (m : Fin D.k) {u v : D.Surface} (hu' : u ∈ Z) (hv' : v ∈ Z) (huv : u ≠ v)
    (hum : u ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m))
    (hvm : v ∈ connectedComponentIn (⋃ l, range (D.upper l))ᶜ (D.w m)) :
    ∃ (D₁ : PointedDiagram) (Z₁ : Set D₁.Surface),
      PointedDiagram.IsStabilisation D Z D₁ Z₁ ∧
        ∃ (E : PointedDiagram) (Z' : Set E.Surface) (q : E.Surface) (χ : ℂ → E.Surface)
          (O : Set ℂ) (h : IsFreeDisc E Z' q χ O),
          q ∈ Z' ∧ IsFurtherPoints E Z' ∧ E.k + 1 = D.k ∧
            ReflTransGen PlainStep ⟨D₁, Z₁⟩ ⟨h.stabilised, newPoints χ Z' q⟩ := by
  obtain ⟨D₁, Z₁, i, m₁, u₁, v₁, Φ, O, hst, hk₁, hZ₁, hl₁, hu₁, hu₁', hv₁', huv₁, hvm₁, hf⟩ :=
    exists_stabilisation_frame hZ hl hu m hu' hv' huv hum hvm
  obtain ⟨γ, hγ, hclear⟩ := hf.exists_clear hZ₁ hu₁' hv₁' hu₁ hvm₁
  obtain ⟨hZ₂, hu₂, hf₂, honly, hvm₂, hsteps₂⟩ := hclear
  set D₂ := BP.swap (withLower (BP.swap D₁) γ hγ) with hD₂
  obtain ⟨Ψ, O', hsf⟩ := IsPairFrame.exists_splitFrame (D := D₂) (m := m₁) hf₂ hZ₂ hu₁' hv₁'
    huv₁ hu₂ honly hvm₂
  obtain ⟨γ', hγ', l, ψ, O'', x₀, hZ₃, hhr, hsteps₃⟩ :=
    hsf.exists_halfRoundFrame hZ₂ hu₁' hv₁' huv₁ hl₁ (hk₁.symm ▸ hk)
  obtain ⟨E, Z', q, χ, O₄, h, hq, hE, hkE, hsteps₄⟩ := IsHalfRoundFrame.exists_isFreeDisc
    (D := withLower D₂ γ' hγ') (m := m₁) hhr hZ₃ hu₁' hv₁' hu₂
    (show 2 ≤ D₁.d from two_le_d_of_isStabilisation hst)
  exact ⟨D₁, Z₁, hst, E, Z', q, χ, O₄, h, hq, hE, hkE.trans hk₁,
    (hsteps₂.trans hsteps₃).trans hsteps₄⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
