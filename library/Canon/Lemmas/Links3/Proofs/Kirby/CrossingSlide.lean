import Canon.Bridge.Proofs.Kirby.OrientedSlideConverse
import Canon.Bridge.Proofs.QuantumLie.IsotopicVia
import Canon.Lemmas.Links3.Proofs.Kirby.Moves
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingSite

/-!
# Slides at crossings and handle slides

Some proofs slide a component of a framed link of `ℝ³` over another at a crossing
(`Canon.SpatialFramedLink.IsSlideAt`): the band runs straight down from the upper component to the
lower one. The official handle slide (`Kirby.IsHandleSlideAt`) is between framed links of the sphere
and allows every band. Up to isotopy the slides are the same: sliding component `i` over component
`j` by an official slide is sliding it at a crossing of an isotopic link where `i` runs over `j`.

## Main definitions

* `Published3.Links.CrossingSlide.NumberedIsotopic`: isotopy in which the components keep their
  numbers.

## Main results

* `Published3.Links.CrossingSlide.isSlideAt_agreement`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Real Set Function

namespace Published3.Links.CrossingSlide

open Canon.SpatialFramedLink Published3.Links.Kirby

variable {m n : ℕ} {F G : Canon.SpatialFramedLink}

/-- The framed links of the sphere are isotopic, the components keeping their numbers and framings
but perhaps not their directions. -/
def NumberedIsotopic (K L : SphereLink n) : Prop :=
  ∃ r : Fin n → Bool, (K.toLink.reorient r).IsotopicB L.toLink ∧ ∀ k, L.framing k = K.framing k

/-- Numbered isotopy is transitive. -/
theorem NumberedIsotopic.trans {K L M : SphereLink n} (h : NumberedIsotopic K L)
    (h' : NumberedIsotopic L M) : NumberedIsotopic K M := by
  obtain ⟨r, h, hf⟩ := h
  obtain ⟨r', h', hf'⟩ := h'
  refine ⟨fun k => xor (r k) (r' k), ?_, fun k => (hf' k).trans (hf k)⟩
  rw [← Knot.Link.reorient_reorient]
  exact (h.reorient r').trans h'

/-- Reversing components commutes with the passage to the sphere. -/
theorem sphereLink_reverseComponents (s : Fin F.numComponents → Bool)
    (a : Fin n ≃ Fin F.numComponents) :
    (sphereLink (F.reverseComponents s) a).toLink = (sphereLink F a).toLink.reorient (s ∘ a) := by
  refine Eq.trans (congrArg Knot.Link.toSphere (Knot.Link.ext fun i t => ?_))
    (Knot.Link.toSphere_reorient _ _)
  refine (congrFun (F.reverseComponents_eq_comp s (a i)).1 _).trans ?_
  show F.curve (a i) _ = F.curve (a i) _
  congr 1
  show Knot.Link.flip (s (a i)) _ = _ * Knot.Link.flip (s (a i)) t
  cases s (a i) <;> simp [Knot.Link.flip]

/-- Framed links of `ℝ³` are isotopic in the sphere, with numbered components, exactly when they are
so in space once some components are reversed. -/
theorem numberedIsotopic_iff (a : Fin n ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents) :
    NumberedIsotopic (sphereLink F a) (sphereLink G b) ↔
      ∃ r, (F.reverseComponents r).IsIsotopicVia G (a.symm.trans b) := by
  constructor
  · rintro ⟨r, h, hf⟩
    refine ⟨r ∘ a.symm, Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink
      (F := F.reverseComponents (r ∘ a.symm)) (a := a) (b := b) ?_ fun k => ?_⟩
    · refine Eq.mpr ?_ h
      rw [sphereLink_reverseComponents]
      simp [Function.comp_def]
    · exact (F.framingNumber_reverseComponents _ _).trans (hf k).symm
  · rintro ⟨r, h⟩
    obtain ⟨h1, h2⟩ := isotopicB_reorient_of_isIsotopicVia h a b (by ext; simp)
    refine ⟨r ∘ a, ?_, fun k => (h2 k).symm⟩
    have := h1.reorient (r ∘ a)
    rwa [Knot.Link.reorient_reorient_self] at this

/-- **Slides at crossings.** Let `i` and `j` be components of the framed link `F` of `ℝ³`. Some link
isotopic to `F` has a crossing of `i` over `j` at which `i` slides over `j` to give `G` if and only
if, in the sphere and up to isotopy, an official handle slide of `i` over `j` leads from `F` to
`G`. -/
theorem isSlideAt_agreement (i j : Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents) :
    (∃ (A : Canon.SpatialFramedLink) (r : Fin F.numComponents → Bool)
        (e : Fin F.numComponents ≃ Fin A.numComponents) (p : ℝ × ℝ) (ρ : ℝ),
        (F.reverseComponents r).IsIsotopicVia A e ∧ Nonempty (A.CrossingSite (e i) (e j) p ρ) ∧
          A.IsSlideAt (e i) (e j) p G) ↔
      ∃ (m : ℕ) (a : Fin m ≃ Fin F.numComponents) (L L' : SphereLink m),
        NumberedIsotopic (sphereLink F a) L ∧
          _root_.Kirby.IsHandleSlideAt (Equiv.refl _) (a.symm i) (a.symm j) L L' ∧
            L'.IsotopicB (sphereLink G b) := by
  constructor
  · rintro ⟨A, r, e, p, ρ, hFA, -, hs⟩
    obtain ⟨ε, hε⟩ := hs.exists
    obtain ⟨κ, B, eB, hGB, hband⟩ := hε.exists
    obtain ⟨L₀, eA, D, c, d, M, f, r₁, r', hc, hd, ha, hva, hb, hvb, hM, hAL, hBM, -, -⟩ :=
      hband.exists_sumLink_via
    obtain ⟨N, M', g, f', hLN, hMM', hslide, -⟩ :=
      exists_isHandleSlideAt_of_isSumLink hM hc hd ha hva hb hvb
    refine ⟨L₀.numComponents, (e.trans eA).symm, sphereLink N g, sphereLink M' f', ?_, hslide,
      (isotopicB_sphereLink_iff f' b).2 ?_⟩
    · refine NumberedIsotopic.trans ((numberedIsotopic_iff _ eA.symm).2 ⟨r, ?_⟩)
        ((numberedIsotopic_iff eA.symm g).2 ⟨r₁, ?_⟩)
      · rwa [show (e.trans eA).symm.symm.trans eA.symm = e from Equiv.ext fun k => by simp]
      · exact hAL.trans hLN
    · exact (IsIsotopicUnoriented.symm ⟨r', _, hBM.trans hMM'⟩).trans hGB.symm
  · rintro ⟨m, a, L, L', hFL, hs, hLG⟩
    obtain ⟨δ, A, B, a', b', -, hA, hAf, hB, hBf, w, φ, hband, -⟩ := hs.exists_isOrientedBandSlide
    obtain ⟨r, r', A₁, eA, ρ, hAA, hsite, hslide, -, -⟩ := hband.exists_isOrientedSlideAt
    have hiso : NumberedIsotopic (sphereLink F a) (sphereLink A₁ (a'.trans eA)) :=
      hFL.trans (NumberedIsotopic.trans (L := sphereLink A a') ⟨_, hA, fun k => (hAf k).symm⟩
        ((numberedIsotopic_iff a' _).2 ⟨r, by
          rwa [show a'.symm.trans (a'.trans eA) = eA from Equiv.ext fun k => by simp]⟩))
    obtain ⟨s, h⟩ := (numberedIsotopic_iff a _).1 hiso
    refine ⟨A₁, s, a.symm.trans (a'.trans eA), 0, ρ, h, hsite, hslide.isSlideAt ?_⟩
    have hLB : L'.IsotopicB (sphereLink B b') :=
      Knot.IntFramedLink.isotopicB_of_toLink hB fun k => (hBf k).symm
    exact ((isotopicB_sphereLink_iff b b').1 (hLG.symm.trans hLB)).trans
      (B.isIsotopicUnoriented_reverseComponents r')

end Published3.Links.CrossingSlide
