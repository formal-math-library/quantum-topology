import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Matched
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue

/-!
# Labelled closures of braids and framed closures of words

A labelled closure of a braid is a framed link in space, with a vector field on each component,
and a map from the positions of the strands to the components. A framed closure of a word is a link
in the 3-sphere with integer framings, whose components are named by the cycles of the permutation.
A framed link in space and its labels are a labelled closure of the braid of a word exactly when the
link in the sphere with the framing numbers is a framed closure of the word and the labels name the
cycles.

## Main results

* `isLabelledClosure_iff`: the two notions agree for every word, framed link and labelling.
* `isFramedClosure_iff`: every framed closure in the sphere comes from a labelled closure.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Function

namespace Published2.Links.LabelledClosure

open Canon (SpatialFramedLink)
open Canon.BraidGroup (ofWord IsLabelledClosure)
open Knot (Link IntFramedLink)
open ReshetikhinTuraev (Component)

variable {n m : ℕ}

/-- Isotopic numbered links are carried onto each other by an ambient isotopy that keeps the
numbers, after the change to period one. -/
theorem isIsotopicMatching_toPeriodOne {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L.IsotopicB L') :
    L.toPeriodOne.IsIsotopicMatching L'.toPeriodOne (id : Fin m → Fin m) (id : Fin m → Fin m) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  refine Canon.Link.isIsotopicMatching_of_family (La := (F 0).toPeriodOne)
    (Lb := (F 1).toPeriodOne) (H := fun i u t => F u i (2 * π * t)) (fun i => ?_)
    (fun u _ => ⟨(F u).toPeriodOne, Equiv.refl _, fun i => rfl⟩)
    (Equiv.refl _) (fun i => rfl) (Equiv.refl _) (fun i => rfl)
  have h := hF i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

/-- The components of a framed closure are named by distinct cycles. -/
theorem injective_of_isFramedClosure {w : List (Fin (n - 1) × Bool)}
    {L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (h : Braid.IsFramedClosure w L e) : Injective e := by
  obtain ⟨f, L₀, hf, -, he, -⟩ := h
  intro c d hcd
  rw [he, he] at hcd
  exact (hf.1 (f d)).unique (Quotient.exact hcd) (Equiv.Perm.SameCycle.refl _ _)

/-- **A framed link in space with labels for the positions is a labelled closure of the braid of a
word exactly when, seen in the 3-sphere with its framing numbers, it is a framed closure of the word
in which the component that labels a position is named by the cycle of that position.** -/
theorem isLabelledClosure_iff (w : List (Fin (n - 1) × Bool)) (F : SpatialFramedLink)
    (g : Fin n → Fin F.numComponents) :
    IsLabelledClosure (ofWord w) F g ↔ ∃ e : Fin F.numComponents → Component w,
      Braid.IsFramedClosure w (IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere e ∧
        ∀ p, e (g p) = Component.mk w p := by
  refine ⟨fun h => Braid.exists_isFramedClosure_of_isLabelledClosure h (Equiv.refl _)
    (Link.IsotopicB.refl _) fun c => rfl, ?_⟩
  rintro ⟨e, he, hg⟩
  obtain ⟨L₀, v, hv, g₀, hiso, hL, hg₀, hnum⟩ := he.exists_isLabelledClosure
  obtain rfl : g₀ = g :=
    funext fun p => injective_of_isFramedClosure he ((hg₀ p).trans (hg p).symm)
  obtain ⟨i, ψ, r, H, hi⟩ := isIsotopicMatching_toPeriodOne (Link.isotopic_toSphere_iff.1 hiso).symm
  have hvia := SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
    (F := ⟨L₀.toPeriodOne, v, hv⟩) (G := F) i ψ r
    (fun c t => (H c t).trans (congrArg (F.curve (i c)) (inv_mul_cancel_left₀ (by positivity) _)))
    fun c => (congrArg F.framingNumber (hi c)).trans (hnum c).symm
  convert hL.of_isIsotopicVia hvia using 1
  exact funext fun p => (hi (g₀ p)).symm

/-- **A framed link in the 3-sphere is a framed closure of a word exactly when it is isotopic, with
its framings, to a labelled closure of the braid of the word whose labels agree with the names of
the components.** -/
theorem isFramedClosure_iff (w : List (Fin (n - 1) × Bool))
    (L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (e : Fin m → Component w) :
    Braid.IsFramedClosure w L e ↔ ∃ (F : SpatialFramedLink) (ε : Fin m ≃ Fin F.numComponents)
      (g : Fin n → Fin F.numComponents), IsLabelledClosure (ofWord w) F g ∧
        L.toLink.IsotopicB (IntFramedLink.ofPeriodOne F ε).toSphere.toLink ∧
          (∀ c, L.framing c = F.framingNumber (ε c)) ∧
            ∀ p, e (ε.symm (g p)) = Component.mk w p := by
  constructor
  · intro h
    obtain ⟨L₀, v, hv, g, hiso, hL, hg, hnum⟩ := h.exists_isLabelledClosure
    refine ⟨⟨L₀.toPeriodOne, v, hv⟩, Equiv.refl _, g, hL, ?_, fun c => (hnum c).symm, hg⟩
    convert hiso
    exact congrArg Link.toSphere (Link.ofPeriodOne_toPeriodOne L₀)
  · rintro ⟨F, ε, g, hF, hiso, hfr, hg⟩
    obtain ⟨e', he', hg'⟩ := Braid.exists_isFramedClosure_of_isLabelledClosure hF ε hiso hfr
    convert he' using 1
    funext c
    obtain ⟨p, hp⟩ := hF.surjective (ε c)
    rw [← ε.symm_apply_apply c, ← hp, hg, hg']

end Published2.Links.LabelledClosure

end
