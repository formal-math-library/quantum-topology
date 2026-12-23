/-
Diffeomorphisms keep the canonical grading of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Diffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.FormIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.BentIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Degree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.GradingLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Parity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.EndFraming

/-!
# Diffeomorphisms and the canonical grading

## Main results

* `FurtherProofs.InstantonKnot.Values.exists_equiv_of_orientedFrame`: diffeomorphisms keep the
  canonical grading.
* `FurtherProofs.InstantonKnot.Values.gradingLaws`: the laws of the canonical grading.
-/

open scoped Manifold ContDiff
open Set Manifold GaugeAnalysis InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The degree of the pairing** of the homologies with both orientations for the canonical
gradings. -/
theorem SliceIso.hasShift_evaluation {K N : FloerSlice} (e : SliceIso K N) (he : e.HasSign false)
    (hN : IsCanonicalParity N.orientation N.parity)
    (hK : IsCanonicalParity K.orientation K.parity) :
    (e.evaluation he).toBordism.HasShift K.frame.harmonicRank := by
  obtain ⟨i, hi⟩ := (e.evaluation he).toBordism.exists_hasFormIndex
  obtain ⟨s, hs⟩ := (e.evaluation he).exists_isUnitSection
  have h := hi.hasShiftFor hs (ε := fun k => (Sum.elim (Sum.elim (fun _ => N) fun _ => K)
    (Sum.elim noSlice noSlice) k).parity) (by
      rintro ((_ | _) | (k | k))
      exacts [hN, hK, k.elim, k.elim])
  rw [e.intCast_eq_harmonicRank he hi] at h
  have h2 : ((Fintype.card ((Unit ⊕ Unit) ⊕ Empty ⊕ Empty) : ℕ) : ZMod 2) = 0 := rfl
  rwa [h2, add_zero] at h

/-- **Diffeomorphisms keep the canonical grading** of the homologies of manifolds with frames. -/
theorem Values.exists_equiv_of_orientedFrame (V : Values) {A B : Marked}
    (hA : Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation))
    (hB : Nonempty (InstantonFloer.Closed.OrientedFrame B.orientation)) (f : A.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y)
    (hf : A.orientation.Preserves B.orientation f)
    (h : BoundsModTwo (symmDiff (f '' A.curve) B.curve)) {a : FloerData A.orientation A.curve}
    (d : OrientationData a) {b : FloerData B.orientation B.curve} (d' : OrientationData b) :
    ∃ L : d.homology ≃ₗ[ℂ] d'.homology,
      (∀ θ, IsCircleMap θ → ∀ x, L (d.muOfMap (θ ∘ f) x) = d'.muOfMap θ (L x)) ∧
      (∀ x, L (d.muPoint x) = d'.muPoint (L x)) ∧
        ∀ ε ε', IsCanonicalParity d ε → IsCanonicalParity d' ε' →
          ∀ q, ∀ x ∈ d.degreePart ε q, L x ∈ d'.degreePart ε' q := by
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity d
  obtain ⟨ε', hε'⟩ := exists_isCanonicalParity d'
  obtain ⟨k, ⟨c⟩⟩ := A.reversed.exists_orientationData (Marked.nonempty_orientedFrame_reversed hA)
  obtain ⟨η, hη⟩ := exists_isCanonicalParity c
  obtain ⟨e, rfl⟩ := exists_sliceIso (K := .ofData d (isParity_of_isCanonicalParity hε) hA)
    (N := .ofData d' (isParity_of_isCanonicalParity hε') hB) f h
  obtain ⟨r, hr⟩ := exists_hasSign_false (.ofData d (isParity_of_isCanonicalParity hε) hA) c
    (isParity_of_isCanonicalParity hη)
  obtain ⟨L, h1, h2, hL⟩ := V.exists_equiv e (e.hasSign_true hf) r hr
  refine ⟨L, h1, h2, fun ρ ρ' hρ hρ' q x hx => ?_⟩
  obtain rfl := isCanonicalParity_unique hε hρ
  obtain rfl := isCanonicalParity_unique hε' hρ'
  have h3 := hL _ _ (V.pairing_degree_eq r hr (r.hasShift_evaluation hr hε hη))
    (V.pairing_degree_eq _ _
      ((r.trans e).hasShift_evaluation (hr.trans (e.hasSign_true hf)) hε' hη)) q x hx
  rwa [sub_self, add_zero] at h3

/-- **The laws of the canonical grading**, if all manifolds have frames. -/
theorem Values.gradingLaws (V : Values)
    (hF : ∀ A : Marked, Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation)) :
    GradingLaws where
  exists_isCanonicalParity := exists_isCanonicalParity
  isParity _ := isParity_of_isCanonicalParity
  exists_equiv_of_diffeomorph f hf h _ d _ d' :=
    V.exists_equiv_of_orientedFrame (hF _) (hF _) f hf h d d'

end FurtherProofs.InstantonKnot
