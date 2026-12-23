/-
Isomorphisms of the bundles of two slices over a diffeomorphism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedExistence

/-!
# Isomorphisms of slices

The bundle of a closed three-manifold with a curve depends only on the manifold and on the class of
the curve modulo two.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.isOfLine`: the bundle is that of the dual lines.
* `FurtherProofs.InstantonKnot.exists_sliceIso`: diffeomorphisms which carry the curves to
  homologous ones are covered by isomorphisms of the bundles.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Homeomorphisms respect curves which bound. -/
theorem BoundsModTwo.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {δ : Set Y}
    (h : BoundsModTwo δ) (f : X ≃ₜ Y) : BoundsModTwo (f ⁻¹' δ) := by
  obtain ⟨ε, h1, h2⟩ := h
  refine ⟨fun x y => ε (f x) (f y), fun z hz => ?_, fun z hz N hN => ?_⟩
  · obtain ⟨N, hN, h⟩ := h1 (f z) hz
    exact ⟨f ⁻¹' N, f.continuous.continuousAt hN, fun x hx y hy t ht => h _ hx _ hy _ ht⟩
  · rintro ⟨s, hs⟩
    refine h2 (f z) hz (f.symm ⁻¹' N) (f.symm.continuous.continuousAt
      (by rwa [f.symm_apply_apply])) ⟨fun y => s (f.symm y), fun y hy => ?_⟩
    obtain ⟨U, hU, h⟩ := hs (f.symm y) ⟨hy.1, fun h => hy.2 (by rwa [mem_preimage,
      f.apply_symm_apply] at h)⟩
    exact ⟨f.symm ⁻¹' U, f.symm.continuous.continuousAt hU, fun a ha b hb => by
      simpa only [f.apply_symm_apply] using h _ ha _ hb⟩

namespace FloerSlice

variable (N : FloerSlice) {P : N.Space → Matrix (Fin 2) (Fin 2) ℂ}

/-- The bundle of a slice is that of the lines which are dual to a homologous curve. -/
theorem isOfLine_of_boundsModTwo {w : Set N.Space} (hP : IsLineOf (𝓡 3) w P)
    (h : BoundsModTwo (symmDiff N.marked.curve w)) : N.bundle.IsOfLine P :=
  hP.isOfLine _ _ _ N.reference N.marked.isTransverseCurve h

/-- **The bundle of a slice** is that of the lines which are dual to the curve. -/
theorem isOfLine (hP : IsLineOf (𝓡 3) N.marked.curve P) : N.bundle.IsOfLine P :=
  N.isOfLine_of_boundsModTwo hP (by rw [symmDiff_self]; exact boundsModTwo_empty)

end FloerSlice

/-- **The bundle depends only on the class of the curve**: diffeomorphisms which carry the curves to
homologous ones are covered by isomorphisms of the bundles. -/
theorem exists_sliceIso {K N : FloerSlice} (f : K.Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Space)
    (h : BoundsModTwo (symmDiff (f '' K.marked.curve) N.marked.curve)) :
    ∃ e : SliceIso K N, e.map = f := by
  obtain ⟨P, hP⟩ := Official.exists_isLineOf N.marked.orientation N.marked.isTransverseCurve
  have hP' : IsLineOf (𝓡 3) (f ⁻¹' N.marked.curve) fun x => P (f x) := by
    refine ⟨⟨fun a b => (hP.contMDiff a b).comp f.contMDiff, fun x => hP.exists_projectsOnto _⟩,
      fun x => hP.eq_zero_iff _, fun x hx => ?_⟩
    have h1 := mfderiv_comp x ((hP.contMDiff 0 1).mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiableAt (x := x) (by simp))
    exact Eq.subst (motive := fun L => Surjective (L : _ → _)) (congrArg _ h1.symm)
      ((hP.surjective_mfderiv _ hx).comp (f.mfderivToContinuousLinearEquiv (by simp) x).surjective)
  have hb : BoundsModTwo (symmDiff K.marked.curve (f ⁻¹' N.marked.curve)) := by
    have h1 := h.preimage f.toHomeomorph
    rwa [preimage_symmDiff, show f.toHomeomorph ⁻¹' (f '' K.marked.curve) = K.marked.curve from
      preimage_image_eq _ f.injective] at h1
  obtain ⟨U, hU, hc⟩ := (K.isOfLine_of_boundsModTwo hP' hb).exists_isCovered
    (j := f.toHomeomorph.toOpenPartialHomeomorph) (N.isOfLine hP) f.contMDiff.contMDiffOn
      fun _ _ => rfl
  exact ⟨⟨f, U, hU, hc⟩, rfl⟩

end FurtherProofs.InstantonKnot
