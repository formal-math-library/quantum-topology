/-
Hyperbolic structures that are completed by the interior of a manifold.
-/
import Canon.Bridge.Proofs.Hyperbolic.Completion
import Canon.Published2.HyperbolicDeformation.Completion

/-!
# Completion by the interior of a manifold

`Canon.IsCompletedBy φ D k` says that a map `k` to a manifold `N` makes the interior of `N` the
completion of a hyperbolic structure `D`. These maps are the completion maps whose existence
`Published2.HyperbolicDeformation.IsCompletedBy` asks for. So such a map exists exactly if the
structure is completed by the interior of `N`.

## Main statements

* `Published2.Links.HyperbolicStructures.isCompletedBy_iff`: the maps.
* `Published2.Links.HyperbolicStructures.exists_isCompletedBy_iff`: their existence.
-/

open Set Topology
open Hyperbolic (UpperHalfSpace CompleteStructure DevelopingPair IsMetricCompletion otherGroup
  otherGroupEquiv)

noncomputable section

namespace Published2.Links.HyperbolicStructures

/-- A map that makes a complete hyperbolic manifold a metric completion has a dense image for the
topology of this manifold. -/
theorem denseRange_of_isMetricCompletion {X Z : Type*} [TopologicalSpace Z]
    (S : CompleteStructure Z) {d : X → X → ENNReal} {f : X → Z}
    (h : IsMetricCompletion d S.developingPair.hyperbolicEDist f) : DenseRange f := by
  obtain ⟨m, hm, -, hf, -⟩ := h
  obtain ⟨m', htop, -, hm'⟩ := S.exists_emetricSpace
  obtain rfl : m = m' := EMetricSpace.ext (by
    ext x y
    exact (hm x y).trans (hm' x y).symm)
  rwa [htop] at hf

variable {X M N : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N] {U : Set M}
  {S : CompleteStructure X}

/-- **The completion maps agree.** Let `D` be a structure on a space `X` with a complete structure
`S`, and let `φ` identify a part `U` of a manifold with `X`. A map `k` from `U` to `N` makes the
interior of `N` the completion of `D` in the sense of the proofs exactly when it is, in these
coordinates, a map `f` as in the official definition: for some complete structure `S'` on the
interior, `f` is in the universal covers the developing map, and it is a metric completion. -/
theorem isCompletedBy_iff
    (φ : U ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3)
    (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) (k : C(U, N)) :
    Canon.IsCompletedBy φ D k ↔ ∃ (S' : CompleteStructure (Canon.manifoldInterior 3 N))
      (f : X → Canon.manifoldInterior 3 N),
      (∀ p, f (S.proj p) = S'.proj ((DevelopingPair.ofOther S D).dev p)) ∧
      IsMetricCompletion (DevelopingPair.ofOther S D).hyperbolicEDist
        S'.developingPair.hyperbolicEDist f ∧
      ∀ x, k x = f (S.otherHomeomorph.symm (φ x)) := by
  constructor
  · rintro ⟨Γ', φ', hΓ', hk, hdense, hdist⟩
    obtain ⟨S₁, rfl⟩ := CompleteStructure.exists_otherGroup_eq hΓ'
    let S' : CompleteStructure (Canon.manifoldInterior 3 N) :=
      { S₁ with homeomorph := φ'.trans (Hyperbolic.otherQuotientHomeomorph S₁.Γ).symm }
    have hS' : ∀ z, S'.otherHomeomorph z = φ' z := fun z =>
      (Hyperbolic.otherQuotientHomeomorph S₁.Γ).apply_symm_apply (φ' z)
    obtain ⟨f, hf, hdev⟩ := DevelopingPair.exists_isMetricCompletion_ofOther S S' D hdense hdist
    refine ⟨S', f, hdev, hf, fun x => ?_⟩
    obtain ⟨q, hq⟩ := Quotient.exists_rep (φ x)
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    have h1 := hk (UpperHalfSpace.toOther p)
    rw [hq, φ.symm_apply_apply] at h1
    rw [h1, ← hq]
    refine congrArg Subtype.val (φ'.injective ?_)
    rw [φ'.apply_symm_apply, ← hS', ← S.otherHomeomorph_proj, S.otherHomeomorph.symm_apply_apply,
      hdev, S'.otherHomeomorph_proj, DevelopingPair.ofOther_dev, IsometryEquiv.apply_symm_apply]
  · rintro ⟨S', f, hdev, hf, hk⟩
    have hφ' : ∀ p, S'.otherHomeomorph (f (S.otherHomeomorph.symm (Quotient.mk _ p))) =
        Quotient.mk _ (D.developingMap p) := fun q => by
      obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
      rw [← S.otherHomeomorph_proj, Homeomorph.symm_apply_apply, hdev, S'.otherHomeomorph_proj,
        DevelopingPair.ofOther_dev, IsometryEquiv.apply_symm_apply]
    refine ⟨otherGroup S'.Γ, S'.otherHomeomorph, S'.isUniformizingGroup, fun q => ?_, ?_,
      fun p q => ?_⟩
    · rw [hk, φ.apply_symm_apply]
      refine congrArg Subtype.val (S'.otherHomeomorph.injective ?_)
      rw [Homeomorph.apply_symm_apply, hφ']
    · refine (S'.otherHomeomorph.surjective.denseRange.comp
        (denseRange_of_isMetricCompletion S' hf) S'.otherHomeomorph.continuous).mono ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨p, hp⟩ := Quotient.exists_rep (S.otherHomeomorph x)
      exact ⟨p, (hφ' p).symm.trans (by rw [hp, Homeomorph.symm_apply_apply, Function.comp_apply])⟩
    · obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective p
      obtain ⟨q, rfl⟩ := UpperHalfSpace.toOther.surjective q
      obtain ⟨-, -, -, -, hdist⟩ := hf
      rw [← DevelopingPair.hyperbolicEDist_ofOther, ← hdist, hdev, hdev,
        S'.hyperbolicEDist_proj_eq_iInf, ← (otherGroupEquiv S'.Γ).toEquiv.iInf_comp]
      refine iInf_congr fun γ => ?_
      rw [← UpperHalfSpace.toOther.isometry.edist_eq]
      exact congrArg₂ edist (IsometryEquiv.apply_symm_apply _ _)
        ((Hyperbolic.otherGroupEquiv_smul γ _).symm.trans
          (congrArg _ (IsometryEquiv.apply_symm_apply _ _)))

/-- **Completions agree.** For a structure `D` on a space with a complete structure `S`, and any
identification `φ` of this space with a part `U` of a manifold, some map from `U` to `N` makes the
interior of `N` the completion of `D` in the sense of the proofs exactly if the official structure
with the same developing map is completed by the interior of `N`. -/
theorem exists_isCompletedBy_iff
    (φ : U ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3)
    (D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ)) :
    (∃ k : C(U, N), Canon.IsCompletedBy φ D k) ↔
      Published2.HyperbolicDeformation.IsCompletedBy (DevelopingPair.ofOther S D)
        (Canon.manifoldInterior 3 N) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨S', f, hdev, hf, -⟩ := (isCompletedBy_iff φ D k).1 hk
    exact ⟨S', f, hdev, hf⟩
  · rintro ⟨S', f, hdev, hf⟩
    have hdev' : ∀ p, f (S.proj p) = S'.proj ((DevelopingPair.ofOther S D).dev p) := hdev
    have hcont : Continuous f := S.proj_isQuotientCoveringMap.continuous_iff.2
      ((S'.proj_isQuotientCoveringMap.continuous.comp
        (DevelopingPair.continuous_dev _)).congr fun p => (hdev' p).symm)
    exact ⟨⟨fun x => f (S.otherHomeomorph.symm (φ x)), continuous_subtype_val.comp
      (hcont.comp (S.otherHomeomorph.symm.continuous.comp φ.continuous))⟩,
      (isCompletedBy_iff φ D _).2 ⟨S', f, hdev', hf, fun _ => rfl⟩⟩

end Published2.Links.HyperbolicStructures

end
