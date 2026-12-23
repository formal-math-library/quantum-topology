/-
Every closed oriented surface with a map to the circle has a filling.
-/
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Filling.Proofs.HandlebodyFilling
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Filling.Proofs.Union
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.SmoothClassification
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Have

/-!
# Fillings of closed oriented surfaces

A connected closed oriented surface is diffeomorphic to a standard surface, and a closed surface
has finitely many components, all open; so every smooth map of a closed oriented surface to the
circle has a filling.

## Main results

* `Knot.CassonGordon.CircleFilling.nonempty`.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.CircleFilling

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
  (oF : Manifold.Orientation (𝓡 2) F) {u : F → Circle}

/-- A connected closed oriented surface with a map to the circle has a filling. -/
theorem nonempty_of_connectedSpace [ConnectedSpace F] (hu : ContMDiff (𝓡 2) (𝓡 1) ∞ u) :
    Nonempty (CircleFilling oF u) := by
  let Φ₀ := Manifold.OverHalfSpace.diffeomorph 2 F ∞
  obtain ⟨oK, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) oF Φ₀).exists
  have : T2Space (Manifold.OverHalfSpace 2 F) := Φ₀.toHomeomorph.t2Space
  have : CompactSpace (Manifold.OverHalfSpace 2 F) := Φ₀.toHomeomorph.compactSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 2 F) :=
    Φ₀.surjective.connectedSpace Φ₀.continuous
  obtain ⟨y⟩ := (inferInstance : Nonempty (Manifold.OverHalfSpace 2 F))
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty y
  have hF : Surface.IsOfType F g 0 0 := hg.of_homeomorph
    (((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ y)).trans
      (Homeomorph.Set.univ _)).trans Φ₀.toHomeomorph.symm)
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_standard_of_isOfType hF oF
  obtain ⟨C⟩ := Filling.nonempty_circleFilling_standard g (Surface.standardOrientation g)
    (hu.comp Φ.symm.contMDiff)
  let B : Opens F := ⊥
  have : IsEmpty B := ⟨fun x => x.2⟩
  obtain ⟨C'⟩ := nonempty_of_isEmpty (oF := oF.restrictOpens B) (u := fun b : B => u b)
  exact nonempty_of_parts (A := Surface.standard g) (B := B) (iA := Φ.symm) (iB := Subtype.val)
    Φ.symm.isLocalDiffeomorph (Manifold.isLocalDiffeomorph_subtype_val B) Φ.symm.injective
    Subtype.val_injective (fun _ b => isEmptyElim b) (fun x => Or.inl ⟨Φ x, Φ.symm_apply_apply x⟩)
    hΦ.diffeomorph_symm (oF.restrictOpens_preserves B) C C'

/-- **Every closed oriented surface with a smooth map to the circle has a filling.** -/
theorem nonempty (hu : ContMDiff (𝓡 2) (𝓡 1) ∞ u) : Nonempty (CircleFilling oF u) := by
  classical
  have : LocallyConnectedSpace F :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : Finite (ConnectedComponents F) := finite_of_compact_of_discrete
  have : Fintype (ConnectedComponents F) := Fintype.ofFinite _
  let part : Finset (ConnectedComponents F) → Opens F := fun T =>
    ⟨ConnectedComponents.mk ⁻¹' (T : Set _),
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  suffices key : ∀ T, Nonempty (CircleFilling (oF.restrictOpens (part T)) fun x => u x.1) by
    obtain ⟨C⟩ := key Finset.univ
    let B : Opens F := ⊥
    have : IsEmpty B := ⟨fun x => x.2⟩
    obtain ⟨C'⟩ := nonempty_of_isEmpty (oF := oF.restrictOpens B) (u := fun b : B => u b)
    exact nonempty_of_parts (A := part Finset.univ) (B := B) (iA := Subtype.val)
      (iB := Subtype.val) (Manifold.isLocalDiffeomorph_subtype_val _)
      (Manifold.isLocalDiffeomorph_subtype_val B) Subtype.val_injective Subtype.val_injective
      (fun _ b => isEmptyElim b) (fun x => Or.inl ⟨⟨x, Finset.mem_univ _⟩, rfl⟩)
      (oF.restrictOpens_preserves _) (oF.restrictOpens_preserves B) C C'
  intro T
  induction T using Finset.induction_on with
  | empty =>
    have : IsEmpty (part ∅) := ⟨fun x => Finset.notMem_empty _ x.2⟩
    exact nonempty_of_isEmpty
  | insert c T hc ih =>
    obtain ⟨CT⟩ := ih
    let A : Opens F := ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
    have : CompactSpace A := isCompact_iff_compactSpace.1
      (((isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe).isCompact)
    have : ConnectedSpace A := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      refine isConnected_iff_connectedSpace.1 ?_
      show IsConnected (ConnectedComponents.mk ⁻¹' {(x : ConnectedComponents F)})
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    obtain ⟨CA⟩ := nonempty_of_connectedSpace (oF.restrictOpens A)
      (hu.comp (contMDiff_subtype_val (U := A)))
    have hAle : A ≤ part (insert c T) := fun x hx =>
      Finset.mem_insert.2 (Or.inl (mem_singleton_iff.1 hx))
    have hTle : part T ≤ part (insert c T) := fun x hx => Finset.mem_insert.2 (Or.inr hx)
    have hincl : ∀ (U V : Opens F) (hUV : U ≤ V),
        IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Opens.inclusion hUV) := fun U V hUV x =>
      Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
        (Manifold.isLocalDiffeomorph_subtype_val V _) (Manifold.isLocalDiffeomorph_subtype_val U x)
    have hpres : ∀ (U V : Opens F) (hUV : U ≤ V),
        (oF.restrictOpens U).Preserves (oF.restrictOpens V) (Opens.inclusion hUV) := fun U V hUV =>
      Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x =>
        Manifold.Orientation.PreservesAt.of_comp_left
          (Manifold.Orientation.preserves_iff_forall_preservesAt.1
            (oF.restrictOpens_preserves V) _)
          (Manifold.Orientation.preserves_iff_forall_preservesAt.1
            (oF.restrictOpens_preserves U) x)
          (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := 1) one_ne_zero)
          ((hincl U V hUV x).mdifferentiableAt (by simp))
    refine nonempty_of_parts (A := A) (B := part T) (iA := Opens.inclusion hAle)
      (iB := Opens.inclusion hTle) (hincl _ _ hAle) (hincl _ _ hTle)
      (Set.inclusion_injective hAle) (Set.inclusion_injective hTle)
      (fun a b h => hc ?_) (fun x => ?_) (hpres _ _ hAle) (hpres _ _ hTle) CA CT
    · have hab : (a : F) = b := congrArg Subtype.val h
      have hb : ConnectedComponents.mk (b : F) ∈ T := b.2
      rwa [← hab, show ConnectedComponents.mk (a : F) = c from a.2] at hb
    · rcases Finset.mem_insert.1 x.2 with h | h
      · exact Or.inl ⟨⟨x.1, h⟩, rfl⟩
      · exact Or.inr ⟨⟨x.1, h⟩, rfl⟩

end FurtherProofs.RationalSurgery.Knot.CassonGordon.CircleFilling
