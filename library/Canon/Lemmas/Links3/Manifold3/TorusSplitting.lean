import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Published3.Manifold3.TorusSplitting

/-!
# Splittings along tori

A 3-manifold that is split along tori is determined by its pieces and the gluing maps.
-/

namespace Published3.TorusEndedManifold.TorusSplitting

open Set
open scoped Manifold ContDiff

universe u v w x y

variable {κ : Type v} {β : Type x} {ι : β → Type w} {M M' : TorusEndedManifold.{u} κ} {σ : Type y}
  {Q : ∀ b, TorusEndedManifold.{u} (ι b)} (S : TorusSplitting M σ Q) (S' : TorusSplitting M' σ Q)

/-- The point of `M'` that corresponds to a point of `M`. -/
noncomputable def transfer (y : M.carrier) : M'.carrier :=
  S'.incl (S.surjective_incl y).choose

variable {S S'} (hs : S.side = S'.side) (hg : S.gluing = S'.gluing)

include hs hg

theorem transfer_incl (x : Σ b, (Q b).carrier) : S.transfer S' (S.incl x) = S'.incl x := by
  rw [transfer, S'.incl_eq_incl_iff, ← hs, ← hg, ← S.incl_eq_incl_iff]
  exact (S.surjective_incl (S.incl x)).choose_spec

theorem isLocalDiffeomorphAt_transfer (y : M.carrier) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (S.transfer S') y := by
  obtain ⟨⟨b, z⟩, rfl⟩ := S.surjective_incl y
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := fun z => S.incl ⟨b, z⟩)
    (S.isLocalDiffeomorph_incl b z) ?_
  convert S'.isLocalDiffeomorph_incl b z using 1
  exact funext fun z => transfer_incl hs hg _

/-- **Gluing is unique**: the pieces and the gluing maps determine the 3-manifold up to an
orientation-preserving diffeomorphism that is compatible with the maps of the pieces. -/
theorem exists_diffeomorph : ∃ f : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'.carrier,
    M.orientation.Preserves M'.orientation f ∧ ∀ x, f (S.incl x) = S'.incl x := by
  have hbij : Function.Bijective (S.transfer S') := by
    constructor
    · intro y y' h
      obtain ⟨x, rfl⟩ := S.surjective_incl y
      obtain ⟨x', rfl⟩ := S.surjective_incl y'
      rw [transfer_incl hs hg, transfer_incl hs hg, S'.incl_eq_incl_iff, ← hs, ← hg] at h
      exact (S.incl_eq_incl_iff x x').2 h
    · intro y'
      obtain ⟨x', rfl⟩ := S'.surjective_incl y'
      exact ⟨S.incl x', transfer_incl hs hg x'⟩
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (S.transfer S') := isLocalDiffeomorphAt_transfer hs hg
  refine ⟨hl.diffeomorphOfBijective hbij, fun y => ?_, transfer_incl hs hg⟩
  obtain ⟨⟨b, z⟩, rfl⟩ := S.surjective_incl y
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := fun z => S.incl ⟨b, z⟩)
    (S.preserves_incl b z) ?_ ((hl _).mdifferentiableAt (by simp))
      ((S.isLocalDiffeomorph_incl b z).mdifferentiableAt (by simp))
  have h : S.transfer S' ∘ (fun z => S.incl ⟨b, z⟩) = fun z => S'.incl ⟨b, z⟩ :=
    funext fun z => transfer_incl hs hg _
  exact h ▸ S'.preserves_incl b z

end Published3.TorusEndedManifold.TorusSplitting
