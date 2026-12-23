/-
Lifts of embeddings of families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Embeddings
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Exceptional

/-!
# Lifts of embeddings

An embedding of surfaces that lands in a part of a surface is an embedding in this part.

## Main results

* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsSmoothEmbedding.of_comp`
* `FurtherNotions.StatementNotions.OpenModuli.isExceptional_of_image`: a disc or an annulus in a part of a
  surface.
-/

open Set Filter Topology Function Manifold StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.StatementNotions.OpenModuli

/-- A disc or an annulus that lies in an open part of a surface is a component of it. -/
theorem isExceptional_of_image {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {f : M → N}
    (hf : IsOpenEmbedding f) {x : M} (hx : IsExceptional (f x))
    (h : connectedComponent (f x) ⊆ range f) : IsExceptional x := by
  have himg : f '' connectedComponent x = connectedComponent (f x) := by
    refine Subset.antisymm ((isPreconnected_connectedComponent.image f
      hf.continuous.continuousOn).subset_connectedComponent
        (mem_image_of_mem f mem_connectedComponent)) ?_
    rw [← image_preimage_eq_of_subset h]
    exact image_mono ((isPreconnected_connectedComponent.preimage_of_isOpenMap hf.injective
      hf.isOpenMap h).subset_connectedComponent mem_connectedComponent)
  have e : connectedComponent x ≃ₜ connectedComponent (f x) :=
    (hf.toIsEmbedding.homeomorphImage _).trans (Homeomorph.setCongr himg)
  exact hx.imp (fun ⟨h⟩ => ⟨e.trans h⟩) fun ⟨h⟩ => ⟨e.trans h⟩

namespace OpenClosedFamily

open FurtherNotions _root_.StatementNotions.OpenModuli.OpenClosedFamily

variable {L : Type u} {α α' α'' β β' β'' : OpenClosedBoundary L} {n : ℕ}
  {X : OpenClosedFamily α β n} {Y : OpenClosedFamily α' β' n} {Z : OpenClosedFamily α'' β'' n}
  {φ : ExtendedSimplex n → X.carrier → Y.carrier} {ψ : ExtendedSimplex n → Y.carrier → Z.carrier}

/-- If `ψ` and `ψ ∘ φ` respect orientations and labels, so does `φ`. -/
theorem IsSmoothEmbedding.of_comp (hψ : IsSmoothEmbedding Y Z ψ) (hφ : IsEmbeddingFamily φ)
    (h : IsSmoothEmbedding X Z fun b => ψ b ∘ φ b) : IsSmoothEmbedding X Y φ := by
  refine ⟨hφ, fun b x v => ?_, fun b x y hy => ?_⟩
  · obtain ⟨s, t, ht, e⟩ := h.oriented b x v
    obtain ⟨s', t', ht', e'⟩ := hψ.oriented b (φ b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v)
    rw [mfderiv_comp x (hψ.mdifferentiableAt b _) (hφ.mdifferentiableAt b x)] at e
    refine ⟨s - t / t' * s', t / t', by positivity,
      (hψ.isEmbeddingFamily.isInvertible_mfderiv b (φ b x)).injective ?_⟩
    refine e.trans ?_
    rw [map_add, map_smul, map_smul, e']
    simp only [ContinuousLinearMap.comp_apply, comp_apply]
    match_scalars <;> field_simp
    ring
  · have h1 := (hψ.isEmbeddingFamily.mem_boundary_iff b).2 y.2
    rw [← hψ.label b y ⟨_, h1⟩ rfl]
    exact h.label b x _ (congrArg (ψ b) hy)

/-- If `ψ` and `ψ ∘ φ` are holomorphic, so is `φ`. -/
theorem IsHolomorphicAt.of_comp_left {b : ExtendedSimplex n} {x : X.carrier}
    (hψ : IsHolomorphicAt Y Z ψ b (φ b x)) (h : IsHolomorphicAt X Z (fun b => ψ b ∘ φ b) b x)
    (hs : IsSmoothEmbedding Y Z ψ) (h' : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (φ b) x) :
    IsHolomorphicAt X Y φ b x := fun v => by
  have h1 := h v
  rw [mfderiv_comp x (hs.mdifferentiableAt b _) h'] at h1
  exact (hs.isEmbeddingFamily.isInvertible_mfderiv b (φ b x)).injective (h1.trans (hψ _).symm)

/-- An isomorphism restricts to an isomorphism of parts with corresponding collars. -/
theorem IsIso.exists_part {X X' : OpenClosedFamily α β n} {Z Z' : OpenClosedFamily α' β' n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {i' : ExtendedSimplex n → X'.carrier → Z'.carrier}
    {φ : ExtendedSimplex n → Z.carrier → Z'.carrier} (hφ : IsIso Z Z' φ) (hi : IsEmbedding X Z i)
    (hi' : IsEmbedding X' Z' i') (h : ∀ b x, φ b (i b x) ∈ range (i' b))
    (h' : ∀ b x', ∃ x, φ b (i b x) = i' b x')
    (hin : ∀ k b z, φ b (i b (X.incoming k b z)) = i' b (X'.incoming k b z))
    (hout : ∀ k b z, φ b (i b (X.outgoing k b z)) = i' b (X'.outgoing k b z))
    (he : ∀ b x, IsExceptional (i b x) → IsExceptional x) :
    ∃ ψ, IsIso X X' ψ ∧ ∀ b x, φ b (i b x) = i' b (ψ b x) := by
  obtain ⟨ψ, hψ, hψi⟩ := hi'.isEmbeddingFamily.exists_lift
    (hφ.isEmbeddingFamily.comp hi.isEmbeddingFamily) h
  have hc : (fun b => i' b ∘ ψ b) = fun b => φ b ∘ i b := funext fun b => funext (hψi b)
  refine ⟨ψ, ⟨hi'.isSmoothEmbedding.of_comp hψ (hc ▸ hφ.isSmoothEmbedding.comp hi.isSmoothEmbedding),
    fun b x' => ?_, fun b x hx => ?_, fun k b z => hi'.injective b ((hψi b _).trans (hin k b z)),
    fun k b z => hi'.injective b ((hψi b _).trans (hout k b z))⟩, fun b x => (hψi b x).symm⟩
  · obtain ⟨x, hx⟩ := h' b x'
    exact ⟨x, hi'.injective b ((hψi b x).trans hx)⟩
  · refine (hi'.holomorphic b _).of_comp_left ?_ hi'.isSmoothEmbedding (hψ.mdifferentiableAt b x)
    rw [hc]
    exact (hφ.holomorphic b _ (hx ∘ he b x)).comp (hi.holomorphic b x)
      (hi.mdifferentiableAt b x) (hφ.mdifferentiableAt b _)

variable {γ : OpenClosedBoundary L} {Z Z' : OpenClosedFamily α γ n}
  {φ : ExtendedSimplex n → Z.carrier → Z'.carrier}

/-- An isomorphism of composites that keeps the second surface restricts to one of the first. -/
theorem IsIso.exists_left {X X' : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X'.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y.carrier → Z'.carrier} (hφ : IsIso Z Z' φ)
    (h : IsComposite X Y Z i j) (h' : IsComposite X' Y Z' i' j')
    (hj : ∀ b y, φ b (j b y) = j' b y) (he : ∀ b x, IsExceptional (i b x) → IsExceptional x) :
    ∃ ψ, IsIso X X' ψ ∧ ∀ b x, φ b (i b x) = i' b (ψ b x) := by
  have hs : ∀ k b z, φ b (i b (X.outgoing k b z)) = i' b (X'.outgoing k b z) := fun k b z => by
    rw [(h.eq_iff b _ _).2 ⟨k, z, rfl, rfl⟩, (h'.eq_iff b _ _).2 ⟨k, z, rfl, rfl⟩, hj]
  refine hφ.exists_part h.left h'.left (fun b x => ?_) (fun b x' => ?_) (fun k b z => ?_) hs he
  · refine (h'.mem_range b _).elim id fun ⟨y, hy⟩ => ?_
    rw [← hj] at hy
    obtain ⟨k, z, rfl, -⟩ := (h.eq_iff b x y).1 (hφ.injective b hy).symm
    exact ⟨_, (hs k b z).symm⟩
  · obtain ⟨z, hz⟩ := hφ.surjective b (i' b x')
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨x, hz⟩
    · rw [hj] at hz
      obtain ⟨k, w, rfl, -⟩ := (h'.eq_iff b x' y).1 hz.symm
      exact ⟨_, hs k b w⟩
  · rw [← h.incoming, hφ.incoming, h'.incoming]

/-- An isomorphism of composites that keeps the first surface restricts to one of the second. -/
theorem IsIso.exists_right {X : OpenClosedFamily α β n} {Y Y' : OpenClosedFamily β γ n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y'.carrier → Z'.carrier} (hφ : IsIso Z Z' φ)
    (h : IsComposite X Y Z i j) (h' : IsComposite X Y' Z' i' j')
    (hi : ∀ b x, φ b (i b x) = i' b x) (he : ∀ b y, IsExceptional (j b y) → IsExceptional y) :
    ∃ ψ, IsIso Y Y' ψ ∧ ∀ b y, φ b (j b y) = j' b (ψ b y) := by
  have hs : ∀ k b z, φ b (j b (Y.incoming k b z)) = j' b (Y'.incoming k b z) := fun k b z => by
    rw [← (h.eq_iff b _ _).2 ⟨k, z, rfl, rfl⟩, ← (h'.eq_iff b _ _).2 ⟨k, z, rfl, rfl⟩, hi]
  refine hφ.exists_part h.right h'.right (fun b y => ?_) (fun b y' => ?_) hs (fun k b z => ?_) he
  · refine (h'.mem_range b _).elim (fun ⟨x, hx⟩ => ?_) id
    rw [← hi] at hx
    obtain ⟨k, z, -, rfl⟩ := (h.eq_iff b x y).1 (hφ.injective b hx)
    exact ⟨_, (hs k b z).symm⟩
  · obtain ⟨z, hz⟩ := hφ.surjective b (j' b y')
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hi] at hz
      obtain ⟨k, w, -, rfl⟩ := (h'.eq_iff b x y').1 hz
      exact ⟨_, hs k b w⟩
    · exact ⟨y, hz⟩
  · rw [← h.outgoing, hφ.outgoing, h'.outgoing]

end OpenClosedFamily

end FurtherNotions.StatementNotions.OpenModuli
