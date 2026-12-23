/-
Surfaces that turn open boundaries into closed ones.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CapEmbeddings
import Canon.Lemmas.FurtherNotions.CircleCapping.CappingExists
import Canon.Lemmas.FurtherNotions.CircleCapping.TurnedFamily

/-!
# Capping incoming closed boundaries

An annulus with one incoming open and one outgoing closed boundary makes an open boundary of an
incoming closed one.

## Main definitions

* `FurtherNotions.CircleCapping.IsPrecapping`: the surfaces that consist of one such annulus for each
  closed boundary and the thinnest strip for each open one.

## Main results

* `FurtherNotions.CircleCapping.IsPrecapping.exists_isIso`: surfaces whose incoming boundaries are
  capped to isomorphic ones are isomorphic.
-/

open Set Filter Topology Function Manifold TopologicalSpace ChainFactorization
open FurtherNotions StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {α β : OpenClosedBoundary L} {γ : OpenBoundary L} {n : ℕ}

/-- The open boundaries `γ` with exchanged D-branes. -/
abbrev turnedOpen (γ : OpenBoundary L) : OpenBoundary L := ⟨turned γ.1, γ.2⟩

/-- The surface `W`, read from its outgoing to its incoming boundaries, caps closed boundaries. -/
def IsPrecapping (W : OpenClosedFamily γ.1 α 0)
    (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen)
    (g : Fin α.numClosed → EuclideanHalfSpace 2 → W.carrier) : Prop :=
  ∃ h : IsTurnable W, IsCapping (β := turnedOpen γ) (turnFamily W h) e g

/-- Surfaces without incoming closed boundaries can be turned. -/
theorem isTurnable_of_open (Z : OpenClosedFamily γ.1 β n) : IsTurnable Z := fun b x =>
  .inl <| (Z.nonempty_boundary b x).resolve_right fun ⟨k, _⟩ =>
    (OpenClosedFamily.isEmpty_closed γ).elim k

/-- A family that is turned twice. -/
theorem isCapping_turn_turn {A : OpenClosedFamily α γ.1 0} {hA : IsTurnable A}
    {hA' : IsTurnable (turnFamily A hA)} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
    {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier} (h : IsCapping A e g) :
    IsCapping (α := turned (turned α)) (β := turnedOpen (turnedOpen γ))
      (turnFamily (turnFamily A hA) hA') e g := by
  have h1 : ∀ k b z, (turnFamily (turnFamily A hA) hA').incoming k b z = A.incoming k b z :=
    fun k b z => congrArg (A.incoming k b) (turnCollar_turnCollar z)
  have h2 : ∀ k b z, (turnFamily (turnFamily A hA) hA').outgoing k b z = A.outgoing k b z :=
    fun k b z => congrArg (A.outgoing k b) (turnCollar_turnCollar z)
  refine ⟨h.isLocalDiffeomorphAt, h.holomorphic, h.eq_of_eq, fun k x hx k' b z => ?_, fun b p => ?_,
    fun k b z => ?_, fun k b z => ?_, fun k b z => ?_⟩
  · rw [h1]
    exact h.ne_incoming k x hx k' b z
  · simp only [h1]
    exact h.mem_range b p
  · rw [h1]
    exact h.incoming_closed k b z
  · exact (h2 (.inr (e (.inl k))) b z).trans (h.outgoing_closed k b z)
  · exact (h2 (.inr (e (.inr k))) b z).trans ((h.outgoing_open k b z).trans (h1 (.inr k) b z).symm)

theorem IsCapping.isTurnable {A : OpenClosedFamily α γ.1 0}
    {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
    {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier} (h : IsCapping A e g) :
    IsTurnable A := fun b y => by
  obtain ⟨k, hk⟩ := h.exists_outgoing_mem b y
  refine .inl ⟨_, hk, ((A.isCollar_outgoing (.inr k)).1.mem_boundary_iff b).2 ?_⟩
  refine ((isLocalDiffeomorph_subtype_val halfAnnulus (middlePoint 0)).isBoundaryPoint_iff (n := ∞)
    (by simp)).2 (HalfSpace.mem_boundary_iff.2 ?_)
  simp [middlePoint]

/-- Every boundary type can be capped on the incoming side. -/
theorem exists_isPrecapping (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen)
    (hc : ∀ k, γ.1.src (e (.inl k)) = γ.1.tgt (e (.inl k)))
    (hs : ∀ k, γ.1.src (e (.inr k)) = α.src k) (ht : ∀ k, γ.1.tgt (e (.inr k)) = α.tgt k) :
    ∃ (W : OpenClosedFamily γ.1 α 0) (g : Fin α.numClosed → EuclideanHalfSpace 2 → W.carrier),
      IsPrecapping W e g := by
  obtain ⟨A, g, hA⟩ := exists_isCapping (α := turned α) (β := turnedOpen γ) e (fun k => (hc k).symm)
    ht hs
  exact ⟨turnFamily A hA.isTurnable, g, fun b x => .inl ((hA.isTurnable b x).resolve_right
    fun ⟨k, _⟩ => (OpenClosedFamily.isEmpty_closed γ).elim k), isCapping_turn_turn hA⟩

variable {W : OpenClosedFamily γ.1 α 0} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
  {g : Fin α.numClosed → EuclideanHalfSpace 2 → W.carrier} {θ : Fin (n + 1) → Fin (0 + 1)}
  {X X' : OpenClosedFamily α β n} {Z Z' : OpenClosedFamily γ.1 β n}
  {i : ExtendedSimplex n → W.carrier → Z.carrier} {j : ExtendedSimplex n → X.carrier → Z.carrier}

/-- The caps are not in discs or annuli. -/
theorem IsPrecapping.not_isExceptional_left (hW : IsPrecapping W e g)
    (h : OpenClosedFamily.IsComposite (W.comap θ) X Z i j) (b : ExtendedSimplex n) (y : W.carrier) :
    ¬ IsExceptional (i b y) := by
  obtain ⟨h', hW⟩ := hW
  obtain ⟨k, hk⟩ := hW.exists_outgoing_mem (ExtendedSimplex.map θ b) y
  have h1 := (h.left.isEmbeddingFamily.isOpenEmbedding b).continuous.image_connectedComponent_subset
    y (mem_image_of_mem _ hk)
  rw [IsExceptional, connectedComponent_eq h1]
  have h2 := not_isExceptional_outgoing (turnFamily Z (isTurnable_of_open Z)) k b (middlePoint 0)
  exact (h.incoming (.inr k) b (turnCollar (middlePoint 0))) ▸ h2

/-- Gluing the caps does not make new discs or annuli. -/
theorem IsPrecapping.isExceptional_of_right (hW : IsPrecapping W e g)
    (h : OpenClosedFamily.IsComposite (W.comap θ) X Z i j) (b : ExtendedSimplex n) {x : X.carrier}
    (hx : IsExceptional (j b x)) : IsExceptional x := by
  refine isExceptional_of_image (h.right.isEmbeddingFamily.isOpenEmbedding b) hx fun z hz => ?_
  refine (h.mem_range b z).resolve_left ?_
  rintro ⟨y, rfl⟩
  refine hW.not_isExceptional_left h b y ?_
  rwa [IsExceptional, ← connectedComponent_eq hz]

/-- **Surfaces whose incoming boundaries are capped to isomorphic ones** are isomorphic. -/
theorem IsPrecapping.exists_isIso (hW : IsPrecapping W e g)
    (h : OpenClosedFamily.IsComposite (W.comap θ) X Z i j)
    {i' : ExtendedSimplex n → W.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → X'.carrier → Z'.carrier}
    (h' : OpenClosedFamily.IsComposite (W.comap θ) X' Z' i' j')
    {φ : ExtendedSimplex n → Z.carrier → Z'.carrier} (hφ : OpenClosedFamily.IsIso Z Z' φ) :
    ∃ ψ, OpenClosedFamily.IsIso X X' ψ ∧ (∀ b x, φ b (j b x) = j' b (ψ b x)) ∧
      ∀ b y, φ b (i b y) = i' b y := by
  have hi : ∀ b y, φ b (i b y) = i' b y :=
    hW.2.eq_of_outgoing (θ := θ) (F := fun b => φ b ∘ i b)
      ⟨hφ.isSmoothEmbedding.comp h.left.isSmoothEmbedding, fun b y =>
        (hφ.holomorphic b _ (hW.not_isExceptional_left h b y)).comp (h.left.holomorphic b y)
          (h.left.mdifferentiableAt b y) (hφ.mdifferentiableAt b _)⟩ h'.left fun k b z =>
      (congrArg (φ b) (h.incoming k b (turnCollar z)).symm).trans
        ((hφ.incoming k b _).trans (h'.incoming k b _))
  obtain ⟨ψ, hψ, h1⟩ := hφ.exists_right h h' hi fun b x => hW.isExceptional_of_right h b
  exact ⟨ψ, hψ, h1, hi⟩

end FurtherNotions.CircleCapping

end
