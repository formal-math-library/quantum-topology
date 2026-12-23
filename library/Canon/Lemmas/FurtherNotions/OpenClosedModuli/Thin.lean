/-
Gluing the thinnest strips and annuli renumbers the boundaries of a surface.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Composites
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CompositeOfPieces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.EndPoints

/-!
# The thinnest strips and annuli

The thinnest strips and annuli of an identification of boundary types are unique up to isomorphism.
A surface to which they are glued is the same surface with its boundaries renumbered.

## Main definitions

* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsThin`: every component is one collar.

## Main results

* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsThin.exists_isIso`
* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsThin.exists_isComposite_left`,
  `IsThin.exists_isComposite_right`: a renumbered surface is glued from the surface and collars.
* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsThin.trans`
-/

open ChainFactorization Set Filter Topology Function Manifold StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

/-- Families of open embeddings of the pieces of a surface that agree on the overlaps are the
restrictions of one family. -/
theorem exists_desc_pieces {n : ℕ} {ι : Type*} {M : ι → Type} {P W : Type}
    [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace (EuclideanHalfSpace 2) (M k)]
    [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 2) W] {i : ∀ k, ExtendedSimplex n → M k → W}
    {f : ∀ k, ExtendedSimplex n → M k → P} (hi : ∀ k, IsEmbeddingFamily (i k))
    (hs : ∀ b w, ∃ k x, i k b x = w) (hf : ∀ k, IsEmbeddingFamily (f k))
    (h : ∀ b k l x y, i k b x = i l b y ↔ f k b x = f l b y) :
    ∃ F : ExtendedSimplex n → W → P, IsEmbeddingFamily F ∧ ∀ k b x, F b (i k b x) = f k b x := by
  choose k x hx using hs
  have key : ∀ l b y, f (k b (i l b y)) b (x b (i l b y)) = f l b y := fun l b y =>
    (h b _ l _ y).1 (hx b _)
  refine ⟨fun b w => f (k b w) b (x b w), ⟨fun b w w' hw => ?_, fun ⟨b, w⟩ => ?_⟩, key⟩
  · rw [← hx b w, ← hx b w']
    exact (h b _ _ _ _).2 hw
  · rw [← hx b w]
    exact isLocalDiffeomorphAt_of_eventually_comp_eq (w := (b, x b w))
      (ψ := fun q : ExtendedSimplex n × W => (q.1, f (k q.1 q.2) q.1 (x q.1 q.2)))
      ((hi _).isLocalDiffeomorph (b, x b w)) ((hf (k b w)).isLocalDiffeomorph (b, x b w))
      (Eventually.of_forall fun q => Prod.ext rfl (key _ q.1 q.2))

end FurtherNotions.OpenClosedModuli

namespace FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily

open FurtherNotions OpenClosedModuli _root_.StatementNotions.OpenModuli.OpenClosedFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {n : ℕ}

/-- The point of a member of a family at a point of the incoming collars. -/
abbrev inPoint (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) (p : EndPoint α) : X.carrier :=
  X.incoming p.1 b p.2

/-- The point of a member of a family at a point of the outgoing collars. -/
abbrev outPoint (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) (p : EndPoint β) : X.carrier :=
  X.outgoing p.1 b p.2

/-- The members of `X` are unions of the thinnest strips and annuli: every component is a single
collar, incoming and outgoing at once, of the boundaries that `e` identifies. -/
def IsThin (e : BoundaryIso α β) (X : OpenClosedFamily α β n) : Prop :=
  (∀ b p, X.outPoint b (p.map e) = X.inPoint b p) ∧ ∀ b, Surjective (X.inPoint b)

theorem inPoint_injective (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) :
    Injective (X.inPoint b) := by
  rintro ⟨k, z⟩ ⟨l, w⟩ h
  by_cases hk : k = l
  · subst hk
    exact congrArg (Sigma.mk k) ((X.isCollar_incoming k).1.injective b h)
  · exact (X.incoming_ne k l hk b z w h).elim

theorem outPoint_injective (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) :
    Injective (X.outPoint b) := by
  rintro ⟨k, z⟩ ⟨l, w⟩ h
  by_cases hk : k = l
  · subst hk
    exact congrArg (Sigma.mk k) ((X.isCollar_outgoing k).1.injective b h)
  · exact (X.outgoing_ne k l hk b z w h).elim

theorem IsComposite.eq_iff_exists {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsComposite X Y Z i j)
    {b : ExtendedSimplex n} {x : X.carrier} {y : Y.carrier} :
    i b x = j b y ↔ ∃ p, X.outPoint b p = x ∧ Y.inPoint b p = y :=
  (h.eq_iff b x y).trans ⟨fun ⟨k, z, h⟩ => ⟨⟨k, z⟩, h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩

/-- Surfaces are glued if the pieces overlap in the collars of the common boundaries. -/
theorem IsComposite.of_points {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (hi : IsEmbedding X Z i)
    (hj : IsEmbedding Y Z j) (hij : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ p, X.outPoint b p = x ∧ Y.inPoint b p = y)
    (hin : ∀ b p, Z.inPoint b p = i b (X.inPoint b p))
    (hout : ∀ b p, Z.outPoint b p = j b (Y.outPoint b p)) : IsComposite X Y Z i j :=
  ⟨hi, hj, hij, fun b x y => (h b x y).trans
    ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨k, z, h⟩ => ⟨⟨k, z⟩, h⟩⟩,
    fun k b z => hin b ⟨k, z⟩, fun k b z => hout b ⟨k, z⟩⟩

namespace IsThin

variable {e : BoundaryIso α β} {S : OpenClosedFamily α β n}

theorem outgoing (hS : IsThin e S) (b : ExtendedSimplex n) (p : EndPoint α) :
    S.outPoint b (p.map e) = S.inPoint b p := hS.1 b p

theorem exists_eq (hS : IsThin e S) (b : ExtendedSimplex n) (x : S.carrier) :
    ∃ p, S.inPoint b p = x := hS.2 b x

/-- Collars in a surface are the images of thin surfaces. -/
theorem exists_isEmbedding (hS : IsThin e S) {X : OpenClosedFamily α' β' n}
    {c : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen, ExtendedSimplex n → collar k → X.carrier}
    (hc : ∀ k, ∃ E, IsCollar X.J (c k) E) (hne : ∀ k l, k ≠ l → ∀ b z w, c k b z ≠ c l b w)
    (hl : ∀ k b z (x : (𝓡∂ 2).boundary X.carrier), x.1 = c (.inr k) b z →
      X.label x = if z.1.1 1 < 0 then α.src k else α.tgt k) :
    ∃ j, IsEmbedding S X j ∧ ∀ k b z, j b (S.incoming k b z) = c k b z := by
  have h : ∀ b k l z w, S.incoming k b z = S.incoming l b w ↔ c k b z = c l b w := by
    intro b k l z w
    by_cases hk : k = l
    · subst hk
      exact ((S.isCollar_incoming k).1.injective b).eq_iff.trans
        ((hc k).choose_spec.1.injective b).eq_iff.symm
    · exact iff_of_false (S.incoming_ne k l hk b z w) (hne k l hk b z w)
  obtain ⟨j, hj, hj'⟩ := exists_desc_pieces
    (fun k => (S.isCollar_incoming k).1) (fun b x => let ⟨p, hp⟩ := hS.exists_eq b x
      ⟨p.1, p.2, hp⟩) (fun k => (hc k).choose_spec.1) h
  obtain rfl : c = fun k b => j b ∘ S.incoming k b :=
    funext fun k => funext fun b => funext fun z => (hj' k b z).symm
  have hh : ∀ b x, IsHolomorphicAt S X j b x := fun b x v => by
    obtain ⟨⟨k, z⟩, rfl⟩ := hS.exists_eq b x
    have hd := mfderiv_comp z (hj.mdifferentiableAt b _)
      ((S.isCollar_incoming k).1.mdifferentiableAt b z)
    obtain ⟨v, rfl⟩ := (S.isCollar_incoming k).1.surjective_mfderiv b z v
    have h1 := (hc k).choose_spec.2.1 b z v
    rw [hd] at h1
    exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) (S.incoming k b z))
      ((S.isCollar_incoming k).2.1 b z v)).symm.trans h1
  refine ⟨j, ⟨⟨hj, fun b x v => ⟨0, 1, one_pos, ?_⟩, fun b x y hy => ?_⟩, hh⟩, fun _ _ _ => rfl⟩
  · rw [hh b x v, zero_smul, one_smul, zero_add]
  · obtain ⟨⟨k | k, z⟩, hz⟩ := hS.exists_eq b x.1
    · have hz' := ((S.isCollar_incoming (.inl k)).1.mem_boundary_iff b (x := z)).1
        ((congrArg (· ∈ (𝓡∂ 2).boundary S.carrier) hz).mpr x.2)
      exact (isEmpty_boundary_collar k).elim ⟨z, hz'⟩
    · rw [hl k b z y (by rw [← hy, ← hz]; rfl), S.label_incoming k b z x hz.symm]

/-- The thinnest strips and annuli of an identification are unique up to isomorphism. -/
theorem exists_isIso (hS : IsThin e S) {T : OpenClosedFamily α β n} (hT : IsThin e T) :
    ∃ φ, IsIso S T φ := by
  obtain ⟨φ, hφ, h⟩ := hS.exists_isEmbedding (fun k => ⟨_, T.isCollar_incoming k⟩) T.incoming_ne
    T.label_incoming
  refine ⟨φ, hφ.isSmoothEmbedding, fun b x => ?_, fun b x _ => hφ.holomorphic b x, h,
    fun k b z => ?_⟩
  · obtain ⟨p, rfl⟩ := hT.exists_eq b x
    exact ⟨_, h p.1 b p.2⟩
  · obtain ⟨p, hp⟩ := EndPoint.map_surjective e ⟨k, z⟩
    have h1 := hS.outgoing b p
    have h2 := hT.outgoing b p
    rw [hp] at h1 h2
    exact (congrArg (φ b) h1).trans ((h p.1 b p.2).trans h2.symm)

/-- A surface with renumbered incoming boundaries is glued from a thin surface and the surface. -/
theorem exists_isComposite_left (hS : IsThin e S) {X : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    (hi : IsEmbedding X Z i) (hs : ∀ b, Surjective (i b))
    (hin : ∀ b p, Z.inPoint b p = i b (X.inPoint b (p.map e)))
    (hout : ∀ b p, Z.outPoint b p = i b (X.outPoint b p)) :
    ∃ j, IsComposite S X Z j i := by
  obtain ⟨j, hj, h⟩ := hS.exists_isEmbedding (fun k => ⟨_, Z.isCollar_incoming k⟩) Z.incoming_ne
    Z.label_incoming
  have h' : ∀ b p, j b (S.inPoint b p) = Z.inPoint b p := fun b p => h p.1 b p.2
  refine ⟨j, .of_points hj hi (fun b z => .inr (hs b z)) (fun b s x => ⟨fun hx => ?_, ?_⟩)
    (fun b p => (h' b p).symm) hout⟩
  · obtain ⟨p, rfl⟩ := hS.exists_eq b s
    rw [h', hin] at hx
    exact ⟨p.map e, hS.outgoing b p, hi.injective b hx⟩
  · rintro ⟨p, rfl, rfl⟩
    obtain ⟨p, rfl⟩ := EndPoint.map_surjective e p
    rw [hS.outgoing, h', hin]

/-- A surface with renumbered outgoing boundaries is glued from the surface and a thin surface. -/
theorem exists_isComposite_right (hS : IsThin e S) {X : OpenClosedFamily γ α n}
    {Z : OpenClosedFamily γ β n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    (hi : IsEmbedding X Z i) (hs : ∀ b, Surjective (i b))
    (hin : ∀ b p, Z.inPoint b p = i b (X.inPoint b p))
    (hout : ∀ b p, Z.outPoint b (p.map e) = i b (X.outPoint b p)) :
    ∃ j, IsComposite X S Z i j := by
  have hc : ∀ k b (z : collar k), i b (X.outgoing k b z) =
      Z.outPoint b (EndPoint.map e ⟨k, z⟩) := fun k b z => (hout b ⟨k, z⟩).symm
  obtain ⟨j, hj, h⟩ := hS.exists_isEmbedding (X := Z) (c := fun k b => i b ∘ X.outgoing k b)
    (fun k => ⟨∅, isCollar_map (X.isCollar_outgoing k) hi.isEmbeddingFamily hi.holomorphic
      fun _ _ _ h => h.elim⟩)
    (fun k l hk b z w => (hi.injective b).ne (X.outgoing_ne k l hk b z w)) fun k b z x hx => by
      rw [Z.label_outgoing (e.intervals k) b z x (hx.trans (hc _ b z)), e.src_eq, e.tgt_eq]
  have h' : ∀ b p, j b (S.inPoint b p) = i b (X.outPoint b p) := fun b p => h p.1 b p.2
  refine ⟨j, .of_points hi hj (fun b z => .inl (hs b z)) (fun b x s => ⟨fun hx => ?_, ?_⟩) hin
    fun b p => ?_⟩
  · obtain ⟨p, rfl⟩ := hS.exists_eq b s
    rw [h'] at hx
    exact ⟨p, (hi.injective b hx).symm, rfl⟩
  · rintro ⟨p, rfl, rfl⟩
    rw [h']
  · obtain ⟨p, rfl⟩ := EndPoint.map_surjective e p
    rw [hS.outgoing, h', hout]

/-- A surface glued from a thin surface and a surface is covered by the surface. -/
theorem surjective_right (hS : IsThin e S) {X : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {j : ExtendedSimplex n → S.carrier → Z.carrier}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} (h : IsComposite S X Z j i)
    (b : ExtendedSimplex n) : Surjective (i b) := fun z => by
  rcases h.mem_range b z with ⟨s, rfl⟩ | hz
  · obtain ⟨p, rfl⟩ := hS.exists_eq b s
    exact ⟨_, (h.eq_iff_exists.2 ⟨p.map e, hS.outgoing b p, rfl⟩).symm⟩
  · exact hz

/-- A thin surface glued to the incoming boundaries renumbers them. -/
theorem incoming_eq (hS : IsThin e S) {X : OpenClosedFamily β γ n} {Z : OpenClosedFamily α γ n}
    {j : ExtendedSimplex n → S.carrier → Z.carrier} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    (h : IsComposite S X Z j i) (b : ExtendedSimplex n) (p : EndPoint α) :
    Z.inPoint b p = i b (X.inPoint b (p.map e)) :=
  (h.incoming p.1 b p.2).trans (h.eq_iff_exists.2 ⟨p.map e, hS.outgoing b p, rfl⟩)

/-- A surface glued from a surface and a thin surface is covered by the surface. -/
theorem surjective_left (hS : IsThin e S) {X : OpenClosedFamily γ α n} {Z : OpenClosedFamily γ β n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → S.carrier → Z.carrier}
    (h : IsComposite X S Z i j) (b : ExtendedSimplex n) : Surjective (i b) := fun z => by
  rcases h.mem_range b z with hz | ⟨s, rfl⟩
  · exact hz
  · obtain ⟨p, rfl⟩ := hS.exists_eq b s
    exact ⟨_, h.eq_iff_exists.2 ⟨p, rfl, rfl⟩⟩

/-- A thin surface glued to the outgoing boundaries renumbers them. -/
theorem outgoing_eq (hS : IsThin e S) {X : OpenClosedFamily γ α n} {Z : OpenClosedFamily γ β n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → S.carrier → Z.carrier}
    (h : IsComposite X S Z i j) (b : ExtendedSimplex n) (p : EndPoint α) :
    Z.outPoint b (p.map e) = i b (X.outPoint b p) :=
  (h.outgoing _ b _).trans ((congrArg (j b) (hS.outgoing b p)).trans
    (h.eq_iff_exists.2 ⟨p, rfl, rfl⟩).symm)

/-- Thin surfaces glued to thin surfaces are thin. -/
theorem trans (hS : IsThin e S) {f : BoundaryIso β γ} {T : OpenClosedFamily β γ n} (hT : IsThin f T)
    {Z : OpenClosedFamily α γ n} {i : ExtendedSimplex n → S.carrier → Z.carrier}
    {j : ExtendedSimplex n → T.carrier → Z.carrier} (h : IsComposite S T Z i j) :
    IsThin (e.trans f) Z := by
  refine ⟨fun b p => ?_, fun b z => ?_⟩
  · rw [EndPoint.map_trans, hT.outgoing_eq h, hS.outgoing]
    exact (h.incoming p.1 b p.2).symm
  · obtain ⟨s, rfl⟩ := hT.surjective_left h b z
    obtain ⟨p, rfl⟩ := hS.exists_eq b s
    exact ⟨p, h.incoming p.1 b p.2⟩

end IsThin

/-- Gluing the thinnest surface to the incoming boundaries changes nothing. -/
theorem exists_isComposite_refl_left {S : OpenClosedFamily α α n} (hS : IsThin (.refl α) S)
    (X : OpenClosedFamily α β n) : ∃ j, IsComposite S X X j fun _ x => x :=
  hS.exists_isComposite_left (.refl X) (fun _ => surjective_id)
    (fun b p => by rw [EndPoint.map_refl]) fun _ _ => rfl

/-- Gluing the thinnest surface to the outgoing boundaries changes nothing. -/
theorem exists_isComposite_refl_right {S : OpenClosedFamily β β n} (hS : IsThin (.refl β) S)
    (X : OpenClosedFamily α β n) : ∃ j, IsComposite X S X (fun _ x => x) j :=
  hS.exists_isComposite_right (.refl X) (fun _ => surjective_id) (fun _ _ => rfl)
    fun b p => by rw [EndPoint.map_refl]

end FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily
