/-
Uniqueness and associativity of gluing of families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Embeddings

/-!
# Gluing families of surfaces with open and closed boundaries

The surface glued from two others is unique up to isomorphism, and gluing is associative.

## Main results

* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsComposite.exists_isIso_pieces`
* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsComposite.assoc`
-/

open Set Function StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily

open FurtherNotions _root_.StatementNotions.OpenModuli.OpenClosedFamily

variable {L : Type u} {α β γ δ : OpenClosedBoundary L} {n : ℕ}

/-- Isomorphisms of the pieces of a surface with the pieces of another one that respect the overlaps
and the collars are the restrictions of an isomorphism. -/
theorem IsIso.exists_desc {ε ε' : OpenClosedBoundary L} {X X' : OpenClosedFamily α β n}
    {Y Y' : OpenClosedFamily γ δ n} {V V' : OpenClosedFamily ε ε' n}
    {i : ExtendedSimplex n → X.carrier → V.carrier} {j : ExtendedSimplex n → Y.carrier → V.carrier}
    {i' : ExtendedSimplex n → X'.carrier → V'.carrier}
    {j' : ExtendedSimplex n → Y'.carrier → V'.carrier}
    {φ : ExtendedSimplex n → X.carrier → X'.carrier}
    {ψ : ExtendedSimplex n → Y.carrier → Y'.carrier} (hφ : IsIso X X' φ) (hψ : IsIso Y Y' ψ)
    (hi : IsEmbedding X V i) (hj : IsEmbedding Y V j)
    (hij : ∀ b v, v ∈ range (i b) ∨ v ∈ range (j b)) (hi' : IsEmbedding X' V' i')
    (hj' : IsEmbedding Y' V' j') (hij' : ∀ b v, v ∈ range (i' b) ∨ v ∈ range (j' b))
    (h : ∀ b x y, i b x = j b y ↔ i' b (φ b x) = j' b (ψ b y))
    (hin : ∀ k b z, (∃ x, i b x = V.incoming k b z ∧ i' b (φ b x) = V'.incoming k b z) ∨
      ∃ y, j b y = V.incoming k b z ∧ j' b (ψ b y) = V'.incoming k b z)
    (hout : ∀ k b z, (∃ x, i b x = V.outgoing k b z ∧ i' b (φ b x) = V'.outgoing k b z) ∨
      ∃ y, j b y = V.outgoing k b z ∧ j' b (ψ b y) = V'.outgoing k b z) :
    ∃ χ, IsIso V V' χ ∧ (∀ b x, χ b (i b x) = i' b (φ b x)) ∧
      ∀ b y, χ b (j b y) = j' b (ψ b y) := by
  obtain ⟨χ, hχ, h1, h2⟩ := hi.isSmoothEmbedding.exists_desc hj.isSmoothEmbedding hij
    (hi'.isSmoothEmbedding.comp hφ.isSmoothEmbedding)
    (hj'.isSmoothEmbedding.comp hψ.isSmoothEmbedding) h
  refine ⟨χ, ⟨hχ, fun b v => ?_, fun b v hv => ?_, fun k b z => ?_, fun k b z => ?_⟩, h1, h2⟩
  · rcases hij' b v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨x, rfl⟩ := hφ.surjective b x
      exact ⟨_, h1 b x⟩
    · obtain ⟨y, rfl⟩ := hψ.surjective b y
      exact ⟨_, h2 b y⟩
  · rcases hij b v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · refine (hi.holomorphic b x).of_comp ?_ hi.isSmoothEmbedding (hχ.mdifferentiableAt b _)
      rw [show (fun b => χ b ∘ i b) = fun b => i' b ∘ φ b from funext fun b => funext (h1 b)]
      exact (hi'.holomorphic b _).comp
        (hφ.holomorphic b x fun hx => hv (hi.isSmoothEmbedding.isExceptional b hx))
        (hφ.mdifferentiableAt b x) (hi'.mdifferentiableAt b _)
    · refine (hj.holomorphic b y).of_comp ?_ hj.isSmoothEmbedding (hχ.mdifferentiableAt b _)
      rw [show (fun b => χ b ∘ j b) = fun b => j' b ∘ ψ b from funext fun b => funext (h2 b)]
      exact (hj'.holomorphic b _).comp
        (hψ.holomorphic b y fun hy => hv (hj.isSmoothEmbedding.isExceptional b hy))
        (hψ.mdifferentiableAt b y) (hj'.mdifferentiableAt b _)
  · rcases hin k b z with ⟨x, h3, h4⟩ | ⟨y, h3, h4⟩
    · rw [← h3, h1]
      exact h4
    · rw [← h3, h2]
      exact h4
  · rcases hout k b z with ⟨x, h3, h4⟩ | ⟨y, h3, h4⟩
    · rw [← h3, h1]
      exact h4
    · rw [← h3, h2]
      exact h4

namespace IsComposite

variable {X X' : OpenClosedFamily α β n} {Y Y' : OpenClosedFamily β γ n}
  {V V' : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → V.carrier}
  {j : ExtendedSimplex n → Y.carrier → V.carrier}
  {i' : ExtendedSimplex n → X'.carrier → V'.carrier}
  {j' : ExtendedSimplex n → Y'.carrier → V'.carrier}
  {φ : ExtendedSimplex n → X.carrier → X'.carrier} {ψ : ExtendedSimplex n → Y.carrier → Y'.carrier}

theorem glue (h : IsComposite X Y V i j) (k : Fin β.numClosed ⊕ Fin β.numOpen)
    (b : ExtendedSimplex n) (z : collar k) : i b (X.outgoing k b z) = j b (Y.incoming k b z) :=
  (h.eq_iff b _ _).2 ⟨k, z, rfl, rfl⟩

/-- The surfaces glued from isomorphic surfaces are isomorphic. -/
theorem exists_isIso_pieces (h : IsComposite X Y V i j) (h' : IsComposite X' Y' V' i' j')
    (hφ : IsIso X X' φ) (hψ : IsIso Y Y' ψ) : ∃ χ, IsIso V V' χ ∧
      (∀ b x, χ b (i b x) = i' b (φ b x)) ∧ ∀ b y, χ b (j b y) = j' b (ψ b y) := by
  refine hφ.exists_desc hψ h.left h.right h.mem_range h'.left h'.right h'.mem_range
    (fun b x y => ?_) (fun k b z => .inl ⟨_, (h.incoming k b z).symm, ?_⟩)
    fun k b z => .inr ⟨_, (h.outgoing k b z).symm, ?_⟩
  · rw [h.eq_iff, h'.eq_iff]
    refine exists_congr fun k => exists_congr fun z => ?_
    rw [← hφ.outgoing, ← hψ.incoming, (hφ.injective b).eq_iff, (hψ.injective b).eq_iff]
  · rw [hφ.incoming, h'.incoming]
  · rw [hψ.outgoing, h'.outgoing]

/-- Gluing is associative: a surface glued from `X` and `Y` first and then `Z` is glued from `X` and
a surface `W` glued from `Y` and `Z`. -/
theorem assoc {Z : OpenClosedFamily γ δ n} {W : OpenClosedFamily β δ n} {T : OpenClosedFamily α δ n}
    {k : ExtendedSimplex n → V.carrier → T.carrier} {l : ExtendedSimplex n → Z.carrier → T.carrier}
    {p : ExtendedSimplex n → Y.carrier → W.carrier} {q : ExtendedSimplex n → Z.carrier → W.carrier}
    (h : IsComposite X Y V i j) (hT : IsComposite V Z T k l) (hW : IsComposite Y Z W p q) :
    ∃ m, IsComposite X W T (fun b => k b ∘ i b) m ∧ (∀ b y, m b (p b y) = k b (j b y)) ∧
      ∀ b z, m b (q b z) = l b z := by
  obtain ⟨m, hm, h1, h2⟩ := hW.left.exists_desc hW.right hW.mem_range (hT.left.comp h.right)
    hT.right fun b y z => by
      rw [hW.eq_iff, comp_apply, hT.eq_iff]
      refine exists_congr fun c => exists_congr fun u => ?_
      rw [h.outgoing, (h.right.injective b).eq_iff]
  refine ⟨m, ⟨hT.left.comp h.left, hm, fun b t => ?_, fun b x w => ⟨fun e => ?_, ?_⟩,
    fun _ _ _ => ?_, fun _ _ _ => ?_⟩, h1, h2⟩
  · rcases hT.mem_range b t with ⟨v, rfl⟩ | ⟨z, rfl⟩
    · rcases h.mem_range b v with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact .inl ⟨x, rfl⟩
      · exact .inr ⟨p b y, h1 b y⟩
    · exact .inr ⟨q b z, h2 b z⟩
  · rcases hW.mem_range b w with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [h1] at e
      obtain ⟨c, u, hx, hy⟩ := (h.eq_iff b x y).1 (hT.left.injective b e)
      exact ⟨c, u, hx, by rw [hW.incoming, hy]⟩
    · rw [h2] at e
      obtain ⟨c, u, hx, hz⟩ := (hT.eq_iff b (i b x) z).1 e
      rw [h.outgoing] at hx
      obtain ⟨c', u', hx', hy⟩ := (h.eq_iff b x _).1 hx.symm
      exact ⟨c', u', hx', by rw [hW.incoming, hy, hW.glue, hz]⟩
  · rintro ⟨c, u, rfl, rfl⟩
    rw [hW.incoming, h1, comp_apply, comp_apply, h.glue]
  · rw [hT.incoming, h.incoming]
    rfl
  · rw [hT.outgoing, hW.outgoing, h2]

end IsComposite

end FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily
