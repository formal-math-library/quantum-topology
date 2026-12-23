/-
Pullback of families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Thin

/-!
# Pullback of families of surfaces with open and closed boundaries

Maps of vertices of simplices pull back families of surfaces, with everything that they are related
by.

## Main results

* `FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.IsComposite.comap`, `IsUnion.comap`,
  `IsThin.comap`
-/

open ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily

open FurtherNotions OpenClosedModuli _root_.StatementNotions.OpenModuli.OpenClosedFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {m n : ℕ}
  (θ : Fin (m + 1) → Fin (n + 1))

theorem IsEmbedding.comap {X : OpenClosedFamily α β n} {Y : OpenClosedFamily α' β' n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsEmbedding X Y φ) :
    IsEmbedding (X.comap θ) (Y.comap θ) fun b => φ (ExtendedSimplex.map θ b) :=
  ⟨⟨h.isEmbeddingFamily.comap θ, fun _ => h.isSmoothEmbedding.oriented _,
    fun _ => h.isSmoothEmbedding.label _⟩, fun _ => h.holomorphic _⟩

theorem IsComposite.comap {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsComposite X Y Z i j) :
    IsComposite (X.comap θ) (Y.comap θ) (Z.comap θ) (fun b => i (ExtendedSimplex.map θ b))
      fun b => j (ExtendedSimplex.map θ b) where
  left := h.left.comap θ
  right := h.right.comap θ
  mem_range _ := h.mem_range _
  eq_iff _ := h.eq_iff _
  incoming k _ := h.incoming k _
  outgoing k _ := h.outgoing k _

theorem IsUnion.comap {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n}
    {Z : OpenClosedFamily (α.union β) (α'.union β') n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : IsUnion X Y Z i j) :
    IsUnion (X.comap θ) (Y.comap θ) (Z.comap θ) (fun b => i (ExtendedSimplex.map θ b))
      fun b => j (ExtendedSimplex.map θ b) where
  left := h.left.comap θ
  right := h.right.comap θ
  mem_range _ := h.mem_range _
  ne _ := h.ne _
  incoming_left k _ := h.incoming_left k _
  incoming_right k _ := h.incoming_right k _
  outgoing_left k _ := h.outgoing_left k _
  outgoing_right k _ := h.outgoing_right k _

theorem IsThin.comap {e : BoundaryIso α β} {X : OpenClosedFamily α β n} (h : IsThin e X) :
    IsThin e (X.comap θ) :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

end FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily
