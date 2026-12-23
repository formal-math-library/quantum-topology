/-
The product of copies of a connection and its conjugate, in turn.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.ConnectionOperations
import Canon.Lemmas.Subfactor.ADE.FlatField
import Canon.Published2.Paragroup.ConnectionPower

/-!
# Powers of a connection times its conjugate

The proofs take the product of `k` copies of the connection of a scalar on a graph and `k` copies of
its conjugate, in turn.  Officially this is the `k`-th power of the product of the connection and
its conjugate.

## Main results

* `Published2.Links.SubfactorConnection.sameUpToNames_power`
-/

open Published2.Paragroup

namespace Published2.Links.SubfactorConnection

section

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V]
  [DecidableEq W] {K : WeightedGraph U} {L : WeightedGraph V} {M : WeightedGraph W}

/-- Changes of names can be made one after the other. -/
theorem SameUpToNames.trans {α β γ : BiunitaryConnection K L} (h : SameUpToNames α β)
    (h' : SameUpToNames β γ) : SameUpToNames α γ := by
  obtain ⟨hd, f, hf⟩ := h
  obtain ⟨hd', g, hg⟩ := h'
  exact ⟨hd.trans hd', fun v w => (f v w).trans (g v w), fun _ _ _ _ k m n l =>
    (hg k _ _ l).trans (hf k m n l)⟩

/-- The product does not depend on the names of the vertical edges. -/
theorem SameUpToNames.product {α α' : BiunitaryConnection K L} {β β' : BiunitaryConnection L M}
    (h : SameUpToNames α α') (h' : SameUpToNames β β') :
    SameUpToNames (α.product β) (α'.product β') := by
  obtain ⟨hd, f, hf⟩ := h
  obtain ⟨hd', g, hg⟩ := h'
  refine ⟨congrArg₂ (· * ·) hd hd',
    fun u w => .sigmaCongrRight fun v => (f u v).prodCongr (g v w), fun _ _ _ _ k m n l => ?_⟩
  exact Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (L.graph.adj m.1 n.1)))) rfl fun i _ =>
    congrArg₂ (· * ·) (hf k m.2.1 n.2.1 i) (hg i m.2.2 n.2.2 l)

end

/-- **Powers agree.** The product of `k` copies of the connection of a scalar and `k` copies of its
conjugate, in turn, is the official `k`-th power of the product of both. -/
theorem sameUpToNames_power {K : Subfactor.StringGraph} (d : K.EpsilonData) : ∀ k : ℕ,
    SameUpToNames (official (d.power k))
      (((official d.conn).product (official d.conn).conjugate).power k)
  | 0 => sameUpToNames_one K
  | k + 1 => (sameUpToNames_comp _ _).trans ((sameUpToNames_power d k).product
      ((sameUpToNames_comp _ _).trans (.product
        ⟨rfl, fun _ _ => .refl _, fun _ _ _ _ _ _ _ _ => rfl⟩ (sameUpToNames_dual _))))

end Published2.Links.SubfactorConnection
