/-
Classes of configurations of strands and the official link-homotopy classes of string links.
-/
import Canon.Lemmas.LinkHomotopy.Markov.Classes

/-!
# Classes of configurations of strands

The proofs on link homotopy work with configurations: continuous strands in the cylinder that need
only be disjoint from each other.  Their classes up to link homotopy are the official classes of
string links, whose strands are smooth and embedded.  The isomorphism is the only map that sends the
class of a string link to the class of its strands.
-/

open DiscStringLink (openDisc centres HomotopyClass)

namespace Published2.Links.LinkHomotopy

open _root_.LinkHomotopy

variable {n : ℕ}

/-- Link homotopy means the same for string links and for their strands. -/
theorem mk_eq_mk_iff_homotopic {p : Fin n ↪ openDisc} (γ δ : DiscStringLink p) :
    HomotopyClass.mk γ = HomotopyClass.mk δ ↔ (Config.ofDisc γ).Homotopic (Config.ofDisc δ) := by
  rw [← ConfigClass.mk_eq_mk_iff, ← classEquiv_mk, ← classEquiv_mk, EmbeddingLike.apply_eq_iff_eq]

/-- **The classes of configurations of the proofs are the official classes of string links**, for
any points of the open disc: there is exactly one isomorphism, for the products given by stacking,
that sends the class of every string link to the class of its strands. -/
theorem existsUnique_configClass_mulEquiv (p : Fin n ↪ openDisc) :
    ∃! e : HomotopyClass p ≃* ConfigClass p,
      ∀ γ : DiscStringLink p, e (HomotopyClass.mk γ) = ConfigClass.mk (Config.ofDisc γ) := by
  refine ⟨classEquiv p, classEquiv_mk, fun e he => MulEquiv.ext fun x => ?_⟩
  obtain ⟨γ, rfl⟩ := x.exists_mk_eq
  rw [he, classEquiv_mk]

end Published2.Links.LinkHomotopy
