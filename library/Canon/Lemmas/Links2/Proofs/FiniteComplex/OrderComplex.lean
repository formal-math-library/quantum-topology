/-
Complexes of chains and the order complex of a partially ordered set.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Shelling
import Canon.Published2.OrderComplex

/-!
# Complexes of chains

For a relation `R` on a type, a subset `A` and names `f` for its elements, the proofs use the
complex `Canon.Stellar.chains R f A` of the finite subsets of `A` with pairwise related members.
The official notion is the order complex of a partially ordered set.  It is the case in which `R` is
comparability, and then the two agree for all subsets and all names, up to the empty simplex.

## Main results

* `Published2.Links.FiniteComplex.chains_eq`: the complex of chains of a subset of a partially
  ordered set is its order complex.
-/

open Published2.OrderComplex

namespace Published2.Links.FiniteComplex

variable {P U : Type*} [DecidableEq U]

/-- **The order complex.**  For every subset `A` of a partially ordered set and every naming `f` of
its elements, the complex of the pairwise comparable finite subsets of `A` consists of the empty
simplex and the simplices of the order complex of `A`, with their vertices named by `f`. -/
theorem chains_eq [PartialOrder P] (f : P → U) (A : Set P) :
    Canon.Stellar.chains (fun x y => x ≤ y ∨ y ≤ x) f A =
      insert ∅ ((orderComplex A).map fun a => f a).faces := by
  classical
  ext s
  constructor
  · rintro ⟨C, hC, hR, rfl⟩
    obtain rfl | hne := C.eq_empty_or_nonempty
    · exact Or.inl (Finset.image_empty f)
    · have h : (C.subtype (· ∈ A)).image Subtype.val = C :=
        (Finset.map_eq_image (Function.Embedding.subtype _) _).symm.trans
          (Finset.subtype_map_of_mem hC)
      refine Or.inr ⟨C.subtype (· ∈ A), ⟨Finset.image_nonempty.1 (h.symm ▸ hne), ?_⟩, ?_⟩
      · exact fun x hx y hy hxy => hR (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hy)
          fun e => hxy (Subtype.ext e)
      · change (C.subtype (· ∈ A)).image (f ∘ Subtype.val) = C.image f
        rw [← Finset.image_image, h]
  · rintro (rfl | ⟨C, ⟨-, hR⟩, rfl⟩)
    · exact Canon.Stellar.empty_mem_chains
    · refine ⟨C.image Subtype.val, fun x hx => ?_, fun x hx y hy hxy => ?_, Finset.image_image⟩
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
        exact a.2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
        exact hR ha hb fun e => hxy (congrArg Subtype.val e)

/-- For families of finite sets ordered by inclusion, the case used for the faces of a cone, the
complex of chains is the order complex. -/
theorem chains_comparable_eq (f : Finset P → U) (A : Set (Finset P)) :
    Canon.Stellar.chains Canon.Stellar.Comparable f A =
      insert ∅ ((orderComplex A).map fun a => f a).faces :=
  chains_eq f A

end Published2.Links.FiniteComplex
