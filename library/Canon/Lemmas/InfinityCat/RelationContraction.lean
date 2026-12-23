import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.OrderBifunctors
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Prod

/-!
# Relations as tensor products of sets of elements

The subsets of `α × β` play the tensor product of those of `α` and of `β`, with the truth values
as unit.  A pairing of subsets contracts a relation with a subset.

## Main definitions

* `InfinityCat.Relations.prodSets`: the rectangle of two subsets.
* `InfinityCat.Relations.act`: a truth value acting on a subset.
* `InfinityCat.Relations.image`, `InfinityCat.Relations.preimage`: contraction along a relation.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Relations

variable {α β : Type}

theorem monotone_prodSets : Monotone fun z : Set α × Set β => z.1 ×ˢ z.2 :=
  fun _ _ h => Set.prod_mono h.1 h.2

/-- The rectangle of two subsets. -/
def prodSets (α β : Type) : nerve (Set α) ⊗ nerve (Set β) ⟶ nerve (Set (α × β)) :=
  pairNerve monotone_prodSets

theorem monotone_act : Monotone fun z : Prop × Set α => {a | z.1 ∧ a ∈ z.2} :=
  fun _ _ h _ hn => ⟨h.1 hn.1, h.2 hn.2⟩

/-- A truth value acting on a subset. -/
def act (α : Type) : nerve Prop ⊗ nerve (Set α) ⟶ nerve (Set α) :=
  pairNerve (f := fun p X => {a | p ∧ a ∈ X}) monotone_act

/-- Whether two subsets are related by `r`. -/
def pairing (r : β → α → Prop) : nerve (Set β) ⊗ nerve (Set α) ⟶ nerve Prop :=
  pairNerve (f := fun Y X => ∃ b ∈ Y, ∃ a ∈ X, r b a)
    (fun _ _ h ⟨b, hb, a, ha, hr⟩ => ⟨b, h.1 hb, a, h.2 ha, hr⟩)

theorem monotone_image (r : β → α → Prop) :
    Monotone fun z : Set (α × β) × Set α => {i | ∃ j, (i, j) ∈ z.1 ∧ ∃ a ∈ z.2, r j a} :=
  fun _ _ h _ ⟨j, hj, a, ha, hr⟩ => ⟨j, h.1 hj, a, h.2 ha, hr⟩

/-- Contraction of a relation with a subset of the first set, through the pairing `r`. -/
def image (r : β → α → Prop) : nerve (Set (α × β)) ⊗ nerve (Set α) ⟶ nerve (Set α) :=
  pairNerve (f := fun R X => {i | ∃ j, (i, j) ∈ R ∧ ∃ a ∈ X, r j a}) (monotone_image r)

theorem monotone_preimage (r : β → α → Prop) :
    Monotone fun z : Set (α × β) × Set β => {j | ∃ i, (i, j) ∈ z.1 ∧ ∃ b ∈ z.2, r b i} :=
  fun _ _ h _ ⟨i, hi, b, hb, hr⟩ => ⟨i, h.1 hi, b, h.2 hb, hr⟩

/-- Contraction of a relation with a subset of the second set, through the pairing `r`. -/
def preimage (r : β → α → Prop) : nerve (Set (α × β)) ⊗ nerve (Set β) ⟶ nerve (Set β) :=
  pairNerve (f := fun R Y => {j | ∃ i, (i, j) ∈ R ∧ ∃ b ∈ Y, r b i}) (monotone_preimage r)

theorem preservesColimits_image (r : β → α → Prop) :
    PreservesColimitsInEachVariable.{0} (image r) := by
  refine preservesColimitsInEachVariable_pairNerve _ (fun X t a h => ?_) fun R t a h => ?_
  · obtain rfl := h.sSup_eq.symm
    refine ⟨?_, fun Y hY i ⟨j, hj, hr⟩ => ?_⟩
    · rintro _ ⟨R, hR, rfl⟩ i ⟨j, hj, hr⟩
      exact ⟨j, Set.mem_sUnion.2 ⟨R, hR, hj⟩, hr⟩
    · obtain ⟨R, hR, hj'⟩ := Set.mem_sUnion.1 hj
      exact hY ⟨R, hR, rfl⟩ ⟨j, hj', hr⟩
  · obtain rfl := h.sSup_eq.symm
    refine ⟨?_, fun Y hY i ⟨j, hj, x, hx, hr⟩ => ?_⟩
    · rintro _ ⟨X, hX, rfl⟩ i ⟨j, hj, x, hx, hr⟩
      exact ⟨j, hj, x, Set.mem_sUnion.2 ⟨X, hX, hx⟩, hr⟩
    · obtain ⟨X, hX, hx'⟩ := Set.mem_sUnion.1 hx
      exact hY ⟨X, hX, rfl⟩ ⟨j, hj, x, hx', hr⟩

theorem preservesColimits_preimage (r : β → α → Prop) :
    PreservesColimitsInEachVariable.{0} (preimage r) := by
  refine preservesColimitsInEachVariable_pairNerve _ (fun X t a h => ?_) fun R t a h => ?_
  · obtain rfl := h.sSup_eq.symm
    refine ⟨?_, fun Y hY i ⟨j, hj, hr⟩ => ?_⟩
    · rintro _ ⟨R, hR, rfl⟩ i ⟨j, hj, hr⟩
      exact ⟨j, Set.mem_sUnion.2 ⟨R, hR, hj⟩, hr⟩
    · obtain ⟨R, hR, hj'⟩ := Set.mem_sUnion.1 hj
      exact hY ⟨R, hR, rfl⟩ ⟨j, hj', hr⟩
  · obtain rfl := h.sSup_eq.symm
    refine ⟨?_, fun Y hY i ⟨j, hj, x, hx, hr⟩ => ?_⟩
    · rintro _ ⟨X, hX, rfl⟩ i ⟨j, hj, x, hx, hr⟩
      exact ⟨j, hj, x, Set.mem_sUnion.2 ⟨X, hX, hx⟩, hr⟩
    · obtain ⟨X, hX, hx'⟩ := Set.mem_sUnion.1 hx
      exact hY ⟨X, hX, rfl⟩ ⟨j, hj, x, hx', hr⟩

/-- Naturally equivalent functors into the nerve of an order are equal. -/
theorem eq_of_areNaturallyEquivalent {K : SSet.{0}} {P : Type} [PartialOrder P]
    {f g : K ⟶ nerve P} (h : AreNaturallyEquivalent f g) : f = g := by
  obtain ⟨t, h₀, h₁, hi⟩ := h
  refine nerve_hom_ext_of_vertices fun k => nerveEquiv.injective ?_
  obtain ⟨e, -⟩ := hi k
  have le₁ := leOfHom (nerve.homEquiv
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ t))))
  have le₂ := leOfHom (nerve.homEquiv e)
  have a₀ := (congrArg nerveEquiv (δ_one_component t k)).trans (by rw [h₀])
  have a₁ := (congrArg nerveEquiv (δ_zero_component t k)).trans (by rw [h₁])
  exact le_antisymm ((a₀.ge.trans le₁).trans a₁.le) ((a₁.ge.trans le₂).trans a₀.le)

end InfinityCat.Relations
