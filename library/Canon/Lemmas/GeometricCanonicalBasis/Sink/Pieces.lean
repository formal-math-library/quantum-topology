import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Induction over disjoint locally closed pieces

Let a scheme contain disjoint locally closed pieces, numbered such that the first ones always form a
closed subset. A property of open subschemes holds for the complement of none of the pieces if it
holds for the complement of all of them, and if the pieces can be added one by one.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {H : Scheme.{u}} {N : ℕ} {C : Fin N → Scheme.{u}}

/-- Let the scheme `H` contain disjoint locally closed pieces outside the closed subset `B`, such
that the first `n` of them and `B` form a closed subset for every `n`. If a property of open subsets
passes from the complement of a piece in an open subset to the open subset, and if it holds for the
complement of the pieces and `B`, then it holds for the complement of `B`. -/
theorem opens_induction_of_pieces (u : ∀ j, C j ⟶ H) [∀ j, IsImmersion (u j)] {B : Set H}
    (hclosed : ∀ n : ℕ, IsClosed (B ∪ {z | ∃ j : Fin N, j < n ∧ z ∈ Set.range (u j)}))
    (hB : ∀ j, Disjoint B (Set.range (u j)))
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (u i)) (Set.range (u j)))
    {P : H.Opens → Prop}
    (step : ∀ (V V' : H.Opens) (hV : V' ≤ V) (j : Fin N) (c : C j ⟶ V), IsClosedImmersion c →
      c ≫ V.ι = u j → IsCompl (Set.range c) (Set.range (H.homOfLE hV)) → P V' → P V)
    (V V' : H.Opens) (hV : (V : Set H) = Bᶜ)
    (hV' : (V' : Set H) = (B ∪ ⋃ j, Set.range (u j))ᶜ) (h : P V') : P V := by
  let W (n : ℕ) : H.Opens := ⟨_, (hclosed n).isOpen_compl⟩
  have hW (n : ℕ) (z : H) : z ∈ W n ↔ z ∉ B ∧ ∀ j : Fin N, j < n → z ∉ Set.range (u j) := by
    change ¬ (z ∈ B ∨ ∃ j : Fin N, j < n ∧ z ∈ Set.range (u j)) ↔ _
    push Not
    rfl
  obtain rfl : V = W 0 := by
    ext z
    rw [hV]
    exact ⟨fun hz ↦ (hW 0 z).2 ⟨hz, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩,
      fun hz ↦ ((hW 0 z).1 hz).1⟩
  obtain rfl : V' = W N := by
    ext z
    rw [hV']
    refine ⟨fun hz ↦ (hW N z).2 ⟨fun h ↦ hz (.inl h), fun j _ hj ↦
      hz (.inr (Set.mem_iUnion.2 ⟨j, hj⟩))⟩, fun hz ↦ ?_⟩
    rintro (h | h)
    · exact ((hW N z).1 hz).1 h
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
      exact ((hW N z).1 hz).2 j j.2 hj
  refine Nat.decreasingInduction' (P := fun n ↦ P (W n)) (fun n hn _ hP ↦ ?_) N.zero_le h
  let j : Fin N := ⟨n, hn⟩
  have hle : W (n + 1) ≤ W n := fun z hz ↦ (hW n z).2 ⟨((hW _ z).1 hz).1, fun i hi ↦
    ((hW _ z).1 hz).2 i (hi.trans n.lt_succ_self)⟩
  have hj : Set.range (u j) ⊆ W n := by
    rintro _ ⟨x, rfl⟩
    refine (hW n _).2 ⟨fun h ↦ Set.disjoint_left.1 (hB j) h ⟨x, rfl⟩, fun i hi h ↦ ?_⟩
    have : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hi
    exact Set.disjoint_left.1 (hdisj this) h ⟨x, rfl⟩
  let c : C j ⟶ W n := IsOpenImmersion.lift (W n).ι (u j) (by simpa using hj)
  have hc : c ≫ (W n).ι = u j := IsOpenImmersion.lift_fac _ _ _
  have hc' (x) : (W n).ι (c x) = u j x := congrArg (fun f : C j ⟶ H ↦ f x) hc
  have hcompl : Set.range c = (Set.range (H.homOfLE hle))ᶜ := by
    have : Set.range (H.homOfLE hle) = (W n).ι ⁻¹ᵁ W (n + 1) :=
      congrArg SetLike.coe (H.opensRange_homOfLE hle)
    ext z
    rw [this, Set.mem_compl_iff]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨x, rfl⟩ hx
      refine ((hW (n + 1) _).1 hx).2 j n.lt_succ_self ⟨x, (hc' x).symm⟩
    · by_contra h
      refine hz ((hW (n + 1) _).2 ⟨((hW n _).1 z.2).1, fun i hi hx ↦ ?_⟩)
      obtain hlt | heq := Nat.lt_succ_iff_lt_or_eq.1 hi
      · exact ((hW n _).1 z.2).2 i hlt hx
      · obtain rfl : i = j := Fin.ext heq
        obtain ⟨x, hx⟩ := hx
        exact h ⟨x, (W n).ι.isOpenEmbedding.injective ((hc' x).trans hx)⟩
  have : IsImmersion (c ≫ (W n).ι) := hc ▸ inferInstance
  have : IsImmersion c := .of_comp c (W n).ι
  have : IsClosedImmersion c := .of_isPreimmersion c (by
    rw [hcompl]
    exact (H.homOfLE hle).isOpenEmbedding.isOpen_range.isClosed_compl)
  exact step (W n) (W (n + 1)) hle j c this hc (hcompl ▸ isCompl_compl.symm) hP

end ComparisonTheorems.GeometricCanonicalBasis
