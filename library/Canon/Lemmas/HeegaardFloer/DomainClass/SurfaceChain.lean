/-
Chains with given multiplicities between two systems of curves.
-/
import Canon.Lemmas.HeegaardFloer.DomainClass.CutChain

/-!
# Chains with given multiplicities between two systems of curves

Two closed subsets `A₁` and `A₂` of a space are cores of collars.  Two integral functions have the
same coboundary off `A₁` and off `A₂`, so that their difference is locally constant off both.  There
is a two-chain which has this difference as its multiplicity, with respect to a given two-cycle, and
whose boundary is the sum of a chain in `A₁` and one in `A₂`.

## Main results

* `HeegaardFloer.exists_cycle_isSmallFor`: a two-cycle small for several coverings by two sets.
* `HeegaardFloer.exists_surfaceChain`: the chain with the given multiplicities.
-/

open AlgebraicTopology Set Topology SingularSimplex CategoryTheory Simplicial Opposite
  SingularSubdivision

noncomputable section

namespace HeegaardFloer

variable {S : Type} [TopologicalSpace S]

/-- The operator of the small simplices theorem keeps chains that are small for two sets. -/
theorem isSmallFor_singHop (𝒰 : Set (Set S)) {W B : Set S} {n : ℕ} {c : singularChain S n}
    (hc : IsSmallFor W B c) : IsSmallFor W B (singHop (X := TopCat.of S) 𝒰 n c) := by
  intro τ hτ
  have hsmall : SmallSupp ({W, B} : Set (Set S)) (chainEquiv (TopCat.of S) n c) := by
    intro ρ hρ
    obtain ⟨ρ', rfl⟩ := (simplexEquiv (TopCat.of S) n).surjective ρ
    rcases hc ρ' ((mem_support_chainEquiv (TopCat.of S) n c ρ').2 hρ) with h | h
    · exact ⟨W, Or.inl rfl, range_subset_iff.2 h⟩
    · exact ⟨B, Or.inr rfl, range_subset_iff.2 h⟩
  rw [mem_support_chainEquiv, chainEquiv_singHop] at hτ
  obtain ⟨V, rfl | rfl, hV⟩ := hsmall.map_hop _ hτ
  exacts [Or.inl fun t => hV ⟨t, rfl⟩, Or.inr fun t => hV ⟨t, rfl⟩]

/-- **A cycle small for several coverings.**  The chain between the two cycles is small where the
given one is. -/
theorem exists_cycle_isSmallFor {ι : Type*} [Finite ι] {W B : ι → Set S} (hW : ∀ i, IsOpen (W i))
    (hB : ∀ i, IsOpen (B i)) (hWB : ∀ i x, x ∈ W i ∨ x ∈ B i) {ζ : singularChain S 2}
    (hζ : singularChainBoundary S 2 ζ = 0) :
    ∃ (ζ' : singularChain S 2) (w : singularChain S 3), singularChainBoundary S 3 w = ζ - ζ' ∧
      (∀ i, IsSmallFor (W i) (B i) ζ') ∧
      ∀ {W' B' : Set S}, IsSmallFor W' B' ζ → IsSmallFor W' B' w := by
  classical
  let 𝒰 : Set (Set S) := {V | IsOpen V ∧ ∀ i, V ⊆ W i ∨ V ⊆ B i}
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ := by
    refine eq_univ_of_forall fun x => mem_iUnion₂.2 ?_
    let V : Set S := ⋂ i, if x ∈ W i then W i else B i
    have hV : IsOpen V := isOpen_iInter_of_finite fun i => by
      split_ifs
      exacts [hW i, hB i]
    refine ⟨V, ⟨hV, fun i => ?_⟩, ?_⟩
    · by_cases h : x ∈ W i
      · exact Or.inl ((iInter_subset _ i).trans (by rw [if_pos h]))
      · exact Or.inr ((iInter_subset _ i).trans (by rw [if_neg h]))
    · rw [hV.interior_eq, mem_iInter]
      intro i
      split_ifs with h
      exacts [h, (hWB i x).resolve_left h]
  let w : singularChain S 3 := singHop (X := TopCat.of S) 𝒰 2 ζ
  refine ⟨ζ - singularChainBoundary S 3 w, w, by abel, fun i τ hτ => ?_,
    fun h => isSmallFor_singHop 𝒰 h⟩
  obtain ⟨V, hV, hVτ⟩ := exists_mem_of_mem_support_sub_singHop (X := S) h𝒰 (n := 1) (c := ζ)
    (b := singularChainBoundary S 3 w) (v := 0) rfl (by rw [hζ, map_zero])
    (by rwa [sub_zero])
  exact (hV.2 i).imp (fun h t => h (hVτ t)) fun h t => h (hVτ t)

/-- **A chain with given multiplicities.** -/
theorem exists_surfaceChain [T1Space S] {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {κ₁ : C(Z₁ × ℝ, S)} {κ₂ : C(Z₂ × ℝ, S)} (hκ₁ : IsOpenEmbedding κ₁) (hκ₂ : IsOpenEmbedding κ₂)
    {A₁ A₂ : Set S} (hA₁ : A₁ = κ₁ '' (univ ×ˢ {0})) (hA₂ : A₂ = κ₂ '' (univ ×ˢ {0}))
    (hc₁ : IsClosed A₁) (hc₂ : IsClosed A₂) {n₁ n₂ : singularCochain S ℤ 0}
    {T : singularCochain S ℤ 1} (hT : singularCoboundary ℤ S ℤ 1 T = 0)
    (hn₁ : ∀ τ, (∀ t, toMap τ t ∈ A₁ᶜ) → singularCoboundary ℤ S ℤ 0 n₁ τ = T τ)
    (hn₂ : ∀ τ, (∀ t, toMap τ t ∈ A₂ᶜ) → singularCoboundary ℤ S ℤ 0 n₂ τ = T τ)
    {ζ : singularChain S 2} (hζ : singularChainBoundary S 2 ζ = 0) :
    ∃ (c : singularChain S 2) (a₁ a₂ : singularChain S 1), a₁ ∈ singularChainsIn S A₁ 1 ∧
      a₂ ∈ singularChainsIn S A₂ 1 ∧ singularChainBoundary S 1 a₁ = 0 ∧
      singularChainBoundary S 1 a₂ = 0 ∧ singularChainBoundary S 2 c = a₁ - a₂ ∧
      ∀ p ∉ A₁ ∪ A₂, ∀ (k : ℤ) (R : Set S), IsOpen R → p ∈ R →
        (∀ v, (∀ t, toMap v t ∈ R) → n₁ v - n₂ v = k) → HomologousRel {p}ᶜ (k • ζ) c := by
  have hsub : ∀ {Z : Type} [TopologicalSpace Z] {κ : C(Z × ℝ, S)} {A : Set S},
      A = κ '' (univ ×ˢ {0}) → ∀ x, x ∈ range κ ∨ x ∈ Aᶜ := fun {Z} _ {κ} {A} h x => by
    by_cases hx : x ∈ A
    · exact Or.inl (image_subset_range _ _ (h ▸ hx))
    · exact Or.inr hx
  obtain ⟨ζ₀, w₀, hw₀, hs₀, -⟩ := exists_cycle_isSmallFor (W := ![range κ₁, range κ₂])
    (B := ![A₁ᶜ, A₂ᶜ]) (Fin.forall_fin_two.2 ⟨hκ₁.isOpen_range, hκ₂.isOpen_range⟩)
    (Fin.forall_fin_two.2 ⟨hc₁.isOpen_compl, hc₂.isOpen_compl⟩)
    (Fin.forall_fin_two.2 ⟨hsub hA₁, hsub hA₂⟩) hζ
  have hζ₀ : singularChainBoundary S 2 ζ₀ = 0 := by
    have h := congrArg (singularChainBoundary S 2) hw₀
    rw [map_sub, hζ, zero_sub] at h
    exact neg_eq_zero.1 (h.symm.trans (singularChainBoundary_singularChainBoundary 1 w₀))
  obtain ⟨e₁, he₁, hp₁⟩ := exists_cutChain hκ₁ hT hA₁ hn₁ hζ₀ (hs₀ 0)
  obtain ⟨e₂, he₂, hp₂⟩ := exists_cutChain hκ₂ hT hA₂ hn₂ hζ₀ (hs₀ 1)
  have hcyc (e : singularChain S 2) :
      singularChainBoundary S 1 (singularChainBoundary S 2 e - capChain 1 1 2 T ζ₀) = 0 := by
    rw [map_sub, singularChainBoundary_capChain_eq_zero 1 1 2 rfl T hT ζ₀ hζ₀, sub_zero]
    exact singularChainBoundary_singularChainBoundary 0 e
  refine ⟨e₁ - e₂, _, _, he₁, he₂, hcyc e₁, hcyc e₂, by rw [map_sub]; abel,
    fun p hp k R hR hpR hk => ?_⟩
  obtain ⟨N₁, hN₁, hAN₁, -, h₁⟩ := hp₁ p fun h => hp (Or.inl h)
  obtain ⟨N₂, hN₂, hAN₂, -, h₂⟩ := hp₂ p fun h => hp (Or.inr h)
  obtain ⟨ζ', w, hw, hs', hws⟩ := exists_cycle_isSmallFor (W := ![N₁, N₂, {p}ᶜ])
    (B := ![A₁ᶜ, A₂ᶜ, R]) (by
      intro i
      fin_cases i
      exacts [hN₁, hN₂, isOpen_compl_singleton]) (by
      intro i
      fin_cases i
      exacts [hc₁.isOpen_compl, hc₂.isOpen_compl, hR]) (by
      intro i x
      fin_cases i
      · exact (em (x ∈ A₁)).imp (fun h => hAN₁ h) id
      · exact (em (x ∈ A₂)).imp (fun h => hAN₂ h) id
      · rcases eq_or_ne x p with rfl | h
        exacts [Or.inr hpR, Or.inl h]) hζ₀
  have h := (h₁ ζ' w hw (hws (hs₀ 0)) (hs' 0)).add (h₂ ζ' w hw (hws (hs₀ 1)) (hs' 1)).neg
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, add_sub_add_right_eq_sub, ← capChain_sub_left] at h
  -- near the point the multiplicity is constant
  have hconst : capChain 2 0 2 (n₁ - n₂ - fun _ => k) ζ' ∈ singularChainsIn S {p}ᶜ 2 :=
    capChain_mem_singularChainsIn (fun τ hτ => sub_eq_zero.2 (hk τ hτ)) (hs' 2)
  have hk' : capChain 2 0 2 (fun _ => k) ζ' = k • ζ' := by
    have h1 : (fun _ => k : singularCochain S ℤ 0) = k • fun _ => (1 : ℤ) :=
      funext fun _ => (mul_one k).symm
    rw [h1, capChain_zsmul_left]
    exact congrArg _ (capChain_const_one 2 ζ')
  rw [capChain_sub_left, hk'] at hconst
  refine HomologousRel.trans (c' := k • ζ') ?_
    ((HomologousRel.of_sub (.of_mem hconst)).trans h.symm)
  refine HomologousRel.zsmul ⟨-(w₀ + w), 0, zero_mem _, ?_⟩ k
  rw [map_neg, map_add, hw₀, hw]
  abel

end HeegaardFloer
