/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.OnePoint
import Canon.Lemmas.FurtherProofs.BundlePicard.ScaledWords

/-!
# Characters of words at many points

A character of the words without pole at several points is trivial if it is so at the words with
poles at one point only: the letters of a word are sums of functions with one pole and of functions
without pole there, and the parts at different points commute up to loops near the unit.

## Main results

* `HopfAlgebra.CellDatum.IsWordCharacter.eq_one`: **characters at many points.**
-/

noncomputable section

open HopfAlgebra TensorProduct
open AlgebraicGeometry (ArcGroup)
open LaurentSeries
open scoped Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {A S : Type} [CommRing A] [Algebra ℂ A]
  {ε : S → A →ₐ[ℂ] LaurentSeries ℂ} {φ : List (ι × A) → ℂˣ}

/-- Functions are sums of a part near one point and a part near others. -/
theorem IsDenseFamily.exists_split (hε : IsDenseFamily ε) (F : Finset S) (s : S) (n : ℤ) :
    ∃ σ : A → A, ∀ a, ε s (a - σ a) ∈ degreeGE n ∧
      (∀ s' ∈ F, s' ≠ s → ε s' (σ a) ∈ degreeGE n) ∧
        ∀ s', s' ≠ s → s' ∉ F → ε s' (σ a) ∈ degreeGE 0 := by
  classical
  choose σ hσ hσ' using fun a =>
    hε.exists_sub_mem (insert s F) (fun s' => if s' = s then ε s a else 0) n
  refine ⟨σ, fun a => ⟨?_, fun s' hs' h => ?_, fun s' h h' => hσ' a s' (by simp [h, h'])⟩⟩
  · have := hσ a s (Finset.mem_insert_self s F)
    rw [if_pos rfl, ← map_sub] at this
    rw [← neg_sub, map_neg]
    exact neg_mem this
  · have := hσ a s' (Finset.mem_insert_of_mem hs')
    rwa [if_neg h, sub_zero] at this

/-- A character that is trivial at the words with poles at one point and at those with poles at some
other points is trivial at the words with poles at all these points. -/
theorem IsWordCharacter.eq_one_of_insert [Algebra.FiniteType ℂ H] (hε : IsDenseFamily ε)
    (hφ : D.IsWordCharacter ε φ) {F : Finset S} {s : S} (hs : s ∉ F)
    (h₁ : ∀ w, D.IsRegularWord ε w → (∀ q ∈ w, ∀ s', s' ≠ s → ε s' q.2 ∈ degreeGE 0) → φ w = 1)
    (h₂ : ∀ w, D.IsRegularWord ε w → (∀ q ∈ w, ∀ s', s' ∉ F → ε s' q.2 ∈ degreeGE 0) → φ w = 1)
    {w : List (ι × A)} (hw : D.IsRegularWord ε w)
    (hw' : ∀ q ∈ w, ∀ s', s' ≠ s → s' ∉ F → ε s' q.2 ∈ degreeGE 0) : φ w = 1 := by
  classical
  let θ (s' : S) (a : A) : LaurentSeries ℂ[X] := expand (ε s') ℂ[X] (Polynomial.X ⊗ₜ[ℂ] a)
  have hθ (s' : S) (a b : A) : θ s' (a - b) = θ s' a - θ s' b := by
    simp only [θ, tmul_sub, map_sub]
  choose n₁ hn₁ using fun s' => D.exists_word_mul_mem_range w (map_sub (ε s'))
  choose n₂ hn₂ using fun s' => D.exists_word_mul_mem_range w (hθ s')
  obtain ⟨m, hm⟩ := ((insert s F).image fun s' => max (n₁ s') (n₂ s')).exists_le
  obtain ⟨σ, hσ⟩ := hε.exists_split F s (max m 0)
  have hmap {R : Type} [CommRing R] [Algebra ℂ R] (g : A → LaurentSeries R) (h : A → A) :
      D.word ((w.map (Prod.map id h)).map (Prod.map id g)) =
        D.word (w.map (Prod.map id fun a => g (h a))) := by
    rw [List.map_map]
    rfl
  have hor {s' : S} (hs' : s' ∈ insert s F) : (∀ a, ε s' (σ a) ∈ degreeGE (max m 0)) ∨
      ∀ a, ε s' (a - σ a) ∈ degreeGE (max m 0) := by
    rcases Finset.mem_insert.1 hs' with rfl | h
    · exact Or.inr fun a => (hσ a).1
    · exact Or.inl fun a => (hσ a).2.1 s' h fun e => hs (e ▸ h)
  have hle {s' : S} {n : ℤ} {a : A} (h : ε s' a ∈ degreeGE n) :
      (n : WithTop ℤ) ≤ (ε s' a).orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun k hk => h k (WithTop.coe_lt_coe.1 hk)
  have hn {s' : S} (hs' : s' ∈ insert s F) : n₁ s' ≤ max m 0 ∧ n₂ s' ≤ max m 0 :=
    max_le_iff.1 ((hm _ (Finset.mem_image_of_mem (fun s' => max (n₁ s') (n₂ s')) hs')).trans
      (le_max_left m 0))
  have h0 {s' : S} {a : A} (h : ε s' a ∈ degreeGE (max m 0)) : ε s' a ∈ degreeGE 0 :=
    degreeGE_anti (le_max_right m 0) h
  have hoff {s' : S} (hs' : s' ∉ insert s F) (a : A) : ε s' (σ a) ∈ degreeGE 0 :=
    (hσ a).2.2 s' (fun e => hs' (e ▸ Finset.mem_insert_self s F))
      fun h => hs' (Finset.mem_insert_of_mem h)
  have hoff' {s' : S} (hs' : s' ∉ insert s F) {q : ι × A} (hq : q ∈ w) : ε s' q.2 ∈ degreeGE 0 :=
    hw' q hq s' (fun e => hs' (e ▸ Finset.mem_insert_self s F))
      fun h => hs' (Finset.mem_insert_of_mem h)
  have hmem {R : Type} [CommRing R] [Algebra ℂ R] {g : A → LaurentSeries R}
      (hg : ∀ q ∈ w, 0 ≤ (g q.2).orderTop) :
      D.word (w.map (Prod.map id g)) ∈ (ArcGroup.toLoopGroup ℂ H R).range :=
    D.word_mem_range fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact hg q' hq'
  have hreg (s' : S) :
      D.word (w.map (Prod.map id fun a => ε s' (σ a))) ∈ (ArcGroup.toLoopGroup ℂ H ℂ).range ∧
      D.word (w.map (Prod.map id fun a => ε s' (a - σ a))) ∈
        (ArcGroup.toLoopGroup ℂ H ℂ).range := by
    by_cases hs' : s' ∈ insert s F
    · have h1 := hn₁ s' σ ((hor hs').imp
        (fun h a => (WithTop.coe_le_coe.2 (hn hs').1).trans (hle (h a)))
        fun h a => (WithTop.coe_le_coe.2 (hn hs').1).trans (hle (h a)))
      have h2 := hw s'
      rw [map_word] at h2
      rw [Subgroup.mul_mem_cancel_left _ h2] at h1
      rcases hor hs' with h | h
      · have h3 := hmem (g := fun a => ε s' (σ a)) fun q _ => hle (h0 (h q.2))
        exact ⟨h3, inv_mem_iff.1 ((Subgroup.mul_mem_cancel_right _ (inv_mem h3)).1 h1)⟩
      · have h3 := hmem (g := fun a => ε s' (a - σ a)) fun q _ => hle (h0 (h q.2))
        exact ⟨inv_mem_iff.1 ((Subgroup.mul_mem_cancel_left _ (inv_mem h3)).1 h1), h3⟩
    · refine ⟨hmem fun q _ => hle (hoff hs' q.2), hmem fun q hq => hle ?_⟩
      rw [map_sub]
      exact sub_mem (hoff' hs' hq) (hoff hs' q.2)
  let w₁ := inverseWord (w.map (Prod.map id σ))
  let w₂ := inverseWord (w.map (Prod.map id fun a => a - σ a))
  have hw₁ : D.IsRegularWord ε w₁ := fun s' => by
    rw [word_inverseWord, map_inv, map_word, hmap]
    exact inv_mem (hreg s').1
  have hw₂ : D.IsRegularWord ε w₂ := fun s' => by
    rw [word_inverseWord, map_inv, map_word, hmap]
    exact inv_mem (hreg s').2
  have hw₂₁ : D.IsRegularWord ε (w₂ ++ w₁) := fun s' => by
    rw [word_append, map_mul]
    exact mul_mem (hw₂ s') (hw₁ s')
  have key : φ (w ++ (w₂ ++ w₁)) = 1 := hφ.eq_one_of_scale fun s' => by
    have hneg (a : A) : θ s' (-a) = -θ s' a := by
      simp only [θ, tmul_neg, map_neg]
    have h1 : pointsMap ℂ H (expand (ε s') ℂ[X]) (D.word ((w ++ (w₂ ++ w₁)).map
        (Prod.map id fun a => (Polynomial.X : ℂ[X]) ⊗ₜ[ℂ] a))) =
          D.word ((w ++ (w₂ ++ w₁)).map (Prod.map id (θ s'))) := by
      rw [map_word, List.map_map]
      rfl
    rw [h1, List.map_append, List.map_append, word_append, word_append, map_inverseWord hneg,
      map_inverseWord hneg, word_inverseWord, word_inverseWord, hmap, hmap]
    by_cases hs' : s' ∈ insert s F
    · exact hn₂ s' σ ((hor hs').imp
        (fun h a => (WithTop.coe_le_coe.2 (hn hs').2).trans (le_orderTop_expand _ _ (h a)))
        fun h a => (WithTop.coe_le_coe.2 (hn hs').2).trans (le_orderTop_expand _ _ (h a)))
    · refine mul_mem (hmem fun q hq => le_orderTop_expand _ _ (hoff' hs' hq))
        (mul_mem (inv_mem (hmem fun q hq => le_orderTop_expand _ _ ?_))
          (inv_mem (hmem fun q hq => le_orderTop_expand _ _ (hoff hs' q.2))))
      rw [map_sub]
      exact sub_mem (hoff' hs' hq) (hoff hs' q.2)
  have h₁' : ∀ q ∈ w₁, ∀ s', s' ≠ s → ε s' q.2 ∈ degreeGE 0 := fun q hq s' hs' => by
    obtain ⟨q₁, hq₁, rfl⟩ := mem_inverseWord.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    rw [map_neg, neg_mem_iff]
    by_cases h : s' ∈ F
    · exact h0 ((hσ q₂.2).2.1 s' h hs')
    · exact (hσ q₂.2).2.2 s' hs' h
  have h₂' : ∀ q ∈ w₂, ∀ s', s' ∉ F → ε s' q.2 ∈ degreeGE 0 := fun q hq s' hs' => by
    obtain ⟨q₁, hq₁, rfl⟩ := mem_inverseWord.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    rw [map_neg, neg_mem_iff]
    by_cases h : s' = s
    · exact h ▸ h0 (hσ q₂.2).1
    · exact (map_sub (ε s') q₂.2 (σ q₂.2)).symm ▸
        sub_mem (hw' q₂ hq₂ s' h hs') ((hσ q₂.2).2.2 s' h hs')
  rwa [hφ.map_append hw hw₂₁, hφ.map_append hw₂ hw₁, h₁ w₁ hw₁ h₁', h₂ w₂ hw₂ h₂', mul_one,
    mul_one] at key

variable {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- **Characters at many points**: a character of the words without pole is trivial if it is trivial
at the words in one root and its opposite whose simple pole at one point cancels. -/
theorem IsWordCharacter.eq_one [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
    [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)] (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) (hκ₀ : κ ≠ 0) (N : D.VacuumModule hκ hκs ℓ) {i : ι}
    (hi : ∀ j, j ≠ D.opp i → -1 ≤ D.P.pairing j i) (hε : IsDenseFamily ε)
    (hφ : D.IsWordCharacter ε φ)
    (h : ∀ s, ∃ p z, IsDualPair ε s p z ∧ ε s p = HahnSeries.single (-1) 1 ∧
      ∀ α β : ℂ, 1 + α * β ≠ 0 → φ (D.poleWord i p z α β) = 1)
    {w : List (ι × A)} (hw : D.IsRegularWord ε w) : φ w = 1 := by
  classical
  have key (F : Finset S) : ∀ w, D.IsRegularWord ε w →
      (∀ q ∈ w, ∀ s ∉ F, ε s q.2 ∈ degreeGE 0) → φ w = 1 := by
    induction F using Finset.induction with
    | empty =>
      intro w hw hw'
      refine hφ.eq_one_of_scale fun s => ?_
      rw [map_word, List.map_map]
      refine D.word_mem_range fun q hq => ?_
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact le_orderTop_expand _ _ (hw' q' hq' s (Finset.notMem_empty s))
    | insert s F hs ih =>
      intro w hw hw'
      refine IsWordCharacter.eq_one_of_insert hε hφ hs (fun w hw hw' => ?_) ih hw
        fun q hq s' h h' => hw' q hq s' (by simp [h, h'])
      obtain ⟨w, rfl⟩ : w ∈ Set.range (List.map (Prod.map id (regularAway ε s).val)) := by
        rw [Set.range_list_map]
        exact fun q hq => ⟨(q.1, ⟨q.2, hw' q hq⟩), rfl⟩
      obtain ⟨p, z, hpz, hp, h1⟩ := h s
      let p' : regularAway ε s := ⟨p, fun s' hs' => (hpz.mem_of_ne s' hs').1⟩
      let z' : regularAway ε s := ⟨z, fun s' hs' => (hpz.mem_of_ne s' hs').2⟩
      refine (hφ.restrict s).eq_one_of_point (p := p') (z := z') hD hℓ hκ₀ N hi
        (fun f n => ?_) hp ?_ h1 fun _ => ?_
      · obtain ⟨a, ha, ha'⟩ := hε.exists_sub_mem {s} (fun _ => f) n
        exact ⟨⟨a, fun s' hs' => ha' s' (by simpa using hs')⟩, ha s (Finset.mem_singleton_self s)⟩
      · have h2 := sub_single_mem_degreeGE hpz.zero_mem
        have h3 := hpz.coeff_mul
        rw [hp, ← add_neg_cancel (1 : ℤ), HahnSeries.coeff_single_mul_add, one_mul] at h3
        rwa [h3] at h2
      · have h2 := hw s
        rwa [← map_word, pointsMap_pointsMap] at h2
  let F := ((List.finite_toSet w).biUnion fun q _ => hε.finite_poles q.2).toFinset
  refine key F w hw fun q hq s hs => ?_
  by_contra h1
  exact hs ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hq h1))

end HopfAlgebra.CellDatum
