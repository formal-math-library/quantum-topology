/-
Flat links at several levels are products in the skein algebra.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.FlatBands
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.CurveLink

/-!
# Flat links at several levels

In a thickened surface a framed link made of flat bands, each at one of finitely many levels, is
the product in the skein algebra of its parts at the single levels, from the top to the bottom.

## Main results

* `FurtherTheorems.GraphLikeBasis.mk_eq_prod_of_levels`: the product formula, when the parts above
  the lowest level have classes in a commutative ring.
-/

open scoped Manifold ContDiff
open Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {A : ℂˣ}

/-- The bands with a property can be listed. -/
theorem exists_list_fin {n : ℕ} (P : Fin n → Prop) :
    ∃ (k : ℕ) (e : Fin k → Fin n), Injective e ∧ ∀ i, P i ↔ ∃ a, e a = i := by
  classical
  refine ⟨Fintype.card {i // P i}, fun a => (Fintype.equivFin {i // P i}).symm a, fun a b h =>
    (Fintype.equivFin _).symm.injective (Subtype.ext h), fun i =>
    ⟨fun h => ⟨Fintype.equivFin _ ⟨i, h⟩, by simp⟩, ?_⟩⟩
  rintro ⟨a, rfl⟩
  exact ((Fintype.equivFin {i // P i}).symm a).2

/-- A flat link at one level has the class of the bands standing over its middle lines. -/
theorem mk_eq_of_level {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    (hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) {h : ℝ}
    (hh : ∀ i r t, |t| ≤ 1 → (c i (r, t)).2 = h) {C : Set F}
    (hC : {x | ∃ i r, (c i (r, 0)).1 = x} = C)
    {L V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = bandSet c)
    (hV : (V : Set (F × ℝ)) = C ×ˢ Icc (-1) 1) :
    SkeinModule.mk (thickenedOrientation o) ℂ A L =
      SkeinModule.mk (thickenedOrientation o) ℂ A V := by
  obtain ⟨V', hV', hiso⟩ := FurtherTheory.exists_isotopic_upright L hc hL hh
  rw [show V = V' from SetLike.coe_injective (by rw [hV, hV', hC])]
  exact SkeinModule.mk_eq_of_isotopic _ _ _ hiso

/-- Over the middle lines at one level of a flat link there is a framed link. -/
theorem exists_framedLink_of_level {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    (hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) {h : Fin n → ℝ}
    (hh : ∀ i r t, |t| ≤ 1 → (c i (r, t)).2 = h i) (y : ℝ) :
    ∃ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (V : Set (F × ℝ)) = {x | ∃ i r, h i = y ∧ (c i (r, 0)).1 = x} ×ˢ Icc (-1) 1 := by
  obtain ⟨k, e, he, hm⟩ := exists_list_fin fun i => h i = y
  obtain ⟨V, hV, -⟩ := FurtherTheory.exists_isotopic_upright
    ⟨bandSet fun j => c (e j), k, _, hc.reindex he, rfl⟩ (hc.reindex he) rfl
    fun j r t ht => (hh _ r t ht).trans ((hm _).2 ⟨j, rfl⟩)
  refine ⟨V, hV.trans (congrArg (· ×ˢ Icc (-1 : ℝ) 1) (Set.ext fun x => ⟨?_, ?_⟩))⟩
  · rintro ⟨j, r, rfl⟩
    exact ⟨e j, r, (hm _).2 ⟨j, rfl⟩, rfl⟩
  · rintro ⟨i, r, hi, rfl⟩
    obtain ⟨j, rfl⟩ := (hm i).1 hi
    exact ⟨j, r, rfl⟩

/-- **A flat link at several levels is a product.** -/
theorem mk_eq_prod_of_levels {ι R : Type*} [CommRing R] (φ : R →+* SkeinAlgebra o ℂ A) {z : ι → R}
    (s : Finset ι) {l : ι → ℝ} (hl : InjOn l s) (hpos : ∀ q ∈ s, 0 < l q) {Z : ι → Set F}
    {W : ι → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hW : ∀ q ∈ s, (W q : Set (F × ℝ)) = Z q ×ˢ Icc (-1) 1)
    (hz : ∀ q ∈ s, φ (z q) = SkeinModule.mk (thickenedOrientation o) ℂ A (W q)) {C : Set F}
    {V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hV : (V : Set (F × ℝ)) = C ×ˢ Icc (-1) 1)
    {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} (hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c)
    {h : Fin n → ℝ} (hh : ∀ i r t, |t| ≤ 1 → (c i (r, t)).2 = h i)
    (hs : ∀ i, h i = 0 ∨ ∃ q ∈ s, h i = l q)
    (hC : {x | ∃ i r, h i = 0 ∧ (c i (r, 0)).1 = x} = C)
    (hZ : ∀ q ∈ s, {x | ∃ i r, h i = l q ∧ (c i (r, 0)).1 = x} = Z q)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = bandSet c) :
    SkeinModule.mk (thickenedOrientation o) ℂ A L =
      φ (∏ q ∈ s, z q) * (SkeinModule.mk (thickenedOrientation o) ℂ A V : SkeinAlgebra o ℂ A) := by
  classical
  induction s using Finset.induction_on_max_value l generalizing n L with
  | empty =>
    rw [Finset.prod_empty, map_one, one_mul]
    have h0 : ∀ i, h i = 0 := fun i => (hs i).resolve_right (by simp)
    exact mk_eq_of_level hc (fun i r t ht => (hh i r t ht).trans (h0 i)) (by simpa [h0] using hC)
      hL hV
  | insert a s ha hmax ih =>
    have hlt : ∀ q ∈ s, l q < l a := fun q hq => lt_of_le_of_ne (hmax q hq) fun he =>
      ha (hl (Finset.mem_insert_of_mem hq) (Finset.mem_insert_self a s) he ▸ hq)
    obtain ⟨k₁, e₁, he₁, hm₁⟩ := exists_list_fin fun i => h i = l a
    obtain ⟨k₂, e₂, he₂, hm₂⟩ := exists_list_fin fun i => h i ≠ l a
    have h₁ : ∀ j, h (e₁ j) = l a := fun j => (hm₁ _).2 ⟨j, rfl⟩
    have h₂ : ∀ j, h (e₂ j) ≠ l a := fun j => (hm₂ _).2 ⟨j, rfl⟩
    let L₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
      ⟨bandSet fun j => c (e₁ j), k₁, _, hc.reindex he₁, rfl⟩
    let L₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
      ⟨bandSet fun j => c (e₂ j), k₂, _, hc.reindex he₂, rfl⟩
    have hlow : ∀ j, h (e₂ j) = 0 ∨ ∃ q ∈ s, h (e₂ j) = l q := fun j => (hs _).imp_right
      fun ⟨q, hq, he⟩ => ⟨q, (Finset.mem_insert.1 hq).resolve_left fun hqa => h₂ j (hqa ▸ he), he⟩
    have e1 : SkeinModule.mk (thickenedOrientation o) ℂ A L₁ = φ (z a) :=
      (mk_eq_of_level (hc.reindex he₁) (fun j r t ht => (hh _ r t ht).trans (h₁ j))
        (C := Z a) (by
          rw [← hZ a (Finset.mem_insert_self a s)]
          ext x
          constructor
          · rintro ⟨j, r, rfl⟩
            exact ⟨e₁ j, r, h₁ j, rfl⟩
          · rintro ⟨i, r, hi, rfl⟩
            obtain ⟨j, rfl⟩ := (hm₁ i).1 hi
            exact ⟨j, r, rfl⟩) rfl (hW a (Finset.mem_insert_self a s))).trans
        (hz a (Finset.mem_insert_self a s)).symm
    have e2 := ih (hl.mono (Finset.coe_subset.2 (Finset.subset_insert a s)))
      (fun q hq => hpos q (Finset.mem_insert_of_mem hq))
      (fun q hq => hW q (Finset.mem_insert_of_mem hq))
      (fun q hq => hz q (Finset.mem_insert_of_mem hq)) (hc.reindex he₂)
      (fun j r t ht => hh (e₂ j) r t ht) hlow (by
        rw [← hC]
        ext x
        constructor
        · rintro ⟨j, r, hj, rfl⟩
          exact ⟨e₂ j, r, hj, rfl⟩
        · rintro ⟨i, r, hi, rfl⟩
          obtain ⟨j, rfl⟩ := (hm₂ i).1 (hi.trans_ne (hpos a (Finset.mem_insert_self a s)).ne)
          exact ⟨j, r, hi, rfl⟩)
      (fun q hq => by
        rw [← hZ q (Finset.mem_insert_of_mem hq)]
        ext x
        constructor
        · rintro ⟨j, r, hj, rfl⟩
          exact ⟨e₂ j, r, hj, rfl⟩
        · rintro ⟨i, r, hi, rfl⟩
          obtain ⟨j, rfl⟩ := (hm₂ i).1 (hi.trans_ne (hlt q hq).ne)
          exact ⟨j, r, hi, rfl⟩) (L := L₂) rfl
    rw [Finset.prod_insert ha, map_mul, mul_assoc, ← e2, ← e1]
    refine (SkeinAlgebra.mk_mul_mk_of_above o ℂ A ?_ ?_).symm
    · rintro _ ⟨j, r, t, ht, rfl⟩ _ ⟨j', r', t', ht', rfl⟩ -
      rw [hh _ _ _ ht, hh _ _ _ ht', h₁]
      rcases hlow j' with h0 | ⟨q, hq, he⟩
      · rw [h0]
        exact hpos a (Finset.mem_insert_self a s)
      · rw [he]
        exact hlt q hq
    · rw [hL]
      ext x
      constructor
      · rintro ⟨i, r, t, ht, rfl⟩
        by_cases hi : h i = l a
        · obtain ⟨j, rfl⟩ := (hm₁ i).1 hi
          exact Or.inl ⟨j, r, t, ht, rfl⟩
        · obtain ⟨j, rfl⟩ := (hm₂ i).1 hi
          exact Or.inr ⟨j, r, t, ht, rfl⟩
      · rintro (⟨j, r, t, ht, rfl⟩ | ⟨j, r, t, ht, rfl⟩)
        · exact ⟨e₁ j, r, t, ht, rfl⟩
        · exact ⟨e₂ j, r, t, ht, rfl⟩

end FurtherTheorems.GraphLikeBasis
