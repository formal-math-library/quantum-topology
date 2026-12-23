/-
The numbers of solutions on a composite over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Comparison
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CompositeMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.StretchedComposite
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.UnionSigns

/-!
# Composites over orbifolds

A composite has metrics with longer and longer necks.  On them the solutions are pairs of solutions
on the parts, and coherent signs multiply.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsComposite.exists_isCount_of_isDegree`: **the numbers of
  solutions** with their signs.
* `FurtherProofs.Orbifold.Bordism.IsComposite.exists_isCount`: signs which depend on the degrees
  at the ends of the composite.
-/

open Function Set
open scoped Manifold

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [Fintype η]
  [IsEmpty η'] [DecidableEq η] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {left right c c'}
  {r : ι₁ ⊕ ι₂ → ℕ} {r' : κ₁ ⊕ κ₂ → ℕ} {r₁ : ι₁ ⊕ η' → ℕ} {r₁' : κ₁ ⊕ η → ℕ} {r₂ : ι₂ ⊕ η → ℕ}
  {r₂' : κ₂ ⊕ η' → ℕ} [Nonempty L.Space] [Nonempty R.Space]

/-- **The numbers of solutions on a composite** are sums of products of those on its parts, with the
signs of the function `q` of the degrees and a common factor.  For one neck the factor is a sign. -/
theorem IsComposite.exists_isCount_of_isDegree [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁]
    [DecidableEq κ₂] (h : X.IsComposite L R left right c c') (hr : Injective r) (hr' : Injective r')
    {q : ZMod 2 → ZMod 2 → (ι₁ ⊕ κ₁ → ZMod 2) → (ι₂ ⊕ κ₂ → ZMod 2) → ZMod 2 → ZMod 2}
    (hq : ∀ c₁ c₂, IsDegree N₁ N₂ N₁' N₂' K r r' r₁ r₁' r₂ r₂' c₁ c₂ (q c₁ c₂))
    {a : Entries (Sum.elim N₁ K') (Sum.elim N₁' K)} {b : Entries (Sum.elim N₂ K) (Sum.elim N₂' K')}
    (ha : IsCount L r₁ r₁' a) (hb : IsCount R r₂ r₂' b) :
    ∃ (n : ℕ) (e : ℤˣ) (c₁ c₂ : ZMod 2), n ≠ 0 ∧ (∀ [Unique η], n = 1) ∧
      (∀ (x : ∀ i, (N₁ i).Generator) (y : ∀ k, (N₁' k).Generator) (s : ∀ j, (K j).Generator),
        a (Sum.rec x isEmptyElim) (Sum.rec y s) ≠ 0 →
          ∑ j, degrees s j = c₁ + ∑ i, degrees x i + ∑ k, degrees y k) ∧
      (∀ (x : ∀ i, (N₂ i).Generator) (y : ∀ k, (N₂' k).Generator) (s : ∀ j, (K j).Generator),
        b (Sum.rec x s) (Sum.rec y isEmptyElim) ≠ 0 →
          ∑ j, degrees s j = c₂ + ∑ i, degrees x i + ∑ k, degrees y k) ∧
      IsCount X r r' fun x y => n * e * ∑ s : ∀ j, (K j).Generator,
        (-1) ^ (q c₁ c₂ (Sum.elim (fun i => degrees x (.inl i)) fun k => degrees y (.inl k))
          (Sum.elim (fun i => degrees x (.inr i)) fun k => degrees y (.inr k))
            (∑ j, degrees s j)).val *
        (a (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) *
          b (Sum.rec (fun i => x (.inr i)) s) (Sum.rec (fun k => y (.inr k)) isEmptyElim)) := by
  have hK (k : η) : ConnectedSpace (SliceType.datum (K k)).Slice := (K k).connectedSpace
  obtain ⟨hr₁, hr₁', m₁, P', o', h1', ⟨R', hR', hs'⟩, hP', ho', rfl⟩ := ha
  obtain ⟨hr₂, hr₂', m₂, P'', o'', h1'', ⟨R'', hR'', hs''⟩, hP'', ho'', rfl⟩ := hb
  obtain ⟨t, ht, s, s', ρ, m, Y, Q, hst, hQ, -⟩ := h.exists_isStretching hP'.isCylindrical
    hP''.isCylindrical h1' h1'' hR' hR'' hs' hs''
  choose o ho using fun n => exists_isCoherent (W := (m n).ends) hr hr'
    ((m n).isReindexed_ends.isCylindrical ((hQ n).2.1.of_late ht))
  obtain ⟨χ, c₁, c₂, hc₁, hc₂, hχ⟩ := exists_isGlued hst (fun n => (hQ n).2.1) ho' ho'' ho hq
  obtain ⟨n, e, hn, hn1, hX⟩ := exists_isCount_of_isStretching hst hP' hP'' ho' ho'' ho
    (χ := fun n => χ n) (τ := fun p p' t => (-1) ^ (q c₁ c₂ p p' t).val) hχ hr hr'
    (fun n => (χ n).isUnit) (fun n => (hQ n).2.1) (fun n => (hQ n).2.2) fun n => (hQ n).1
  have h0 {c t x y : ZMod 2} (h : c + t + (x + y) = 0) : t = c + x + y := by
    linear_combination h - CharTwo.add_self_eq_zero (c + x + y)
  refine ⟨n, e, c₁, c₂, hn, hn1, fun x y s h => ?_, fun x y s h => ?_, hX⟩
  · rw [← m₁.number_leftSigns ht] at h
    have h1 := hc₁.eq_of_number_ne_zero (fun z hz => hz.1) h
    rw [Module.finrank_zero_of_subsingleton, add_zero, Nat.cast_zero, Fintype.sum_sum_type] at h1
    exact h0 h1
  · rw [← m₂.number_rightSigns ht] at h
    have h1 := hc₂.eq_of_number_ne_zero (fun z hz => hz.1) h
    rw [Module.finrank_zero_of_subsingleton, add_zero, Nat.cast_zero, Fintype.sum_sum_type] at h1
    exact h0 h1

/-- **The numbers of solutions on a composite** are sums of products of those on its parts, up to
signs and a common factor.  For one neck the factor is one. -/
theorem IsComposite.exists_isCount (h : X.IsComposite L R left right c c') (hr : Injective r)
    (hr' : Injective r') (hk : ∀ k j, r₁' (.inl k) < r₁' (.inr j))
    (hi : ∀ i j, r₂ (.inl i) < r₂ (.inr j))
    (hj : ∀ j j', r₁' (.inr j) < r₁' (.inr j') → r₂ (.inr j) < r₂ (.inr j'))
    {a : Entries (Sum.elim N₁ K') (Sum.elim N₁' K)} {b : Entries (Sum.elim N₂ K) (Sum.elim N₂' K')}
    (ha : IsCount L r₁ r₁' a) (hb : IsCount R r₂ r₂' b) :
    ∃ (n : ℕ) (σ : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → ℤˣ),
      n ≠ 0 ∧ (∀ [Unique η], n = 1) ∧ IsCount X r r' fun x y =>
        n * (σ (degrees x) (degrees y) : ℤ) * ∑ s : ∀ j, (K j).Generator,
          a (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) *
            b (Sum.rec (fun i => x (.inr i)) s) (Sum.rec (fun k => y (.inr k)) isEmptyElim) := by
  classical
  choose q hq using exists_isDegree (N₁ := N₁) (N₂ := N₂) (N₁' := N₁') (N₂' := N₂') (K := K) hr hr'
    ha.1 ha.2.1 hb.1 hb.2.1 hk hi hj
  obtain ⟨n, e, c₁, c₂, hn, hn1, hd, -, h1⟩ := h.exists_isCount_of_isDegree hr hr' hq ha hb
  refine ⟨n, fun p p' => e * (-1) ^ (q c₁ c₂ (Sum.elim (fun i => p (.inl i)) fun k => p' (.inl k))
    (Sum.elim (fun i => p (.inr i)) fun k => p' (.inr k))
      (c₁ + ∑ i, p (.inl i) + ∑ k, p' (.inl k))).val, hn, hn1, ?_⟩
  convert h1 using 3 with x y
  rw [Units.val_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h2 : a (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) = 0
  · rw [h2]
    simp
  · have h3 : ∑ j, degrees s j = c₁ + ∑ i, degrees x (.inl i) + ∑ k, degrees y (.inl k) :=
      hd _ _ _ h2
    rw [h3]
    push_cast
    ring

end FurtherProofs.Orbifold.Bordism
