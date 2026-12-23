/-
The numbers of solutions on a composite.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.CompositeMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.StretchedComposite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.UnionSigns

/-!
# Composites

A composite has metrics with longer and longer necks.  On them the solutions are pairs of solutions
on the parts, and coherent signs multiply.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsComposite.exists_isCount`: **the numbers of solutions**.
* `FurtherProofs.InstantonKnot.Bordism.IsComposite.exists_isMatrix`: **the matrix**.
-/

open Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Fintype η]
  [IsEmpty η'] [DecidableEq η] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {left right c c'}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι₁ ⊕ ι₂ → ℕ} {r' : κ₁ ⊕ κ₂ → ℕ} {r₁ : ι₁ ⊕ η' → ℕ}
  {r₁' : κ₁ ⊕ η → ℕ} {r₂ : ι₂ ⊕ η → ℕ} {r₂' : κ₂ ⊕ η' → ℕ}

/-- **The numbers of solutions on a composite** are products of those on its parts, up to signs and
a common factor.  For one neck the factor is one. -/
theorem IsComposite.exists_isCount [Nonempty L.Space] [Nonempty R.Space]
    (h : X.IsComposite L R left right c c') (hr : Injective r) (hr' : Injective r')
    (hσ : ∀ (m : X.Model) (Q : Perturbation m.bundle), Nonempty (SignSystem m.ends Q o₀ r r'))
    (hk : ∀ k j, r₁' (.inl k) < r₁' (.inr j)) (hi : ∀ i j, r₂ (.inl i) < r₂ (.inr j))
    (hj : ∀ j j', r₁' (.inr j) < r₁' (.inr j') → r₂ (.inr j) < r₂ (.inr j'))
    {a : Entries (Sum.elim N₁ K') (Sum.elim N₁' K)} {b : Entries (Sum.elim N₂ K) (Sum.elim N₂' K')}
    (ha : IsCount o₀ L r₁ r₁' a) (hb : IsCount o₀ R r₂ r₂' b) :
    ∃ (n : ℕ) (σ : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → ℤˣ),
      n ≠ 0 ∧ (∀ [Unique η], n = 1) ∧ IsCount o₀ X r r' fun x y =>
        n * (σ (degrees x) (degrees y) : ℤ) * ∑ s : ∀ j, (K j).Generator,
          a (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) *
            b (Sum.rec (fun i => x (.inr i)) s) (Sum.rec (fun k => y (.inr k)) isEmptyElim) := by
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite κ₁
  have := Fintype.ofFinite η'
  obtain ⟨d, hd⟩ := IsMatrix.exists_degree ⟨1, one_ne_zero, a, ha, (one_smul ℂ a).symm⟩
  obtain ⟨hr₁, hr₁', m₁, P', o', h1', ⟨R', hR', hs'⟩, hP', ho', rfl⟩ := ha
  obtain ⟨hr₂, hr₂', m₂, P'', o'', h1'', ⟨R'', hR'', hs''⟩, hP'', ho'', rfl⟩ := hb
  obtain ⟨t, ht, s, s', ρ, m, Y, Q, hst, hQ⟩ := h.exists_isStretching hP'.isCylindrical
    hP''.isCylindrical h1' h1'' hR' hR'' hs' hs''
  choose o ho using fun n => (m n).exists_isCoherent (hσ (m n))
    ((m n).isReindexed_ends.isCylindrical ((hQ n).2.1.of_late ht))
  obtain ⟨χ, τ, hχ⟩ := exists_isGlued hst (fun n => (hQ n).2.1) ho' ho'' ho hr hr' hr₁ hr₁' hr₂ hr₂'
    hk hi hj
  refine exists_isCount_of_isStretching hst hP' hP'' ho' ho'' ho (χ := fun n => χ n)
    (τ := fun p q t => τ p q t) hχ hr hr' (fun n => (χ n).isUnit) (fun p q t => (τ p q t).isUnit)
    (fun n => (hQ n).2.1) (fun n => (hQ n).2.2) (fun n => (hQ n).1) rfl rfl
      (t := fun p q => ∑ i, p i + d + ∑ k, q k) fun x y s h => ?_
  have h1 := hd _ _ h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_empty fun i : η' => _, add_zero] at h1
  have h2 : ∑ k, degrees y k + ∑ j, degrees s j = ∑ i, degrees x i + d := h1
  rw [← h2, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- **The matrix of a composite** is the product of those of its parts, up to signs. -/
theorem IsComposite.exists_isMatrix [Nonempty L.Space] [Nonempty R.Space]
    (h : X.IsComposite L R left right c c') (hr : Injective r) (hr' : Injective r')
    (hσ : ∀ (m : X.Model) (Q : Perturbation m.bundle), Nonempty (SignSystem m.ends Q o₀ r r'))
    (hk : ∀ k j, r₁' (.inl k) < r₁' (.inr j)) (hi : ∀ i j, r₂ (.inl i) < r₂ (.inr j))
    (hj : ∀ j j', r₁' (.inr j) < r₁' (.inr j') → r₂ (.inr j) < r₂ (.inr j'))
    {a : Entries (Sum.elim N₁ K') (Sum.elim N₁' K)} {b : Entries (Sum.elim N₂ K) (Sum.elim N₂' K')}
    (ha : IsMatrix o₀ L r₁ r₁' a) (hb : IsMatrix o₀ R r₂ r₂' b) :
    ∃ σ : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧
      IsMatrix o₀ X r r' fun x y => σ (degrees x) (degrees y) * ∑ s : ∀ j, (K j).Generator,
        a (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) *
          b (Sum.rec (fun i => x (.inr i)) s) (Sum.rec (fun k => y (.inr k)) isEmptyElim) := by
  obtain ⟨α, hα, a, ha, rfl⟩ := ha
  obtain ⟨β, hβ, b, hb, rfl⟩ := hb
  obtain ⟨n, σ, hn, -, h1⟩ := h.exists_isCount hr hr' hσ hk hi hj ha hb
  refine ⟨fun p q => n * (σ p q : ℤ), fun p q => mul_ne_zero (Nat.cast_ne_zero.2 hn) (by simp),
    α * β, mul_ne_zero hα hβ, _, h1, funext₂ fun x y => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm α, ← Finset.mul_sum]
  exact mul_left_comm _ _ _

end FurtherProofs.InstantonKnot.Bordism
