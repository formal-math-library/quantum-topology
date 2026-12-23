/-
The matrices of the twist of a letter of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Units

/-!
# The shape of a letter

A step through a letter changes the chords that end on its outer strand, or begin there, by a
multiple of one chord between its two strands.  So does a product of steps, and with the change of
the numbers of the strands at the end of the block its matrices are those of a generator of the
braid group, up to one integer each.

## Main result

* `KnotContact.Thin.shape_blockTwist`
-/

noncomputable section

namespace KnotContact.Thin

open Braid NgDGA Matrix
open scoped DualNumber

variable {n : ℕ}

private theorem one_sub_single_mul {ι S : Type*} [DecidableEq ι] [Fintype ι] [Ring S] {p q : ι}
    (h : p ≠ q) (x y : S) : (1 - single p q x) * (1 - single p q y) = 1 - single p q (x + y) := by
  rw [mul_sub, mul_one, sub_mul, one_mul, single_mul_single_of_ne _ _ _ _ h.symm, sub_zero,
    single_add, sub_sub]

private theorem map_one_sub_single {ι S T : Type*} [DecidableEq ι] [Ring S] [Ring T] (f : S →+* T)
    (p q : ι) (x : S) : (1 - single p q x : Matrix ι ι S).map f = 1 - single p q (f x) := by
  rw [Matrix.map_sub f (map_sub f), Matrix.map_one f (map_zero f) (map_one f), Matrix.map_single]

/-- The twist of a few steps through the letter `g`, in the numbers of the strands before them. -/
private structure IsSteps (g : Fin (n - 1) × Bool) (t : Twist ℤ (Fin n)) : Prop where
  L : ∃ x : ℤ, t.L = 1 - single (outer g) (inner g) (x • FreeAlgebra.ι ℤ (outward g))
  R' : ∃ y : ℤ, t.R' = 1 - single (inner g) (outer g) (y • FreeAlgebra.ι ℤ (inward g))
  φ : ∀ p, p = outward g ∨ p = inward g →
    ∃ s : ℤˣ, t.φ (FreeAlgebra.ι ℤ p) = (s : ℤ) • FreeAlgebra.ι ℤ p
  linear : ∃ s : OffDiag (Fin n) → ℤˣ, ∀ (S : Type) [CommRing S] (c : OffDiag (Fin n) → S)
    (p : OffDiag (Fin n)), FreeAlgebra.lift ℤ (fun p => c p • (ε : S[ε]))
      (t.φ (FreeAlgebra.ι ℤ p)) = ((s p : ℤ) • c p) • (ε : S[ε])

private theorem IsSteps.one (g : Fin (n - 1) × Bool) : IsSteps g (1 : Twist ℤ (Fin n)) where
  L := ⟨0, by simp⟩
  R' := ⟨0, by simp⟩
  φ p _ := ⟨1, by simp⟩
  linear := ⟨1, fun S _ c p => by simp⟩

private theorem IsSteps.mul {g : Fin (n - 1) × Bool} {t t' : Twist ℤ (Fin n)} (h : IsSteps g t)
    (h' : IsSteps g t') : IsSteps g (t * t') where
  L := by
    obtain ⟨x, hx⟩ := h.L
    obtain ⟨x', hx'⟩ := h'.L
    obtain ⟨s, hs⟩ := h.φ _ (.inl rfl)
    refine ⟨x' * s + x, ?_⟩
    rw [Twist.mul_L, hx, hx', ← AlgHom.coe_toRingHom, map_one_sub_single, AlgHom.coe_toRingHom,
      map_smul, hs, one_sub_single_mul (outer_ne_inner g), smul_smul, add_smul]
  R' := by
    obtain ⟨y, hy⟩ := h.R'
    obtain ⟨y', hy'⟩ := h'.R'
    obtain ⟨s, hs⟩ := h.φ _ (.inr rfl)
    refine ⟨y + y' * s, ?_⟩
    rw [Twist.mul_R', hy, hy', ← AlgHom.coe_toRingHom, map_one_sub_single, AlgHom.coe_toRingHom,
      map_smul, hs, one_sub_single_mul (outer_ne_inner g).symm, smul_smul, add_smul]
  φ p hp := by
    obtain ⟨s, hs⟩ := h.φ p hp
    obtain ⟨s', hs'⟩ := h'.φ p hp
    exact ⟨s' * s, by simp [hs', hs, mul_smul]⟩
  linear := by
    obtain ⟨s, hs⟩ := h.linear
    obtain ⟨s', hs'⟩ := h'.linear
    refine ⟨s' * s, fun S _ c p => ?_⟩
    have h1 : (FreeAlgebra.lift ℤ fun p => c p • (ε : S[ε])).comp t.φ =
        FreeAlgebra.lift ℤ fun p => ((s p : ℤ) • c p) • (ε : S[ε]) :=
      FreeAlgebra.hom_ext (funext fun p => by simpa using hs S c p)
    rw [Twist.mul_φ, AlgHom.comp_apply, ← AlgHom.comp_apply, h1, hs' S (fun p => (s p : ℤ) • c p) p]
    simp [mul_smul]

private theorem IsSteps.prod {g : Fin (n - 1) × Bool} {l : List (Twist ℤ (Fin n))}
    (h : ∀ t ∈ l, IsSteps g t) : IsSteps g l.prod := by
  induction l with
  | nil => exact .one g
  | cons t l ih =>
    rw [List.prod_cons]
    exact (h t List.mem_cons_self).mul (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- **The shape of a letter.** The matrices of the twist of a block are those of a generator of the
braid group, up to an integer each, and its linear part is that of the generator, up to signs. -/
theorem shape_blockTwist {D : StepCounts n} {τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)}
    (hτ : ∀ k g, D.IsPassage k g (τ k g))
    (hs : ∀ k g, ∃ s : OffDiag (Fin n) → ℤˣ, ∀ (S : Type) [CommRing S] (c : OffDiag (Fin n) → S)
      (p : OffDiag (Fin n)),
      FreeAlgebra.lift ℤ (fun p => c p • (DualNumber.eps : DualNumber S))
        ((τ k g).φ (FreeAlgebra.ι ℤ p)) = ((s p : ℤ) • c p) • (DualNumber.eps : DualNumber S))
    (ha : ∀ k g p, p = outward g ∨ p = inward g →
      ∃ s : ℤˣ, (τ k g).φ (FreeAlgebra.ι ℤ p) = (s : ℤ) • FreeAlgebra.ι ℤ p)
    (q j : ℕ) (g : Fin (n - 1) × Bool) :
    (∃ x : ℤ, (blockTwist τ q j g).L =
      swapMat (outer g) (inner g) (x • FreeAlgebra.ι ℤ (inward g))) ∧
    (∃ y : ℤ, (blockTwist τ q j g).R' =
      swapMat (outer g) (inner g) (y • FreeAlgebra.ι ℤ (outward g))) ∧
    IsLinearLetter (blockTwist τ q j g).φ g.1 := by
  have key : IsSteps g ((List.range q).map fun i => τ (j * q + i) g).reverse.prod := by
    refine .prod fun t ht => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ht)
    set k := j * q + i
    have h1 : ∀ (a : Bool → Bool → ℤ) (b : Bool → Bool → Bool) (p : OffDiag (Fin n)),
        (∃ s : ℤˣ, (τ k g).φ (FreeAlgebra.ι ℤ p) = (s : ℤ) • FreeAlgebra.ι ℤ p) → ∃ x : ℤ,
          (∑ u, ∑ v, a u v • if b u v then FreeAlgebra.ι ℤ p else (τ k g).φ (FreeAlgebra.ι ℤ p)) =
            x • FreeAlgebra.ι ℤ p := by
      rintro a b p ⟨s, hs⟩
      refine ⟨∑ u, ∑ v, a u v * if b u v then 1 else (s : ℤ), ?_⟩
      simp_rw [Finset.sum_smul, mul_smul, ite_smul, one_smul, hs]
    obtain ⟨x, hx⟩ := h1 (D.finish k g (outer g)) (fun u _ => u) _ (ha k g _ (.inl rfl))
    obtain ⟨y, hy⟩ := h1 (D.start k g (outer g)) (fun _ v => v) _ (ha k g _ (.inr rfl))
    exact ⟨⟨x, by rw [(hτ k g).L (outer g), hx]⟩, ⟨y, by rw [(hτ k g).R' (outer g), hy]⟩, ha k g,
      hs k g⟩
  have hπ : BraidGroup.adjSwap n g.1 = Equiv.swap (outer g) (inner g) := by
    rcases g with ⟨k, _ | _⟩
    exacts [Equiv.swap_comm _ _, rfl]
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, -, s, hs⟩ := key
  have h1 : pairMap (BraidGroup.adjSwap n g.1) (outward g) = inward g := by
    simp [hπ, pairMap, outward, inward]
  have h2 : pairMap (BraidGroup.adjSwap n g.1) (inward g) = outward g := by
    simp [hπ, pairMap, outward, inward]
  have hφ : ∀ p, (permTwist ℤ (BraidGroup.adjSwap n g.1)).φ (FreeAlgebra.ι ℤ p) =
      FreeAlgebra.ι ℤ (pairMap (BraidGroup.adjSwap n g.1) p) := fun p =>
    FreeAlgebra.lift_ι_apply _ _
  refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩, s, fun S _ c p => ?_⟩
  · ext i j
    rw [blockTwist, Twist.mul_L, hx, ← AlgHom.coe_toRingHom, map_one_sub_single,
      AlgHom.coe_toRingHom, map_smul, hφ, h1, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    by_cases hi : i = outer g
    · subst hi
      rw [single_mul_apply_same]
      simp [permTwist, swapMat, hπ, eq_comm]
    · rw [single_mul_apply_of_ne _ _ _ _ _ hi]
      simp [permTwist, swapMat, hπ, hi, eq_comm]
  · ext i j
    rw [blockTwist, Twist.mul_R', hy, ← AlgHom.coe_toRingHom, map_one_sub_single,
      AlgHom.coe_toRingHom, map_smul, hφ, h2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    have h3 : j = Equiv.swap (outer g) (inner g) i ↔ i = Equiv.swap (outer g) (inner g) j := by
      rw [eq_comm, Equiv.swap_apply_eq_iff]
    by_cases hj : j = outer g
    · subst hj
      rw [mul_single_apply_same]
      simp [permTwist, swapMat, hπ, h3]
    · rw [mul_single_apply_of_ne _ _ _ _ _ hj]
      simp [permTwist, swapMat, hπ, hj, h3]
  · have h3 : (FreeAlgebra.lift ℤ fun p : OffDiag (Fin n) => c p.1.1 p.1.2 • (ε : S[ε])).comp
        (permTwist ℤ (BraidGroup.adjSwap n g.1)).φ = FreeAlgebra.lift ℤ fun p =>
          c (BraidGroup.adjSwap n g.1 p.1.1) (BraidGroup.adjSwap n g.1 p.1.2) • ε :=
      FreeAlgebra.hom_ext (funext fun p => by simp [hφ, pairMap])
    rw [blockTwist, Twist.mul_φ, AlgHom.comp_apply, ← AlgHom.comp_apply, h3]
    exact hs S (fun p => c (BraidGroup.adjSwap n g.1 p.1.1) (BraidGroup.adjSwap n g.1 p.1.2)) p

end KnotContact.Thin
