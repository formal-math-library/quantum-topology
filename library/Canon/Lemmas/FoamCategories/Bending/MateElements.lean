/-
The crossing element under a cap and the crossing above a cap.
-/
import Canon.Lemmas.FoamCategories.Bending.BlockValues
import Canon.Lemmas.FoamCategories.Bending.SquareElements

/-!
# The crossing element and its mate

In the word `c c d^(b+1) c^a` two strands of the colour `c` lie over a bent square. Carrying the
lower one across the square and then capping the upper one gives the same element as crossing the
two, capping, and straightening a cup with a cap.

* `FoamCat.Strands.wordDemazure_merge_two`: the two chains end with the divided difference of
  the first two strands.
* `FoamCat.Strands.mate_crossElt`: the equation of elements.
-/

universe u v w

open MvPolynomial KLRAlgebra

noncomputable section

namespace FoamCat.Strands

section Chains

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k] {v : ℕ → σ} {N : ℕ}
  (hv : Set.InjOn v (Set.Iio N))

include hv

/-- Merging the second strand and then the first starts with crossing them. -/
theorem wordDemazure_merge_two {a : ℕ} (hN : a + 1 < N) (f : MvPolynomial σ k) :
    wordDemazure v (rightWord 0 (a + 1)) (wordDemazure v (rightWord 1 a) f) =
      wordDemazure v (rightWord 0 a)
        (wordDemazure v (rightWord 1 a) (Soergel.demazure (v 0) (v 1) f)) := by
  have e : ∀ r, (rightWord 0 r).map (· + 1) = rightWord 1 r := fun r => by
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [rightWord, List.map_cons, ih, List.cons.injEq, and_true]
      omega
  have h := wordDemazure_right_map (k := k) hv (p := 0) (r := a + 1) (by omega) (rightWord 0 a)
    (fun i hi => by have := mem_rightWord hi; omega) f
  rw [e] at h
  rw [h, rightWord_concat, wordDemazure_append]
  rfl

/-- The values of the two sides of the mate. -/
theorem mate_values {a b : ℕ} (hN : a + 1 < N) (y : ℕ → σ)
    (hy : ∀ i < a + 2, ∀ j < b + 1, y j ≠ v i) (f : MvPolynomial σ k) :
    chain v (a + 1) ((∏ j ∈ Finset.range b, (X (y j) - X (v 0))) *
        chain (fun i => v (1 + i)) a ((∏ j ∈ Finset.range b, (X (y j) - X (v 1))) * f)) =
      chain v (a + 1) ((∏ j ∈ Finset.range b, (X (y j) - X (v 0))) *
        chain (fun i => v (1 + i)) a ((∏ j ∈ Finset.range (b + 1), (X (y j) - X (v 1))) *
          Soergel.demazure (v 0) (v 1) f)) := by
  set P : MvPolynomial σ k := ∏ j ∈ Finset.range b, (X (y j) - X (v 0)) with hP
  set Q : MvPolynomial σ k := ∏ j ∈ Finset.range b, (X (y j) - X (v 1)) with hQ
  have hne : v 0 ≠ v 1 := ne_succ hv (by omega)
  have hfix : ∀ i < a + 1, ∀ j < b + 1, Equiv.swap (v i) (v (i + 1)) (y j) = y j :=
    fun i hi j hj => Equiv.swap_apply_of_ne_of_ne (hy i (by omega) j hj) (hy _ (by omega) j hj)
  have hfixP : ∀ i ∈ rightWord 1 a, rename (Equiv.swap (v i) (v (i + 1))) P = P := fun i hi => by
    have := mem_rightWord hi
    rw [hP, map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [map_sub, rename_swap_X hv (by omega) (by omega) (by omega) (by omega) (by omega),
      rename_X, hfix i (by omega) j (by have := Finset.mem_range.1 hj; omega)]
  have hPQ : rename (Equiv.swap (v 0) (v 1)) (P * Q) = P * Q := by
    rw [map_mul, hP, hQ, map_prod, map_prod,
      mul_comm (∏ j ∈ Finset.range b, (X (y j) - X (v 0)))]
    congr 1 <;> refine Finset.prod_congr rfl fun j hj => ?_ <;>
      simp [hfix 0 (by omega) j (by have := Finset.mem_range.1 hj; omega)]
  have hlast : Soergel.demazure (v 0) (v 1) (X (y b) - X (v 1) : MvPolynomial σ k) = 1 := by
    refine Soergel.demazure_eq_of_mul_eq hne ?_
    simp [hfix 0 (by omega) b (by omega)]
  have hchain : ∀ g : MvPolynomial σ k, chain v (a + 1) (P * chain (fun i => v (1 + i)) a g) =
      wordDemazure v (rightWord 0 a)
        (wordDemazure v (rightWord 1 a) (Soergel.demazure (v 0) (v 1) (P * g))) := fun g => by
    have hne' : ∀ i ∈ rightWord 1 a, v i ≠ v (i + 1) := fun i hi =>
      ne_succ hv (by have := mem_rightWord hi; omega)
    have e₁ := wordDemazure_rightWord (v := v) (k := k) 1 a g
    have e₀ := wordDemazure_rightWord (v := v) (k := k) 0 (a + 1)
      (wordDemazure v (rightWord 1 a) (P * g))
    simp only [Nat.zero_add] at e₀
    rw [← wordDemazure_merge_two hv hN, e₀, wordDemazure_invariant_mul hne' hfixP g, e₁]
  rw [hchain, hchain, Finset.prod_range_succ, ← hQ,
    show P * (Q * (X (y b) - X (v 1)) * Soergel.demazure (v 0) (v 1) f) =
      P * Q * (Soergel.demazure (v 0) (v 1) f * (X (y b) - X (v 1))) by ring,
    ← mul_assoc P Q f, Soergel.demazure_invariant_mul hne hPQ,
    Soergel.demazure_invariant_mul hne hPQ,
    Soergel.demazure_invariant_mul hne (Soergel.rename_swap_demazure hne f), hlast, mul_one]

end Chains

variable {I : Type u} {k : Type v} [CommRing k] [IsDomain k] {Γ : Quiver.{w} I} {ν : Multiset I}
  {Λ : Type*} [DecidableEq Λ] {col : Λ → I}

/-- **The crossing element under a cap is the crossing above a cap, straightened.** -/
theorem mate_crossElt (c d : I) (hcd : c ≠ d) (hone : Nat.card (Γ.Hom c d) = 1)
    (hnone : Nat.card (Γ.Hom d c) = 0) {a b : ℕ} (hN : Multiset.card ν = a + b + 3)
    {e : Naming ν col} {v : ℕ → Λ} (hev : ∀ p : Fin (Multiset.card ν), e.name p = v p)
    (hc : ∀ p < a + b + 3, (p < 2 ∨ b + 3 ≤ p) → col (v p) = c)
    (hd : ∀ p, 2 ≤ p → p < b + 3 → col (v p) = d) :
    tauWord (orientedDatum (k := k) Γ) (rightWord b (a + 1)) * tauWord _ (rightWord 0 b) *
        (tauWord _ (rightWord (1 + b) a) * tauWord _ (rightWord (1 + b + 1) a) *
          tauWord _ (rightWord 1 b)) * idem (orientedDatum Γ) e.seq =
      tauWord (orientedDatum (k := k) Γ) (rightWord b (a + 1)) * tauWord _ (rightWord 0 b) *
        tauWord _ (rightWord (1 + b) (a + 1)) *
        (tauWord _ (rightWord (1 + b + 1) a) * tauWord _ (rightWord 1 (b + 1))) *
        tau (orientedDatum Γ) ν 0 * idem (orientedDatum Γ) e.seq := by
  classical
  have hinj : ∀ {i j}, i < a + b + 3 → j < a + b + 3 → v i = v j → i = j := fun {i j} hi hj h => by
    have := e.name_injective (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) (by rw [hev, hev]; exact h)
    simpa using congrArg Fin.val this
  -- the strands of colour `c`, and those of colour `d`
  let w : ℕ → Λ := fun i => if i = 0 then v 0 else if i = 1 then v 1 else v (b + 1 + i)
  have hw : Set.InjOn w (Set.Iio (a + 2)) := fun i hi j hj h => by
    have hi' := Set.mem_Iio.1 hi
    have hj' := Set.mem_Iio.1 hj
    simp only [w] at h
    split_ifs at h <;> have := hinj (by omega) (by omega) h <;> omega
  have hwc : ∀ i < a + 2, col (w i) = c := fun i hi => by
    simp only [w]
    split_ifs <;> exact hc _ (by omega) (by omega)
  have hy : ∀ j < b + 1, col (v (2 + j)) = d := fun j hj => hd _ (by omega) (by omega)
  -- the crossing element
  obtain ⟨e₁, h1u, h1v, h1o, h1a⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) hcd b 1 e (by omega)
    (v 1) (fun j => v (2 + j)) (hev _) (hc 1 (by omega) (by omega))
    (fun j _ => hev _) fun j hj => hy j (by omega)
  obtain ⟨e₂, h2u, h2v, h2o, h2a⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) hcd.symm a (1 + b + 1)
    e₁ (by omega) (v (b + 2)) (fun i => w (i + 2))
    (by rw [h1o _ (Or.inr (by simp)), hev]; exact congrArg v (by simp; omega))
    (hd _ (by omega) (by omega))
    (fun i hi => by
      rw [h1o _ (Or.inr (by simp; omega)), hev]
      simp only [w, show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega, if_false]
      exact congrArg v (by omega))
    fun i hi => hwc _ (by omega)
  -- the crossing above, and the cap and cup below it
  have ht := acts_tau_of_eq (k := k) (Γ := Γ) e (p := 0) (by omega) (hev _) (hev _)
    ((hc 0 (by omega) (by omega)).trans (hc 1 (by omega) (by omega)).symm)
  obtain ⟨f₁, g1u, g1v, g1o, g1a⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) hcd (b + 1) 1 e
    (by omega) (v 1) (fun j => v (2 + j)) (hev _) (hc 1 (by omega) (by omega))
    (fun j _ => hev _) hy
  have hf₁ : ∀ i (hi : i ≤ a), f₁.name ⟨1 + b + 1 + i, by omega⟩ = w (1 + i) := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simpa [w, Nat.add_assoc] using g1u
    · rw [g1o _ (Or.inr (by simp; omega)), hev]
      simp only [w, show 1 + i ≠ 0 by omega, show 1 + i ≠ 1 by omega, if_false]
      exact congrArg v (by omega)
  have g2a := acts_moveRight_of_eq (k := k) (Γ := Γ) a (1 + b + 1) f₁ (by omega)
    (fun i => w (1 + i)) hf₁ fun i hi => (hwc _ (by omega)).trans (hwc _ (by omega)).symm
  obtain ⟨f₃, g3u, g3v, g3o, g3a⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) hcd.symm (a + 1)
    (1 + b) f₁ (by omega) (v (b + 2)) (fun i => w (1 + i))
    (by rw [g1v b (by omega)]; exact congrArg v (by omega))
    (hd _ (by omega) (by omega)) (fun i hi => hf₁ i (by omega)) fun i hi => hwc _ (by omega)
  -- both sides end in the same names
  have hmid : ∀ i (hi : i ≤ a), e₂.name ⟨1 + b + i, by omega⟩ = w (1 + i) := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · rw [h2o _ (Or.inl (by simp))]
      simpa [w] using h1u
    · rw [show (⟨1 + b + i, by omega⟩ : Fin (Multiset.card ν)) =
        ⟨1 + b + 1 + (i - 1), by omega⟩ from Fin.ext (by simp; omega), h2v _ (by omega)]
      exact congrArg w (by omega)
  obtain rfl : e₂ = f₃ := Naming.ext' fun p => by
    have := p.2
    rcases Nat.lt_or_ge p.1 (1 + b) with h | h
    · rw [h2o p (Or.inl (by omega)), g3o p (Or.inl (by omega))]
      rcases Nat.eq_zero_or_pos p.1 with h₀ | h₀
      · rw [h1o p (Or.inl (by omega)), g1o p (Or.inl (by omega))]
      · rw [show p = ⟨1 + (p.1 - 1), by omega⟩ from Fin.ext (by simp; omega),
          h1v _ (by omega), g1v _ (by omega)]
    obtain ⟨i, hi, rfl⟩ : ∃ i, ∃ hi : 1 + b + i < Multiset.card ν, p = ⟨1 + b + i, hi⟩ :=
      ⟨p.1 - (1 + b), by omega, Fin.ext (by simp; omega)⟩
    rcases Nat.lt_or_ge i (a + 1) with hi' | hi'
    · rw [hmid i (by omega), g3v i hi']
    · obtain rfl : i = a + 1 := by omega
      rw [g3u]
      exact (show (⟨1 + b + (a + 1), hi⟩ : Fin (Multiset.card ν)) =
        ⟨1 + b + 1 + a, by omega⟩ from Fin.ext (by simp; omega)) ▸ h2u
  have h3a := acts_moveRight_of_eq (k := k) (Γ := Γ) a (1 + b) e₂ (by omega) (fun i => w (1 + i))
    hmid fun i hi => (hwc _ (by omega)).trans (hwc _ (by omega)).symm
  -- the cap that both share
  obtain ⟨e₃, h3u, h3v, h3o, h4a⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) hcd b 0 e₂ (by omega)
    (v 0) (fun j => v (2 + j))
    (by rw [h2o _ (Or.inl (by simp)), h1o _ (Or.inl (by simp)), hev])
    (hc 0 (by omega) (by omega))
    (fun j hj => by
      rw [h2o _ (Or.inl (by simp; omega)),
        show (⟨0 + 1 + j, by omega⟩ : Fin (Multiset.card ν)) = ⟨1 + j, by omega⟩ from
          Fin.ext (by simp), h1v j hj])
    fun j hj => hy j (by omega)
  have h5a := acts_moveRight_of_eq (k := k) (Γ := Γ) (a + 1) b e₃ (by omega) w
    (fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · simpa [w] using h3u
      · rw [h3o _ (Or.inr (by simp; omega)),
          show (⟨b + i, by omega⟩ : Fin (Multiset.card ν)) = ⟨1 + b + (i - 1), by omega⟩ from
            Fin.ext (by simp; omega), hmid _ (by omega)]
        exact congrArg w (by omega))
    fun i hi => (hwc _ (by omega)).trans (hwc _ (by omega)).symm
  refine Eq.trans ?_ (Eq.trans (mul_idem_eq_of_acts
    ((((h1a.mul h2a).mul h3a).mul h4a).mul h5a)
    (((ht.mul (g1a.mul g2a)).mul g3a).mul (h4a.mul h5a)) fun f => ?_) ?_)
  · simp only [mul_assoc]
  swap
  · simp only [mul_assoc]
  simp only [crossFactor_forward (k := k) (Γ := Γ) c d hone,
    crossFactor_backward (k := k) (Γ := Γ) c d hnone, Finset.prod_const_one, one_mul]
  have hne : ∀ i < a + 2, ∀ j < b + 1, v (2 + j) ≠ w i := fun i hi j hj h => by
    simp only [w] at h
    split_ifs at h <;> have := hinj (by omega) (by omega) h <;> omega
  simpa [w] using mate_values (k := k) (a := a) (b := b) hw (by omega) (fun j => v (2 + j)) hne f

end FoamCat.Strands
