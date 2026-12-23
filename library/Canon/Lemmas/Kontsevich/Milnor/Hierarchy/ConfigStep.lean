/-
Moving a mark of a configuration down along its edge: the chords that the mark passes.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigJump

/-!
# Moving a mark down along its edge

Let a mark of a configuration of chords and marks on a string picture move down along its edge
`e`, from the height `t` to the height `t'`.  For a linear functional that vanishes on the
diagrams with a component having two legs on the extra strand `*`, the value on the class of the
configuration changes by a sum over the feet on `e` of the chords whose height lies between `t'`
and `t`: each of them contributes, with the sign opposite to the direction of `e`, the difference
of the values on the two configurations in which the chord is deleted, the mark stands at the
height of the chord, and the other end of the chord has become a new mark, placed just after,
respectively just before, the moving mark.

## Main statements

* `StringPicture.apply_cfgClass_sub_of_le_of_reindex`: this formula, given the description of the
  diagrams in which a foot of a chord has been moved to `*` as classes of configurations.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n : ℕ} {N : StringPicture m}

/-- The foot of a chord lies strictly between the places of a mark on the edge `e` at the heights
`t₀` and `t₁`, the second place being farther along the edge, exactly if the foot is on `e` and
its height is strictly between the two heights, counted along the edge; the height of the foot
is supposed to be different from `t₁`. -/
private theorem edgeKey_between_iff {e f : Fin N.c} {t₀ t₁ s : ℝ} (r : ℕ) (hs : s ≠ t₁) :
    (N.edgeKey e t₀ (r + 1) < N.edgeKey f s 0 ∧ N.edgeKey f s 0 < N.edgeKey e t₁ (r + 1)) ↔
      f = e ∧ N.along e t₀ < N.along e s ∧ N.along e s < N.along e t₁ := by
  rw [edgeKey_lt_edgeKey, edgeKey_lt_edgeKey]
  constructor
  · rintro ⟨h1 | ⟨rfl, h1⟩, h2 | ⟨h2, h3⟩⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd (h2 ▸ h1) (lt_irrefl _)
    · exact absurd h2 (lt_irrefl _)
    · refine ⟨rfl, ?_, ?_⟩
      · rcases h1 with h1 | ⟨_, h1⟩
        · exact h1
        · exact absurd h1 (Nat.not_lt_zero _)
      · rcases h3 with h3 | ⟨h3, _⟩
        · exact h3
        · exact absurd (along_injective e h3) hs
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨Or.inr ⟨rfl, Or.inl h1⟩, Or.inr ⟨rfl, Or.inl h2⟩⟩

open Classical in
/-- Moving a mark forward along its edge, from the height `t₀` to the height `t₁`: the value of
the functional on the class of the configuration changes by the sum, over the feet on the edge
of the chords whose height is between the two heights, of the differences of the values on the
two configurations without the chord, with the mark at the height of the chord and a new mark at
the other end of the chord, placed just after, respectively just before, the moving mark. -/
private theorem apply_cfgClass_sub_forward {ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ}
    (hℓ : ∀ x ∈ starPart ℂ (starKinds m), ℓ x = 0) {w : Fin (d + 1) → Fin N.c × Fin N.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) {τ : Fin (d + 1) → ℝ} (hτ : Function.Injective τ)
    (μ : Fin n → Fin N.c × ℝ) (a : Fin n) (e : Fin N.c) {t₀ t₁ : ℝ}
    (hlt : N.along e t₀ < N.along e t₁)
    (hgen : ∀ i, τ i ≠ t₁ ∧ ∀ a', a' ≠ a → (μ a').2 ≠ τ i)
    (hre : ∀ (μ' : Fin n → Fin N.c × ℝ) (i : Fin (d + 1)) (β : Bool) (p : Fin (n + 1)),
      (∀ a', a' ≠ a → (μ' a').2 ≠ τ i) →
      N.strand (N.footEdge w (i, β)) = N.strand (μ' a).1 →
      N.jumpClass w τ μ' a (i, β) (2 * (p : ℕ)) =
        N.cfgClass (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j))
          (Fin.insertNth p (N.footEdge w (i, !β), τ i)
            (Function.update μ' a (N.footEdge w (i, β), τ i)))) :
    ℓ (N.cfgClass w τ (Function.update μ a (e, t₁))) -
        ℓ (N.cfgClass w τ (Function.update μ a (e, t₀))) =
      ∑ i : Fin (d + 1), ∑ β : Bool,
        if N.footEdge w (i, β) = e ∧ N.along e t₀ < N.along e (τ i) ∧
            N.along e (τ i) < N.along e t₁ then
          ℓ (N.cfgClass (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j))
              (Fin.insertNth a.succ (N.footEdge w (i, !β), τ i)
                (Function.update μ a (e, τ i)))) -
            ℓ (N.cfgClass (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j))
              (Fin.insertNth a.castSucc (N.footEdge w (i, !β), τ i)
                (Function.update μ a (e, τ i))))
        else 0 := by
  set μ₀ : Fin n → Fin N.c × ℝ := Function.update μ a (e, t₀) with hμ₀
  have hμ₀a : μ₀ a = (e, t₀) := Function.update_self ..
  have hμ₀' : ∀ x : Fin N.c × ℝ, Function.update μ₀ a x = Function.update μ a x := fun x => by
    rw [hμ₀, Function.update_idem]
  have hgen₀ : ∀ i a', a' ≠ a → (μ₀ a').2 ≠ τ i := fun i a' ha' => by
    rw [hμ₀, Function.update_of_ne ha']
    exact (hgen i).2 a' ha'
  have hmove := apply_cfgClass_move ℓ hℓ hw hτ μ₀ a (x' := (e, t₁)) (by rw [hμ₀a])
    (by
      rw [hμ₀a, edgeKey_lt_edgeKey]
      exact Or.inr ⟨rfl, Or.inl hlt⟩)
  rw [hμ₀' (e, t₁)] at hmove
  rw [hmove, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
  have hiff : (N.strand (N.footEdge w (i, β)) = N.strand (μ₀ a).1 ∧
      N.edgeKey (μ₀ a).1 (μ₀ a).2 ((a : ℕ) + 1) < N.edgeKey (N.footEdge w (i, β)) (τ i) 0 ∧
      N.edgeKey (N.footEdge w (i, β)) (τ i) 0 < N.edgeKey e t₁ ((a : ℕ) + 1)) ↔
      (N.footEdge w (i, β) = e ∧ N.along e t₀ < N.along e (τ i) ∧
        N.along e (τ i) < N.along e t₁) := by
    rw [hμ₀a, edgeKey_between_iff (a : ℕ) (hgen i).1]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], h1, h2⟩
  rw [if_congr hiff rfl rfl]
  split_ifs with h
  · have hs : N.strand (N.footEdge w (i, β)) = N.strand (μ₀ a).1 := by rw [hμ₀a, h.1]
    have h1 := hre μ₀ i β a.succ (hgen₀ i) hs
    have h2 := hre μ₀ i β a.castSucc (hgen₀ i) hs
    rw [hμ₀', h.1] at h1 h2
    rw [Fin.val_succ, mul_add, mul_one] at h1
    rw [Fin.val_castSucc] at h2
    rw [h1, h2]
  · rfl

open Classical in
/-- **Moving a mark down along its edge.**  Let the mark `a` of a configuration move on the edge
`e` from the height `t` down to the height `t'`, no chord being at one of these two heights or at
the height of another mark.  For a linear functional that vanishes on the diagrams with a
component having two legs on `*`, the value on the class of the configuration changes by the sum,
over the feet on `e` of the chords whose height is between `t'` and `t`, of the opposite of the
sign of `e` times the difference of the values on the two configurations without the chord, with
the mark at the height of the chord and a new mark at the other end of the chord, placed just
after, respectively just before, the moving mark.  The hypothesis `hre` describes the diagrams in
which a foot of a chord has been moved to `*` as classes of configurations. -/
theorem apply_cfgClass_sub_of_le_of_reindex {ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ}
    (hℓ : ∀ x ∈ starPart ℂ (starKinds m), ℓ x = 0) {w : Fin (d + 1) → Fin N.c × Fin N.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) {τ : Fin (d + 1) → ℝ} (hτ : Function.Injective τ)
    (μ : Fin n → Fin N.c × ℝ) (a : Fin n) (e : Fin N.c) {t t' : ℝ} (htt : t' ≤ t)
    (hgen : ∀ i, τ i ≠ t ∧ τ i ≠ t' ∧ ∀ a', a' ≠ a → (μ a').2 ≠ τ i)
    (hre : ∀ (μ' : Fin n → Fin N.c × ℝ) (i : Fin (d + 1)) (β : Bool) (p : Fin (n + 1)),
      (∀ a', a' ≠ a → (μ' a').2 ≠ τ i) →
      N.strand (N.footEdge w (i, β)) = N.strand (μ' a).1 →
      N.jumpClass w τ μ' a (i, β) (2 * (p : ℕ)) =
        N.cfgClass (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j))
          (Fin.insertNth p (N.footEdge w (i, !β), τ i)
            (Function.update μ' a (N.footEdge w (i, β), τ i)))) :
    ℓ (N.cfgClass w τ (Function.update μ a (e, t'))) -
        ℓ (N.cfgClass w τ (Function.update μ a (e, t))) =
      ∑ i : Fin (d + 1), ∑ β : Bool,
        if N.footEdge w (i, β) = e ∧ t' < τ i ∧ τ i < t then
          -N.dir e *
            (ℓ (N.cfgClass (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j))
                (Fin.insertNth a.succ (N.footEdge w (i, !β), τ i)
                  (Function.update μ a (e, τ i)))) -
              ℓ (N.cfgClass (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j))
                (Fin.insertNth a.castSucc (N.footEdge w (i, !β), τ i)
                  (Function.update μ a (e, τ i)))))
        else 0 := by
  rcases htt.eq_or_lt with rfl | hlt
  · rw [sub_self]
    symm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun β _ => if_neg ?_
    rintro ⟨-, h1, h2⟩
    exact lt_asymm h1 h2
  by_cases hup : N.up e = true
  · -- an ascending edge: the mark moves forward from `t'` to `t`
    have hal : ∀ x, N.along e x = x := fun x => by rw [along, if_pos hup]
    have hdir : N.dir e = 1 := by rw [dir, if_pos hup]
    have h := apply_cfgClass_sub_forward hℓ hw hτ μ a e (t₀ := t') (t₁ := t)
      (by rwa [hal, hal]) (fun i => ⟨(hgen i).1, (hgen i).2.2⟩) hre
    rw [← neg_sub, h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hal, hdir]
    split_ifs
    · ring
    · exact neg_zero
  · -- a descending edge: the mark moves forward from `t` to `t'`
    have hal : ∀ x, N.along e x = -x := fun x => by rw [along, if_neg hup]
    have hdir : N.dir e = -1 := by rw [dir, if_neg hup]
    have h := apply_cfgClass_sub_forward hℓ hw hτ μ a e (t₀ := t) (t₁ := t')
      (by rwa [hal, hal, neg_lt_neg_iff]) (fun i => ⟨(hgen i).2.1, (hgen i).2.2⟩) hre
    rw [h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [hal, hdir, neg_lt_neg_iff, neg_neg, one_mul]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h3, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h3, h2⟩

end StringPicture

end Milnor

end Kontsevich

end
