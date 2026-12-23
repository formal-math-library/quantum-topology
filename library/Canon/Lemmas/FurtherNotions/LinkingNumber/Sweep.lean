/-
The Gauss linking integral along a moving closed curve that crosses a fixed one finitely often.
-/
import Canon.Lemmas.Knot.LinkingJump

/-!
# A closed curve sweeping across another one

Let the closed curves `g u`, for real `u`, move smoothly, and let them meet the closed curve `B`
in finitely many points altogether, each time transversally to the swept surface. Then the Gauss
linking integral of `g u` and `B` changes by `4π` times the number of the points passed, counted
with signs (`FurtherNotions.LinkingNumber.linkingIntegral_sub_eq_sum`).
-/

open Set Knot

noncomputable section

namespace FurtherNotions.LinkingNumber

variable {g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {B : ℝ → EuclideanSpace ℝ (Fin 3)} {x₀ y₀ : ℝ}

/-- The Gauss linking integral of a moving closed curve `g u` with a fixed closed curve `B` changes
between `u = a` and `u = b` by `4π` times the number of the points passed in between, counted with
the signs of the triple products of the two velocities and the velocity of the motion. -/
theorem linkingIntegral_sub_eq_sum
    (hg : ContDiff ℝ 2 fun p : ℝ × ℝ => g p.1 p.2) (hB : ContDiff ℝ 2 B)
    (hpg : ∀ u s, g u (s + 2 * Real.pi) = g u s) (hpB : Function.Periodic B (2 * Real.pi))
    (S : Finset (ℝ × ℝ × ℝ))
    (hSq : ∀ p ∈ S, p.2.1 ∈ Ioo x₀ (x₀ + 2 * Real.pi) ∧ p.2.2 ∈ Ioo y₀ (y₀ + 2 * Real.pi))
    (hS : ∀ p ∈ S, g p.1 p.2.1 = B p.2.2)
    (honly : ∀ u s t, g u s = B t → ∃ p ∈ S, p.1 = u ∧
      (∃ m : ℤ, s = p.2.1 + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = p.2.2 + n * (2 * Real.pi))
    (hD : ∀ p ∈ S, tripleProduct (deriv (g p.1) p.2.1) (deriv B p.2.2)
      (deriv (fun v => g v p.2.1) p.1) ≠ 0)
    {a b : ℝ} (hab : a ≤ b) (ha : ∀ p ∈ S, p.1 ≠ a) (hb : ∀ p ∈ S, p.1 ≠ b) :
    linkingIntegral (g b) B - linkingIntegral (g a) B =
      4 * Real.pi * ∑ p ∈ S with p.1 ∈ Ioo a b, Real.sign (tripleProduct (deriv (g p.1) p.2.1)
        (deriv B p.2.2) (deriv (fun v => g v p.2.1) p.1)) := by
  have hB' : ContDiff ℝ 2 fun p : ℝ × ℝ => B p.2 := hB.comp contDiff_snd
  -- induction on the number of the times of the crossings
  obtain ⟨n, hn⟩ : ∃ n, ((S.image Prod.fst).filter (· ∈ Ioo a b)).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    rcases ((S.image Prod.fst).filter (· ∈ Ioo a b)).eq_empty_or_nonempty with h0 | h0
    · -- no crossing at all
      have hno : ∀ p ∈ S, p.1 ∉ Ioo a b := fun p hp h => by
        have : p.1 ∈ (S.image Prod.fst).filter (· ∈ Ioo a b) :=
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hp, h⟩
        rw [h0] at this
        exact Finset.notMem_empty _ this
      rw [Finset.filter_false_of_mem hno, Finset.sum_empty, mul_zero, sub_eq_zero]
      refine linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := g) (g₂ := fun _ => B) hg hB' hpg
        (fun _ t => hpB t) fun v hv s t h => ?_
      obtain ⟨p, hp, rfl, -, -⟩ := honly v s t h
      rw [uIcc_of_ge hab] at hv
      exact hno p hp ⟨lt_of_le_of_ne hv.1 (ha p hp).symm, lt_of_le_of_ne hv.2 (hb p hp)⟩
    · -- the last time of a crossing
      set T := (S.image Prod.fst).filter (· ∈ Ioo a b) with hT
      obtain ⟨τ, hτ, hmax⟩ := T.exists_max_image id h0
      simp only [id] at hmax
      have hτ' : τ ∈ Ioo a b := (Finset.mem_filter.1 hτ).2
      -- a time between the last crossing and the one before it
      obtain ⟨m, ham, hmτ, hmT⟩ : ∃ m, a < m ∧ m < τ ∧ ∀ x ∈ T, x < τ → x < m := by
        have hne : (insert a (T.filter (· < τ))).Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
        obtain ⟨w, hw, hwmax⟩ := (insert a (T.filter (· < τ))).exists_max_image id hne
        simp only [id] at hwmax
        have hwτ : w < τ := by
          rcases Finset.mem_insert.1 hw with rfl | h
          · exact hτ'.1
          · exact (Finset.mem_filter.1 h).2
        have haw : a ≤ w := hwmax a (Finset.mem_insert_self _ _)
        refine ⟨(w + τ) / 2, by linarith, by linarith, fun x hx hxτ => ?_⟩
        have := hwmax x (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx, hxτ⟩))
        linarith
      have hmemT : ∀ p ∈ S, p.1 ∈ Ioo a b → p.1 ∈ T := fun p hp h =>
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hp, h⟩
      have hmS : ∀ p ∈ S, p.1 ≠ m := fun p hp h => by
        have h1 : p.1 ∈ Ioo a b := by rw [h]; exact ⟨ham, hmτ.trans hτ'.2⟩
        exact (hmT p.1 (hmemT p hp h1) (by rw [h]; exact hmτ)).ne h
      have hτonly : ∀ p ∈ S, p.1 ∈ Icc m b → p.1 = τ := fun p hp h => by
        have h1 : p.1 ∈ Ioo a b := ⟨ham.trans_le h.1, lt_of_le_of_ne h.2 (hb p hp)⟩
        refine le_antisymm (hmax _ (hmemT p hp h1)) (not_lt.1 fun h2 => ?_)
        exact (hmT _ (hmemT p hp h1) h2).not_ge h.1
      -- the interval before `m`
      have hlt : ((S.image Prod.fst).filter (· ∈ Ioo a m)).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨h1, h2.1, h2.2.trans (hmτ.trans hτ'.2)⟩
        · exact ((Finset.mem_filter.1 (h hτ)).2.2).not_gt hmτ
      have h1 := ih _ hlt ham.le hmS rfl
      -- the interval from `m` on
      have hS₁ : ∀ q : ℝ × ℝ, q ∈ (S.filter (·.1 = τ)).image Prod.snd ↔ (τ, q) ∈ S := by
        intro q
        constructor
        · intro h
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
          obtain ⟨hpS, hpτ⟩ := Finset.mem_filter.1 hp
          rw [← hpτ]
          exact hpS
        · intro h
          exact Finset.mem_image.2 ⟨(τ, q), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩
      have hderiv : ∀ s, deriv (fun v => g (v + τ) s) 0 = deriv (fun v => g v s) τ := fun s => by
        rw [deriv_comp_add_const (f := fun v => g v s), zero_add]
      have h2 := linkingIntegral_sub_eq_of_crossings (g₁ := fun u => g (u + τ)) (g₂ := fun _ => B)
        (a := m - τ) (b := b - τ) (x₀ := x₀) (y₀ := y₀) (by linarith) (by linarith [hτ'.2])
        (hg.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)) hB'
        (fun u s => hpg _ s) (fun _ t => hpB t) ((S.filter (·.1 = τ)).image Prod.snd)
        (fun q hq => hSq _ ((hS₁ q).1 hq))
        (fun q hq => by rw [zero_add]; exact hS _ ((hS₁ q).1 hq))
        (fun u hu s t h => by
          obtain ⟨p, hp, hpu, hs, ht⟩ := honly _ s t h
          have hpτ : p.1 = τ := hτonly p hp (by
            rw [hpu]
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          refine ⟨by linarith, p.2, (hS₁ _).2 ?_, hs, ht⟩
          rw [← hpτ]
          exact hp)
        (fun q hq => by
          have := hD _ ((hS₁ q).1 hq)
          simpa only [zero_add, hderiv, deriv_const, sub_zero] using this)
      simp only [sub_add_cancel, zero_add, hderiv, deriv_const, sub_zero] at h2
      have h3 : ∑ q ∈ (S.filter (·.1 = τ)).image Prod.snd, Real.sign (tripleProduct
          (deriv (g τ) q.1) (deriv B q.2) (deriv (fun v => g v q.1) τ)) =
          ∑ p ∈ S with p.1 = τ, Real.sign (tripleProduct (deriv (g p.1) p.2.1)
            (deriv B p.2.2) (deriv (fun v => g v p.2.1) p.1)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.1 hp).2]
        · intro p hp q hq h
          exact Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) h
      have h4 : S.filter (fun p => p.1 ∈ Ioo a b) =
          S.filter (fun p => p.1 ∈ Ioo a m) ∪ S.filter (fun p => p.1 = τ) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hp, h⟩
          rcases lt_or_ge p.1 m with h5 | h5
          · exact Or.inl ⟨hp, h.1, h5⟩
          · exact Or.inr ⟨hp, hτonly p hp ⟨h5, h.2.le⟩⟩
        · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
          · exact ⟨hp, h.1, h.2.trans (hmτ.trans hτ'.2)⟩
          · exact ⟨hp, by rw [h]; exact hτ'⟩
      have h5 : Disjoint (S.filter (fun p => p.1 ∈ Ioo a m)) (S.filter (fun p => p.1 = τ)) := by
        rw [Finset.disjoint_filter]
        intro p _ h h'
        rw [h'] at h
        exact h.2.not_gt hmτ
      rw [h4, Finset.sum_union h5, mul_add, ← h1, ← h3, ← h2]
      ring

end FurtherNotions.LinkingNumber
