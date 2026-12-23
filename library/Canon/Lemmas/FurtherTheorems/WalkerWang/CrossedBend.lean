/-
The exchange of two strings that cross on an edge which they pass in opposite ways.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.EndExchange
import Canon.Lemmas.FurtherTheorems.WalkerWang.ThreadedLoop

/-!
# Crossings of strings that run against each other

Where a string and a loop pass an edge in opposite ways, the string is read backwards with the dual
label, and its junctions are bent at both ends of the edge. The bendings cancel, so that such a
crossing is again a multiple of the identity.

## Main results

* `FurtherTheorems.WalkerWang.isCrossing_crossKernel`: strings that pass the edge the same way.
* `FurtherTheorems.WalkerWang.isCrossing_bend`: strings that pass it in opposite ways.
* `FurtherTheorems.WalkerWang.isCrossing_endExchange`: exchanges of opposite senses at the ends of an
  edge.
-/

-- the sums over junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open FusionTheory

universe u

namespace FurtherTheorems.WalkerWang

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The contraction of the exchanges of strings that pass an edge the same way and cross on it. -/
theorem isCrossing_crossKernel (B : T.Braiding) (σ o h : Bool) (s t : M) :
    IsCrossing (bondGauge B) o h o s t (loopValue B σ s t) (crossKernel B σ o t s) :=
  fun ha ha' hl hl' h₁ h₂ h₃ h₄ => sum_qdim_crossKernel B σ o h ha ha' hl hl' h₁ h₂ h₃ h₄

/-- The contraction of two exchanges with bent junctions of the second string. -/
theorem sum_bend_mul_bend {J : Type*} [Fintype J] [DecidableEq J] {N : J → Prop} {g g' : J → J → ℂ}
    {W W' : J × J → J × J → ℂ} (hW : ∀ {y z}, W y z ≠ 0 → N z.2) (hW' : ∀ {y z}, W' y z ≠ 0 → N z.2)
    (hg : ∀ r r', N r → N r' → ∑ k, g' k r * g k r' = if r = r' then 1 else 0) (y y' : J × J) :
    ∑ z : J × J, (∑ r, ∑ r', g y.1 r * g' z.2 r' * W (r, y.2) (z.1, r')) *
        (∑ ρ, ∑ ρ', g' y'.1 ρ * g z.2 ρ' * W' (ρ, y'.2) (z.1, ρ')) =
      ∑ r, ∑ ρ, g y.1 r * g' y'.1 ρ * ∑ z, W (r, y.2) z * W' (ρ, y'.2) z := by
  rw [Fintype.sum_prod_type]
  refine (sum_bent_mul_bent (g y.1) (g' y'.1) g' g (fun r j' r' => W (r, y.2) (j', r'))
    fun ρ j' ρ' => W' (ρ, y'.2) (j', ρ')).trans ?_
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ρ _ => congrArg _ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun r' _ => ?_
  by_cases h : W (r, y.2) (j', r') = 0
  · simp [h]
  rw [Finset.sum_eq_single r']
  · rw [hg r' r' (hW h) (hW h), if_pos rfl, mul_one]
  · intro ρ' _ hne
    by_cases h' : W' (ρ, y'.2) (j', ρ') = 0
    · simp [h']
    · rw [hg r' ρ' (hW h) (hW' h'), if_neg hne.symm, mul_zero]
  · simp

/-- The sums over the bent junctions come first. -/
theorem sum_junctions_rotate {J N : Type*} [Fintype J] [AddCommMonoid N] {t w : M}
    (F : ∀ u : M, T.V u t w → J → J → J → J → J → N) :
    ∑ u, ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m, ∑ r, ∑ ρ, F u i k k' m r ρ =
      ∑ r, ∑ ρ, ∑ u, ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m, F u i k k' m r ρ := by
  have h := fun (G : (Σ u, T.V u t w) → N) => Fintype.sum_sigma G
  refine (h fun x => ∑ k, ∑ k', ∑ m, ∑ r, ∑ ρ, F x.1 x.2 k k' m r ρ).symm.trans (Eq.trans ?_
    (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ρ _ =>
      h fun x => ∑ k, ∑ k', ∑ m, F x.1 x.2 k k' m r ρ))
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun x => (x.2.2.2.2.1, x.2.2.2.2.2, x.1, x.2.1, x.2.2.1, x.2.2.2.1),
      fun x => (x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.1, x.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

/-- A crossing of a loop with the dual string, the junctions of the string bent at both ends of the
edge, is a crossing with the string that passes the edge the other way. -/
theorem isCrossing_bend {A : T.BondGauge} {o h o' : Bool} {s t : M} {c : ℂ}
    {K : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    (hK : IsCrossing A o h o' (T.dual s) t c K)
    {g g' : (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → ℂ}
    (hg : ∀ a r, g a r ≠ 0 → r.1 = T.dual s ∧ junctionOld o' a = junctionNew o' r ∧
      junctionNew o' a = junctionOld o' r)
    (hg' : ∀ a r, g' a r ≠ 0 → r.1 = T.dual s ∧ junctionOld o' a = junctionNew o' r ∧
      junctionNew o' a = junctionOld o' r)
    (hgg : ∀ a a' : Σ a b c, T.V a b c, a.1 = s → a'.1 = s →
      ∑ r, g a r * g' a' r = if a = a' then 1 else 0) :
    IsCrossing A o h (!o') s t c fun y y' =>
      ∑ r, ∑ ρ, g y.1 r * g' y'.1 ρ * K (r, y.2) (ρ, y'.2) := by
  intro w a a' l l' ha ha' hl hl' h₁ h₂ h₃ h₄
  have hn : ∀ j : Σ a b c, T.V a b c, junctionOld (!o') j = junctionNew o' j ∧
      junctionNew (!o') j = junctionOld o' j := fun j => by cases o' <;> exact ⟨rfl, rfl⟩
  rw [(hn _).1] at h₁ h₂
  rw [(hn _).2, (hn _).2] at h₃
  have hkey : ∀ r ρ, g a r * g' a' ρ * ∑ u, (T.qdim u : ℂ) * ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m,
      K (r, k) (ρ, k') * (A t u o h (k, m) (⟨w, i⟩, l) * star (A t u o h (k', m) (⟨w, i⟩, l'))) =
      g a r * g' a' ρ * if r = ρ ∧ l = l' then T.qdim w * c else 0 := by
    intro r ρ
    by_cases hr : g a r = 0
    · simp [hr]
    by_cases hρ : g' a' ρ = 0
    · simp [hρ]
    obtain ⟨r1, r2, r3⟩ := hg a r hr
    obtain ⟨ρ1, ρ2, ρ3⟩ := hg' a' ρ hρ
    rw [hK r1 ρ1 hl hl' (r3.symm.trans h₁) (ρ3.symm.trans h₂) (r2.symm.trans (h₃.trans ρ2)) h₄]
  calc ∑ u, (T.qdim u : ℂ) * ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m,
        (∑ r, ∑ ρ, g a r * g' a' ρ * K (r, k) (ρ, k')) *
          (A t u o h (k, m) (⟨w, i⟩, l) * star (A t u o h (k', m) (⟨w, i⟩, l')))
      = ∑ r, ∑ ρ, g a r * g' a' ρ * ∑ u, (T.qdim u : ℂ) * ∑ i : T.V u t w, ∑ k, ∑ k', ∑ m,
          K (r, k) (ρ, k') *
            (A t u o h (k, m) (⟨w, i⟩, l) * star (A t u o h (k', m) (⟨w, i⟩, l'))) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine (sum_junctions_rotate _).trans ?_
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ρ _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ =>
          Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ r, ∑ ρ, g a r * g' a' ρ * if r = ρ ∧ l = l' then T.qdim w * c else 0 :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ρ _ => hkey r ρ
    _ = (∑ r, g a r * g' a' r) * if l = l' then T.qdim w * c else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r (fun ρ _ hne => by
          rw [if_neg fun e => hne e.1.symm, mul_zero]) (by simp)]
        simp only [true_and]
    _ = if a = a' ∧ l = l' then T.qdim w * c else 0 := by
        rw [hgg a a' ha ha']
        simp only [ite_and, ite_mul, one_mul, zero_mul]

/-- **Exchanges of opposite senses at the two ends of an edge** make a crossing there, on whichever
way the string `s` passes the end at which the loop `t` comes in. -/
theorem isCrossing_endExchange (B : T.Braiding) (s t : M) (entry along top h σ : Bool) :
    IsCrossing (bondGauge B) along h (along ^^ !entry) s t
      (loopValue B (!σ) (bif entry then s else T.dual s) t) fun y y' =>
        ∑ z, endExchange B t s true entry along top σ y z *
          endExchange B t s false (!entry) along top (!σ) y' z := by
  cases entry
  · have hg : ∀ e a r, endBend B (T.dual s) e (!along) top a r ≠ 0 → r.1 = T.dual s ∧
        junctionOld along a = junctionNew along r ∧ junctionNew along a = junctionOld along r := by
      intro e a r hr
      obtain ⟨h₁, -, h₂, h₃⟩ := labels_of_endBend_ne_zero B hr
      exact ⟨h₁, by cases along <;> exact h₂.symm, by cases along <;> exact h₃.symm⟩
    have hK : (fun y y' => ∑ z, endExchange B t s true false along top σ y z *
          endExchange B t s false true along top (!σ) y' z) = fun y y' =>
        ∑ r, ∑ ρ, endBend B (T.dual s) false (!along) top y.1 r *
          endBend B (T.dual s) true (!along) top y'.1 ρ *
            crossKernel B (!σ) along t (T.dual s) (r, y.2) (ρ, y'.2) := by
      funext y y'
      simp only [endExchange, Bool.true_eq_false, Bool.false_eq_true, if_false]
      refine (sum_bend_mul_bend (N := fun r => r.1 = T.dual s)
        (g := endBend B (T.dual s) false (!along) top)
        (g' := endBend B (T.dual s) true (!along) top)
        (W := endPass B t (T.dual s) true along σ) (W' := endPass B t (T.dual s) false along (!σ))
        (fun h => ((isExchangeGauge_endPass B t (T.dual s) true along σ).labels h).2.2.2.2.1)
        (fun h => ((isExchangeGauge_endPass B t (T.dual s) false along (!σ)).labels h).2.2.2.2.1)
        (fun r r' hr hr' => sum_mul_endBend B true (!along) top hr hr') y y').trans ?_
      simp only [crossKernel, endPass, Bool.not_not, cond_true, cond_false]
    rw [Bool.not_false, Bool.xor_true, hK]
    intro w a a' l l'
    exact isCrossing_bend (isCrossing_crossKernel B (!σ) along h (T.dual s) t) (hg false) (hg true)
      fun a a' ha _ => sum_endBend_mul B false (!along) top (ha.trans (T.dual_dual s).symm)
  · have hK : (fun y y' => ∑ z, endExchange B t s true true along top σ y z *
          endExchange B t s false false along top (!σ) y' z) = crossKernel B (!σ) along t s := by
      funext y y'
      simp [endExchange, endPass, crossKernel]
    rw [Bool.not_true, Bool.xor_false, hK]
    intro w a a' l l'
    exact isCrossing_crossKernel B (!σ) along h s t

end FurtherTheorems.WalkerWang
