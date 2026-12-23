/-
Lemmas only: edges with prescribed parities at the vertices.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Coboundary
import Mathlib.Algebra.Field.ZMod

/-!
# Joins of vertices

In a finite graph edges can be chosen that meet every vertex with a prescribed parity, if the
parities add up to zero on every component: join each vertex to a representative of its component
by a walk, modulo `2`.

## Main results

* `FloerLinks.Detection.exists_join`: edges with prescribed parities.
-/

open Grid.Cubical Relation Finset

namespace FloerLinks.Detection

variable {α : Type*} [DecidableEq α]

/-- A walk gives edges that meet oddly only its two ends. -/
theorem exists_join_of_walk {V : Finset α} {R : α → α → Prop} (hsymm : ∀ v w, R v w → R w v)
    (hirr : ∀ v, ¬R v v) (hmem : ∀ v w, R v w → w ∈ V) {v w : α} (h : ReflTransGen R v w) :
    ∃ f : α → α → ZMod 2, (∀ a b, f a b = f b a) ∧ (∀ a b, f a b ≠ 0 → R a b) ∧
      ∀ x ∈ V, ∑ y ∈ V, f x y = (if x = v then 1 else 0) + if x = w then 1 else 0 := by
  induction h with
  | refl => exact ⟨0, fun _ _ => rfl, by simp, fun x _ => by simp [CharTwo.add_self_eq_zero]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨f, hf, hR, hsum⟩ := ih
    have hne : b ≠ c := fun e => hirr c (e ▸ hbc)
    set g : α → α → ZMod 2 :=
      fun x y => (if x = b ∧ y = c then 1 else 0) + if x = c ∧ y = b then 1 else 0 with hg
    refine ⟨f + g, fun x y => ?_, fun x y hxy => ?_, fun x hx => ?_⟩
    · simp only [Pi.add_apply, hg, hf x y, and_comm]
      ring
    · by_contra hn
      have h₀ : f x y = 0 := by_contra fun h => hn (hR x y h)
      refine hxy ?_
      have h₁ : ¬(x = b ∧ y = c) := fun e => hn (e.1 ▸ e.2 ▸ hbc)
      have h₂ : ¬(x = c ∧ y = b) := fun e => hn (e.1 ▸ e.2 ▸ hsymm _ _ hbc)
      simp [hg, h₀, h₁, h₂]
    · have hc : c ∈ V := hmem b c hbc
      have hb : b ∈ V := hmem c b (hsymm b c hbc)
      have hgx : ∑ y ∈ V, g x y = (if x = b then 1 else 0) + if x = c then 1 else 0 := by
        simp only [hg, sum_add_distrib, ite_and, sum_ite_irrel, sum_ite_eq', sum_const_zero, hc,
          hb, if_true]
      simp only [Pi.add_apply, sum_add_distrib, hsum x hx, hgx]
      generalize (if x = b then (1 : ZMod 2) else 0) = q
      linear_combination CharTwo.add_self_eq_zero q

open Classical in
/-- **Edges with prescribed parities**, if these add up to zero on every component. -/
theorem exists_join {V : Finset α} {R : α → α → Prop} (hsymm : ∀ v w, R v w → R w v)
    (hirr : ∀ v, ¬R v v) (hmem : ∀ v w, R v w → w ∈ V) (t : α → ZMod 2)
    (ht : ∀ v ∈ V, ∑ w ∈ V.filter (ReflTransGen R v), t w = 0) :
    ∃ f : α → α → ZMod 2, (∀ a b, f a b = f b a) ∧ (∀ a b, f a b ≠ 0 → R a b) ∧
      ∀ x ∈ V, ∑ y ∈ V, f x y = t x := by
  have hback : ∀ {v w}, ReflTransGen R v w → ReflTransGen R w v := fun h =>
    ReflTransGen.mono (fun a b hab => hsymm b a hab) _ _ h.swap
  let s : Setoid α := ⟨ReflTransGen R, fun _ => .refl, hback, ReflTransGen.trans⟩
  let rep : α → α := fun v => (Quotient.mk s v).out
  have hrep : ∀ v, ReflTransGen R v (rep v) := fun v => hback (Quotient.exact (s := s) (Quotient.out_eq (Quotient.mk s v)))
  choose g hg hgR hgsum using fun v => exists_join_of_walk hsymm hirr hmem (hrep v)
  refine ⟨fun a b => ∑ v ∈ V, t v * g v a b, fun a b => by simp only [hg _ a b],
    fun a b hab => ?_, fun x hx => ?_⟩
  · obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero hab
    exact hgR v a b (right_ne_zero_of_mul hv)
  · rw [sum_comm, sum_congr rfl fun v _ => (mul_sum V (g v x) (t v)).symm]
    simp only [hgsum _ x hx, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, if_pos hx, add_eq_left, ← sum_filter]
    by_cases hr : rep x = x
    · refine Eq.trans (sum_congr (Finset.filter_congr fun v hv => ?_) fun _ _ => rfl) (ht x hx)
      refine ⟨fun e => e ▸ hback (hrep v), fun e => ?_⟩
      have hq : Quotient.mk s v = Quotient.mk s x := Quotient.sound (hback e)
      exact (hr.symm.trans (congrArg Quotient.out hq.symm))
    · refine sum_eq_zero fun v hv => absurd ?_ hr
      obtain ⟨-, rfl⟩ := mem_filter.1 hv
      exact congrArg Quotient.out (Quotient.out_eq _)

end FloerLinks.Detection
