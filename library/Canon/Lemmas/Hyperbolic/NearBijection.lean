/-
Injective choices from large sets, and bijections near maps of metric spaces that are almost
surjective.
-/
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Bijections near a given map

* `Cardinal.exists_injective_forall_mem`: if each of the sets `s a`, `a : α`, has at least as many
  elements as `α`, then there is an injective map `f` with `f a ∈ s a` for all `a`.
* `Metric.exists_bijective_forall_dist_le`: a map `F` between metric spaces that increases
  distances by a bounded factor and summand and whose image comes near every point stays within a
  bounded distance of a bijection, provided that every ball of some radius in each of the two
  spaces has at least as many points as the other space.
-/

universe u v

open Cardinal

/-- Injective choice from large sets: if each of the sets `s a` of elements of `β`, indexed by
`a : α`, has at least the cardinality of `α`, then there is an injective map `f : α → β` with
`f a ∈ s a` for all `a`. -/
theorem Cardinal.exists_injective_forall_mem {α : Type u} {β : Type v} (s : α → Set β)
    (h : ∀ a, Cardinal.lift.{v} (Cardinal.mk α) ≤ Cardinal.lift.{u} (Cardinal.mk (s a))) :
    ∃ f : α → β, Function.Injective f ∧ ∀ a, f a ∈ s a := by
  obtain ⟨r, hwo, hr⟩ := Cardinal.exists_ord_eq α
  have hlt : ∀ a, Cardinal.mk {b // r b a} < Cardinal.mk α := fun a =>
    Cardinal.card_typein_lt (r := r) a hr
  have key : ∀ (a : α) (F : ∀ b, r b a → β),
      (s a \ Set.range fun b : {b // r b a} => F b.1 b.2).Nonempty := by
    intro a F
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have h1 : Cardinal.lift.{u} (Cardinal.mk (s a)) ≤
        Cardinal.lift.{v} (Cardinal.mk {b // r b a}) :=
      (Cardinal.lift_le.2 (Cardinal.mk_le_mk_of_subset hne)).trans Cardinal.mk_range_le_lift
    exact absurd ((h a).trans h1) (not_le.2 (Cardinal.lift_lt.2 (hlt a)))
  let f : α → β := hwo.wf.fix fun a F => (key a F).some
  have hf : ∀ a, f a = (key a fun b _ => f b).some := fun a => WellFounded.fix_eq _ _ _
  have hnot : ∀ a b, r b a → f a ≠ f b := by
    intro a b hba heq
    have hsome := (key a fun b _ => f b).some_mem.2
    rw [← hf] at hsome
    exact hsome ⟨⟨b, hba⟩, heq.symm⟩
  refine ⟨f, fun a b hab => ?_, fun a => ?_⟩
  · by_contra hne
    rcases trichotomous_of r a b with h | h | h
    · exact hnot b a h hab.symm
    · exact hne h
    · exact hnot a b h hab
  · rw [hf]
    exact (key a fun b _ => f b).some_mem.1

/-- A bijection near a map that is almost surjective: let `F : α → β` be a map of metric spaces
with `d(F a, F a') ≤ K d(a, a') + c` for all `a`, `a'`, and let `G : β → α` be a map for which
`F (G b)` is within `c` of `b` for all `b`. If every open ball of radius `δ` in `β` has at least
the cardinality of `α`, and every open ball of radius `δ` in `α` has at least the cardinality of
`β`, then there is a bijection `h : α → β` with `d(F a, h a) ≤ K δ + 2 c + δ` for all `a`. -/
theorem Metric.exists_bijective_forall_dist_le {α : Type u} {β : Type v} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {F : α → β} {G : β → α} {K c δ : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hδ : 0 < δ) (hF : ∀ a a', dist (F a) (F a') ≤ K * dist a a' + c)
    (hG : ∀ b, dist (F (G b)) b ≤ c)
    (hα : ∀ b : β,
      Cardinal.lift.{v} (Cardinal.mk α) ≤ Cardinal.lift.{u} (Cardinal.mk (Metric.ball b δ)))
    (hβ : ∀ a : α,
      Cardinal.lift.{u} (Cardinal.mk β) ≤ Cardinal.lift.{v} (Cardinal.mk (Metric.ball a δ))) :
    ∃ h : α → β, Function.Bijective h ∧ ∀ a, dist (F a) (h a) ≤ K * δ + 2 * c + δ := by
  obtain ⟨f, hf, hfmem⟩ := Cardinal.exists_injective_forall_mem
    (fun a => Metric.ball (F a) δ) fun a => hα (F a)
  obtain ⟨g, hg, hgmem⟩ := Cardinal.exists_injective_forall_mem
    (fun b => Metric.ball (G b) δ) fun b => hβ (G b)
  refine Function.Embedding.schroeder_bernstein_of_rel hf hg
    (fun a b => dist (F a) b ≤ K * δ + 2 * c + δ) (fun a => ?_) fun b => ?_
  · have h1 : dist (f a) (F a) < δ := hfmem a
    have h2 : 0 ≤ K * δ := mul_nonneg hK hδ.le
    rw [dist_comm]
    linarith
  · have h1 : dist (g b) (G b) < δ := hgmem b
    have h2 : K * dist (g b) (G b) ≤ K * δ := mul_le_mul_of_nonneg_left h1.le hK
    have h3 := hF (g b) (G b)
    have h4 := dist_triangle (F (g b)) (F (G b)) b
    linarith [hG b]
