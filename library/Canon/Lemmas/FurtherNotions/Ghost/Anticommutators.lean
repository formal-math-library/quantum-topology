/-
Words in operators with scalar anticommutators.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Words in operators with scalar anticommutators

Let the elements of a module act linearly on a vector space, with anticommutators that are numbers.
A linear form is determined by its value on one vector `D` if each element is the sum of one whose
image the form kills and one that kills `D`, and if the words applied to `D` span the space.

## Main results

* `FurtherNotions.Ghost.HasAnticommutators.apply_prod_eq_zero`: the words in all elements.
* `FurtherNotions.Ghost.HasAnticommutators.mem_of_prod_mem`: the way back from a word to the vector.
-/

namespace FurtherNotions.Ghost

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The operators `a x` have the anticommutators `B x y`. -/
def HasAnticommutators (a : W →ₗ[K] Module.End K V) (B : W → W → K) : Prop :=
  ∀ x y v, a x (a y v) + a y (a x v) = B x y • v

namespace HasAnticommutators

variable {a : W →ₗ[K] Module.End K V} {B : W → W → K} (h : HasAnticommutators a B)

include h

/-- An operator which kills a vector and anticommutes with the letters of a word kills the word. -/
theorem apply_prod_of_forall {x : W} {v : V} (hx : a x v = 0) {l : List W}
    (hl : ∀ y ∈ l, B x y = 0) : a x ((l.map a).prod v) = 0 := by
  induction l with
  | nil => simpa using hx
  | cons y l ih =>
    have h1 := h x y ((l.map a).prod v)
    rw [hl y List.mem_cons_self, zero_smul, ih fun z hz => hl z (List.mem_cons_of_mem _ hz),
      map_zero, add_zero] at h1
    simpa using h1

/-- A word is zero if one of its letters kills the vector and anticommutes with the others. -/
theorem prod_eq_zero_of_mem {y : W} {v : V} (hy : a y v = 0) {l : List W} (hyl : y ∈ l)
    (hl : ∀ z ∈ l, B y z = 0) : (l.map a).prod v = 0 := by
  induction l with
  | nil => simp at hyl
  | cons z l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rcases List.mem_cons.1 hyl with rfl | hyl
    · exact h.apply_prod_of_forall hy fun z hz => hl z (List.mem_cons_of_mem _ hz)
    · rw [ih hyl fun z hz => hl z (List.mem_cons_of_mem _ hz), map_zero]

/-- A letter which anticommutes with a word and is in it kills the word. -/
theorem apply_prod_of_mem [NeZero (2 : K)] {y : W} {l : List W} (hyl : y ∈ l)
    (hl : ∀ z ∈ l, B y z = 0) (v : V) : a y ((l.map a).prod v) = 0 := by
  induction l with
  | nil => simp at hyl
  | cons z l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    have h1 := h y z ((l.map a).prod v)
    rw [hl z List.mem_cons_self, zero_smul] at h1
    rcases List.mem_cons.1 hyl with rfl | hyl
    · rw [← two_smul K] at h1
      rw [← inv_smul_smul₀ (NeZero.ne (2 : K)) (a y _), h1, smul_zero]
    · rwa [ih hyl fun z hz => hl z (List.mem_cons_of_mem _ hz), map_zero, add_zero] at h1

/-- A linear form which kills the image of one letter of a word, which anticommutes with the others,
kills the word. -/
theorem apply_prod_eq_zero_of_mem {y : W} {l : List W} (hyl : y ∈ l) (hl : ∀ z ∈ l, B y z = 0)
    {e : Module.Dual K V} (he : ∀ v, e (a y v) = 0) (v : V) : e ((l.map a).prod v) = 0 := by
  induction l generalizing e with
  | nil => simp at hyl
  | cons z l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rcases List.mem_cons.1 hyl with rfl | hyl
    · exact he _
    · refine ih hyl (fun z hz => hl z (List.mem_cons_of_mem _ hz)) (e := e ∘ₗ a z) fun v => ?_
      have h1 := congrArg e (h y z v)
      rw [hl z List.mem_cons_self, zero_smul, map_zero, map_add, he, zero_add] at h1
      exact h1

/-- An operator which kills a vector shortens the words applied to it. -/
theorem apply_prod_mem_span {x : W} {v : V} (hx : a x v = 0) (l : List W) :
    a x ((l.map a).prod v) ∈
      Submodule.span K {u | ∃ s : List W, s.length < l.length ∧ u = (s.map a).prod v} := by
  induction l with
  | nil => simp [hx]
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
      eq_sub_of_add_eq (h x y ((l.map a).prod v))]
    refine sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, by simp, rfl⟩)) ?_
    refine (Submodule.span_le (p := (Submodule.span K _).comap (a y))).2 ?_ ih
    rintro _ ⟨s, hs, rfl⟩
    exact Submodule.subset_span ⟨y :: s, by simpa using hs, by simp⟩

/-- **A linear form is determined by its value on one vector**, on the words applied to it, if each
letter is the sum of one whose image it kills and one which kills the vector. -/
theorem apply_prod_eq_zero {e : Module.Dual K V} {v : V} (hev : e v = 0)
    (hx : ∀ x, ∃ y, (∀ u, e (a y u) = 0) ∧ a (x - y) v = 0) (l : List W) :
    e ((l.map a).prod v) = 0 := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  subst hn
  cases l with
  | nil => simpa using hev
  | cons x l =>
    obtain ⟨y, hy, hxy⟩ := hx x
    have h1 : a x = a y + a (x - y) := by rw [← map_add, add_sub_cancel]
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, h1, LinearMap.add_apply, map_add, hy,
      zero_add]
    refine (Submodule.span_le (p := LinearMap.ker e)).2 ?_ (h.apply_prod_mem_span hxy l)
    rintro _ ⟨s, hs, rfl⟩
    exact ih _ (hs.trans (by simp)) s rfl

/-- **The way back**: a subspace stable under the operators which contains a word applied to a
vector contains the vector, if each letter has a partner which kills the vector and anticommutes
with the letters on its right, but not with its own. -/
theorem mem_of_prod_mem {M : Submodule K V} (hM : ∀ x, ∀ u ∈ M, a x u ∈ M) {v : V}
    {l : List (W × W)} (hv : ∀ p ∈ l, a p.1 v = 0) (hp : ∀ p ∈ l, B p.1 p.2 ≠ 0)
    (hl : l.Pairwise fun p q => B p.1 q.2 = 0)
    (hm : ((l.map Prod.snd).map a).prod v ∈ M) : v ∈ M := by
  induction l with
  | nil => simpa using hm
  | cons p l ih =>
    rw [List.pairwise_cons] at hl
    refine ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
      (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hl.2 ?_
    set u := ((l.map Prod.snd).map a).prod v
    have h0 : a p.1 u = 0 := h.apply_prod_of_forall (hv p List.mem_cons_self) fun y hy => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      exact hl.1 q hq
    have h1 := h p.1 p.2 u
    rw [h0, map_zero, add_zero] at h1
    have h2 : a p.1 (a p.2 u) ∈ M := hM _ _ hm
    rw [h1] at h2
    exact (M.smul_mem_iff (hp p List.mem_cons_self)).1 h2

end HasAnticommutators

end FurtherNotions.Ghost
