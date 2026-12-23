/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Jordan.Eilenberg

/-!
# Components off disjoint curves

Two points of the plane that no one of finitely many disjoint compact sets separates are not
separated by all of them together.  For Jordan curves the sides may be told by signs.

## Main results

* `Jordan.mem_connectedComponentIn_compl_iUnion`
* `Jordan.mem_connectedComponentIn_of_sign_eq`
-/

open Set Filter Topology

namespace Jordan

/-- In the plane finitely many disjoint compact sets, none of which separates two points, do not
separate them together. -/
theorem mem_connectedComponentIn_compl_iUnion {ι : Type*} [Finite ι] {K : ι → Set ℂ}
    (hK : ∀ j, IsCompact (K j)) (hdis : Pairwise fun j k => Disjoint (K j) (K k)) {a b : ℂ}
    (h : ∀ j, b ∈ connectedComponentIn (K j)ᶜ a) :
    b ∈ connectedComponentIn (⋃ j, K j)ᶜ a := by
  classical
  suffices hall : ∀ s : Finset ι, b ∈ connectedComponentIn (⋃ j ∈ s, K j)ᶜ a by
    cases nonempty_fintype ι
    simpa using hall Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    refine mem_connectedComponentIn_union (hK i) (s.isCompact_biUnion fun j _ => hK j)
      ?_ (h i) ih
    have : K i ∩ ⋃ j ∈ s, K j = ∅ := by
      refine disjoint_iff_inter_eq_empty.1 (disjoint_iUnion₂_right.2 fun j hj => hdis ?_)
      rintro rfl
      exact hi hj
    rw [this]
    exact isPreconnected_empty

/-- A function to signs which is locally constant off a Jordan curve and not constant tells its
two sides apart. -/
theorem mem_connectedComponentIn_of_sign_eq {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) {g : ℂ → ℤˣ} (hg : ∀ z ∉ range γ, ∀ᶠ w in 𝓝 z, g w = g z)
    (hne : ∃ z w, z ∉ range γ ∧ w ∉ range γ ∧ g z ≠ g w) {a b : ℂ} (ha : a ∉ range γ)
    (hb : b ∉ range γ) (hab : g a = g b) : b ∈ connectedComponentIn (range γ)ᶜ a := by
  have hconst : ∀ {x y}, y ∈ connectedComponentIn (range γ)ᶜ x → g y = g x := by
    intro x y hy
    exact isPreconnected_connectedComponentIn.constant
      (fun w hw => (continuousAt_const.congr (Filter.EventuallyEq.symm
        (hg w (connectedComponentIn_subset _ _ hw)))).continuousWithinAt) hy
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩))
  by_contra hn
  obtain ⟨z, w, hz, hw, hzw⟩ := hne
  have key : ∀ x ∉ range γ, g x = g a := by
    intro x hx
    have two : ∀ {p q r : ℂ}, p ∉ range γ → q ∉ range γ → r ∉ range γ →
        q ∉ connectedComponentIn (range γ)ᶜ p → r ∈ connectedComponentIn (range γ)ᶜ p ∨
          r ∈ connectedComponentIn (range γ)ᶜ q := by
      intro p q r hp hq hr hpq
      have hself := mem_connectedComponentIn (x := r) (F := (range γ)ᶜ) hr
      have hq' := mem_connectedComponentIn (x := q) (F := (range γ)ᶜ) hq
      rcases connectedComponentIn_compl_range hγ hinj hp with e1 | e1 <;>
        rcases connectedComponentIn_compl_range hγ hinj hq with e2 | e2 <;>
        rcases connectedComponentIn_compl_range hγ hinj hr with e3 | e3 <;>
        simp only [e1, e2, e3] at hpq hself hq' ⊢ <;> first
          | exact Or.inl hself
          | exact Or.inr hself
          | exact absurd hq' hpq
    rcases two ha hb hx hn with h | h
    · exact hconst h
    · exact (hconst h).trans hab.symm
  exact hzw ((key z hz).trans (key w hw).symm)

end Jordan
