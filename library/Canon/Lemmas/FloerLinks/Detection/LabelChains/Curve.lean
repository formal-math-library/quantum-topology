/-
A closed lattice chain with values at most one as a lattice curve.
-/
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Coboundary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Curves from closed chains

An antisymmetric function on the oriented lattice edges, supported on finitely many vertices,
with values at most one, with no divergence and with at most one edge leaving each vertex, is the
chain of a lattice curve.  Boundaries of squares have no divergence, so the boundary of a chain
of squares is a curve as soon as it has valence at most two.

## Main results

* `FloerLinks.Detection.exists_isCurve_of_chain`: the curve of a closed chain.
* `FloerLinks.Detection.sum_boundary_snd`: boundaries have no divergence.
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The total of an edge at a vertex. -/
theorem sum_edgeChain {V : Finset Vertex} {a b : Vertex} (ha : a ∈ V) (hb : b ∈ V) (u : Vertex) :
    ∑ v ∈ V, edgeChain a b u v = (if u = a then 1 else 0) - (if u = b then 1 else 0) := by
  classical
  simp only [edgeChain, Finset.sum_sub_distrib, ite_and]
  by_cases h₁ : u = a <;> by_cases h₂ : u = b <;> simp [h₁, h₂, ha, hb]

/-- Boundaries of squares have no divergence. -/
theorem sum_boundary_snd {V : Finset Vertex} {s : Square}
    (h : s.base ∈ V ∧ s.middle₁ ∈ V ∧ s.middle₂ ∈ V ∧ s.top ∈ V) (u : Vertex) :
    ∑ v ∈ V, s.boundary u v = 0 := by
  simp only [Square.boundary, Finset.sum_add_distrib]
  rw [sum_edgeChain h.1 h.2.1, sum_edgeChain h.2.1 h.2.2.2, sum_edgeChain h.2.2.2 h.2.2.1,
    sum_edgeChain h.2.2.1 h.1]
  ring

/-- **A closed chain of valence two is a curve.** -/
theorem exists_isCurve_of_chain (f : Vertex → Vertex → ℤ) (V : Finset Vertex)
    (hswap : ∀ u v, f v u = -f u v) (hsupp : ∀ u v, f u v ≠ 0 → u ∈ V ∧ Adjacent u v)
    (hone : ∀ u v, f u v ≤ 1) (hout : ∀ u v w, f u v = 1 → f u w = 1 → v = w)
    (hdiv : ∀ u, ∑ v ∈ V, f u v = 0) :
    ∃ (S : Finset Vertex) (next : Equiv.Perm Vertex), IsCurve S next ∧
      (∀ u v, f u v = curveChain S next u v) ∧ ∀ u, u ∈ S ↔ ∃ v, f u v ≠ 0 := by
  classical
  have hsupp' : ∀ u v, f u v ≠ 0 → v ∈ V := fun u v h =>
    (hsupp v u (by rw [hswap]; exact neg_ne_zero.2 h)).1
  have hlow : ∀ u v, -1 ≤ f u v := fun u v => by
    have := hone v u
    rw [hswap] at this
    omega
  -- an edge that comes in is continued by one that goes out, and conversely
  have hcont : ∀ u v, f u v ≠ 0 → ∃ w, f u w = 1 := fun u v hv => by
    by_contra hn
    push Not at hn
    have hle : ∀ w ∈ V, f u w ≤ 0 := fun w _ => by
      have := hone u w
      have := hn w
      omega
    exact hv ((Finset.sum_eq_zero_iff_of_nonpos hle).1 (hdiv u) v (hsupp' u v hv))
  -- at most one edge comes in
  have hin : ∀ u v w, f v u = 1 → f w u = 1 → v = w := fun u v w hv hw => by
    by_contra hne
    have hv' : f u v = -1 := by rw [hswap, hv]
    have hw' : f u w = -1 := by rw [hswap, hw]
    obtain ⟨o, ho⟩ := hcont u v (by omega)
    have hsub : ({v, w, o} : Finset Vertex) ⊆ V := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hsupp' u v (by omega), hsupp' u w (by omega), hsupp' u o (by omega)⟩
    have hsum := Finset.sum_sdiff hsub (f := f u)
    rw [hdiv, Finset.sum_insert (by simp [hne]; rintro rfl; omega),
      Finset.sum_insert (by simp; rintro rfl; omega), Finset.sum_singleton, hv', hw', ho] at hsum
    have : ∑ x ∈ V \ {v, w, o}, f u x ≤ 0 := Finset.sum_nonpos fun x hx => by
      have := hone u x
      by_contra hc
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hx.2.2.2 (hout u x o (by omega) ho)
    omega
  set S := V.filter fun u => ∃ v, f u v = 1
  have hSiff : ∀ u, u ∈ S ↔ ∃ v, f u v ≠ 0 := fun u => by
    simp only [S, Finset.mem_filter]
    refine ⟨fun ⟨_, v, hv⟩ => ⟨v, by omega⟩, fun ⟨v, hv⟩ => ⟨(hsupp u v hv).1, hcont u v hv⟩⟩
  choose succ hsucc using fun u : S => (Finset.mem_filter.1 u.2).2
  have hmem : ∀ u : S, succ u ∈ S := fun u =>
    (hSiff _).2 ⟨u, by rw [hswap, hsucc u]; decide⟩
  let e : S → S := fun u => ⟨succ u, hmem u⟩
  have he : Function.Injective e := fun u v h => Subtype.ext
    (hin (succ u) u v (hsucc u) (by
      have : succ u = succ v := congrArg Subtype.val h
      rw [this]
      exact hsucc v))
  let next : Equiv.Perm Vertex := Equiv.Perm.ofSubtype
    (Equiv.ofBijective e (Finite.injective_iff_bijective.1 he))
  have hnext : ∀ u (hu : u ∈ S), next u = succ ⟨u, hu⟩ := fun u hu =>
    (Equiv.Perm.ofSubtype_apply_of_mem _ hu).trans rfl
  have hoff : ∀ u, u ∉ S → next u = u := fun u hu => Equiv.Perm.ofSubtype_apply_of_not_mem _ hu
  have hiff : ∀ u v, (u ∈ S ∧ next u = v) ↔ f u v = 1 := fun u v => by
    refine ⟨fun ⟨hu, huv⟩ => huv ▸ (hnext u hu ▸ hsucc ⟨u, hu⟩), fun h => ?_⟩
    have hu : u ∈ S := (hSiff u).2 ⟨v, by omega⟩
    exact ⟨hu, (hnext u hu).trans (hout u _ v (hsucc ⟨u, hu⟩) h)⟩
  have hstep : ∀ u ∈ S, f u (next u) = 1 := fun u hu => (hiff u _).1 ⟨hu, rfl⟩
  refine ⟨S, next, ⟨fun v => ⟨fun hv => (hnext v hv).symm ▸ hmem _, fun hv => ?_⟩,
    fun v hv => (hsupp v _ (by rw [hstep v hv]; decide)).2, fun v hv e => ?_⟩,
    fun u v => ?_, hSiff⟩
  · by_contra hn
    rw [hoff v hn] at hv
    exact hn hv
  · have h₁ := hstep v hv
    have h₂ := hstep (next v) ((hSiff _).2 ⟨v, by rw [hswap, h₁]; decide⟩)
    rw [e, hswap, h₁] at h₂
    omega
  · have := hone u v
    have := hlow u v
    have := hswap u v
    simp only [curveChain, hiff]
    split_ifs <;> omega

end FloerLinks.Detection
