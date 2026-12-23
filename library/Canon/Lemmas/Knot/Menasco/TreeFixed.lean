/-
Two elliptic elements of a group acting on a tree and a central power of their quotient.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Elliptic elements with a common fixed vertex

Two elements of a group acting on a tree that fix vertices, but none in common, move the nearest
of their fixed vertices apart in turn, so no positive power of their quotient carries a fixed
vertex of the one back to its fixed set.  In particular, when such a power commutes with the
first element the two have a common fixed vertex.

## Main results

* `SimpleGraph.IsTree.exists_common_fixed`: a common fixed vertex.
-/

namespace SimpleGraph.IsTree

variable {V G : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- If `x` and `y` fix vertices and a positive power of `y * x⁻¹` commutes with `x`, then `x`
and `y` fix a common vertex. -/
theorem exists_common_fixed (hT : T.IsTree)
    (hG : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v)) {x y : G} {v₀ w₀ : V}
    (hx : x • v₀ = v₀) (hy : y • w₀ = w₀) {k : ℕ} (hk : 0 < k)
    (hc : Commute ((y * x⁻¹) ^ k) x) : ∃ u : V, x • u = u ∧ y • u = u := by
  classical
  by_contra hne
  push Not at hne
  -- a shortest path between the fixed sets
  have hex : ∃ m, ∃ v w, x • v = v ∧ y • w = w ∧ ∃ p : T.Walk v w, p.IsPath ∧ p.length = m := by
    obtain ⟨p, hp⟩ := (hT.1.preconnected v₀ w₀).exists_isPath
    exact ⟨_, v₀, w₀, hx, hy, p, hp, rfl⟩
  obtain ⟨v, w, hv, hw, p, hp, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ {v' w'} (q : T.Walk v' w'), q.IsPath → x • v' = v' → y • w' = w' →
      p.length ≤ q.length := fun q hq hv' hw' =>
    hlen ▸ Nat.find_min' hex ⟨_, _, hv', hw', q, hq, rfl⟩
  have hnil : ¬p.Nil := fun h => hne v hv (by
    have := h.eq
    subst this
    exact hw)
  let act : G → (T →g T) := fun g => ⟨(g • ·), fun h => hG g _ _ h⟩
  have hfirst : x • p.snd ≠ p.snd := fun h => by
    have := hmin p.tail hp.tail h hw
    rw [← Walk.length_tail_add_one hnil] at this
    omega
  have hlast : y • p.penultimate ≠ p.penultimate := fun h => by
    have := hmin p.dropLast hp.dropLast hv h
    rw [← Walk.length_dropLast_add_one hnil] at this
    omega
  let A : Set V := {u | ∀ q : T.Walk v u, q.IsPath → q.edges.head? ≠ some s(v, p.snd)}
  let B : Set V := {u | ∀ q : T.Walk w u, q.IsPath → q.edges.head? ≠ some s(w, p.penultimate)}
  have hhead : p.edges.head? = some s(v, p.snd) := by
    cases p with
    | nil => exact absurd Walk.Nil.nil hnil
    | cons h q => simp [Walk.edges_cons]
  have hrev : p.reverse.edges.head? = some s(w, p.penultimate) := by
    have h : ¬p.reverse.Nil := by simpa using hnil
    revert h
    rw [← Walk.snd_reverse]
    generalize p.reverse = r
    intro h
    cases r with
    | nil => exact absurd Walk.Nil.nil h
    | cons h' q => simp [Walk.edges_cons]
  have hedges : ∀ {a b} (q : T.Walk a b) (e : Sym2 V), q.edges.head? = some e →
      q.reverse.edges.getLast? = some e := fun q e h => by
    rw [Walk.edges_reverse, List.getLast?_reverse, h]
  have hcat : ∀ {a b u} (r : T.Walk a b) (q : T.Walk b u) (e : Sym2 V), r.IsPath → q.IsPath →
      r.edges.getLast? = some e → q.edges.head? ≠ some e → (r.append q).IsPath := by
    intro a b u r q e hr hq hre hqe
    rw [hT.isAcyclic.isPath_iff_isChain, Walk.edges_append, List.isChain_append]
    refine ⟨(hT.isAcyclic.isPath_iff_isChain r).1 hr, (hT.isAcyclic.isPath_iff_isChain q).1 hq,
      fun a ha b hb => ?_⟩
    rw [Option.mem_def] at ha hb
    rintro rfl
    exact hqe (hb.trans (ha.symm.trans hre))
  have huniq : ∀ {a b} (q q' : T.Walk a b), q.IsPath → q'.IsPath → q = q' := fun q q' hq hq' =>
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨q, hq⟩ ⟨q', hq'⟩)
  -- an element fixing one end carries the far side to the side away from the path
  have hyA : ∀ {u}, u ∈ A → y • u ∈ B := by
    intro u hu q hq
    obtain ⟨r, hr⟩ := (hT.1.preconnected v u).exists_isPath
    have hpath := hcat p.reverse r _ hp.reverse hr (hedges p _ hhead) (hu r hr)
    have hm : ((p.reverse.append r).map (act y)).IsPath := hpath.map (MulAction.injective y)
    rw [← huniq _ q ((Walk.isPath_copy _ (show act y w = w from hw) rfl).2 hm) hq]
    simp only [Walk.edges_copy, Walk.edges_map, Walk.edges_append, List.head?_map]
    rw [List.head?_append, hrev, Option.some_or, Option.map_some, Ne, Option.some.injEq]
    intro h
    change Sym2.map (y • ·) s(w, p.penultimate) = _ at h
    rw [Sym2.map_mk, hw] at h
    exact hlast (Sym2.congr_right.1 h)
  have hxB : ∀ {u}, u ∈ B → x⁻¹ • u ∈ A := by
    intro u hu q hq
    obtain ⟨r, hr⟩ := (hT.1.preconnected w u).exists_isPath
    have hlast' : p.edges.getLast? = some s(w, p.penultimate) := by
      have := hedges p.reverse _ hrev
      rwa [Walk.reverse_reverse] at this
    have hpath := hcat p r _ hp hr hlast' (hu r hr)
    have hv' : act x⁻¹ v = v := inv_smul_eq_iff.2 hv.symm
    have hm : ((p.append r).map (act x⁻¹)).IsPath := hpath.map (MulAction.injective x⁻¹)
    rw [← huniq _ q ((Walk.isPath_copy _ hv' rfl).2 hm) hq]
    simp only [Walk.edges_copy, Walk.edges_map, Walk.edges_append, List.head?_map]
    rw [List.head?_append, hhead, Option.some_or, Option.map_some, Ne, Option.some.injEq]
    intro h
    change Sym2.map (x⁻¹ • ·) s(v, p.snd) = _ at h
    rw [Sym2.map_mk, inv_smul_eq_iff.2 hv.symm] at h
    exact hfirst (inv_smul_eq_iff.1 (Sym2.congr_right.1 h)).symm
  have hvA : v ∈ A := fun q hq => by
    rw [huniq q Walk.nil hq (by simp)]
    simp
  have hiter : ∀ m : ℕ, (y * x⁻¹) ^ (m + 1) • v ∈ B := by
    intro m
    induction m with
    | zero =>
      rw [pow_one, mul_smul, inv_smul_eq_iff.2 hv.symm]
      exact hyA hvA
    | succ m ih =>
      rw [pow_succ', mul_smul, mul_smul]
      exact hyA (hxB ih)
  -- the power keeps the fixed set of `x`, to which the path is the only way back
  set u := (y * x⁻¹) ^ k • v
  have hxu : x • u = u := by rw [← mul_smul, ← hc.eq, mul_smul, hv]
  have huB : u ∈ B := by
    have := hiter (k - 1)
    rwa [Nat.sub_add_cancel hk] at this
  obtain ⟨r, hr⟩ := (hT.1.preconnected w u).exists_isPath
  have hlast' : p.edges.getLast? = some s(w, p.penultimate) := by
    have := hedges p.reverse _ hrev
    rwa [Walk.reverse_reverse] at this
  have hpath := hcat p r _ hp hr hlast' (huB r hr)
  have hm : (((p.append r).map (act x)).copy (show act x v = v from hv) hxu).IsPath :=
    (Walk.isPath_copy _ _ _).2 (hpath.map (MulAction.injective x))
  have h := congrArg (fun q => q.edges.head?) (huniq _ _ hm hpath)
  simp only [Walk.edges_copy, Walk.edges_map, Walk.edges_append, List.head?_map,
    List.head?_append, hhead, Option.some_or, Option.map_some, Option.some.injEq] at h
  change Sym2.map (x • ·) s(v, p.snd) = _ at h
  rw [Sym2.map_mk, hv] at h
  exact hfirst (Sym2.congr_right.1 h)

end SimpleGraph.IsTree
