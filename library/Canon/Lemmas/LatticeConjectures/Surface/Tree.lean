/-
A dual spanning forest of a set of faces and the forest of edges that is left over.
-/
import Canon.CombinatorialMap.Branching
import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Lemmas.LatticeConjectures.Surface.Kills
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Trees in a set of faces whose cycles bound

Let `H` be a set of faces of a combinatorial map that contains no whole component of the surface.
Then the faces of `H` can be ordered, each with a parent edge on its boundary whose other side is
an earlier face of `H` or, for one face in each piece of `H`, a face outside. If moreover every
cycle modulo two on the edges of `H` bounds a chain of faces of `H`, the edges of `H` that are
no parent edges form a forest, so a set of them without free ends, or with at most one free end
in each of its pieces, is empty.

## Main results

* `LatticeConjectures.Surface.exists_parents`: the parent edges and the order.
* `LatticeConjectures.Surface.eq_empty_of_no_free_end`: the left-over edges form a forest.
* `LatticeConjectures.Surface.mem_of_two_of_three`: a property of darts that holds on the parent
  edges and on the edges leading out of `H`, one left free in each piece, and that passes from
  two darts of a vertex to the third, holds on all darts at the vertices of `H`.
-/

namespace LatticeConjectures.Surface

open CombinatorialMapB

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- Two faces are linked in `H` when a chain of faces of `H` leads from the one to the other,
each sharing an edge with the next. -/
def Linked (H : Set F) : F → F → Prop :=
  Relation.ReflTransGen fun p q => p ∈ H ∧ q ∈ H ∧ ∃ d, M.face d = p ∧ M.face (M.flip d) = q

/-- The chain modulo two of a list of darts, as a function on the darts that takes equal values
on the two darts of an edge. -/
noncomputable def dartChain (γ : List D) (d : D) : ZMod 2 :=
  haveI : DecidableEq D := Classical.decEq D
  (γ.map fun x => (if d = x then 1 else 0) + if d = M.flip x then 1 else 0).sum

variable {M}

/-- Being linked in `H` is symmetric. -/
theorem Linked.symm {H : Set F} {p q : F} (h : Linked M H p q) : Linked M H q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨hp, hq, d, rfl, rfl⟩ := h
    exact Relation.ReflTransGen.head ⟨hq, hp, M.flip d, rfl, by rw [M.flip_flip]⟩ ih

/-- A face of `H` is linked only to faces of `H`. -/
theorem Linked.mem {H : Set F} {p q : F} (h : Linked M H p q) (hp : p ∈ H) : q ∈ H := by
  induction h with
  | refl => exact hp
  | tail _ h _ => exact h.2.1

/-- When every component that meets `H` has a face outside `H`, each piece of `H` has an edge
whose other side is outside `H`. -/
theorem exists_exit {H : Set F}
    (hout : ∀ d, M.face d ∈ H → ∃ s ∈ Subgroup.closure {M.rot, M.flip}, M.face (s d) ∉ H)
    {p : F} (hp : p ∈ H) : ∃ d, Linked M H p (M.face d) ∧ M.face (M.flip d) ∉ H := by
  by_contra hno
  push Not at hno
  obtain ⟨d₀, rfl⟩ := M.face_surjective p
  obtain ⟨s, hs, hsd⟩ := hout d₀ hp
  have hflip : ∀ d, Linked M H (M.face d₀) (M.face d) →
      Linked M H (M.face d₀) (M.face (M.flip d)) := fun d hd =>
    hd.tail ⟨hd.mem hp, hno d hd, d, rfl, rfl⟩
  have hrot : ∀ d, Linked M H (M.face d₀) (M.face d) →
      Linked M H (M.face d₀) (M.face (M.rot d)) := fun d hd => by
    have h1 : M.face (M.flip (M.rot d)) = M.face d := by
      rw [face_flip_eq, Equiv.symm_apply_apply]
    rw [← h1] at hd
    have h2 := hflip _ hd
    rwa [M.flip_flip] at h2
  have hrot' : ∀ d, Linked M H (M.face d₀) (M.face d) →
      Linked M H (M.face d₀) (M.face (M.rot.symm d)) := fun d hd => by
    rw [← face_flip_eq]
    exact hflip d hd
  have key : ∀ g ∈ Subgroup.closure {M.rot, M.flip}, ∀ d,
      Linked M H (M.face d₀) (M.face d) ↔ Linked M H (M.face d₀) (M.face (g d)) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      intro d
      rcases hx with rfl | hx
      · exact ⟨hrot d, fun h => by simpa using hrot' _ h⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨hflip d, fun h => by simpa [M.flip_flip] using hflip _ h⟩
    | one => intro d; rfl
    | mul x y _ _ hx hy => intro d; exact (hy d).trans (hx (y d))
    | inv x _ hx =>
      intro d
      have h := hx (x⁻¹ d)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
      exact h.symm
  exact hsd (((key s hs d₀).1 Relation.ReflTransGen.refl).mem hp)

/-- Chains of linked faces are counted by their length. -/
theorem Linked.exists_chain {H : Set F} {r p : F} (h : Linked M H r p) :
    ∃ n : ℕ, ∃ f : ℕ → F, f 0 = r ∧ f n = p ∧
      ∀ i < n, f (i + 1) ∈ H ∧ ∃ d, M.face d = f (i + 1) ∧ M.face (M.flip d) = f i := by
  induction h with
  | refl => exact ⟨0, fun _ => r, rfl, rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | @tail a b _ h ih =>
    obtain ⟨n, f, hf0, hfn, hf⟩ := ih
    obtain ⟨-, hb, d, hda, hdb⟩ := h
    refine ⟨n + 1, fun i => if i ≤ n then f i else b, by simp [hf0], by simp, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i n with hin | hin
    · simp only [show i + 1 ≤ n by omega, show i ≤ n by omega, if_true]
      exact hf i hin
    · have hi' : i = n := by omega
      subst hi'
      simp only [le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false, hfn]
      exact ⟨hb, M.flip d, hdb, by rw [M.flip_flip]; exact hda⟩

/-- Given a root for each piece of `H`, a distance from the roots and, away from them, an edge of
`H` to a face that is nearer. -/
theorem exists_dist {H : Set F} {root : F → D}
    (hrootEq : ∀ {p q : F}, Linked M H p q → root p = root q)
    (hroot : ∀ p ∈ H, Linked M H p (M.face (root p))) :
    ∃ dist : F → ℕ, (∀ p ∈ H, dist p = 0 → p = M.face (root p)) ∧
      ∀ p ∈ H, dist p ≠ 0 →
        ∃ d, M.face d = p ∧ M.face (M.flip d) ∈ H ∧ dist (M.face (M.flip d)) < dist p := by
  classical
  have hchain : ∀ p, ∃ n : ℕ, ∃ f : ℕ → F, p ∈ H → f 0 = M.face (root p) ∧ f n = p ∧
      ∀ i < n, f (i + 1) ∈ H ∧ ∃ d, M.face d = f (i + 1) ∧ M.face (M.flip d) = f i := by
    intro p
    by_cases hp : p ∈ H
    · obtain ⟨n, f, h⟩ := (hroot p hp).symm.exists_chain
      exact ⟨n, f, fun _ => h⟩
    · exact ⟨0, fun _ => p, fun h => absurd h hp⟩
  let dist : F → ℕ := fun p => Nat.find (hchain p)
  refine ⟨dist, fun p hp h0 => ?_, fun p hp h0 => ?_⟩
  · obtain ⟨f, hf⟩ := Nat.find_spec (hchain p)
    obtain ⟨h1, h2, -⟩ := hf hp
    change Nat.find (hchain p) = 0 at h0
    rw [h0] at h2
    exact h2.symm.trans h1
  · obtain ⟨f, hf⟩ := Nat.find_spec (hchain p)
    obtain ⟨h1, h2, h3⟩ := hf hp
    change f (dist p) = p at h2
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    obtain ⟨hmem, d, hd1, hd2⟩ := h3 k (by change k < dist p; omega)
    have hd : M.face d = p := by rw [hd1, show k + 1 = dist p by omega, h2]
    have hq : M.face (M.flip d) ∈ H := by
      rw [hd2]
      rcases k with _ | j
      · rw [h1]
        exact (hroot p hp).mem hp
      · exact (h3 j (by change j < dist p; omega)).1
    refine ⟨d, hd, hq, lt_of_le_of_lt (Nat.find_min' _ ⟨f, fun _ => ⟨?_, hd2.symm, fun i hi => ?_⟩⟩)
      (show k < dist p by omega)⟩
    · rw [h1, hrootEq (Relation.ReflTransGen.single ⟨hp, hq, d, hd, rfl⟩)]
    · exact h3 i (by change i < dist p; omega)

/-- **A dual spanning forest.** When every component that meets `H` has a face outside `H`, the
faces of `H` get distinct ranks and each a parent dart `par p` on its boundary, whose other side
is a face of `H` of smaller rank, or, for at most one face in each piece of `H`, a face outside
`H`. In particular `p` lies on one side only of its parent edge, and no face of larger rank has
it on its boundary. -/
theorem exists_parents {H : Set F}
    (hout : ∀ d, M.face d ∈ H → ∃ s ∈ Subgroup.closure {M.rot, M.flip}, M.face (s d) ∉ H) :
    ∃ (rank : F → ℕ) (par : F → D), Set.InjOn rank H ∧ (∀ p, M.face (par p) = p) ∧
      (∀ p ∈ H, M.face (M.flip (par p)) ∈ H → rank (M.face (M.flip (par p))) < rank p) ∧
      ∀ p ∈ H, ∀ q ∈ H, M.face (M.flip (par p)) ∉ H → M.face (M.flip (par q)) ∉ H →
        Linked M H p q → p = q := by
  classical
  have : Finite F := Finite.of_surjective M.face M.face_surjective
  obtain ⟨N, ⟨idx⟩⟩ := Finite.exists_equiv_fin F
  let r : Setoid F := ⟨Linked M H, fun _ => Relation.ReflTransGen.refl, Linked.symm,
    fun h h' => Relation.ReflTransGen.trans h h'⟩
  let rep : F → F := fun p => (Quotient.mk r p).out
  have hrep : ∀ p, Linked M H (rep p) p := fun p => Quotient.mk_out (s := r) p
  choose ext hext using fun x (hx : x ∈ H) => exists_exit hout hx
  have hex : ∀ p, ∃ d, M.face d = p := M.face_surjective
  -- the root of the piece of a face of `H`, with a dart that leads out
  let rootOf : F → D := fun x => if h : x ∈ H then ext x h else (hex x).choose
  let root : F → D := fun p => rootOf (rep p)
  have hrootEq : ∀ {p q : F}, Linked M H p q → root p = root q := fun h =>
    congrArg rootOf (congrArg Quotient.out (Quotient.sound (s := r) h))
  have hroot : ∀ p ∈ H, Linked M H p (M.face (root p)) ∧ M.face (M.flip (root p)) ∉ H := by
    intro p hp
    have h1 : rep p ∈ H := (hrep p).symm.mem hp
    obtain ⟨h3, h4⟩ := hext (rep p) h1
    simp only [root, rootOf, dif_pos h1]
    exact ⟨(hrep p).symm.trans h3, h4⟩
  obtain ⟨dist, hdist, hstep⟩ := exists_dist hrootEq fun p hp => (hroot p hp).1
  choose par₀ hpar₁ hpar₂ hpar₃ using hstep
  let par : F → D := fun p => if hp : p ∈ H then
    (if h0 : dist p = 0 then root p else par₀ p hp h0) else (hex p).choose
  have hparFace : ∀ p, M.face (par p) = p := by
    intro p
    by_cases hp : p ∈ H
    · by_cases h0 : dist p = 0
      · simp only [par, dif_pos hp, dif_pos h0]
        exact (hdist p hp h0).symm
      · simp only [par, dif_pos hp, dif_neg h0]
        exact hpar₁ p hp h0
    · simp only [par, dif_neg hp]
      exact (hex p).choose_spec
  have hparOut : ∀ p ∈ H, M.face (M.flip (par p)) ∉ H → dist p = 0 := by
    intro p hp h
    by_contra h0
    simp only [par, dif_pos hp, dif_neg h0] at h
    exact h (hpar₂ p hp h0)
  refine ⟨fun p => dist p * (N + 1) + (idx p).val, par, fun p hp q hq h => ?_, hparFace,
    fun p hp h => ?_, fun p hp q hq hp' hq' hpq => ?_⟩
  · apply idx.injective
    apply Fin.ext
    have h1 : ((idx p).val + dist p * (N + 1)) % (N + 1) =
        ((idx q).val + dist q * (N + 1)) % (N + 1) := by
      simp only at h
      rw [Nat.add_comm, h, Nat.add_comm]
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  · by_cases h0 : dist p = 0
    · simp only [par, dif_pos hp, dif_pos h0] at h
      exact absurd h (hroot p hp).2
    · simp only [par, dif_pos hp, dif_neg h0]
      have h1 := hpar₃ p hp h0
      have h2 := (idx (M.face (M.flip (par₀ p hp h0)))).isLt
      calc dist (M.face (M.flip (par₀ p hp h0))) * (N + 1) +
            (idx (M.face (M.flip (par₀ p hp h0)))).val
          < dist (M.face (M.flip (par₀ p hp h0))) * (N + 1) + (N + 1) := by omega
        _ = (dist (M.face (M.flip (par₀ p hp h0))) + 1) * (N + 1) := by rw [Nat.succ_mul]
        _ ≤ dist p * (N + 1) := Nat.mul_le_mul_right _ h1
        _ ≤ _ := Nat.le_add_right _ _
  · exact (hdist p hp (hparOut p hp hp')).trans
      ((congrArg M.face (hrootEq hpq)).trans (hdist q hq (hparOut q hq hq')).symm)

variable [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The chain of a list of darts takes equal values on the two darts of an edge. -/
theorem dartChain_flip (γ : List D) (d : D) : dartChain M γ (M.flip d) = dartChain M γ d := by
  classical
  unfold dartChain
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rw [add_comm]
  congr 1
  · simp [M.flip.injective.eq_iff]
  · simp [← M.flip.injective.eq_iff (a := d), M.flip_flip]

omit [Fintype V] [DecidableEq V] in
/-- The chain of a list of darts lives on the edges of its darts. -/
theorem mem_of_dartChain_ne_zero {γ : List D} {d : D} (h : dartChain M γ d ≠ 0) :
    d ∈ γ ∨ M.flip d ∈ γ := by
  classical
  by_contra hno
  push Not at hno
  refine h (List.sum_eq_zero fun a ha => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  rw [if_neg fun hd : d = x => hno.1 (by rw [hd]; exact hx),
    if_neg fun hd : d = M.flip x => hno.2 (by rw [hd, M.flip_flip]; exact hx), add_zero]

omit [Fintype V] in
/-- The chain of an edge path meets each vertex evenly, but for the two ends of the path. -/
theorem sum_dartChain [Fintype D] {γ : List D} {u w : V} (h : M.IsPath γ u w) (v : V) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), dartChain M γ d =
      (if u = v then 1 else 0) + if w = v then 1 else 0 := by
  classical
  induction γ generalizing u with
  | nil =>
    have huw : u = w := h
    simp [dartChain, huw, CharTwo.add_self_eq_zero]
  | cons x γ ih =>
    obtain ⟨hx, hγ⟩ := h
    have h1 : ∀ d, dartChain M (x :: γ) d =
        ((if d = x then 1 else 0) + if d = M.flip x then 1 else 0) + dartChain M γ d :=
      fun d => by simp [dartChain]
    simp only [h1, Finset.sum_add_distrib, ih hγ, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and, ← hx]
    split_ifs <;> decide

omit [Fintype V] [DecidableEq V] in
/-- A vertex on an edge path is where a terminal piece of it starts. -/
theorem exists_suffix {γ : List D} {u w t : V} (h : M.IsPath γ u w)
    (ht : t ∈ γ.map M.vert ++ [w]) : ∃ γ', γ'.Sublist γ ∧ M.IsPath γ' t w := by
  induction γ generalizing u with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.mem_singleton] at ht
    exact ⟨[], List.Sublist.refl _, ht⟩
  | cons x γ ih =>
    by_cases hxt : M.vert x = t
    · exact ⟨x :: γ, List.Sublist.refl _, hxt, h.2⟩
    · simp only [List.map_cons, List.cons_append, List.mem_cons] at ht
      obtain ⟨γ', h₁, h₂⟩ := ih h.2 (ht.resolve_left (Ne.symm hxt))
      exact ⟨γ', h₁.cons x, h₂⟩

omit [Fintype V] [DecidableEq V] in
/-- The vertices along an edge path, read backwards, are those along the path run backwards. -/
theorem isPath_reverse {γ : List D} {u w : V} (h : M.IsPath γ u w) :
    M.IsPath (γ.reverse.map M.flip) w u ∧
      (γ.reverse.map M.flip).map M.vert ++ [u] = (γ.map M.vert ++ [w]).reverse := by
  induction γ generalizing u with
  | nil => exact ⟨Eq.symm h, by simp [show u = w from h]⟩
  | cons x γ ih =>
    obtain ⟨h₁, h₂⟩ := ih h.2
    have hx : M.IsPath [M.flip x] (M.vert (M.flip x)) u :=
      ⟨rfl, show M.vert (M.flip (M.flip x)) = u by rw [M.flip_flip]; exact h.1⟩
    refine ⟨by simpa using isPath_append h₁ hx, ?_⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.reverse_cons, ← h₂, h.1]

omit [Fintype V] in
/-- A simple path in a set of edges without cycles modulo two can be continued at an end at which
a second edge of the set leaves. -/
theorem exists_append_notMem [Fintype D] {U : Set D} (hU : ∀ d ∈ U, M.flip d ∈ U)
    (hnocycle : ∀ z : D → ZMod 2, (∀ d, z (M.flip d) = z d) → (∀ d, z d ≠ 0 → d ∈ U) →
      (∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), z d = 0) → ∀ d, z d = 0)
    {γ : List D} {u w : V} (hne : γ ≠ []) (hγ : M.IsPath γ u w)
    (hnd : (γ.map M.vert ++ [w]).Nodup) (hγU : ∀ d ∈ γ, d ∈ U)
    (hdeg : ∀ d ∈ U, M.vert d = w → ∃ d' ∈ U, M.vert d' = M.vert d ∧ d' ≠ d) :
    ∃ d ∈ U, M.vert d = w ∧ M.vert (M.flip d) ∉ γ.map M.vert ++ [w] := by
  classical
  obtain ⟨hrev, -⟩ := isPath_reverse hγ
  have hl : γ.getLast hne ∈ γ := List.getLast_mem hne
  have hlw : M.vert (M.flip (γ.getLast hne)) = w := by
    rw [show γ.reverse = γ.getLast hne :: γ.dropLast.reverse by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      simp] at hrev
    exact hrev.1
  obtain ⟨d', hd', hvd', hne'⟩ := hdeg _ (hU _ (hγU _ hl)) hlw
  rw [hlw] at hvd'
  refine ⟨d', hd', hvd', fun ht => ?_⟩
  have hapart : ∀ x ∈ γ, M.vert x ≠ w := fun x hx h =>
    (List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem hx) _ (List.mem_singleton.2 rfl) h
  obtain ⟨γ', hsub, hγ'⟩ := exists_suffix hγ ht
  have hcl : M.IsPath (d' :: γ') w w := ⟨hvd', hγ'⟩
  have hz : ∀ x, dartChain M (d' :: γ') x ≠ 0 → x ∈ U := fun x hx => by
    have hmem : ∀ y ∈ d' :: γ', y ∈ U := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [hd', hγU y (hsub.subset hy)]
    rcases mem_of_dartChain_ne_zero hx with h | h
    · exact hmem _ h
    · have := hU _ (hmem _ h)
      rwa [M.flip_flip] at this
  have h0 := hnocycle _ (dartChain_flip _) hz (fun v => by
    rw [sum_dartChain hcl v]; exact CharTwo.add_self_eq_zero _) d'
  have h1 : dartChain M γ' d' = 0 := by
    by_contra h
    rcases mem_of_dartChain_ne_zero h with h | h
    · exact hapart d' (hsub.subset h) hvd'
    · -- the path would run into `w` by the edge of `d'`
      have hx := hsub.subset h
      obtain ⟨s, t, hst⟩ := List.append_of_mem hx
      rcases t with _ | ⟨y, t⟩
      · exact hne' (by simp [hst, M.flip_flip])
      · have hy : M.vert y = w := by
          have aux : ∀ (s : List D) (a : V), M.IsPath (s ++ M.flip d' :: y :: t) a w →
              M.vert y = M.vert (M.flip (M.flip d')) := by
            intro s
            induction s with
            | nil => exact fun a h => h.2.1
            | cons z s ih => exact fun a h => ih _ h.2
          rw [aux s u (hst ▸ hγ), M.flip_flip, hvd']
        exact hapart y (by simp [hst]) hy
  have h3 : dartChain M (d' :: γ') d' = 1 + dartChain M γ' d' := by
    simp [dartChain, (M.flip_ne d').symm]
  rw [h3, h1, add_zero] at h0
  exact one_ne_zero h0

/-- **The edges left over by a dual spanning forest form a forest.** Let every cycle modulo two
on the edges of `H` be the boundary of a chain of faces of `H`, let `rank`, `par` be parents as
in `exists_parents`, and let `U` be a set of edges of `H` none of which is a parent edge. If
every end of `U` outside `X` is met by a second dart of `U`, and no piece of `U` has two vertices
in `X`, then `U` is empty. -/
theorem eq_empty_of_no_free_end [Fintype D] {H : Set F}
    (hcyc : ∀ z : D → ZMod 2, (∀ d, z (M.flip d) = z d) →
      (∀ d, z d ≠ 0 → M.face d ∈ H ∨ M.face (M.flip d) ∈ H) →
      (∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), z d = 0) →
      ∃ m : F → ZMod 2, (∀ p, p ∉ H → m p = 0) ∧
        ∀ d, z d = m (M.face d) + m (M.face (M.flip d)))
    {rank : F → ℕ} {par : F → D} (hpar : ∀ p, M.face (par p) = p)
    (hrank : ∀ p ∈ H, M.face (M.flip (par p)) ∈ H → rank (M.face (M.flip (par p))) < rank p)
    {U : Set D} (hU : ∀ d ∈ U, M.flip d ∈ U)
    (hUH : ∀ d ∈ U, M.face d ∈ H ∨ M.face (M.flip d) ∈ H)
    (htree : ∀ p ∈ H, par p ∉ U)
    {X : Set V} (hX : ∀ x ∈ X, ∀ y ∈ X, Joined M U x y → x = y)
    (hdeg : ∀ d ∈ U, M.vert d ∉ X → ∃ d' ∈ U, M.vert d' = M.vert d ∧ d' ≠ d) : U = ∅ := by
  classical
  have hnocycle : ∀ z : D → ZMod 2, (∀ d, z (M.flip d) = z d) → (∀ d, z d ≠ 0 → d ∈ U) →
      (∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), z d = 0) → ∀ d, z d = 0 := by
    intro z hz hzU hzv
    obtain ⟨m, hm0, hm⟩ := hcyc z hz (fun d hd => hUH d (hzU d hd)) hzv
    have key : ∀ n p, rank p ≤ n → m p = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro p hn
        by_cases hp : p ∈ H
        · have h1 : z (par p) = 0 := by
            by_contra h
            exact htree p hp (hzU _ h)
          rw [hm, hpar] at h1
          by_cases hq : M.face (M.flip (par p)) ∈ H
          · rw [ih _ (lt_of_lt_of_le (hrank p hp hq) hn) _ le_rfl, add_zero] at h1
            exact h1
          · rw [hm0 _ hq, add_zero] at h1
            exact h1
        · exact hm0 p hp
    intro d
    rw [hm, key _ _ le_rfl, key _ _ le_rfl, add_zero]
  by_contra hne
  obtain ⟨d₀, hd₀⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hloop : ∀ d ∈ U, M.vert (M.flip d) ≠ M.vert d := by
    intro d hd hv
    have hz : ∀ x, dartChain M [d] x ≠ 0 → x ∈ U := fun x hx => by
      rcases mem_of_dartChain_ne_zero hx with h | h
      · rw [List.mem_singleton.1 h]; exact hd
      · have := hU _ (List.mem_singleton.1 h ▸ hd)
        rwa [M.flip_flip] at this
    have h1 := hnocycle _ (dartChain_flip _) hz (fun v => by
      rw [sum_dartChain (show M.IsPath [d] (M.vert d) (M.vert d) from ⟨rfl, hv⟩) v]
      exact CharTwo.add_self_eq_zero _) d
    simp [dartChain, (M.flip_ne d).symm] at h1
  let Q : ℕ → Prop := fun n => ∃ (γ : List D) (u w : V), γ.length = n ∧ M.IsPath γ u w ∧
    (γ.map M.vert ++ [w]).Nodup ∧ ∀ d ∈ γ, d ∈ U
  have hbound : ∀ {n}, Q n → n ≤ Fintype.card V := by
    rintro n ⟨γ, u, w, rfl, -, hnd, -⟩
    have h1 := hnd.length_le_card
    simp at h1
    omega
  have hQ1 : Q 1 := ⟨[d₀], M.vert d₀, M.vert (M.flip d₀), rfl, ⟨rfl, rfl⟩,
    by simp [(hloop d₀ hd₀).symm], by simp [hd₀]⟩
  have hspec : Q (Nat.findGreatest Q (Fintype.card V)) := Nat.findGreatest_spec (hbound hQ1) hQ1
  obtain ⟨γ, u, w, hlen, hγ, hnd, hγU⟩ := hspec
  have hmax : ∀ {n}, Q n → n ≤ γ.length := fun hn =>
    hlen ▸ Nat.le_findGreatest (hbound hn) hn
  have hpos : 0 < γ.length := hmax hQ1
  -- an end of a longest simple path in `U` lies in `X`
  have hend : ∀ (γ' : List D) (u' w' : V), γ'.length = γ.length → M.IsPath γ' u' w' →
      (γ'.map M.vert ++ [w']).Nodup → (∀ d ∈ γ', d ∈ U) → w' ∈ X := by
    intro γ' u' w' hlen' hγ' hnd' hγU'
    by_contra hw'
    have hne : γ' ≠ [] := fun h => by
      rw [h, List.length_nil] at hlen'
      omega
    obtain ⟨d', hd', hvd', ht⟩ := exists_append_notMem hU hnocycle hne hγ' hnd' hγU'
      fun d hd hv => hdeg d hd (hv ▸ hw')
    have hQ : Q (γ'.length + 1) := ⟨γ' ++ [d'], u', M.vert (M.flip d'), by simp,
      isPath_append hγ' ⟨hvd', rfl⟩, by
        simp only [List.map_append, List.map_cons, List.map_nil, hvd']
        simpa [List.concat_eq_append] using hnd'.concat ht
      , by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        exacts [hγU' x hx, List.mem_singleton.1 hx ▸ hd']⟩
    have := hmax hQ
    omega
  have hw := hend γ u w rfl hγ hnd hγU
  obtain ⟨hrev, hverts⟩ := isPath_reverse hγ
  have hu := hend (γ.reverse.map M.flip) w u (by simp) hrev
    (by rw [hverts]; exact List.nodup_reverse.2 hnd) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hU y (hγU y (List.mem_reverse.1 hy)))
  have huw := hX u hu w hw (joined_of_isPath hγ hγU)
  rcases γ with _ | ⟨x, γ⟩
  · simp at hpos
  · refine (List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem List.mem_cons_self) _
      (List.mem_singleton.2 rfl) ?_
    rw [hγ.1, huw]

/-- **The closure property.** Let `P` hold on the parent edges, together with the flip on the
edges of `H`, and on every dart that leaves `H` from a vertex outside `X`, where no two vertices
of `X` are joined by edges of `H`. If `P` passes from two darts of a vertex of a trivalent map to
the third, it holds on all darts at the vertices of `H`. -/
theorem mem_of_two_of_three [Fintype D] (hT : M.IsTrivalent) {H : Set F}
    (hcyc : ∀ z : D → ZMod 2, (∀ d, z (M.flip d) = z d) →
      (∀ d, z d ≠ 0 → M.face d ∈ H ∨ M.face (M.flip d) ∈ H) →
      (∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), z d = 0) →
      ∃ m : F → ZMod 2, (∀ p, p ∉ H → m p = 0) ∧
        ∀ d, z d = m (M.face d) + m (M.face (M.flip d)))
    {rank : F → ℕ} {par : F → D} (hpar : ∀ p, M.face (par p) = p)
    (hrank : ∀ p ∈ H, M.face (M.flip (par p)) ∈ H → rank (M.face (M.flip (par p))) < rank p)
    {P : Set D} (hP : ∀ d ∈ P, (M.face d ∈ H ∨ M.face (M.flip d) ∈ H) → M.flip d ∈ P)
    (htree : ∀ p ∈ H, par p ∈ P)
    {X : Set V}
    (hX : ∀ x ∈ X, ∀ y ∈ X,
      Joined M {d | M.face d ∈ H ∨ M.face (M.flip d) ∈ H} x y → x = y)
    (hleg : ∀ d d', M.vert d' = M.vert d → (M.face d' ∈ H ∨ M.face (M.flip d') ∈ H) →
      M.face d ∉ H → M.face (M.flip d) ∉ H → M.vert d ∉ X → d ∈ P)
    (htwo : ∀ d d', M.vert d' = M.vert d → (M.face d' ∈ H ∨ M.face (M.flip d') ∈ H) →
      M.rot d ∈ P → M.rot (M.rot d) ∈ P → d ∈ P)
    (d d' : D) (hv : M.vert d' = M.vert d) (hd' : M.face d' ∈ H ∨ M.face (M.flip d') ∈ H) :
    d ∈ P := by
  have hvr : ∀ d, M.vert (M.rot d) = M.vert d := fun d => vert_rot_eq M d
  have hU : {d | (M.face d ∈ H ∨ M.face (M.flip d) ∈ H) ∧ d ∉ P} = ∅ := by
    refine eq_empty_of_no_free_end hcyc hpar hrank (fun x hx => ⟨?_, fun h => hx.2 ?_⟩)
      (fun x hx => hx.1) (fun p hp h => h.2 (htree p hp)) (X := X) (fun x hx y hy h => hX x hx y hy
        (h.mono fun z hz => hz.1)) fun x hx hxX => ?_
    · rw [M.flip_flip]
      exact hx.1.symm
    · have := hP _ h (by rw [M.flip_flip]; exact hx.1.symm)
      rwa [M.flip_flip] at this
    · by_contra hno
      push Not at hno
      have key : ∀ y, M.vert y = M.vert x → y ≠ x → y ∈ P := fun y hy hyx => by
        by_contra hyP
        exact hyx (hno y ⟨by
          by_contra hyH
          push Not at hyH
          exact hyP (hleg y x hy.symm hx.1 hyH.1 hyH.2 (hy ▸ hxX)), hyP⟩ hy)
      exact hx.2 (htwo x x rfl hx.1 (key _ (hvr x) (hT x).2)
        (key _ (by rw [hvr, hvr]) fun h => (hT x).2 (by
          nth_rw 2 [← (hT x).1]
          rw [h])))
  have hall : ∀ y, (M.face y ∈ H ∨ M.face (M.flip y) ∈ H) → y ∈ P := fun y hy => by
    by_contra h
    exact (Set.eq_empty_iff_forall_notMem.1 hU) y ⟨hy, h⟩
  by_contra hd
  have hdH : M.face d ∉ H ∧ M.face (M.flip d) ∉ H := by
    constructor <;> intro h <;> exact hd (hall d (by tauto))
  have hprev : ∀ y, M.face (M.flip (M.rot y)) = M.face y := fun y => by
    rw [face_flip_eq, Equiv.symm_apply_apply]
  have hflip : M.face (M.flip d) = M.face (M.rot (M.rot d)) := by
    conv_lhs => rw [← (hT d).1]
    rw [hprev]
  have hmid : M.face (M.rot d) ∈ H := by
    rcases hT.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl
    · exact absurd hd' (by tauto)
    · rw [hprev] at hd'
      exact hd'.resolve_right hdH.1
    · rw [hprev, ← hflip] at hd'
      exact hd'.resolve_left hdH.2
  exact hd (htwo d d' hv hd' (hall _ (Or.inl hmid)) (hall _ (Or.inr (by rwa [hprev]))))

end LatticeConjectures.Surface
