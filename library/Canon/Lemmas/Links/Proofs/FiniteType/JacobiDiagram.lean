import Canon.Other.Proofs.FiniteType.JacobiDiagram
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Fintype

/-!
# Jacobi diagrams in two versions

A Jacobi diagram on a skeleton of circles and arcs is a uni-trivalent graph with cyclic orders at
its trivalent vertices, some of whose univalent vertices lie on the skeleton while the others carry
labels. The library has such diagrams as `Canon.FiniteType.JacobiDiagram`, with finitely many
numbered vertices, and as `JacobiDiagram`, as a set of half-edges in use with a pairing. This file
translates the first into the second, for every skeleton and every set of labels, and shows that
the translation is a bijection of isomorphism classes that keeps the degree.

## Main definitions and results

* `Published.Links.JacobiDiagram.toOfficial`: the translation.
* `Published.Links.JacobiDiagram.isIso_toOfficial_iff`: two diagrams are isomorphic exactly when
  their translations are.
* `Published.Links.JacobiDiagram.exists_isIso_toOfficial`: up to isomorphism every diagram is a
  translation.
* `Published.Links.JacobiDiagram.degree_toOfficial`: the translation keeps the degree.
-/

noncomputable section

open Canon.FiniteType.JacobiDiagram (End relabelEnd)
open JacobiDiagram (HalfEdge IsIso)

namespace Published.Links.JacobiDiagram

section Cyclic

/-- Three numbers are in cyclic order. -/
def IsCyclic (a b c : ℕ) : Prop := a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b

/-- A rotation keeps the cyclic order. -/
theorem IsCyclic.finRotate_pow {k : ℕ} {a b c : Fin k} (h : IsCyclic a b c) (r : ℕ) :
    IsCyclic ((finRotate k ^ r) a) ((finRotate k ^ r) b) ((finRotate k ^ r) c) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply]
    generalize (finRotate k ^ r) a = a at ih ⊢
    generalize (finRotate k ^ r) b = b at ih ⊢
    generalize (finRotate k ^ r) c = c at ih ⊢
    obtain _ | k := k
    · exact a.elim0
    · unfold IsCyclic at *
      simp only [coe_finRotate, Fin.ext_iff, Fin.val_last]
      split_ifs <;> omega

/-- Some rotation carries a given number to `0`. -/
theorem exists_finRotate_pow_eq_zero {k : ℕ} (a : Fin (k + 1)) :
    ∃ r, (finRotate (k + 1) ^ r) a = 0 := by
  induction a using Fin.reverseInduction with
  | last => exact ⟨1, by simp⟩
  | cast i ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r + 1, by rw [pow_succ, Equiv.Perm.mul_apply, finRotate_apply, Fin.coeSucc_eq_succ, hr]⟩

/-- The only permutation of `0, …, k - 1` that keeps the order is the identity. -/
theorem eq_one_of_strictMono {k : ℕ} (π : Equiv.Perm (Fin k)) (h : StrictMono π) : π = 1 :=
  Equiv.ext fun i => congrFun ((h.range_inj strictMono_id).1
    (by rw [π.range_eq_univ, Set.range_id])) i

/-- A permutation of `0, …, k - 1` that keeps the cyclic order is a rotation. -/
theorem exists_eq_finRotate_pow {k : ℕ} (π : Equiv.Perm (Fin k))
    (h : ∀ a b c, a < b → b < c → IsCyclic (π a) (π b) (π c)) : ∃ r : ℕ, π = finRotate k ^ r := by
  obtain _ | k := k
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨r, hr⟩ := exists_finRotate_pow_eq_zero (π 0)
  let ρ := finRotate (k + 1) ^ r * π
  have hρ : StrictMono ρ := by
    intro s t hst
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
    · refine lt_of_le_of_ne (hr.trans_le (Fin.zero_le _)) (ρ.injective.ne hst.ne)
    · have := (h 0 _ _ (Fin.succ_pos s) hst).finRotate_pow r
      rw [hr] at this
      have h0 : 0 < ((finRotate (k + 1) ^ r) (π s.succ) : ℕ) ∧
          ((finRotate (k + 1) ^ r) (π s.succ) : ℕ) < (finRotate (k + 1) ^ r) (π t) := by
        simpa [IsCyclic] using this
      exact h0.2
  have hρ1 : ρ = 1 := eq_one_of_strictMono ρ hρ
  obtain ⟨s, hs⟩ := (isOfFinOrder_of_finite (finRotate (k + 1) ^ r)).mem_powers_iff_mem_zpowers.2
    ⟨-1, zpow_neg_one _⟩
  exact ⟨r * s, by rw [pow_mul]; exact (eq_inv_of_mul_eq_one_right hρ1).trans hs.symm⟩

end Cyclic

variable {X : TangleSkeleton} {Y : Type*}

/-- The circles and the arcs of a skeleton, without the places of the end points of the arcs. -/
abbrev skeleton (X : TangleSkeleton) : Canon.FiniteType.Skeleton := ⟨X.circles, X.arcs⟩

variable (D D' : Canon.FiniteType.JacobiDiagram (skeleton X) Y)

/-- The half-edge of an end of an edge: the end number `i` at the vertex `v` is the half-edge
`inner v i`, the end at the point number `p` of the component `x` is `foot x p`, and the end at the
leg number `j` with the label `y` is `leg y j`. -/
def halfEdge : D.Ends ↪ HalfEdge X Y where
  toFun
    | .inl (v, i) => .inner v i
    | .inr (.inl ⟨x, p⟩) => .foot x p
    | .inr (.inr j) => .leg (D.colour j) j
  inj' := by
    rintro (⟨v, i⟩ | ⟨x, p⟩ | j) (⟨v', i'⟩ | ⟨x', p'⟩ | j') h <;>
      simp only [HalfEdge.inner.injEq, HalfEdge.foot.injEq, HalfEdge.leg.injEq, Fin.val_inj,
        reduceCtorEq] at h
    · rw [h.1, h.2]
    · obtain ⟨rfl, h⟩ := h
      rw [Fin.ext h]
    · rw [h.2]

@[simp]
theorem halfEdge_vertexEnd (v : Fin D.numVertices) (i : Fin 3) :
    halfEdge D (.inl (v, i)) = .inner v i := rfl

@[simp]
theorem halfEdge_pointEnd (x : (skeleton X).Component) (p : Fin (D.numPoints x)) :
    halfEdge D (.inr (.inl ⟨x, p⟩)) = .foot x p := rfl

@[simp]
theorem halfEdge_legEnd (j : Fin D.numLegs) :
    halfEdge D (.inr (.inr j)) = .leg (D.colour j) j := rfl

/-- The translation of a Jacobi diagram `Canon.FiniteType.JacobiDiagram` into a Jacobi diagram
`JacobiDiagram`: the same graph on the same skeleton, with the same cyclic orders and labels. -/
def toOfficial : JacobiDiagram X Y where
  ends := Finset.univ.map (halfEdge D)
  pair := D.mate_involutive.toPerm.viaEmbedding (halfEdge D)
  pair_pair e := by
    by_cases he : e ∈ Set.range (halfEdge D)
    · obtain ⟨a, rfl⟩ := he
      simp [Equiv.Perm.viaEmbedding_apply]
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he,
        Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he]
  pair_eq_self e := by
    by_cases he : e ∈ Set.range (halfEdge D)
    · obtain ⟨a, rfl⟩ := he
      simp [Equiv.Perm.viaEmbedding_apply, D.mate_ne]
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he]
      simpa using he
  inner_mem v k k' h := by
    obtain ⟨⟨w, i⟩ | ⟨x, p⟩ | j, -, h⟩ := Finset.mem_map.1 h
    · obtain ⟨rfl, -⟩ := HalfEdge.inner.inj h
      exact Finset.mem_map.2 ⟨.inl (w, k'), Finset.mem_univ _, rfl⟩
    · cases h
    · cases h

variable {D D'}

/-- The half-edges in use of the translation are those of the ends of the edges. -/
theorem mem_ends_toOfficial {e : HalfEdge X Y} :
    e ∈ (toOfficial D).ends ↔ ∃ a, halfEdge D a = e := by
  simp [toOfficial]

/-- The edges of the translation are those of the diagram. -/
theorem pair_toOfficial (a : D.Ends) :
    (toOfficial D).pair (halfEdge D a) = halfEdge D (D.mate a) :=
  Equiv.Perm.viaEmbedding_apply (D.mate_involutive.toPerm) (halfEdge D) a

/-- The vertices of the translation are those of the diagram. -/
theorem inner_mem_ends {v : ℕ} {i : Fin 3} :
    .inner v i ∈ (toOfficial D).ends ↔ v < D.numVertices := by
  rw [mem_ends_toOfficial]
  constructor
  · rintro ⟨⟨v, i⟩ | ⟨x, p⟩ | j, h⟩
    · obtain ⟨rfl, rfl⟩ := HalfEdge.inner.inj h
      exact v.2
    · cases h
    · cases h
  · exact fun h => ⟨.inl (⟨v, h⟩, i), rfl⟩

/-- The points of the translation on the skeleton are those of the diagram. -/
theorem foot_mem_ends {x : Fin X.circles ⊕ Fin X.arcs} {t : ℕ} :
    .foot x t ∈ (toOfficial D).ends ↔ t < D.numPoints x := by
  rw [mem_ends_toOfficial]
  constructor
  · rintro ⟨⟨v, i⟩ | ⟨x, p⟩ | j, h⟩
    · cases h
    · obtain ⟨rfl, rfl⟩ := HalfEdge.foot.inj h
      exact p.2
    · cases h
  · exact fun h => ⟨.inr (.inl ⟨x, ⟨t, h⟩⟩), rfl⟩

/-- The legs of the translation are those of the diagram, with the same labels. -/
theorem leg_mem_ends {y : Y} {m : ℕ} :
    .leg y m ∈ (toOfficial D).ends ↔ ∃ h : m < D.numLegs, D.colour ⟨m, h⟩ = y := by
  rw [mem_ends_toOfficial]
  constructor
  · rintro ⟨⟨v, i⟩ | ⟨x, p⟩ | j, h⟩
    · cases h
    · cases h
    · obtain ⟨rfl, rfl⟩ := HalfEdge.leg.inj h
      exact ⟨j.2, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨.inr (.inr ⟨m, h⟩), rfl⟩

/-- The renaming of half-edges made of permutations of the vertices, the legs of each label and the
points of each component, and of a rotation at each vertex. -/
def rename (f : Equiv.Perm ℕ) (r : ℕ → Fin 3) (g : Y → Equiv.Perm ℕ)
    (h : Fin X.circles ⊕ Fin X.arcs → Equiv.Perm ℕ) : Equiv.Perm (HalfEdge X Y) where
  toFun
    | .inner v k => .inner (f v) (k + r v)
    | .leg y n => .leg y (g y n)
    | .foot j t => .foot j (h j t)
  invFun
    | .inner v k => .inner (f.symm v) (k - r (f.symm v))
    | .leg y n => .leg y ((g y).symm n)
    | .foot j t => .foot j ((h j).symm t)
  left_inv := by rintro (_ | _ | _) <;> simp
  right_inv := by rintro (_ | _ | _) <;> simp

/-- A renaming of half-edges that follows a surjection `F` of the ends of two diagrams, which keeps
the edges, carries the translation of the first diagram to that of the second. -/
theorem isRelabel_toOfficial {σ : Equiv.Perm (HalfEdge X Y)} {F : D.Ends → D'.Ends}
    (hF : Function.Surjective F) (hσ : ∀ a, σ (halfEdge D a) = halfEdge D' (F a))
    (hm : ∀ a, F (D.mate a) = D'.mate (F a)) :
    JacobiDiagram.IsRelabel σ (toOfficial D) (toOfficial D') := by
  intro e
  by_cases he : ∃ a, halfEdge D a = e
  · obtain ⟨a, rfl⟩ := he
    rw [hσ, pair_toOfficial, pair_toOfficial, hσ, hm]
  · have h1 := ((toOfficial D).pair_eq_self e).2 (mem_ends_toOfficial.not.2 he)
    rw [h1, (toOfficial D').pair_eq_self, mem_ends_toOfficial]
    rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := hF b
    exact he ⟨a, σ.injective ((hσ a).trans hb)⟩

/-- Isomorphic diagrams have isomorphic translations. -/
theorem isIso_toOfficial (h : D.Iso D') : IsIso (toOfficial D) (toOfficial D') := by
  obtain ⟨n, k, l, c, m, hm, hne⟩ := D
  obtain ⟨n', k', l', c', m', hm', hne'⟩ := D'
  obtain ⟨f, r, hk, π, hπ, τ, hτ, hmate⟩ := h
  dsimp only at f r hk π hπ τ hτ hmate
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨f⟩
  obtain rfl : l = l' := Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hk
  have hval {N : ℕ} (p : Equiv.Perm (Fin N)) (i : Fin N) :
      p.viaEmbedding Fin.valEmbedding i = p i := p.viaEmbedding_apply Fin.valEmbedding i
  refine ⟨rename (Equiv.Perm.viaEmbedding f Fin.valEmbedding)
    (fun v => if h : v < n then r ⟨v, h⟩ else 0)
    (fun _ => Equiv.Perm.viaEmbedding τ Fin.valEmbedding)
    (fun j => (π j).viaEmbedding Fin.valEmbedding),
    isRelabel_toOfficial (F := relabelEnd f r rfl (fun x => π x) τ) ?_ ?_ hmate, ?_, ?_,
    fun j t => (π j).viaEmbedding Fin.valEmbedding t, ?_, ?_, ?_⟩
  · rintro (⟨v, i⟩ | ⟨x, p⟩ | j)
    · exact ⟨.inl (f.symm v, i - r (f.symm v)), by simp [relabelEnd]⟩
    · exact ⟨.inr (.inl ⟨x, (π x).symm p⟩), by simp [relabelEnd]⟩
    · exact ⟨.inr (.inr (τ.symm j)), by simp [relabelEnd]⟩
  · rintro (⟨v, i⟩ | ⟨x, p⟩ | j)
    · exact congrArg₂ HalfEdge.inner (hval f v) (congrArg (i + ·) (dif_pos v.2))
    · exact congrArg (HalfEdge.foot x) (hval (π x) p)
    · exact congrArg₂ HalfEdge.leg (hτ j).symm (hval τ j)
  · exact fun v => ⟨_, _, fun k => rfl⟩
  · exact fun y n => ⟨_, rfl⟩
  · exact fun j t => rfl
  · intro a s t hs ht hst
    have h {t : ℕ} (ht : t < k (.inr a)) : (π (.inr a)).viaEmbedding Fin.valEmbedding t = t :=
      (hval _ ⟨t, ht⟩).trans (by rw [hπ.2]; rfl)
    exact (h (foot_mem_ends.1 hs)).trans_lt (hst.trans_eq (h (foot_mem_ends.1 ht)).symm)
  · intro j s t u hs ht hu hst htu
    have h {t : ℕ} (ht : t < k j) :
        (π j).viaEmbedding Fin.valEmbedding t = π j ⟨t, ht⟩ := hval (π j) ⟨t, ht⟩
    beta_reduce
    rw [h (foot_mem_ends.1 hs), h (foot_mem_ends.1 ht), h (foot_mem_ends.1 hu)]
    obtain ⟨r, hr⟩ : ∃ r : ℕ, π j = finRotate (k j) ^ r := by
      obtain c | a := j
      · exact hπ.1 c
      · exact ⟨0, hπ.2 a⟩
    rw [hr]
    exact IsCyclic.finRotate_pow (.inl ⟨hst, htu⟩) r

/-- A renaming that carries one diagram to another carries the half-edges in use to those in use. -/
theorem apply_mem_ends {A B : JacobiDiagram X Y} {σ : Equiv.Perm (HalfEdge X Y)}
    (h : JacobiDiagram.IsRelabel σ A B) {e : HalfEdge X Y} : σ e ∈ B.ends ↔ e ∈ A.ends := by
  rw [← not_iff_not, ← B.pair_eq_self, ← A.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- Diagrams with isomorphic translations are isomorphic. -/
theorem nonempty_iso_of_isIso (h : IsIso (toOfficial D) (toOfficial D')) :
    Nonempty (D.Iso D') := by
  obtain ⟨σ, hσ, hv, hl, φ, hf, harc, hcyc⟩ := h
  choose w r hw using hv
  choose g hg using hl
  have hmem {e} := apply_mem_ends hσ (e := e)
  let f (v : Fin D.numVertices) : Fin D'.numVertices :=
    ⟨w v, inner_mem_ends.1 ((hw v 0) ▸ hmem.2 (inner_mem_ends.2 v.2))⟩
  let p (x : (skeleton X).Component) (t : Fin (D.numPoints x)) : Fin (D'.numPoints x) :=
    ⟨φ x t, foot_mem_ends.1 ((hf x t) ▸ hmem.2 (foot_mem_ends.2 t.2))⟩
  let τ (j : Fin D.numLegs) : Fin D'.numLegs :=
    ⟨g (D.colour j) j, (leg_mem_ends.1 ((hg _ j) ▸ hmem.2 (leg_mem_ends.2 ⟨j.2, rfl⟩))).choose⟩
  have hτ (j : Fin D.numLegs) : D'.colour (τ j) = D.colour j :=
    (leg_mem_ends.1 ((hg _ j) ▸ hmem.2 (leg_mem_ends.2 ⟨j.2, rfl⟩))).choose_spec
  have hsurj (b : D'.Ends) : ∃ a, σ (halfEdge D a) = halfEdge D' b := by
    obtain ⟨a, ha⟩ := mem_ends_toOfficial.1 (hmem.1 (by
      rw [σ.apply_symm_apply]
      exact mem_ends_toOfficial.2 ⟨b, rfl⟩) : σ.symm (halfEdge D' b) ∈ (toOfficial D).ends)
    exact ⟨a, by rw [ha, σ.apply_symm_apply]⟩
  have hfb : Function.Bijective f := by
    refine ⟨fun v v' h => ?_, fun v' => ?_⟩
    · have h : σ (.inner v (r v')) = σ (.inner v' (r v)) := by
        rw [hw, hw, add_comm, show w v = w v' from congrArg Fin.val h]
      exact Fin.ext (HalfEdge.inner.inj (σ.injective h)).1
    · obtain ⟨⟨v, i⟩ | ⟨x, t⟩ | j, h⟩ := hsurj (.inl (v', 0))
      · exact ⟨v, Fin.ext (HalfEdge.inner.inj ((hw v i).symm.trans h)).1⟩
      · cases (hf x t).symm.trans h
      · cases (hg _ j).symm.trans h
  have hpb (x) : Function.Bijective (p x) := by
    refine ⟨fun t t' h => ?_, fun t' => ?_⟩
    · have h : σ (.foot x t) = σ (.foot x t') := by
        rw [hf, hf, show φ x t = φ x t' from congrArg Fin.val h]
      exact Fin.ext (HalfEdge.foot.inj (σ.injective h)).2
    · obtain ⟨⟨v, i⟩ | ⟨x', t⟩ | j, h⟩ := hsurj (.inr (.inl ⟨x, t'⟩))
      · cases (hw v i).symm.trans h
      · obtain ⟨rfl, h⟩ := HalfEdge.foot.inj ((hf x' t).symm.trans h)
        exact ⟨t, Fin.ext h⟩
      · cases (hg _ j).symm.trans h
  have hτb : Function.Bijective τ := by
    refine ⟨fun j j' h => ?_, fun j' => ?_⟩
    · have hc : D.colour j = D.colour j' := by rw [← hτ, ← hτ, h]
      have h : σ (.leg (D.colour j) j) = σ (.leg (D.colour j') j') := by
        rw [hg, hg, show g (D.colour j) j = g (D.colour j') j' from congrArg Fin.val h, hc]
      exact Fin.ext (HalfEdge.leg.inj (σ.injective h)).2
    · obtain ⟨⟨v, i⟩ | ⟨x, t⟩ | j, h⟩ := hsurj (.inr (.inr j'))
      · cases (hw v i).symm.trans h
      · cases (hf x t).symm.trans h
      · exact ⟨j, Fin.ext (HalfEdge.leg.inj ((hg _ j).symm.trans h)).2⟩
  have hk : D.numPoints = D'.numPoints :=
    funext fun x => Fin.equiv_iff_eq.1 ⟨Equiv.ofBijective _ (hpb x)⟩
  let π (x) : Equiv.Perm (Fin (D.numPoints x)) :=
    (Equiv.ofBijective _ (hpb x)).trans (finCongr (congrFun hk x).symm)
  let F := relabelEnd (Equiv.ofBijective f hfb) (fun v => r v) hk (fun x => π x)
    (Equiv.ofBijective τ hτb)
  have key (a : D.Ends) : σ (halfEdge D a) = halfEdge D' (F a) := by
    obtain ⟨v, i⟩ | ⟨x, t⟩ | j := a
    · exact hw v i
    · exact hf x t
    · exact (hg _ j).trans (congrArg (HalfEdge.leg · _) (hτ j).symm)
  refine ⟨Equiv.ofBijective f hfb, fun v => r v, hk, π, ⟨fun c => ?_, fun a => ?_⟩,
    Equiv.ofBijective τ hτb, hτ, fun a => ?_⟩
  · exact exists_eq_finRotate_pow _ fun s t u => hcyc (.inl c) s t u (foot_mem_ends.2 s.2)
      (foot_mem_ends.2 t.2) (foot_mem_ends.2 u.2)
  · exact eq_one_of_strictMono _ fun s t => harc a s t (foot_mem_ends.2 s.2) (foot_mem_ends.2 t.2)
  · apply (halfEdge D').injective
    rw [← pair_toOfficial]
    exact (key _).symm.trans (by rw [← pair_toOfficial, ← hσ, key])

/-- Two Jacobi diagrams `Canon.FiniteType.JacobiDiagram` are isomorphic exactly when their
translations into Jacobi diagrams `JacobiDiagram` are. -/
theorem isIso_toOfficial_iff : IsIso (toOfficial D) (toOfficial D') ↔ Nonempty (D.Iso D') :=
  ⟨nonempty_iso_of_isIso, fun ⟨h⟩ => isIso_toOfficial h⟩

/-- Every Jacobi diagram `JacobiDiagram` is isomorphic to the translation of a Jacobi diagram
`Canon.FiniteType.JacobiDiagram`. -/
theorem exists_isIso_toOfficial (A : JacobiDiagram X Y) :
    ∃ D : Canon.FiniteType.JacobiDiagram (skeleton X) Y, IsIso A (toOfficial D) := by
  classical
  let V : Finset ℕ := A.ends.preimage (.inner · 0) fun _ _ _ _ h => (HalfEdge.inner.inj h).1
  let S (x : Fin X.circles ⊕ Fin X.arcs) : Finset ℕ :=
    A.ends.preimage (.foot x) fun _ _ _ _ h => (HalfEdge.foot.inj h).2
  let L : Finset (Y × ℕ) := A.ends.preimage (fun q => .leg q.1 q.2) fun _ _ _ _ h =>
    Prod.ext (HalfEdge.leg.inj h).1 (HalfEdge.leg.inj h).2
  have hV {v : ℕ} : v ∈ V ↔ .inner v 0 ∈ A.ends := Finset.mem_preimage
  have hS {x} {t : ℕ} : t ∈ S x ↔ .foot x t ∈ A.ends := Finset.mem_preimage
  have hL {q : Y × ℕ} : q ∈ L ↔ .leg q.1 q.2 ∈ A.ends := Finset.mem_preimage
  let v := V.orderEmbOfFin rfl
  let p (x) := (S x).orderEmbOfFin rfl
  let q := L.equivFin.symm
  let e : End V.card (fun x : (skeleton X).Component => (S x).card) L.card → A.ends := fun a =>
    match a with
    | .inl (a, i) => ⟨.inner (v a) i, A.inner_mem _ 0 i (hV.1 (V.orderEmbOfFin_mem rfl a))⟩
    | .inr (.inl ⟨x, t⟩) => ⟨.foot x (p x t), hS.1 ((S x).orderEmbOfFin_mem rfl t)⟩
    | .inr (.inr j) => ⟨.leg (q j).1.1 (q j).1.2, hL.1 (q j).2⟩
  have hv {a : ℕ} (ha : a ∈ V) : ∃ i, v i = a := by
    rwa [← Finset.mem_coe, ← V.range_orderEmbOfFin rfl] at ha
  have hp {x} {t : ℕ} (ht : t ∈ S x) : ∃ i, p x i = t := by
    rwa [← Finset.mem_coe, ← (S x).range_orderEmbOfFin rfl] at ht
  have he : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro (⟨a, i⟩ | ⟨x, t⟩ | j) (⟨a', i'⟩ | ⟨x', t'⟩ | j') h <;>
        replace h := congrArg Subtype.val h
      · obtain ⟨h1, rfl⟩ := HalfEdge.inner.inj h
        rw [v.injective h1]
      · cases h
      · cases h
      · cases h
      · obtain ⟨rfl, h1⟩ := HalfEdge.foot.inj h
        rw [(p x).injective h1]
      · cases h
      · cases h
      · cases h
      · obtain ⟨h1, h2⟩ := HalfEdge.leg.inj h
        rw [q.injective (Subtype.ext (Prod.ext h1 h2))]
    · rintro ⟨a | ⟨y, m⟩ | ⟨x, t⟩, h⟩
      · obtain ⟨i, rfl⟩ := hv (hV.2 (A.inner_mem _ _ 0 h))
        exact ⟨.inl (i, _), rfl⟩
      · obtain ⟨j, hj⟩ := q.surjective ⟨(y, m), hL.2 h⟩
        exact ⟨.inr (.inr j), Subtype.ext (by simp only [e, hj])⟩
      · obtain ⟨i, rfl⟩ := hp (hS.2 h)
        exact ⟨.inr (.inl ⟨x, i⟩), rfl⟩
  have hpair {a : HalfEdge X Y} (ha : a ∈ A.ends) : A.pair a ∈ A.ends := by
    by_contra h
    rw [← A.pair_eq_self, A.pair_pair] at h
    exact (A.pair_eq_self a).1 h.symm ha
  let E := Equiv.ofBijective e he
  let D : Canon.FiniteType.JacobiDiagram (skeleton X) Y :=
    { numVertices := V.card
      numPoints := fun x => (S x).card
      numLegs := L.card
      colour := fun j => (q j).1.1
      mate := fun a => E.symm ⟨A.pair (E a), hpair (E a).2⟩
      mate_involutive := fun a => by simp [A.pair_pair]
      mate_ne := fun a h => by
        rw [Equiv.symm_apply_eq, Subtype.ext_iff] at h
        exact (A.pair_eq_self _).1 h (E a).2 }
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair v Fin.val v.injective Fin.val_injective
  have hg (x) := Equiv.Perm.exists_extending_pair (p x) Fin.val (p x).injective Fin.val_injective
  choose g hg using hg
  have hτ (y : Y) : ∃ τ : Equiv.Perm ℕ, ∀ m (h : (y, m) ∈ L), τ m = L.equivFin ⟨(y, m), h⟩ := by
    have : Finite {m // (y, m) ∈ L} := Finite.of_injective (fun m => (⟨(y, m.1), m.2⟩ : L))
      fun m m' h => Subtype.ext (congrArg (fun q : L => q.1.2) h)
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun m : {m // (y, m) ∈ L} => m.1)
      (fun m => (L.equivFin ⟨(y, m), m.2⟩ : ℕ)) Subtype.val_injective fun m m' h =>
        Subtype.ext (congrArg (fun q : L => q.1.2) (L.equivFin.injective (Fin.ext h)))
    exact ⟨τ, fun m h => hτ ⟨m, h⟩⟩
  choose τ hτ using hτ
  let σ : Equiv.Perm (HalfEdge X Y) := rename f 0 τ g
  have hσ (a : D.Ends) : σ (E a) = halfEdge D a := by
    obtain ⟨a, i⟩ | ⟨x, t⟩ | j := a
    · exact congrArg₂ HalfEdge.inner (hf a) (add_zero i)
    · exact congrArg (HalfEdge.foot x) (hg x t)
    · exact congrArg (HalfEdge.leg _) ((hτ _ _ (q j).2).trans
        (congrArg Fin.val (L.equivFin.apply_symm_apply j)))
  refine ⟨D, σ, fun a => ?_, fun a => ⟨f a, 0, fun k => rfl⟩, fun y m => ⟨τ y m, rfl⟩,
    fun x t => g x t, fun _ _ => rfl, ?_, ?_⟩
  · by_cases ha : a ∈ A.ends
    · obtain ⟨b, hb⟩ := E.surjective ⟨a, ha⟩
      obtain rfl : (E b : HalfEdge X Y) = a := congrArg Subtype.val hb
      rw [hσ, pair_toOfficial, ← hσ]
      exact congrArg (fun c => σ (Subtype.val c)) (E.apply_symm_apply _)
    · rw [(A.pair_eq_self a).2 ha, (toOfficial D).pair_eq_self, mem_ends_toOfficial]
      rintro ⟨b, hb⟩
      rw [← hσ] at hb
      exact ha (σ.injective hb ▸ (E b).2)
  · intro a s t hs ht hst
    obtain ⟨i, rfl⟩ := hp (hS.2 hs)
    obtain ⟨j, rfl⟩ := hp (hS.2 ht)
    beta_reduce
    rw [hg, hg]
    exact (p _).lt_iff_lt.1 hst
  · intro x s t u hs ht hu hst htu
    obtain ⟨i, rfl⟩ := hp (hS.2 hs)
    obtain ⟨j, rfl⟩ := hp (hS.2 ht)
    obtain ⟨k, rfl⟩ := hp (hS.2 hu)
    beta_reduce
    rw [hg, hg, hg]
    exact .inl ⟨(p _).lt_iff_lt.1 hst, (p _).lt_iff_lt.1 htu⟩

variable (D) in
/-- A diagram and its translation have the same degree. -/
theorem degree_toOfficial : (toOfficial D).degree = D.degree := by
  have h (p : HalfEdge X Y → Bool) : ((toOfficial D).ends.filter (p ·)).card =
      ∑ a, if p (halfEdge D a) then 1 else 0 := by
    rw [toOfficial, Finset.filter_map, Finset.card_map, Finset.card_filter]
    rfl
  have h1 (q : Fin D.numVertices × Fin 3) : (halfEdge D (.inl q)).isInner = true := rfl
  have h2 (x : (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs) :
      (halfEdge D (.inr x)).isInner = false := by rcases x with _ | _ <;> rfl
  rw [JacobiDiagram.degree, h, h (!·.isInner), Canon.FiniteType.JacobiDiagram.degree]
  simp only [Fintype.sum_sum_type, h1, h2]
  simp [add_assoc]

end Published.Links.JacobiDiagram
