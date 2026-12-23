/-
Jacobi diagrams and their isomorphisms: the versions of the proofs and the official ones.
-/
import Canon.Lemmas.SharedLemmasB.JacobiReading.CyclicOrder
import Canon.Other.Proofs.FiniteType.JacobiDiagram
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Jacobi diagrams and their isomorphisms

A Jacobi diagram of the proofs, `Canon.FiniteType.JacobiDiagram`, numbers its trivalent vertices,
the vertices on each component of the skeleton and its coloured legs by `0, 1, 2, …`.  An official
one, `JacobiDiagram`, uses any finite set of numbers.  So a diagram of the proofs is an official
diagram, and two diagrams are isomorphic in the one sense exactly if they are in the other.

The official notion `JacobiDiagram.GraphIso` is wider: it is an isomorphism of the graphs of two
diagrams without skeleton that may reverse the cyclic order at a trivalent vertex.  The isomorphisms
of the proofs between such diagrams are those that keep all the cyclic orders.

## Main statements

* `Published2.Links.JacobiDiagram.toOfficial`: a diagram of the proofs as an official diagram.
* `Published2.Links.JacobiDiagram.nonempty_iso_iff_isIso`: the two relations of isomorphism agree,
  on every skeleton.
* `Published2.Links.JacobiDiagram.isoEquiv`: between diagrams without skeleton, the isomorphisms of
  the proofs are the official isomorphisms of graphs that keep the cyclic orders.
-/

noncomputable section

open JacobiDiagram (HalfEdge GraphIso)

namespace Published2.Links.JacobiDiagram

/-! ### Rotations and cyclic orders -/

/-- The rotation of `n` numbers by `m` places adds `m` modulo `n`. -/
theorem val_finRotate_pow (n m : ℕ) (i : Fin n) : ((finRotate n ^ m) i : ℕ) = (i + m) % n := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ m ih =>
    have := i.neZero
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
    rcases n with - | - | n
    · exact i.elim0
    · simp [Nat.mod_one]
    · simp [Nat.add_assoc]

/-- A permutation of `n` numbers is a rotation exactly if it keeps their cyclic order. -/
theorem exists_finRotate_pow_iff {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (∃ r : ℕ, e = finRotate n ^ r) ↔ ∀ s t u, s < t → t < u →
      e s < e t ∧ e t < e u ∨ e t < e u ∧ e u < e s ∨ e u < e s ∧ e s < e t := by
  constructor
  · rintro ⟨r, rfl⟩ s t u hst htu
    simp only [Fin.lt_def, val_finRotate_pow] at hst htu ⊢
    have hu := u.2
    have key : ∀ i : ℕ, i < n →
        (i + r) % n = if i + r % n < n then i + r % n else i + r % n - n := by
      intro i hi
      have := Nat.mod_lt r (by omega : 0 < n)
      rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [key s (by omega), key t (by omega), key u (by omega)]
    have := Nat.mod_lt r (by omega : 0 < n)
    split_ifs <;> omega
  · intro h
    obtain ⟨l, hl, hlt⟩ := SharedLemmasB.JacobiReading.exists_isRotated (l := List.finRange n)
      (a := Fin.val) (b := fun i => (e i : ℕ))
      (by
        rw [List.pairwise_map]
        exact List.pairwise_lt_finRange n)
      ((List.nodup_map_iff fun i j hij => e.injective (Fin.ext hij)).2 (List.nodup_finRange n))
      (fun s _ t _ u _ hst htu => by
        rw [sbtw_iff]
        exact h s t u hst htu)
    have he : l.map e = List.finRange n :=
      ((hl.perm.map e).trans e.map_finRange_perm).eq_of_pairwise
        (fun _ _ _ _ h h' => absurd h' (not_lt_of_gt h))
        (by rw [List.pairwise_map] at hlt ⊢; exact hlt) (List.pairwise_lt_finRange n)
    obtain ⟨m, rfl⟩ := hl.symm
    have hm : e * finRotate n ^ m = 1 := Equiv.ext fun i => by
      have h := List.getElem_of_eq he (i := i) (by simp)
      rw [List.getElem_map, List.getElem_rotate] at h
      simp only [List.getElem_finRange, List.length_finRange, Fin.cast_mk] at h
      refine Eq.trans (congrArg e (Fin.ext ?_)) h
      exact val_finRotate_pow n m i
    have : e ∈ Subgroup.zpowers (finRotate n) :=
      eq_inv_of_mul_eq_one_left hm ▸ inv_mem (pow_mem (Subgroup.mem_zpowers _) m)
    obtain ⟨r, hr⟩ := mem_powers_iff_mem_zpowers.2 this
    exact ⟨r, hr.symm⟩

/-! ### Diagrams -/

variable {X : TangleSkeleton} {C : Type*}

/-- The skeleton of the proofs with the circles and the arcs of an official skeleton. -/
abbrev skeleton (X : TangleSkeleton) : Canon.FiniteType.Skeleton := ⟨X.circles, X.arcs⟩

/-- The half-edges of a diagram of the proofs under their official names: a leg is named by its
colour and its number. -/
def halfEdge (v : ℕ) {l : ℕ} (k : Fin X.circles ⊕ Fin X.arcs → ℕ) (colour : Fin l → C) :
    Canon.FiniteType.JacobiDiagram.End v k l ↪ HalfEdge X C where
  toFun := Sum.elim (fun w => .inner w.1 w.2)
    (Sum.elim (fun p => .foot p.1 p.2) fun j => .leg (colour j) j)
  inj' := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j) (⟨w', i'⟩ | ⟨x', p'⟩ | j') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, HalfEdge.inner.injEq,
        HalfEdge.foot.injEq, HalfEdge.leg.injEq] at h
    · rw [Fin.ext h.1, h.2]
    · obtain ⟨rfl, h⟩ := h
      rw [Fin.ext h]
    · rw [Fin.ext h.2]

/-- The official diagram with the half-edges `halfEdge v k colour` and the edges given by `m`. -/
def ofMate (v : ℕ) {l : ℕ} (k : Fin X.circles ⊕ Fin X.arcs → ℕ) (colour : Fin l → C)
    (m : Equiv.Perm (Canon.FiniteType.JacobiDiagram.End v k l)) (hm : ∀ a, m (m a) = a)
    (hne : ∀ a, m a ≠ a) : JacobiDiagram X C where
  ends := Finset.univ.map (halfEdge v k colour)
  pair := m.viaEmbedding (halfEdge v k colour)
  pair_pair e := by
    by_cases he : e ∈ Set.range (halfEdge v k colour)
    · obtain ⟨a, rfl⟩ := he
      rw [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply, hm]
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he,
        Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he]
  pair_eq_self e := by
    by_cases he : e ∈ Set.range (halfEdge v k colour)
    · obtain ⟨a, rfl⟩ := he
      rw [Equiv.Perm.viaEmbedding_apply]
      simpa using hne a
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he]
      simpa using he
  inner_mem n i i' h := by
    obtain ⟨⟨w, j⟩ | ⟨x, p⟩ | j, -, h⟩ := Finset.mem_map.1 h
    · obtain ⟨rfl, rfl⟩ := HalfEdge.inner.inj h
      exact Finset.mem_map.2 ⟨.inl (w, i'), Finset.mem_univ _, rfl⟩
    · cases h
    · cases h

/-- A diagram of the proofs as an official diagram. -/
def toOfficial (D : Canon.FiniteType.JacobiDiagram (skeleton X) C) : JacobiDiagram X C :=
  ofMate D.numVertices D.numPoints D.colour D.mate_involutive.toPerm D.mate_mate D.mate_ne

/-! ### Isomorphisms -/

/-- A permutation of the numbers below `n` as a permutation of all numbers. -/
def extend {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm ℕ := e.extendDomain Fin.equivSubtype

/-- The extended permutation agrees with the given one on the numbers below `n`. -/
theorem extend_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) : extend e i = e i :=
  e.extendDomain_apply_image Fin.equivSubtype i

/-- The renaming of the half-edges that renames the vertices by `ν`, turns the half-edges at the
vertex `n` by `ρ n`, renumbers the legs by `τ` and the feet on the component `x` by `π x`. -/
def rename (ν : Equiv.Perm ℕ) (ρ : ℕ → Fin 3) (τ : Equiv.Perm ℕ)
    (π : Fin X.circles ⊕ Fin X.arcs → Equiv.Perm ℕ) : Equiv.Perm (HalfEdge X C) where
  toFun
    | .inner n i => .inner (ν n) (i + ρ n)
    | .leg y n => .leg y (τ n)
    | .foot x t => .foot x (π x t)
  invFun
    | .inner n i => .inner (ν.symm n) (i - ρ (ν.symm n))
    | .leg y n => .leg y (τ.symm n)
    | .foot x t => .foot x ((π x).symm t)
  left_inv := by rintro (⟨n, i⟩ | ⟨y, n⟩ | ⟨x, t⟩) <;> simp
  right_inv := by rintro (⟨n, i⟩ | ⟨y, n⟩ | ⟨x, t⟩) <;> simp

/-- The half-edges in use of the official diagram are those of the diagram of the proofs. -/
theorem mem_ends_toOfficial {D : Canon.FiniteType.JacobiDiagram (skeleton X) C}
    {e : HalfEdge X C} :
    e ∈ (toOfficial D).ends ↔ ∃ a, halfEdge D.numVertices D.numPoints D.colour a = e := by
  simp [toOfficial, ofMate]

/-- The official diagram uses the half-edges at the trivalent vertices below their number. -/
theorem inner_mem_ends {D : Canon.FiniteType.JacobiDiagram (skeleton X) C} {n : ℕ} {i : Fin 3} :
    .inner n i ∈ (toOfficial D).ends ↔ n < D.numVertices := by
  rw [mem_ends_toOfficial]
  constructor
  · rintro ⟨⟨w, i⟩ | ⟨x, p⟩ | j, h⟩
    · exact (HalfEdge.inner.inj h).1 ▸ w.2
    · cases h
    · cases h
  · exact fun h => ⟨.inl (⟨n, h⟩, i), rfl⟩

/-- The official diagram uses the feet on each component below their number. -/
theorem foot_mem_ends {D : Canon.FiniteType.JacobiDiagram (skeleton X) C}
    {x : Fin X.circles ⊕ Fin X.arcs} {t : ℕ} :
    .foot x t ∈ (toOfficial D).ends ↔ t < D.numPoints x := by
  rw [mem_ends_toOfficial]
  constructor
  · rintro ⟨⟨w, i⟩ | ⟨x, p⟩ | j, h⟩
    · cases h
    · obtain ⟨rfl, rfl⟩ := HalfEdge.foot.inj h
      exact p.2
    · cases h
  · exact fun h => ⟨.inr (.inl ⟨x, t, h⟩), rfl⟩

/-- The official diagram uses the legs that are named by their colour and their number. -/
theorem leg_mem_ends {D : Canon.FiniteType.JacobiDiagram (skeleton X) C} {y : C} {n : ℕ} :
    .leg y n ∈ (toOfficial D).ends ↔ ∃ h : n < D.numLegs, D.colour ⟨n, h⟩ = y := by
  rw [mem_ends_toOfficial]
  constructor
  · rintro ⟨⟨w, i⟩ | ⟨x, p⟩ | j, h⟩
    · cases h
    · cases h
    · obtain ⟨rfl, rfl⟩ := HalfEdge.leg.inj h
      exact ⟨j.2, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨.inr (.inr ⟨n, h⟩), rfl⟩

/-- The edges of the official diagram are those of the diagram of the proofs. -/
theorem pair_halfEdge (D : Canon.FiniteType.JacobiDiagram (skeleton X) C) (a : D.Ends) :
    (toOfficial D).pair (halfEdge D.numVertices D.numPoints D.colour a) =
      halfEdge D.numVertices D.numPoints D.colour (D.mate a) :=
  Equiv.Perm.viaEmbedding_apply _ _ _

/-- Isomorphic diagrams of the proofs are isomorphic official diagrams. -/
theorem isIso_of_iso {D D' : Canon.FiniteType.JacobiDiagram (skeleton X) C} (f : D.Iso D') :
    (toOfficial D).IsIso (toOfficial D') := by
  obtain ⟨v, k, l, c, m, hm, hne⟩ := D
  obtain ⟨v', k', l', c', m', hm', hne'⟩ := D'
  obtain ⟨ν, ρ, hk, π, hπ, τ, hc, hmate⟩ := f
  dsimp only at ν ρ hk π hπ τ hc hmate
  obtain rfl : v = v' := Fin.equiv_iff_eq.1 ⟨ν⟩
  obtain rfl : l = l' := Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hk
  let σ : Equiv.Perm (HalfEdge X C) := rename (extend ν)
    (fun n => if h : n < v then ρ ⟨n, h⟩ else 0) (extend τ) fun x => extend (π x)
  let g := Canon.FiniteType.JacobiDiagram.relabelEnd ν ρ rfl (fun x => π x) τ
  have hσ : ∀ a, σ (halfEdge v k c a) = halfEdge v k c' (g a) := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j)
    · change HalfEdge.inner (extend ν w) (i + dite _ _ _) = HalfEdge.inner (ν w) (i + ρ w)
      rw [extend_apply, dif_pos w.2]
    · change HalfEdge.foot x (extend (π x) p) = HalfEdge.foot x (π x p)
      rw [extend_apply]
    · change HalfEdge.leg (c j) (extend τ j) = HalfEdge.leg (c' (τ j)) (τ j)
      rw [extend_apply, hc]
  have hg : Function.Surjective g := Finite.surjective_of_injective fun a b hab =>
    (halfEdge v k c).injective (σ.injective (by rw [hσ, hσ, hab]))
  refine ⟨σ, fun e => ?_, fun n => ⟨extend ν n, _, fun i => rfl⟩, fun y n => ⟨extend τ n, rfl⟩,
    fun x => extend (π x), fun x t => rfl, fun a s t hs ht hst => ?_,
    fun x s t u hs ht hu hst htu => ?_⟩
  · by_cases he : e ∈ Set.range (halfEdge v k c)
    · obtain ⟨a, rfl⟩ := he
      have h1 : (toOfficial ⟨v, k, l, c, m, hm, hne⟩).pair (halfEdge v k c a) =
        halfEdge v k c (m a) := Equiv.Perm.viaEmbedding_apply _ _ _
      have h2 : (toOfficial ⟨v, k, l, c', m', hm', hne'⟩).pair (halfEdge v k c' (g a)) =
        halfEdge v k c' (m' (g a)) := Equiv.Perm.viaEmbedding_apply _ _ _
      rw [h1, hσ, hσ, h2]
      exact congrArg _ (hmate a).symm
    · have h1 : (toOfficial ⟨v, k, l, c, m, hm, hne⟩).pair e = e :=
        Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he
      rw [h1]
      refine Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ?_
      rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := hg b
      exact he ⟨a, σ.injective ((hσ a).trans hb)⟩
  · have h1 : extend (π (.inr a)) = 1 := by
      rw [hπ.2 a]
      exact Equiv.Perm.extendDomain_one _
    change extend (π (.inr a)) s < extend (π (.inr a)) t
    rwa [h1]
  · rw [foot_mem_ends] at hs ht hu
    have key := (exists_finRotate_pow_iff (π x)).1 (by
      rcases x with x | x
      · exact hπ.1 x
      · exact ⟨0, hπ.2 x⟩) ⟨s, hs⟩ ⟨t, ht⟩ ⟨u, hu⟩ hst htu
    simpa only [Fin.lt_def, ← extend_apply] using key

/-- Diagrams of the proofs that are isomorphic as official diagrams are isomorphic. -/
theorem nonempty_iso_of_isIso {D D' : Canon.FiniteType.JacobiDiagram (skeleton X) C}
    (h : (toOfficial D).IsIso (toOfficial D')) : Nonempty (D.Iso D') := by
  obtain ⟨σ, hσ, hv, hl, φ, hf, harc, hcyc⟩ := h
  have hmem : ∀ e, σ e ∈ (toOfficial D').ends ↔ e ∈ (toOfficial D).ends := fun e => by
    rw [← not_iff_not, ← _root_.JacobiDiagram.pair_eq_self, ← _root_.JacobiDiagram.pair_eq_self,
      hσ, σ.apply_eq_iff_eq]
  choose w r hw using hv
  choose μ hμ using hl
  have hsurj : ∀ a', ∃ a, σ (halfEdge D.numVertices D.numPoints D.colour a) =
      halfEdge D'.numVertices D'.numPoints D'.colour a' := fun a' => by
    obtain ⟨a, ha⟩ := mem_ends_toOfficial.1 ((hmem (σ.symm
      (halfEdge D'.numVertices D'.numPoints D'.colour a'))).1 (by
        rw [σ.apply_symm_apply]
        exact mem_ends_toOfficial.2 ⟨a', rfl⟩))
    exact ⟨a, by rw [ha, σ.apply_symm_apply]⟩
  -- the vertices
  have hwv : ∀ n : Fin D.numVertices, w n < D'.numVertices := fun n => by
    have := (hmem (.inner n 0)).2 (inner_mem_ends.2 n.2)
    rw [hw] at this
    exact inner_mem_ends.1 this
  have hν : Function.Bijective fun n : Fin D.numVertices =>
      (⟨w n, hwv n⟩ : Fin D'.numVertices) := by
    refine ⟨fun n n' h => ?_, fun n' => ?_⟩
    · have := σ.injective (a₁ := .inner n (r n')) (a₂ := .inner n' (r n)) (by
        rw [hw, hw, Fin.mk.inj h, add_comm])
      exact Fin.ext (HalfEdge.inner.inj this).1
    · obtain ⟨⟨n, i⟩ | ⟨x, p⟩ | j, h⟩ := hsurj (.inl (n', 0))
      · have h' := (hw n i).symm.trans h
        exact ⟨n, Fin.ext (HalfEdge.inner.inj h').1⟩
      · cases (hf x p).symm.trans h
      · cases (hμ (D.colour j) j).symm.trans h
  -- the legs
  have hμl : ∀ j : Fin D.numLegs, ∃ h : μ (D.colour j) j < D'.numLegs,
      D'.colour ⟨μ (D.colour j) j, h⟩ = D.colour j := fun j => by
    have := (hmem (.leg (D.colour j) j)).2 (leg_mem_ends.2 ⟨j.2, rfl⟩)
    rw [hμ] at this
    exact leg_mem_ends.1 this
  have hτ : Function.Bijective fun j : Fin D.numLegs =>
      (⟨μ (D.colour j) j, (hμl j).1⟩ : Fin D'.numLegs) := by
    refine ⟨fun j j' h => ?_, fun j' => ?_⟩
    · have hc : D.colour j = D.colour j' := by
        rw [← (hμl j).2, ← (hμl j').2]
        exact congrArg _ h
      have := σ.injective (a₁ := .leg (D.colour j) j) (a₂ := .leg (D.colour j') j') (by
        rw [hμ, hμ, Fin.mk.inj h, hc])
      exact Fin.ext (HalfEdge.leg.inj this).2
    · obtain ⟨⟨n, i⟩ | ⟨x, p⟩ | j, h⟩ := hsurj (.inr (.inr j'))
      · cases (hw n i).symm.trans h
      · cases (hf x p).symm.trans h
      · exact ⟨j, Fin.ext (HalfEdge.leg.inj ((hμ (D.colour j) j).symm.trans h)).2⟩
  -- the points on the skeleton
  have hφ : ∀ x (p : Fin (D.numPoints x)), φ x p < D'.numPoints x := fun x p => by
    have := (hmem (.foot x p)).2 (foot_mem_ends.2 p.2)
    rw [hf] at this
    exact foot_mem_ends.1 this
  have hπ : ∀ x, Function.Bijective fun p : Fin (D.numPoints x) =>
      (⟨φ x p, hφ x p⟩ : Fin (D'.numPoints x)) := fun x => by
    refine ⟨fun p p' h => ?_, fun p' => ?_⟩
    · have := σ.injective (a₁ := .foot x p) (a₂ := .foot x p') (by rw [hf, hf, Fin.mk.inj h])
      exact Fin.ext (HalfEdge.foot.inj this).2
    · obtain ⟨⟨n, i⟩ | ⟨x', p⟩ | j, h⟩ := hsurj (.inr (.inl ⟨x, p'⟩))
      · cases (hw n i).symm.trans h
      · have h' := (hf x' p).symm.trans h
        obtain ⟨rfl, h'⟩ := HalfEdge.foot.inj h'
        exact ⟨p, Fin.ext h'⟩
      · cases (hμ (D.colour j) j).symm.trans h
  have hk : D.numPoints = D'.numPoints := funext fun x =>
    Fin.equiv_iff_eq.1 ⟨Equiv.ofBijective _ (hπ x)⟩
  let π : ∀ x, Equiv.Perm (Fin (D.numPoints x)) := fun x =>
    (Equiv.ofBijective _ (hπ x)).trans (finCongr (congrFun hk x).symm)
  have hπφ : ∀ x p, (π x p : ℕ) = φ x p := fun x p => rfl
  refine ⟨⟨Equiv.ofBijective _ hν, fun n => r n, hk, π, ⟨fun c => ?_, fun a => ?_⟩,
    Equiv.ofBijective _ hτ, fun j => (hμl j).2, fun a => ?_⟩⟩
  · refine (exists_finRotate_pow_iff _).2 fun s t u hst htu => ?_
    simp only [Fin.lt_def, hπφ]
    exact hcyc _ s t u (foot_mem_ends.2 s.2) (foot_mem_ends.2 t.2) (foot_mem_ends.2 u.2) hst htu
  · refine Equiv.coe_fn_injective ((StrictMono.range_inj (fun s t hst => ?_) strictMono_id).1 ?_)
    · rw [Fin.lt_def, hπφ, hπφ]
      exact harc a s t (foot_mem_ends.2 s.2) (foot_mem_ends.2 t.2) hst
    · rw [Set.range_id, (π _).surjective.range_eq]
  · have key : ∀ a, halfEdge D'.numVertices D'.numPoints D'.colour
        (Canon.FiniteType.JacobiDiagram.relabelEnd (Equiv.ofBijective _ hν) (fun n => r n) hk
          (fun x => π x) (Equiv.ofBijective _ hτ) a) =
        σ (halfEdge D.numVertices D.numPoints D.colour a) := by
      rintro (⟨n, i⟩ | ⟨x, p⟩ | j)
      · exact (hw n i).symm
      · exact (hf x p).symm
      · refine Eq.trans ?_ (hμ (D.colour j) j).symm
        exact congrArg (fun c => HalfEdge.leg c _) (hμl j).2
    refine (halfEdge D'.numVertices D'.numPoints D'.colour).injective ?_
    rw [key, ← pair_halfEdge, ← pair_halfEdge, key, hσ]

/-- **Isomorphisms of Jacobi diagrams.**  Two diagrams of the proofs on one skeleton, with coloured
legs, are isomorphic exactly if the same diagrams are isomorphic in the official sense: the three
half-edges at a trivalent vertex go to those at a trivalent vertex in the same cyclic order, legs
keep their colours, and the feet on each component of the skeleton keep their order on an arc and
their cyclic order on a circle. -/
theorem nonempty_iso_iff_isIso {D D' : Canon.FiniteType.JacobiDiagram (skeleton X) C} :
    Nonempty (D.Iso D') ↔ (toOfficial D).IsIso (toOfficial D') :=
  ⟨fun ⟨f⟩ => isIso_of_iso f, nonempty_iso_of_isIso⟩

/-! ### Open diagrams -/

/-- The ends of the edges of a diagram of the proofs are the half-edges in use of the official
diagram. -/
def endsEquiv (D : Canon.FiniteType.JacobiDiagram (skeleton X) C) : D.Ends ≃ (toOfficial D).ends :=
  .ofBijective (fun a => ⟨halfEdge D.numVertices D.numPoints D.colour a,
      mem_ends_toOfficial.2 ⟨a, rfl⟩⟩)
    ⟨fun _ _ h => (halfEdge D.numVertices D.numPoints D.colour).injective (congrArg Subtype.val h),
      fun e => (mem_ends_toOfficial.1 e.2).imp fun _ h => Subtype.ext h⟩

/-- The vertices of a diagram of the proofs are those of the official diagram. -/
def verticesEquiv (D : Canon.FiniteType.JacobiDiagram (skeleton X) C) :
    Fin D.numVertices ≃ {v : ℕ // HalfEdge.inner v 0 ∈ (toOfficial D).ends} :=
  Fin.equivSubtype.trans (Equiv.subtypeEquivRight fun _ => inner_mem_ends.symm)

section Open

/-- An open diagram has no point on a skeleton. -/
private theorem isEmpty_points
    {k : Fin (TangleSkeleton.twist 0).circles ⊕ Fin (TangleSkeleton.twist 0).arcs → ℕ} :
    IsEmpty (Σ x, Fin (k x)) :=
  ⟨fun p => p.1.elim Fin.elim0 Fin.elim0⟩

attribute [local instance] isEmpty_points

variable {D D' : Canon.FiniteType.JacobiDiagram (skeleton (.twist 0)) C}

/-- The bijection of the ends of the edges given by an isomorphism of open diagrams. -/
def relabelEquiv (f : D.Iso D') : D.Ends ≃ D'.Ends :=
  (f.vertexEquiv.prodShear fun v => Equiv.addRight (f.rotation v)).sumCongr
    ((Equiv.equivOfIsEmpty _ _).sumCongr f.legEquiv)

/-- The bijection of the ends respects the edges. -/
theorem relabelEquiv_mate (f : D.Iso D') (a : D.Ends) :
    relabelEquiv f (D.mate a) = D'.mate (relabelEquiv f a) := by
  have h : ∀ a, relabelEquiv f a = Canon.FiniteType.JacobiDiagram.relabelEnd f.vertexEquiv
      f.rotation f.numPoints_eq (fun x => f.pointPerm x) f.legEquiv a := by
    rintro (⟨n, i⟩ | p | j)
    · rfl
    · exact isEmptyElim p
    · rfl
  rw [h, h, f.mate_comm]

/-- An isomorphism of open diagrams of the proofs as an isomorphism of official diagrams. -/
def toGraphIso (f : D.Iso D') : GraphIso (toOfficial D) (toOfficial D') where
  toEquiv := (endsEquiv D).symm.trans ((relabelEquiv f).trans (endsEquiv D'))
  vertexEquiv := (verticesEquiv D).symm.trans (f.vertexEquiv.trans (verticesEquiv D'))
  map_pair e e' h := by
    obtain ⟨a, rfl⟩ := (endsEquiv D).surjective e
    obtain ⟨b, rfl⟩ := (endsEquiv D).surjective e'
    obtain rfl : D.mate a = b := (halfEdge D.numVertices D.numPoints D.colour).injective
      ((pair_halfEdge D a).symm.trans h)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, relabelEquiv_mate]
    exact pair_halfEdge D' _
  map_inner v i := by
    obtain ⟨n, rfl⟩ := (verticesEquiv D).surjective v
    refine ⟨i + f.rotation n, ?_⟩
    change ((endsEquiv D' (relabelEquiv f ((endsEquiv D).symm (endsEquiv D (.inl (n, i)))))) :
      HalfEdge (.twist 0) C) = .inner (verticesEquiv D' (f.vertexEquiv
        ((verticesEquiv D).symm (verticesEquiv D n)))) _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  map_leg e y n h := by
    obtain ⟨⟨n, i⟩ | p | j, rfl⟩ := (endsEquiv D).surjective e
    · cases h
    · exact isEmptyElim p
    · obtain ⟨rfl, rfl⟩ := HalfEdge.leg.inj h
      refine ⟨f.legEquiv j, ?_⟩
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact congrArg (fun c => HalfEdge.leg c _) (f.colour_comp j)

/-- An isomorphism of the proofs keeps the cyclic order at every trivalent vertex. -/
theorem keepsOrder_toGraphIso (f : D.Iso D') (v) : (toGraphIso f).KeepsOrder v := by
  obtain ⟨n, rfl⟩ := (verticesEquiv D).surjective v
  refine ⟨f.rotation n, fun i => ?_⟩
  change ((endsEquiv D' (relabelEquiv f ((endsEquiv D).symm (endsEquiv D (.inl (n, i)))))) :
    HalfEdge (.twist 0) C) = .inner (verticesEquiv D' (f.vertexEquiv
      ((verticesEquiv D).symm (verticesEquiv D n)))) _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- Different isomorphisms of the proofs are different official isomorphisms. -/
theorem toGraphIso_injective : Function.Injective (toGraphIso (D := D) (D' := D')) := by
  intro f f' h
  have hR : relabelEquiv f = relabelEquiv f' := by
    have := congrArg GraphIso.toEquiv h
    exact Equiv.ext fun a => (endsEquiv D').injective (by
      simpa [toGraphIso] using DFunLike.congr_fun this (endsEquiv D a))
  have hv : ∀ n i, (f.vertexEquiv n, i + f.rotation n) = (f'.vertexEquiv n, i + f'.rotation n) :=
    fun n i => Sum.inl_injective (DFunLike.congr_fun hR (.inl (n, i)))
  have hl : ∀ j, f.legEquiv j = f'.legEquiv j := fun j =>
    Sum.inr_injective (Sum.inr_injective (DFunLike.congr_fun hR (.inr (.inr j))))
  obtain ⟨ν, ρ, hk, π, hπ, τ, hc, hm⟩ := f
  obtain ⟨ν', ρ', hk', π', hπ', τ', hc', hm'⟩ := f'
  obtain rfl : ν = ν' := Equiv.ext fun n => congrArg Prod.fst (hv n 0)
  obtain rfl : ρ = ρ' := funext fun n => by simpa using congrArg Prod.snd (hv n 0)
  obtain rfl : τ = τ' := Equiv.ext hl
  obtain rfl : π = π' := funext fun x => x.elim Fin.elim0 Fin.elim0
  rfl

/-- Every official isomorphism that keeps the cyclic orders is one of the proofs. -/
theorem exists_toGraphIso_eq (g : GraphIso (toOfficial D) (toOfficial D'))
    (hg : ∀ v, g.KeepsOrder v) : ∃ f : D.Iso D', toGraphIso f = g := by
  let G : D.Ends ≃ D'.Ends := (endsEquiv D).trans (g.toEquiv.trans (endsEquiv D').symm)
  have hG : ∀ a, endsEquiv D' (G a) = g.toEquiv (endsEquiv D a) := fun a =>
    (endsEquiv D').apply_symm_apply _
  have hmate : ∀ a, G (D.mate a) = D'.mate (G a) := fun a => by
    refine (endsEquiv D').injective (Subtype.ext ?_)
    have := g.map_pair (endsEquiv D a) (endsEquiv D (D.mate a)) (pair_halfEdge D a)
    rw [hG, ← this, ← hG]
    exact pair_halfEdge D' (G a)
  choose r hr using hg
  let ν : Fin D.numVertices ≃ Fin D'.numVertices :=
    (verticesEquiv D).trans (g.vertexEquiv.trans (verticesEquiv D').symm)
  have hν : ∀ n i, G (.inl (n, i)) = .inl (ν n, i + r (verticesEquiv D n)) := fun n i => by
    refine (endsEquiv D').injective (Subtype.ext ?_)
    rw [hG]
    refine (hr (verticesEquiv D n) i).trans ?_
    exact congrArg (fun v : {v : ℕ // HalfEdge.inner v 0 ∈ (toOfficial D').ends} =>
      HalfEdge.inner v.1 _) ((verticesEquiv D').apply_symm_apply _).symm
  have hleg : ∀ j, ∃ j', G (.inr (.inr j)) = .inr (.inr j') ∧
      D'.colour j' = D.colour j := fun j => by
    obtain ⟨m, hm⟩ := g.map_leg (endsEquiv D (.inr (.inr j))) (D.colour j) j rfl
    rw [← hG] at hm
    rcases hb : G (.inr (.inr j)) with ⟨n, i⟩ | p | j'
    · rw [hb] at hm
      cases hm
    · exact isEmptyElim p
    · rw [hb] at hm
      exact ⟨j', rfl, (HalfEdge.leg.inj hm).1⟩
  choose t ht hc using hleg
  have htb : Function.Bijective t := by
    refine ⟨fun j j' h => Sum.inr_injective (Sum.inr_injective (G.injective ?_)), fun j' => ?_⟩
    · rw [ht, ht, h]
    · obtain ⟨⟨n, i⟩ | p | j, h⟩ := G.surjective (.inr (.inr j'))
      · cases (hν n i).symm.trans h
      · exact isEmptyElim p
      · exact ⟨j, Sum.inr_injective (Sum.inr_injective ((ht j).symm.trans h))⟩
  have hR : ∀ hk π a, Canon.FiniteType.JacobiDiagram.relabelEnd ν (fun n => r (verticesEquiv D n))
      hk π t a = G a := by
    rintro hk π (⟨n, i⟩ | p | j)
    · exact (hν n i).symm
    · exact isEmptyElim p
    · exact (ht j).symm
  let f : D.Iso D' :=
    { vertexEquiv := ν
      rotation := fun n => r (verticesEquiv D n)
      numPoints_eq := funext fun x => x.elim Fin.elim0 Fin.elim0
      pointPerm := fun x => 1
      isRenumbering := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
      legEquiv := .ofBijective t htb
      colour_comp := hc
      mate_comm := fun a => by
        rw [Equiv.coe_ofBijective, hR, hR, hmate] }
  have hfG : relabelEquiv f = G := Equiv.ext fun a => by
    rcases a with ⟨n, i⟩ | p | j
    · exact (hν n i).symm
    · exact isEmptyElim p
    · exact (ht j).symm
  refine ⟨f, ?_⟩
  have h1 : (toGraphIso f).toEquiv = g.toEquiv := Equiv.ext fun e => by
    obtain ⟨a, rfl⟩ := (endsEquiv D).surjective e
    rw [← hG, ← hfG]
    exact congrArg (fun a => endsEquiv D' (relabelEquiv f a)) ((endsEquiv D).symm_apply_apply a)
  have h2 : (toGraphIso f).vertexEquiv = g.vertexEquiv := Equiv.ext fun v => by
    obtain ⟨n, rfl⟩ := (verticesEquiv D).surjective v
    refine (congrArg (fun n => verticesEquiv D' (ν n))
      ((verticesEquiv D).symm_apply_apply n)).trans ((verticesEquiv D').apply_symm_apply _)
  cases hf : toGraphIso f
  cases g
  rw [hf] at h1 h2
  cases h1
  cases h2
  rfl

/-- **Isomorphisms of open diagrams.**  The isomorphisms of the proofs between two open Jacobi
diagrams are the official isomorphisms of the underlying graphs that keep the cyclic order at every
trivalent vertex. -/
def isoEquiv : D.Iso D' ≃ {g : GraphIso (toOfficial D) (toOfficial D') // ∀ v, g.KeepsOrder v} :=
  .ofBijective (fun f => ⟨toGraphIso f, keepsOrder_toGraphIso f⟩)
    ⟨fun _ _ h => toGraphIso_injective (congrArg Subtype.val h),
      fun g => (exists_toGraphIso_eq g.1 g.2).imp fun _ h => Subtype.ext h⟩

end Open

end Published2.Links.JacobiDiagram
