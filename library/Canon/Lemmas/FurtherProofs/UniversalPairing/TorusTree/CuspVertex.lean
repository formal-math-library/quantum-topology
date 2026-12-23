/-
Vertices of a tree whose edges are the free abelian subgroups of rank two.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.VertexMarks

/-!
# Vertices whose edges are cusps

At a vertex of a hyperbolic piece every free abelian subgroup of rank two is contained in the group
of an edge, and the groups of different edges have no common element.  So an isomorphism of the
groups of two such vertices carries edges to edges.  If the group of such a vertex is marked in a
set with a common completion, element by element, then it is carried onto the group of a vertex of
the other tree, and there is an isomorphism that respects the matching of the edges.

## Main definitions

* `UniversalPairing.IsCuspVertex`: these vertices.

## Main results

* `UniversalPairing.IsCuspVertex.exists_edge_iff`: isomorphisms carry edges to edges.
* `UniversalPairing.IsMarkedCompletion.exists_carriesStabilizer`: marked groups.
* `UniversalPairing.IsVertexMatching.exists_respectsMatching`: the isomorphisms.
-/

open Function MulAction

namespace UniversalPairing

section Cusp

variable {X Y V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']
  {T : SimpleGraph V} {T' : SimpleGraph V'} {v : V} {v' : V'}

variable (X) in
/-- The groups of the edges at the vertex are its free abelian subgroups of rank two, up to
inclusion, and different edges have no common element. -/
structure IsCuspVertex (T : SimpleGraph V) (v : V) : Prop where
  edge {a : V} : T.Adj v a →
    Nonempty ((stabilizer X a).subgroupOf (stabilizer X v) ≃* Multiplicative (ℤ × ℤ))
  exists_edge (H : Subgroup (stabilizer X v)) : Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
    ∃ a, T.Adj v a ∧ ∀ x ∈ H, (x : X) • a = a
  eq_of_smul_eq {a b : V} {x : X} : T.Adj v a → T.Adj v b → x ≠ 1 → x • v = v → x • a = a →
    x • b = b → a = b

/-- **Isomorphisms carry edges to edges.** -/
theorem IsCuspVertex.exists_edge_iff (hv : IsCuspVertex X T v) (hv' : IsCuspVertex Y T' v')
    (φ : stabilizer X v ≃* stabilizer Y v') {a : V} (ha : T.Adj v a) :
    ∃ b, T'.Adj v' b ∧ ∀ x : stabilizer X v, (x : X) • a = a ↔ (φ x : Y) • b = b := by
  obtain ⟨e⟩ := hv.edge ha
  obtain ⟨b, hb, hab⟩ := hv'.exists_edge
    (((stabilizer X a).subgroupOf (stabilizer X v)).map φ.toMonoidHom)
    ⟨(φ.subgroupMap _).symm.trans e⟩
  have hab' : ∀ x : stabilizer X v, (x : X) • a = a → (φ x : Y) • b = b := fun x hx =>
    hab _ ⟨x, hx, rfl⟩
  refine ⟨b, hb, fun x => ⟨hab' x, fun hx => ?_⟩⟩
  obtain ⟨e'⟩ := hv'.edge hb
  obtain ⟨c, hc, hbc⟩ := hv.exists_edge
    (((stabilizer Y b).subgroupOf (stabilizer Y v')).map φ.symm.toMonoidHom)
    ⟨(φ.symm.subgroupMap _).symm.trans e'⟩
  have hbc' : ∀ x : stabilizer X v, (φ x : Y) • b = b → (x : X) • c = c := fun x hx =>
    hbc _ ⟨φ x, hx, φ.symm_apply_apply x⟩
  -- a non-trivial element of the first edge
  let z := e.symm (.ofAdd (1, 0))
  have hz : (z : stabilizer X v) ≠ 1 := fun h => by
    have h1 : e.symm (.ofAdd (1, 0)) = e.symm 1 := (Subtype.ext h).trans (map_one _).symm
    exact one_ne_zero (congrArg Prod.fst (Multiplicative.ofAdd.injective (e.symm.injective h1)))
  obtain rfl : a = c := hv.eq_of_smul_eq ha hc (fun h => hz (Subtype.ext h)) z.1.2 z.2
    (hbc' _ (hab' _ z.2))
  exact hbc' x hx

end Cusp

section Conjugate

variable {X Y : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']
  {j : Y →* permLimit X} {T : SimpleGraph V} {T' : SimpleGraph V'} {S : Set V} {S' : Set V'}
  {N : V → V' → permLimit X → Prop} {v : V} {v' : V'} {p : permLimit X}

/-- **An isomorphism that respects the matching**, for two such vertices that are matched by one
element which carries the group of the first onto that of the second. -/
theorem IsVertexMatching.exists_respectsMatching (h : IsVertexMatching j T T' S S' N)
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
    (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
    (hex : ∀ d : V × V, T.Adj d.1 d.2 → ∃ d' p, MatchesDarts j T T' N d d' p)
    (hi : Injective (toPermLimit X)) (hj : Injective j) (hv : v ∈ S) (hp : N v v' p)
    (hcar : CarriesStabilizer (toPermLimit X) j v v' p) (hT : IsCuspVertex X T v)
    (hT' : IsCuspVertex Y T' v') :
    ∃ φ : stabilizer X v ≃* stabilizer Y v', (∀ x, j (φ x) = p * toPermLimit X x * p⁻¹) ∧
      RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ := by
  obtain ⟨φ, hφ⟩ := hcar.exists_mulEquiv hi hj
  exact ⟨φ, hφ, h.respectsMatching_of_carries hadj hadj' hex hv hp hφ fun a ha =>
    hT.exists_edge_iff hT' φ ha⟩

end Conjugate

section Marks

variable {O Q C ι : Type} {L M : ι → Type*} [∀ i, Group (L i)] {X W Y W' : Type} [Group X]
  [Group Y] [MulAction X W] [MulAction Y W'] {A : Marking O Q C X W} {B : Marking O Q C Y W'}
  {a : ∀ i, L i →* X} {b : ∀ i, L i →* Y} {m : ∀ i, M i → W} {n : ∀ i, M i → W'}
  {j : Y →* permLimit X} {q : ι → permLimit X} {β : ∀ k, W' → OrbitQuotient W (permKernel X k)}
  {V V' : Type*} [MulAction X V] [MulAction Y V'] {R : Set V} {R' : Set V'} {ν : V → W}
  {ν' : V' → W'}

namespace IsMarkedCompletion

variable (h : IsMarkedCompletion A a m B b n j q β)
include h

/-- Every point of the first set corresponds to a point of the second one. -/
theorem exists_corresponds_right [Group.FG X] [Finite (orbitRel.Quotient X W)] (w : W) :
    ∃ w' p, Corresponds β w' w p := by
  obtain ⟨e, he⟩ := h.exists_orbitEquiv
  obtain ⟨w', hw'⟩ := Quotient.exists_rep (e.symm (Quotient.mk _ w))
  exact ⟨w', (he w' w).1 (by rw [hw', e.apply_symm_apply])⟩

/-- Corresponding points have conjugate groups of values. -/
theorem carries_closure_val {w : W} {w' : W'} {p : permLimit X} (hp : Corresponds β w' w p) :
    (Subgroup.closure (Set.range fun c => A.val c w)).map
        ((MulAut.conj p).toMonoidHom.comp (toPermLimit X)) =
      (Subgroup.closure (Set.range fun c => B.val c w')).map j := by
  rw [MonoidHom.map_closure, MonoidHom.map_closure, ← Set.range_comp, ← Set.range_comp]
  exact congrArg (fun f => Subgroup.closure (Set.range f))
    (funext fun c => (h.map_val_eq hp c).symm)

/-- **Vertices whose groups are marked.**  If a point `w` carries generators of the group of the
vertex `v` and sees the point of `v`, and all points which correspond to `w` are of this kind, then
one element matches `v` with a vertex and carries its group onto that of this vertex. -/
theorem exists_carriesStabilizer [Group.FG X] [Finite (orbitRel.Quotient X W)] {v : V} (hv : v ∈ R)
    {w : W} {o : O} (hw : A.op o w = ν v)
    (hgen : Subgroup.closure (Set.range fun c => A.val c w) = stabilizer X v)
    (hB : ∀ w' p, Corresponds β w' w p → ∃ v' ∈ R', B.op o w' = ν' v' ∧
      Subgroup.closure (Set.range fun c => B.val c w') = stabilizer Y v') :
    ∃ v' p, MatchesMarks β R R' ν ν' v v' p ∧ CarriesStabilizer (toPermLimit X) j v v' p := by
  obtain ⟨w', p, hp⟩ := h.exists_corresponds_right w
  obtain ⟨v', hv', hw', hgen'⟩ := hB w' p hp
  have key := h.carries_closure_val hp
  rw [hgen, hgen'] at key
  refine ⟨v', p, ⟨hv, hv', ?_⟩, fun {x} hx => ?_, fun {y} hy => ?_⟩
  · rw [← hw, ← hw']
    exact h.corresponds_op hp o
  · obtain ⟨y, hy, h1⟩ := key.le ⟨x, hx, rfl⟩
    exact ⟨y, hy, h1⟩
  · obtain ⟨x, hx, h1⟩ := key.ge ⟨y, hy, rfl⟩
    exact ⟨x, hx, h1.symm⟩

end IsMarkedCompletion

end Marks

end UniversalPairing
