import Canon.Lemmas.Links2.CurveMap.Crossing
import Canon.Lemmas.Links2.Proofs.CombinatorialMap.Basic
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.FaceStep

/-!
# Dart maps of two families of circles

The proofs about nice diagrams record two transverse families of circles on a surface by a
`FloerAnalysis.DartMap`: its darts with their rotation, the other end of each edge and the family.
The official `Published2.CurveMap` also names the crossings, edges and regions. On a finite set of
darts the two structures are equivalent up to the names of these cells, and they have the same
squares, domains and balanced crossings.

## Main definitions

* `Published2.Links.CurveMap.toDartMap`, `Published2.Links.CurveMap.ofDartMap`

## Main results

* `Published2.Links.CurveMap.toDartMap_ofDartMap`, `Published2.Links.CurveMap.toDartMap_eq_iff`
* `Published2.Links.CurveMap.isSquareAt_iff`, `Published2.Links.CurveMap.isFaceConstant_iff`,
  `Published2.Links.CurveMap.balanced_iff`
-/

open Equiv.Perm FloerAnalysis

namespace Published2.Links.CurveMap

variable {D V E F V' E' F' : Type*} [Finite D]

open Classical in
/-- The dart map of an official combinatorial map of two families of circles. It forgets the names
of the cells. -/
noncomputable def toDartMap (N : Published2.CurveMap D V E F) : DartMap D where
  rot := N.rot
  flip := N.flip
  colour d := decide (N.edge d ∈ N.first)
  rot_four := N.rot_four
  rot_rot_ne := N.rot_two_ne
  flip_flip := N.flip_flip
  flip_ne := N.flip_ne
  colour_rot d := by simp [N.edge_rot_mem_iff]
  colour_flip d := by rw [(N.edge_eq_iff d (N.flip d)).2 (.inr rfl)]

omit [Finite D] in
/-- The cycles of the exchange of ends are the edges. -/
theorem sameCycle_flip_iff (M : DartMap D) {d d' : D} :
    M.flip.SameCycle d d' ↔ d' = d ∨ d' = M.flip d := by
  have h2 : M.flip ^ 2 = 1 := Equiv.ext fun d => M.flip_flip d
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := i.even_or_odd'
    · exact .inl (by rw [zpow_mul, zpow_ofNat, h2, one_zpow]; rfl)
    · exact .inr (by rw [zpow_add, zpow_mul, zpow_ofNat, h2, one_zpow, one_mul, zpow_one])
  · rintro (rfl | rfl)
    exacts [.refl _ _, ⟨1, rfl⟩]

omit [Finite D] in
/-- The family of an edge is that of its darts. -/
theorem mk_mem_first (M : DartMap D) (d : D) :
    Quotient.mk (SameCycle.setoid M.flip) d ∈ Quotient.mk _ '' {d | M.colour d = true} ↔
      M.colour d = true := by
  refine ⟨?_, fun h => ⟨d, h, rfl⟩⟩
  rintro ⟨d', hd', h⟩
  rcases (sameCycle_flip_iff M).1 (Quotient.eq.1 h) with rfl | rfl
  exacts [hd', (M.colour_flip d').trans hd']

/-- The official combinatorial map of a finite dart map. Its cells are the cycles of the rotation,
of the exchange of ends and of the walk around a region. -/
def ofDartMap (M : DartMap D) : Published2.CurveMap D (Quotient (SameCycle.setoid M.rot))
    (Quotient (SameCycle.setoid M.flip)) (Quotient (SameCycle.setoid M.next)) where
  rot := M.rot
  flip := M.flip
  vert := Quotient.mk _
  edge := Quotient.mk _
  face := Quotient.mk _
  flip_flip := M.flip_flip
  flip_ne := M.flip_ne
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff _ _ := Quotient.eq
  edge_eq_iff _ _ := Quotient.eq.trans (sameCycle_flip_iff M)
  face_eq_iff _ _ := Quotient.eq.trans (by rw [DartMap.next_eq_symm_mul]; rfl)
  first := Quotient.mk _ '' {d | M.colour d = true}
  rot_four := M.rot_four
  rot_two_ne := M.rot_rot_ne
  edge_rot_mem_iff d := by rw [mk_mem_first, mk_mem_first, M.colour_rot]; simp

omit [Finite D] in
/-- A dart map is given by its rotation, its exchange of ends and its families. -/
theorem dartMap_ext {M M' : DartMap D} (hr : M.rot = M'.rot) (hf : M.flip = M'.flip)
    (hc : ∀ d, M.colour d = true ↔ M'.colour d = true) : M = M' := by
  have hc' : M.colour = M'.colour := funext fun d => Bool.eq_iff_iff.2 (hc d)
  cases M
  cases M'
  subst hr hf hc'
  rfl

/-- The colour of a dart says whether its edge belongs to the first family. -/
theorem colour_toDartMap (N : Published2.CurveMap D V E F) (d : D) :
    (toDartMap N).colour d = true ↔ N.edge d ∈ N.first := by
  simp [toDartMap]

/-- Every finite dart map is that of an official combinatorial map. -/
theorem toDartMap_ofDartMap (M : DartMap D) : toDartMap (ofDartMap M) = M :=
  dartMap_ext rfl rfl fun d => (colour_toDartMap _ d).trans (mk_mem_first M d)

/-- Two official combinatorial maps have the same dart map exactly when they differ by the names of
the cells. -/
theorem toDartMap_eq_iff (N : Published2.CurveMap D V E F) (N' : Published2.CurveMap D V' E' F') :
    toDartMap N = toDartMap N' ↔ N.rot = N'.rot ∧ N.flip = N'.flip ∧
      ∃ (v : V ≃ V') (e : E ≃ E') (f : F ≃ F'), (∀ d, v (N.vert d) = N'.vert d) ∧
        (∀ d, e (N.edge d) = N'.edge d) ∧ (∀ d, f (N.face d) = N'.face d) ∧
          e '' N.first = N'.first := by
  constructor
  · intro h
    have hr : N.rot = N'.rot := congrArg DartMap.rot h
    have hf : N.flip = N'.flip := congrArg DartMap.flip h
    obtain ⟨v, hv⟩ := CombinatorialMap.exists_equiv_of_eq_iff N.vert_surjective N'.vert_surjective
      fun d d' => by rw [N.vert_eq_iff, N'.vert_eq_iff, hr]
    obtain ⟨e, he⟩ := CombinatorialMap.exists_equiv_of_eq_iff N.edge_surjective N'.edge_surjective
      fun d d' => by rw [N.edge_eq_iff, N'.edge_eq_iff, hf]
    obtain ⟨f, hf'⟩ := CombinatorialMap.exists_equiv_of_eq_iff N.face_surjective N'.face_surjective
      fun d d' => by rw [N.face_eq_iff, N'.face_eq_iff, hr, hf]
    refine ⟨hr, hf, v, e, f, hv, he, hf', Set.ext fun x => ?_⟩
    obtain ⟨d, rfl⟩ := N'.edge_surjective x
    rw [← colour_toDartMap, ← h, colour_toDartMap, ← he, e.injective.mem_set_image]
  · rintro ⟨hr, hf, v, e, f, -, he, -, h⟩
    refine dartMap_ext hr hf fun d => ?_
    rw [colour_toDartMap, colour_toDartMap, ← h, ← he, e.injective.mem_set_image]

/-- Two corners belong to one region when the walk around it leads from one to the other. -/
theorem face_eq_iff (N : Published2.CurveMap D V E F) (d d' : D) :
    N.face d = N.face d' ↔ (toDartMap N).next.SameCycle d d' := by
  rw [N.face_eq_iff, DartMap.next_eq_symm_mul]
  rfl

/-- The same corners belong to squares. -/
theorem isSquareAt_iff (N : Published2.CurveMap D V E F) (d : D) :
    (toDartMap N).IsSquareAt d ↔ N.IsSquareAt d := by
  classical
  set g := (toDartMap N).next
  have : Fintype D := Fintype.ofFinite D
  have hset : {d' | N.face d' = N.face d} = MulAction.orbit (Subgroup.zpowers g) d := by
    ext d'
    rw [Set.mem_ofPred_eq, face_eq_iff, sameCycle_comm, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨g ^ i, i, rfl⟩, hi⟩, fun ⟨⟨_, i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  have hcard : Nat.card {d' // N.face d' = N.face d} = Function.minimalPeriod g d := by
    have h := MulAction.minimalPeriod_eq_card g d
    rw [← Nat.card_eq_fintype_card, ← hset] at h
    exact h.symm
  have h4 : g (g (g (g d))) = d ↔ Function.minimalPeriod g d ∣ 4 :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd (f := g) (x := d) (n := 4)
  have h2 : g (g d) = d ↔ Function.minimalPeriod g d ∣ 2 :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd (f := g) (x := d) (n := 2)
  rw [DartMap.IsSquareAt, CurveMap.IsSquareAt, hcard, h4, ne_eq, h2]
  generalize Function.minimalPeriod g d = n
  refine ⟨fun ⟨h, h'⟩ => ?_, fun h => by subst h; decide⟩
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases n <;> simp_all

/-- The same functions on the corners are domains. -/
theorem isFaceConstant_iff (N : Published2.CurveMap D V E F) (f : D → ℤ) :
    (toDartMap N).IsFaceConstant f ↔ N.IsRegionConstant f := by
  simp only [DartMap.IsFaceConstant, CurveMap.IsRegionConstant, face_eq_iff]
  refine ⟨fun h d d' hd => ?_, fun h d => h _ _ (sameCycle_apply_left.2 (.refl _ _))⟩
  obtain ⟨n, rfl⟩ := hd.exists_nat_pow_eq
  clear hd
  induction n with
  | zero => rfl
  | succ n ih => rw [ih, pow_succ', Equiv.Perm.mul_apply, h]

/-- The same crossings are balanced. -/
theorem balanced_iff (N : Published2.CurveMap D V E F) (f : D → ℤ) (d : D) :
    (toDartMap N).Balanced f d ↔ N.IsBalancedAt f (N.vert d) :=
  (CurveMap.isBalancedAt_vert N f d).symm

end Published2.Links.CurveMap
