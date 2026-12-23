import Canon.NormalSurfaces.Counting
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Check
import Canon.Topology.ThreeManifold.NormalCoordinates.Index

/-!
# The disc types of a listed complex

`Canon.Complexity.NormalDisc.discTypes` lists the disc types of a list of tetrahedra, each by the
corners that are cut off. For a list of the tetrahedra of a simplicial complex these are the indices
`Geometry.SimplicialComplex.NormalCoordinateIndex` of the normal coordinates. In the order of the
list they are the types `0, …, 6` of `NormalSurfaces.discSide` in the first tetrahedron, then those
in the second, and so on. So a list of values at the disc types is a vector of normal coordinates,
and the test `Canon.Complexity.NormalDisc.hasOneQuad` of the list is the official condition
`NormalSurfaces.HasOneSquareType` on the vector.

## Main results

* `Published2.Links.NormalDisc.exists_equiv_normalCoordinateIndex`: the disc types of a listed
  simplicial complex are the indices of its normal coordinates.
* `Published2.Links.NormalDisc.exists_values_eq_iff`: the lists of values are the vectors.
* `Published2.Links.NormalDisc.hasOneQuad_values_iff`: the conditions on the squares agree.
-/

namespace Published2.Links.NormalDisc

open Canon.Complexity.NormalDisc

variable {V : Type}

/-- Four different vertices are the values of an embedding. -/
theorem exists_embedding {q : Tet V} (hq : (vertices q).Nodup) :
    ∃ e : Fin 4 ↪ V, q = (e 0, e 1, e 2, e 3) := by
  obtain ⟨a, b, c, d⟩ := q
  exact ⟨⟨![a, b, c, d], List.nodup_ofFn.1 (by simpa [vertices] using hq)⟩, rfl⟩

section indices

open PLManifold

variable [DecidableEq V]

/-- The two sets of corners that a disc of the given type separates. -/
def splitting (t : DiscType V) : Sym2 (Finset V) :=
  s(t.2.toFinset, (vertices t.1).toFinset \ t.2.toFinset)

/-- The parts of a tetrahedron give each of its seven splittings once. -/
theorem splitting_spec {q : Tet V} (hq : (vertices q).Nodup) :
    ((parts q).map fun U => splitting (q, U)).Nodup ∧
      ((parts q).map fun U => splitting (q, U)).toFinset =
        vertexSplittings (vertices q).toFinset := by
  obtain ⟨e, rfl⟩ := exists_embedding hq
  have hv : (vertices (e 0, e 1, e 2, e 3)).toFinset = (Finset.univ : Finset (Fin 4)).map e := by
    ext x
    simp [vertices, Fin.exists_fin_succ, eq_comm]
  have h : ((parts (e 0, e 1, e 2, e 3)).map fun U => splitting ((e 0, e 1, e 2, e 3), U)) =
      ((parts ((0, 1, 2, 3) : Tet (Fin 4))).map fun U => splitting ((0, 1, 2, 3), U)).map
        (Sym2.map (Finset.map e)) := by
    rw [List.map_map]
    change (((parts ((0, 1, 2, 3) : Tet (Fin 4))).map (List.map e)).map _) = _
    rw [List.map_map]
    refine List.map_congr_left fun U _ => ?_
    have hU : (U.map e).toFinset = U.toFinset.map e := by
      ext x; simp
    simp only [Function.comp_apply, splitting, hv, hU, Sym2.map_mk, ← Finset.map_sdiff]
    rfl
  rw [h, hv, vertexSplittings_map, List.nodup_map_iff (Sym2.map.injective (Finset.map_injective e))]
  exact ⟨by decide, (Multiset.toFinset_map _ (Multiset.ofList _)).trans (congrArg _ (by decide))⟩

variable [AddCommGroup V] [Module ℝ V] {K : Geometry.SimplicialComplex ℝ V} {l : List (Tet V)}

/-- If a list has each tetrahedron of a simplicial complex once, with its vertices in some order,
then its disc types are listed once each and are the indices of the normal coordinates of the
complex: a type in a tetrahedron is read as the splitting of the corners into two sets. -/
theorem exists_equiv_normalCoordinateIndex
    (hl : (l.map fun q => (vertices q).toFinset).Nodup)
    (hK : ∀ s, s ∈ l.map (fun q => (vertices q).toFinset) ↔ s ∈ K.faces ∧ s.card = 4) :
    (discTypes l).Nodup ∧ ∃ e : {t // t ∈ discTypes l} ≃ K.NormalCoordinateIndex,
      ∀ t, (e t).1.1 = (vertices t.1.1).toFinset ∧ (e t).2.1 = splitting t.1 := by
  have hq : ∀ q ∈ l, (vertices q).Nodup := fun q hq =>
    Multiset.toFinset_card_eq_card_iff_nodup.1 ((hK _).1 (List.mem_map_of_mem hq)).2
  have hmem : ∀ t ∈ discTypes l, t.1 ∈ l ∧ t.2 ∈ parts t.1 := fun t ht => by
    simp only [discTypes, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨q, hq, U, hU, rfl⟩ := ht
    exact ⟨hq, hU⟩
  refine ⟨List.nodup_flatMap.2 ⟨fun q h => ?_, (hl.of_map _).imp fun {q r} hqr => ?_⟩, ?_⟩
  · exact ((splitting_spec (hq q h)).1.of_map _).map fun U W e => (Prod.mk.injEq .. ▸ e).2
  · rintro t ht ht'
    simp only [List.mem_map] at ht ht'
    obtain ⟨U, -, rfl⟩ := ht
    obtain ⟨W, -, e⟩ := ht'
    exact hqr (Prod.mk.injEq .. ▸ e).1.symm
  let f : {t // t ∈ discTypes l} → K.NormalCoordinateIndex := fun t =>
    ⟨⟨(vertices t.1.1).toFinset, (hK _).1 (List.mem_map_of_mem (hmem _ t.2).1)⟩, splitting t.1, by
      rw [← (splitting_spec (hq _ (hmem _ t.2).1)).2]
      exact List.mem_toFinset.2 (List.mem_map_of_mem (f := fun U => splitting (t.1.1, U))
        (hmem _ t.2).2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨q, U⟩, ht⟩ ⟨⟨r, W⟩, hu⟩ h
      obtain rfl : q = r := List.inj_on_of_nodup_map hl (hmem _ ht).1 (hmem _ hu).1
        (congrArg (fun i : K.NormalCoordinateIndex => i.1.1) h)
      have := List.inj_on_of_nodup_map (splitting_spec (hq _ (hmem _ ht).1)).1 (hmem _ ht).2
        (hmem _ hu).2 (congrArg (fun i : K.NormalCoordinateIndex => i.2.1) h)
      exact Subtype.ext (Prod.ext rfl this)
    · rintro ⟨⟨s, hs⟩, p, hp⟩
      obtain ⟨q, h, rfl⟩ := List.mem_map.1 ((hK s).2 hs)
      rw [← (splitting_spec (hq q h)).2] at hp
      obtain ⟨U, hU, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      exact ⟨⟨(q, U), List.mem_flatMap.2 ⟨q, h, List.mem_map_of_mem hU⟩⟩, rfl⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => ⟨rfl, rfl⟩⟩

end indices

section coordinates

open NormalSurfaces

/-- The corners that a disc of type `k` cuts off from a tetrahedron. -/
def part (q : Tet V) (k : Fin 7) : List V :=
  ((List.finRange 4).filter (· ∈ discSide k)).map ![q.1, q.2.1, q.2.2.1, q.2.2.2]

/-- The list of the values of a vector of normal coordinates at the disc types. -/
def values (l : List (Tet V)) (x : Fin l.length × Fin 7 → ℕ) : List (DiscType V × ℤ) :=
  ((List.finRange l.length).product (List.finRange 7)).map fun p =>
    ((l.get p.1, part (l.get p.1) p.2), (x p : ℤ))

/-- The parts of a tetrahedron are those of the types `0, …, 6`, in this order. -/
theorem parts_eq (q : Tet V) : parts q = (List.finRange 7).map (part q) :=
  rfl

/-- The disc types of a list are the types `0, …, 6` in each of its tetrahedra, in this order. -/
theorem discTypes_eq (l : List (Tet V)) :
    discTypes l = ((List.finRange l.length).product (List.finRange 7)).map fun p =>
      (l.get p.1, part (l.get p.1) p.2) := by
  conv_lhs => rw [discTypes, ← List.map_get_finRange l]
  simp only [List.flatMap_map, parts_eq, List.map_map, List.product, List.map_flatMap]
  rfl

/-- The lists of nonnegative integers at the disc types are the vectors of normal coordinates. -/
theorem exists_values_eq_iff {l : List (Tet V)} {E : List (DiscType V × ℤ)} :
    (∃ x, values l x = E) ↔ E.map Prod.fst = discTypes l ∧ ∀ y ∈ E, 0 ≤ y.2 := by
  rw [discTypes_eq]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨List.map_map, fun y hy => ?_⟩
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
    exact Int.natCast_nonneg _
  · rintro ⟨hE, h0⟩
    set P := (List.finRange l.length).product (List.finRange 7)
    have hP : P.Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
    have hlen : E.length = P.length := by simpa using congrArg List.length hE
    refine ⟨fun p => ((E.map Prod.snd).getD (P.idxOf p) 0).toNat,
      List.ext_getElem (by simp [values, P, hlen]) fun i hi hi' => ?_⟩
    have h1 := List.getElem_of_eq hE (i := i) (by simpa using hi')
    simp only [List.getElem_map] at h1
    have h2 : (((E.map Prod.snd).getD (P.idxOf (P[i]'(hlen ▸ hi'))) 0).toNat : ℤ) = E[i].2 := by
      rw [hP.idxOf_getElem]
      simp [hi', h0]
    exact (List.getElem_map ..).trans (Prod.ext h1.symm h2)

/-- For a list of different tetrahedra, each with four different corners, the test of a list of
values is the official condition on the vector of normal coordinates. -/
theorem hasOneQuad_values_iff [DecidableEq V] {l : List (Tet V)} (hl : l.Nodup)
    (hq : ∀ q ∈ l, (vertices q).Nodup) (x : Fin l.length × Fin 7 → ℕ) :
    hasOneQuad (values l x) = true ↔ HasOneSquareType x := by
  have h2 : ∀ q : Tet V, ∀ k, (part q k).length = 2 ↔ 4 ≤ k.val := fun q k => by
    rw [part, List.length_map]
    revert k
    decide
  have hk : ∀ q ∈ l, ∀ k m, part q k = part q m ↔ k = m := by
    refine fun q h k m => ⟨fun e => ?_, congrArg _⟩
    obtain ⟨f, rfl⟩ := exists_embedding (hq q h)
    have hf : ![f 0, f 1, f 2, f 3] = f := by
      ext i; fin_cases i <;> rfl
    change List.map ![f 0, f 1, f 2, f 3] _ = List.map ![f 0, f 1, f 2, f 3] _ at e
    rw [hf] at e
    replace e := List.map_injective_iff.2 f.injective e
    revert k m
    decide
  simp only [hasOneQuad, List.all_eq_true, values, List.forall_mem_map, Prod.forall,
    List.pair_mem_product, List.mem_finRange, and_self, true_imp_iff, h2, hl.get_inj_iff,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    Nat.cast_eq_zero]
  refine ⟨fun h t k m h₁ h₂ hx hy => ?_, fun h t k u m => ?_⟩
  · exact (hk _ (l.get_mem t) k m).1 (by simpa [h₁, h₂, hx, hy] using h t k t m)
  · by_contra! hn
    obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, rfl⟩, hx⟩, hy⟩, hkm⟩ := hn
    exact hkm (congrArg _ (h t k m h₁ h₂ hx hy))

end coordinates

end Published2.Links.NormalDisc
