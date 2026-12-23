/-
Trivial and non-trivial normal spheres.
-/
import Canon.Lemmas.NormalSurface.Gluing.SphereSearch
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.Published3.NormalSurface.Crushing

/-!
# Trivial and non-trivial normal spheres

The links of the vertices are trivial normal spheres.  Two tetrahedra glued along their boundaries
form a 3-sphere, and the double of a square that separates two opposite edges is a non-trivial
normal sphere in it.

* `Published3.SphereExamples.not_isNontrivialNormalSphere`
* `Published3.SphereExamples.isNontrivialNormalSphere_doubleFlatSquare`
-/

namespace Published3.SphereExamples

open Set Metric NormalSurface TetrahedralGluing

/-- The link of a vertex is no non-trivial normal sphere. -/
theorem not_isNontrivialNormalSphere {τ : Type*} {g : TetrahedralGluing τ} {v : g.space}
    {S : Set g.space} (hS : g.IsVertexLink v S) : ¬ IsNontrivialNormalSphere g S := by
  rintro ⟨-, -, t, k, D, A, hD, -, -, hDA⟩
  obtain ⟨E, hE, hE0, hdisj, hpart⟩ := hS.2 t
  have hk : IsPieceOfType ((k.natAdd 4).castLE (by norm_num)) D := by fin_cases k <;> exact hD
  obtain ⟨⟨x, hx⟩, -, hconn⟩ := isPieceOfType_topology hk
  have hsub : D ⊆ ⋃ a, E a := hpart ▸ hDA ▸ subset_union_left
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hsub hx)
  have hv : ∀ a, (E a).Nonempty → IsDiscSeparating {a} (E a) := fun a ha =>
    hE a (by_contra fun h => ha.ne_empty (hE0 a h))
  have hDc : D ⊆ E c := hconn.subset_of_subset_iUnion_of_pairwise_disjoint (fun a => by
    rcases (E a).eq_empty_or_nonempty with h | h
    · exact h ▸ isClosed_empty
    · exact ((hv a h).isNormalDisc ⟨a, by simp⟩
        ((by decide : ∀ a : Fin 4, {a} ≠ Finset.univ) a)).isClosed) hdisj hsub ⟨x, hx, hc⟩
  obtain ⟨a, b, hab, ha, hb, h⟩ : ∃ a b : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (a ∈ ({0, k.succ} : Finset (Fin 4)) ↔ b ∉ ({0, k.succ} : Finset (Fin 4))) := by
    clear * -
    revert c k
    decide
  have h1 := ((hv c ⟨x, hc⟩).inter_edgeOf_nonempty_iff hab).1
    (((hD.inter_edgeOf_nonempty_iff hab).2 h).mono (inter_subset_inter_left _ hDc))
  simp [ha, hb] at h1

/-- Two tetrahedra glued along all their faces, each corner to its copy. -/
def doubledGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self _ := rfl
  vertexMap_partner _ := rfl

/-- The subset of the doubled tetrahedron with the same part `Z` in both tetrahedra. -/
def doubleSubset (Z : Set (stdSimplex ℝ (Fin 4))) : Set doubledGluing.space :=
  {v | Quot.lift (fun p : Σ _ : Fin 2, stdSimplex ℝ (Fin 4) => p.2 ∈ Z) (fun p q h => by
    obtain ⟨t, x⟩ := p
    obtain ⟨t', y⟩ := q
    obtain ⟨a, -, -, hc⟩ := h
    exact congrArg (· ∈ Z) (Subtype.ext (funext fun i => (hc i).symm))) v}

/-- The square in the middle between the edges `01` and `23`. -/
def flatSquare : Set (stdSimplex ℝ (Fin 4)) := {x | affineValue ![-1, -1, 1, 1] x = 0}

theorem isDiscSeparating_flatSquare : IsDiscSeparating {0, 1} flatSquare := by
  refine ⟨Homeomorph.refl _, ![-1, -1, 1, 1], isFacePreserving_refl, ?_, ?_, by simp [flatSquare]⟩
  · intro i hi; fin_cases i <;> simp at hi ⊢
  · intro i hi; fin_cases i <;> simp at hi ⊢

/-- One square separating the corners 0 and 1 from the others in each tetrahedron. -/
def squareCoordinates {n : ℕ} (i : Fin n × Fin 10) : ℕ := if i.2 = 4 then 1 else 0

theorem hasPieceCoordinates_doubleFlatSquare :
    doubledGluing.HasPieceCoordinates (doubleSubset flatSquare) squareCoordinates := by
  intro t
  have h4 : ∀ p : Σ k : Fin 10, Fin (if k = 4 then 1 else 0), p = ⟨4, ⟨0, by decide⟩⟩ := by
    rintro ⟨k, i⟩
    by_cases hk : k = 4
    · subst hk
      exact congrArg (Sigma.mk (4 : Fin 10)) (Subsingleton.elim (α := Fin 1) i 0)
    · exact (Fin.elim0 (by simpa [hk] using i))
  refine ⟨fun _ => flatSquare, fun p => ?_,
    fun p q hpq => absurd ((h4 p).trans (h4 q).symm) hpq, ?_⟩
  · rw [h4 p]
    exact isDiscSeparating_flatSquare
  · have : Nonempty (Σ k : Fin 10, Fin (squareCoordinates (t, k))) := ⟨⟨4, ⟨0, Nat.one_pos⟩⟩⟩
    exact (Set.iUnion_const flatSquare).symm

theorem hasNoReversedEdge_doubledGluing : doubledGluing.HasNoReversedEdge :=
  fun _ _ _ hij h => hij (Prod.mk.inj (congrArg (Quot.lift (fun x : Fin 2 × Fin 4 × Fin 4 => x.2)
    fun x y hxy => by obtain ⟨a, -, -, rfl⟩ := hxy; rfl) h)).1

/-- The two squares of the double share their sides. -/
theorem piecesAdjacent_double : ∀ a b : Fin 2, a ≠ b →
    doubledGluing.PiecesAdjacent squareCoordinates (a, 4, 0) (b, 4, 0) := by
  refine fun a b h => ⟨0, 1, 0, by decide, ?_, ?_, ?_⟩
  · unfold IsPieceArc
    revert a b
    decide
  · revert a b
    decide
  · unfold IsPieceArc
    revert a b
    decide

/-- The double of the square meets the edges of the double in four points. -/
theorem coordinateWeight_double : doubledGluing.coordinateWeight squareCoordinates = 4 := by
  have hx := (doubledGluing.solvesAll_matchingEquations_iff _).1
    (doubledGluing.solvesAll_of_hasPieceCoordinates hasPieceCoordinates_doubleFlatSquare)
  have hb : Function.Bijective fun o : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} =>
      doubledGluing.edgeClass ⟨(0, o.1.1, o.1.2), o.2⟩ := by
    constructor
    · intro o o' h
      exact Subtype.ext (congrArg (Quot.lift (fun x : Fin 2 × Fin 4 × Fin 4 => x.2)
        fun x y hxy => by obtain ⟨a, -, -, rfl⟩ := hxy; rfl) (congrArg Subtype.val h))
    · intro C
      obtain ⟨⟨⟨t, b, c⟩, hbc⟩, rfl⟩ := doubledGluing.exists_edgeClass C
      refine ⟨⟨(b, c), hbc⟩, Subtype.ext ?_⟩
      obtain ⟨a, hb, hc⟩ := (by decide : ∀ b c : Fin 4, ∃ a, a ≠ b ∧ a ≠ c) b c
      have h := doubledGluing.endPair_map (t := 0) hb hc
      fin_cases t
      · rfl
      · exact h.symm
  let := Fintype.ofFinite doubledGluing.EdgeClass
  have hsum : ∑ C : doubledGluing.EdgeClass,
      edgeCount squareCoordinates (doubledGluing.exists_edgeClass C).choose =
        ∑ o : {p : Fin 4 × Fin 4 // p.1 ≠ p.2},
          edgeCount squareCoordinates ⟨((0 : Fin 2), o.1.1, o.1.2), o.2⟩ :=
    (hb.sum_comp fun C =>
      edgeCount squareCoordinates (doubledGluing.exists_edgeClass C).choose).symm.trans
        (Finset.sum_congr rfl fun _ _ => doubledGluing.edgeCount_eq_of_edgeClass_eq hx
          (doubledGluing.exists_edgeClass _).choose_spec)
  exact (congrArg (· / 2) hsum).trans (by decide)

/-- The double of the square is a sphere. -/
theorem nonempty_homeomorph_sphere_doubleFlatSquare :
    Nonempty (doubleSubset flatSquare ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine (hasPieceCoordinates_doubleFlatSquare.nonempty_homeomorph_sphere_iff
    hasNoReversedEdge_doubledGluing (by decide)).2 ⟨⟨⟨(0, 4), by decide⟩, fun p q hp hq => ?_⟩,
      by rw [HasEulerCharacteristic, coordinateWeight_double]; decide⟩
  have key : ∀ r : Fin 2 × Fin 10 × ℕ, r.2.2 < squareCoordinates (r.1, r.2.1) → r = (r.1, 4, 0) :=
    fun r hr => by
      obtain ⟨t, k, i⟩ := r
      simp only [squareCoordinates] at hr
      split_ifs at hr with h <;> simp_all
  rw [key p hp, key q hq]
  by_cases h : p.1 = q.1
  · rw [h]
  · exact .single (piecesAdjacent_double _ _ h)

/-- The double of the square is a non-trivial normal sphere. -/
theorem isNontrivialNormalSphere_doubleFlatSquare :
    IsNontrivialNormalSphere doubledGluing (doubleSubset flatSquare) := by
  have hA : IsNormalPieces ∅ := ⟨∅, finite_empty, pairwiseDisjoint_empty, fun _ h => h.elim,
    sUnion_empty⟩
  refine ⟨fun _ => ⟨{flatSquare}, finite_singleton _, pairwiseDisjoint_singleton _ _,
    fun _ hD => hD ▸ isDiscSeparating_flatSquare.isNormalDisc ⟨0, by simp⟩ (by decide), ?_⟩,
    nonempty_homeomorph_sphere_doubleFlatSquare, 0, 0, flatSquare, ∅, isDiscSeparating_flatSquare,
    hA, disjoint_empty _, ?_⟩
  · exact sUnion_singleton _
  · exact (union_empty _).symm

end Published3.SphereExamples
