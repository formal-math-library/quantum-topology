/-
The scalar state sum across a 2–3 H-move.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Moves.TwoThree
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.NumberedCells
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.TwoThreeBipyramid

/-!
# The state sum across a 2–3 H-move

The poles of the bipyramid become the apexes `1` and `3` of a 2–3 move of complexes and its
equator the vertices `0`, `2`, `4`, in one of two orders according to the orientation of the
bipyramid, so that all five tetrahedra are listed positively. One cocycle colours both
H-triangulations admissibly and a rank free scalar sum is then the same on both sides.

## Main results

* `SpineCalculus.TwoThreeHMove.twoThree`: the move of complexes.
* `SpineCalculus.exists_rankedSum_eq_of_twoThreeHMove`: the scalar sum across the move.
-/

open TuraevViro TuraevViro.GluedTetrahedra RelativeModular
open Equiv (Perm)
open scoped Manifold

universe w₁ w v

noncomputable section

namespace SpineCalculus

/-- The sign of one of the two orientations. -/
def orientationSign (b : Bool) : ℤˣ :=
  if b then 1 else -1

/-- The name in the bipyramid of each of the five vertices of a move of complexes. -/
def bipyramidName (b : Bool) : Fin 5 → Fin 5 :=
  if b then ![1, 4, 2, 0, 3] else ![3, 4, 2, 0, 1]

/-- The three new tetrahedra of a move of complexes among those of the bipyramid. -/
def bipyramidIndex (b : Bool) : Perm (Fin 3) :=
  if b then Equiv.swap 0 2 else 1

/-- The vertex of the base that names an outer face. -/
def outerPoint : Fin 3 → Fin 5 :=
  ![0, 2, 4]

/-- The names are distinct. -/
theorem bipyramidName_injective : ∀ b, Function.Injective (bipyramidName b) := by
  decide

/-- The vertices of the base are on the equator. -/
theorem bipyramidName_outerPoint : ∀ b q, ¬IsPole (bipyramidName b (outerPoint q)) := by
  unfold IsPole
  decide

/-- The vertices of the base are not missed by the old tetrahedra. -/
theorem bipyramidName_outerPoint_ne : ∀ b j q,
    bipyramidName b (outerPoint q) ≠ missedOld j := by
  decide

/-- The increasing listing of an old tetrahedron by the places of its names. -/
theorem exists_oldPlacing : ∀ (b : Bool) (j : Fin 2), ∃ P : Perm (Fin 4),
    Perm.sign P = orientationSign b ∧
      ∀ a, (missedOld j).succAbove (P a) = bipyramidName b (TetComplex.oldPoint j a) := by
  decide +kernel

/-- The increasing listing of a new tetrahedron by the places of its names. -/
theorem exists_newPlacing : ∀ (b : Bool) (i : Fin 3), ∃ P : Perm (Fin 4),
    Perm.sign P = (if bipyramidIndex b i = 1 then -1 else 1) * orientationSign b ∧
      ∀ a, (missedNew (bipyramidIndex b i)).succAbove (P a) =
        bipyramidName b (TetComplex.newPoint i a) := by
  decide +kernel

/-- The faces of the old tetrahedra by the names of their opposite vertices. -/
theorem oldFace_cases : ∀ (b : Bool) (j : Fin 2) (a : Fin 4),
    ((bipyramidName b (TetComplex.oldPoint j a) = 0 ∨
          bipyramidName b (TetComplex.oldPoint j a) = 4) ∧
        TetComplex.oldFace Prod.mk j a = .inr ()) ∨
      ∃ q, TetComplex.oldFace Prod.mk j a = .inl (j, q) ∧
        TetComplex.oldPoint j a = outerPoint q := by
  decide

/-- The faces of the new tetrahedra by the names of their opposite vertices. -/
theorem newFace_cases : ∀ (b : Bool) (i : Fin 3) (a : Fin 4),
    (∃ j q, TetComplex.newFace Prod.mk i a = .inl (j, q) ∧
        bipyramidName b (TetComplex.newPoint i a) = missedOld j ∧
        bipyramidName b (outerPoint q) = missedNew (bipyramidIndex b i)) ∨
      ∃ q l, TetComplex.newFace Prod.mk i a = .inr q ∧
        bipyramidName b (TetComplex.newPoint i a) = missedNew l ∧
        ((bipyramidIndex b i = bipyramidIndex b (innerPair q).1 ∧
            l = bipyramidIndex b (innerPair q).2) ∨
          (l = bipyramidIndex b (innerPair q).1 ∧
            bipyramidIndex b i = bipyramidIndex b (innerPair q).2)) := by
  decide +kernel

variable {M : Type} [TopologicalSpace M] {L L' : Set M} {H : HTriangulation M L}
  {H' : HTriangulation M L'}

namespace TwoThreeHMove

variable (m : TwoThreeHMove H H')

/-- An outer face of the bipyramid. -/
def outerFace (b : Bool) (j : Fin 2) (q : Fin 3) : {f : H.tri.Face // f ≠ m.innerFace} :=
  ⟨(H.tri.side.symm (m.oldTet j, m.oldVertex j (bipyramidName b (outerPoint q)))).1,
    fun h => by
      obtain ⟨x', φ, hx⟩ := m.exists_sideCorr (x := (m.oldTet j,
        m.oldVertex j (bipyramidName b (outerPoint q)))) fun j' hj hp => by
          obtain rfl : j = j' := m.oldTet_injective hj
          rw [m.oldLabel_oldVertex (bipyramidName_outerPoint_ne b j q)] at hp
          exact bipyramidName_outerPoint b q hp
      exact m.face_ne_innerFace hx h⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)} (hπ : H.tri.IsPositiveNumbering o π)
  (hπ' : H'.tri.IsPositiveNumbering o π') (hkeep : ∀ t, π' (m.keep t).1 = π t.1) (b : Bool)
  (hold : ∀ j, Perm.sign (π (m.oldTet j)) = orientationSign b)
  (hnew : ∀ k, Perm.sign (π' (m.newTet k)) = orientationSign b)

open Classical in
/-- **The move of complexes of a 2–3 H-move**, for numberings that agree on the kept tetrahedra. -/
def twoThree : TetComplex.TwoThree (toTetComplex H hπ) (toTetComplex H' hπ') where
  vertexMap := Subtype.impEmbedding _ _ m.cornerSet_subset
  edgeMap := (Equiv.optionEquivSumPUnit H.tri.Edge).symm.trans m.edgeEquiv
  OuterFace := {f : H.tri.Face // f ≠ m.innerFace}
  face := m.faceEquiv
  face' := m.faceEquiv' (bipyramidIndex b)
  Kept := {t : H.tri.Tet // t ∉ Set.range m.oldTet}
  tet := m.tetEquiv
  tet' := m.tetEquiv' (bipyramidIndex b)
  vertex_kept t a := Subtype.ext <| by
    obtain ⟨c, hc, -⟩ :=
      (show ∀ a c : Fin 4, ∃ b, b ≠ a ∧ b ≠ c by decide) (π t.1 a) (π t.1 a)
    show cornerPoint H'.quasiRegular (m.keep t).1 (π' (m.keep t).1 a) =
      cornerPoint H.quasiRegular t.1 (π t.1 a)
    rw [hkeep]
    exact m.cornerPoint_outer (m.sideCorr_keep t.2 c) hc.symm
  edge_kept t a c h := by
    show edgeOf H'.tri (m.keep t).1 (π' (m.keep t).1 a) (π' (m.keep t).1 c) =
      m.edgeEquiv (some (edgeOf H.tri t.1 (π t.1 a) (π t.1 c)))
    rw [hkeep, m.edgeEquiv_keep t ((π t.1).injective.ne h)]
  face_kept t a := by
    refine ⟨⟨_, m.face_ne_innerFace (m.sideCorr_keep t.2 (π t.1 a))⟩, rfl, ?_⟩
    show (H'.tri.side.symm ((m.keep t).1, π' (m.keep t).1 a)).1 = m.outerImage _
    rw [hkeep, m.outerImage_eq (m.sideCorr_keep t.2 (π t.1 a)) _ rfl]
  point p := ⟨m.namedPoint (bipyramidName b p), m.namedPoint_mem _⟩
  point_injective p q h := bipyramidName_injective b
    (m.namedPoint_injective (congrArg Subtype.val h))
  order j := (π (m.oldTet j)).symm * (m.oldOrder j).symm * (exists_oldPlacing b j).choose
  sign_order j := by
    rw [map_mul, map_mul, Equiv.Perm.sign_symm, Equiv.Perm.sign_symm, hold, m.sign_oldOrder,
      (exists_oldPlacing b j).choose_spec.1, mul_one, Int.units_mul_self]
  order' i := (π' (m.newTet (bipyramidIndex b i))).symm *
    (m.newOrder (bipyramidIndex b i)).symm * (exists_newPlacing b i).choose
  sign_order' i := by
    rw [map_mul, map_mul, Equiv.Perm.sign_symm, Equiv.Perm.sign_symm, hnew, m.sign_newOrder,
      (exists_newPlacing b i).choose_spec.1, ← mul_assoc, mul_assoc (orientationSign b),
      Int.units_mul_self, mul_one, Int.units_mul_self]
  vertex_old j a := Subtype.ext <| by
    show cornerPoint H.quasiRegular (m.oldTet j) (π (m.oldTet j) _) = m.namedPoint _
    rw [m.cornerPoint_oldTet, TwoThreeMove.oldLabel, ← (exists_oldPlacing b j).choose_spec.2 a]
    simp [Equiv.Perm.mul_def]
  vertex_new i a := Subtype.ext <| by
    show cornerPoint H'.quasiRegular (m.newTet (bipyramidIndex b i))
      (π' (m.newTet (bipyramidIndex b i)) _) = m.namedPoint _
    rw [m.cornerPoint_newTet, TwoThreeMove.newLabel, ← (exists_newPlacing b i).choose_spec.2 a]
    simp [Equiv.Perm.mul_def]
  span p q := m.newEdge (bipyramidName b p) (bipyramidName b q)
  edge_old j a c h := by
    show m.edgeEquiv
      (some (edgeOf H.tri (m.oldTet j) (π (m.oldTet j) _) (π (m.oldTet j) _))) = _
    rw [m.edgeEquiv_oldTet j ((π (m.oldTet j)).injective.ne ((Equiv.injective _).ne h.ne)),
      ← (exists_oldPlacing b j).choose_spec.2 a, ← (exists_oldPlacing b j).choose_spec.2 c]
    simp [TwoThreeMove.oldLabel, Equiv.Perm.mul_def]
  edge_new i a c h := by
    show edgeOf H'.tri (m.newTet (bipyramidIndex b i)) (π' (m.newTet (bipyramidIndex b i)) _)
      (π' (m.newTet (bipyramidIndex b i)) _) = _
    rw [m.edgeOf_newTet _ ((π' _).injective.ne ((Equiv.injective _).ne h.ne)),
      ← (exists_newPlacing b i).choose_spec.2 a, ← (exists_newPlacing b i).choose_spec.2 c]
    simp [TwoThreeMove.newLabel, Equiv.Perm.mul_def]
  span_axis := (m.edgeEquiv_none (by cases b <;> simp [bipyramidName, IsPole])
    (by cases b <;> simp [bipyramidName, IsPole])
    ((bipyramidName_injective b).ne (by decide))).symm
  outer := m.outerFace b
  face_old j a := by
    show (H.tri.side.symm (m.oldTet j, π (m.oldTet j) _)).1 = _
    rw [TetComplex.oldFace_eq_map]
    have hl : π (m.oldTet j) (((π (m.oldTet j)).symm * (m.oldOrder j).symm *
        (exists_oldPlacing b j).choose) a) =
          m.oldVertex j (bipyramidName b (TetComplex.oldPoint j a)) := by
      refine m.oldLabel_injective j ?_
      rw [m.oldLabel_oldVertex, ← (exists_oldPlacing b j).choose_spec.2 a]
      · simp [TwoThreeMove.oldLabel, Equiv.Perm.mul_def]
      · rw [← (exists_oldPlacing b j).choose_spec.2 a]
        exact Fin.succAbove_ne _ _
    rw [hl]
    rcases oldFace_cases b j a with ⟨hp, hF⟩ | ⟨q, hF, hq⟩ <;> rw [hF]
    · refine m.face_of_isPole ?_
      rw [m.oldLabel_oldVertex]
      · exact hp
      · rw [← (exists_oldPlacing b j).choose_spec.2 a]
        exact Fin.succAbove_ne _ _
    · rw [hq]
      rfl
  face_new i a := by
    show (H'.tri.side.symm (m.newTet (bipyramidIndex b i),
      π' (m.newTet (bipyramidIndex b i)) _)).1 = _
    rw [TetComplex.newFace_eq_map]
    have hne : bipyramidName b (TetComplex.newPoint i a) ≠ missedNew (bipyramidIndex b i) := by
      rw [← (exists_newPlacing b i).choose_spec.2 a]
      exact Fin.succAbove_ne _ _
    have hl : π' (m.newTet (bipyramidIndex b i)) (((π' (m.newTet (bipyramidIndex b i))).symm *
        (m.newOrder (bipyramidIndex b i)).symm * (exists_newPlacing b i).choose) a) =
          m.newVertex (bipyramidIndex b i) (bipyramidName b (TetComplex.newPoint i a)) := by
      refine m.newLabel_injective (bipyramidIndex b i) ?_
      rw [m.newLabel_newVertex hne, ← (exists_newPlacing b i).choose_spec.2 a]
      simp [TwoThreeMove.newLabel, Equiv.Perm.mul_def]
    rw [hl]
    rcases newFace_cases b i a with ⟨j, q, hF, hp, hq⟩ | ⟨q, l, hF, hp, hpair⟩ <;> rw [hF, hp]
    · have hold' := m.oldLabel_oldVertex (bipyramidName_outerPoint_ne b j q)
      have hx := m.sideCorr_outer (hold'.trans hq)
      refine Eq.trans ?_ (m.outerImage_eq hx (m.outerFace b j q) rfl).symm
      rw [show m.newVertex (bipyramidIndex b i) (missedOld j) =
          m.outerMap j (bipyramidIndex b i) (m.oldVertex j (bipyramidName b (outerPoint q))) from
        m.newLabel_injective (bipyramidIndex b i) (by
          rw [m.newLabel_newVertex (missedOld_ne_missedNew _ _), m.newLabel_outerMap, hold', hq,
            Equiv.swap_apply_right])]
    · show m.newFaceBetween (bipyramidIndex b i) l =
        m.newFaceBetween (bipyramidIndex b (innerPair q).1) (bipyramidIndex b (innerPair q).2)
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, m.newFaceBetween_comm]
  link_kept e := m.edgeEquiv_mem_linkEdges e
  axis_notMem := m.edgeEquiv_none_notMem

end TwoThreeHMove

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {G : Type w₁} [AddCommGroup G] {X : Set G} {k : Type w}
  [Field k] {Λ : Type v} [DecidableEq Λ]

/-- **The state sum across a 2–3 H-move.** For any positive numberings on both sides a class has
admissible colourings with equal scalar sums. -/
theorem exists_rankedSum_eq_of_twoThreeHMove (S : SymbolSystem G X k Λ) (hS : S.IsRankFree)
    (hX : IsSmallSymmetric X) (φ : FirstCohomologyClass M G) (m : TwoThreeHMove H H')
    {π : H.tri.Tet → Perm (Fin 4)} (hπ : H.tri.IsPositiveNumbering o π)
    {π' : H'.tri.Tet → Perm (Fin 4)} (hπ' : H'.tri.IsPositiveNumbering o π') :
    ∃ (Φ : H.Colouring G) (Φ' : H'.Colouring G) (rk : (toTetComplex H hπ).Vertex ↪ ℕ)
      (rk' : (toTetComplex H' hπ').Vertex ↪ ℕ), Φ.IsAdmissible X ∧ Φ'.IsAdmissible X ∧
      Φ.Represents φ ∧ Φ'.Represents φ ∧
      (toTetComplex H hπ).rankedSum rk S (toColouring H Φ hπ) =
        (toTetComplex H' hπ').rankedSum rk' S (toColouring H' Φ' hπ') := by
  classical
  obtain ⟨ψ, hψ, hA⟩ := exists_toClass_eq_forall_isAdmissible hX
    (L := fun b : Bool => bif b then L' else L)
    (fun b => Bool.rec (motive := fun b => HTriangulation M (bif b then L' else L)) H H' b) φ
  -- a numbering after the move that agrees with `π` on the kept tetrahedra
  obtain ⟨π'', hπ'', hkeep, hnew⟩ := m.exists_adapted_numbering hπ hπ'
  obtain ⟨b, hb⟩ : ∃ b, Perm.sign (π (m.oldTet 0)) = orientationSign b := by
    rcases Int.units_eq_one_or (Perm.sign (π (m.oldTet 0))) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  let μ := m.twoThree hπ hπ'' hkeep b (fun j => ((hnew j 0).symm.trans (hnew 0 0)).trans hb)
    (fun k => (hnew 0 k).trans hb)
  have hext : μ.Extends (toColouring H (cocycleColouring H ψ) hπ)
      (toColouring H' (cocycleColouring H' ψ) hπ'') := by
    intro e v hv
    obtain ⟨t, a, c, hac, rfl⟩ := exists_edgeOf_eq e
    have key : ∀ a c, a ≠ c →
        (toColouring H' (cocycleColouring H' ψ) hπ'').value
            (m.edgeEquiv (some (edgeOf H.tri t a c)))
            (Subtype.impEmbedding _ _ m.cornerSet_subset (cornerVertex H t a)) =
          (toColouring H (cocycleColouring H ψ) hπ).value (edgeOf H.tri t a c)
            (cornerVertex H t a) := fun a c hac => by
      obtain ⟨d, x', χ, hda, hdc, hx⟩ := m.exists_sideCorr_containing t a c
      rw [m.edgeEquiv_sideCorr hx hac hda.symm hdc.symm, toColouring_value _ _ _ _ hac,
        show Subtype.impEmbedding _ _ m.cornerSet_subset (cornerVertex H t a) =
          cornerVertex H' x'.1 (χ a) from Subtype.ext (m.cornerPoint_outer hx hda.symm).symm,
        toColouring_value _ _ _ _ (χ.injective.ne hac)]
      exact cocycleColouring_value_outer m ψ hx hda.symm hdc.symm
    rw [show (toTetComplex H hπ).ends (edgeOf H.tri t a c) = _ from vertexEnds_edgeOf H hac,
      Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact key a c hac
    · rw [← edgeOf_swap]
      exact key c a hac.symm
  let rk : (toTetComplex H hπ).Vertex ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let rk'' : (toTetComplex H' hπ'').Vertex ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let rk' : (toTetComplex H' hπ').Vertex ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  refine ⟨cocycleColouring H ψ, cocycleColouring H' ψ, rk, rk', hA false, hA true,
    cocycleColouring_represents H hψ, cocycleColouring_represents H' hψ, ?_⟩
  rw [← rankedSum_eq_of_numberings hS hπ'' hπ' (hA true) rk'' rk']
  exact μ.rankedSum_eq hS hext (toColouring_isAdmissible H' _ hπ'' (hA true)) rk rk''

end SpineCalculus

end
