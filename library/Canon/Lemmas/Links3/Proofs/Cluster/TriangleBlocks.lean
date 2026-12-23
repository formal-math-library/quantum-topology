/-
The blocks of a triangle of an ideal triangulation, in the proof and in the library.
-/
import Canon.Lemmas.Cluster.MutationFinite.SideLabelling
import Canon.Lemmas.Links3.Proofs.Cluster.BlockDecomposable
import Canon.Lemmas.Links3.Proofs.Cluster.BlockDecomposition
import Canon.Published3.Surface.TriangleBlocks

/-!
# The blocks of a triangle

The proof that the quiver of an ideal triangulation is block-decomposable lists the blocks of each
triangle by the numbers of arcs that stand at its sides: none at a side on the boundary, two at the
loop of a self-folded triangle, and one at every other side.  These are the blocks that the triangle
contributes in the sense of Fomin, Shapiro and Thurston.

## Main results

* `Published3.Links.exists_isTriangleBlocks`
-/

open Surface.IdealTriangulation
open Published3.Links.BlockDecomposition (toQuiv kind)

namespace Published3.Links

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [DecidableEq E]
  (T : Surface.IdealTriangulation S F E)

namespace TriangleBlocks

/-- The loop around an edge is the edge that stands for it. -/
theorem enclosingLoop_eq (a : E) : enclosingLoop T a = T.standIn a :=
  Finset.mem_singleton.1 ((Finset.ext_iff.1 (T.enclosingEdges_eq_standIn a) _).1
    (Finset.choose_mem _ _ (existsUnique_mem_enclosingEdges T a)))

variable {T}

/-- The contribution of a triangle with three different sides. -/
theorem faceTerm_eq {f : F} (hf : Function.Injective (T.side f)) (a b : E) :
    T.faceTerm f (T.standIn a) (T.standIn b) = triangleAdjacency T f a b := by
  have key : ∀ (e e' : E), T.faceTerm f e e' =
      if ∃ k, T.side f (k + 1) = e ∧ T.side f k = e' then 1
      else if ∃ k, T.side f k = e ∧ T.side f (k + 1) = e' then -1 else 0 := by
    intro e e'
    by_cases he : ∃ k, T.side f k = e
    · by_cases he' : ∃ k, T.side f k = e'
      · obtain ⟨k, rfl⟩ := he
        obtain ⟨l, rfl⟩ := he'
        simp only [faceTerm, hf.eq_iff]
        revert k l
        decide
      · push Not at he'
        simp [faceTerm, he']
    · push Not at he
      simp [faceTerm, he]
  rw [key, triangleAdjacency, Matrix.of_apply, enclosingLoop_eq, enclosingLoop_eq]

/-- A folded edge stands for no edge. -/
theorem standIn_ne {f : F} {k : Fin 3} (hk : T.side f k = T.side f (k + 1)) (a : E) :
    T.standIn a ≠ T.side f k := by
  have h3 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  intro h
  rcases T.eq_standIn_iff.1 h.symm with ⟨g, m, h1, h2, h4⟩ | ⟨h1, h2⟩
  · have hne : T.side f k ≠ T.side f (k + 2) := fun h5 => by
      rcases T.eq_or_eq_of_side_eq (p := (f, k)) (q := (f, k + 1)) (r := (f, k + 2))
        (fun h => h3 k (congrArg Prod.snd h)) rfl hk.symm h5.symm with h | h
      · exact (by decide : ∀ k : Fin 3, k + 2 ≠ k) k (congrArg Prod.snd h)
      · exact (by decide : ∀ k : Fin 3, k + 2 ≠ k + 1) k (congrArg Prod.snd h)
    rcases T.eq_or_eq_of_side_eq (p := (f, k)) (q := (f, k + 1)) (r := (g, m + 2))
      (fun h => h3 k (congrArg Prod.snd h)) rfl hk.symm h4 with h | h <;>
    obtain ⟨rfl, hm⟩ := Prod.mk.inj h
    · obtain rfl : m = k + 1 := (by decide : ∀ m k : Fin 3, m + 2 = k → m = k + 1) m k hm
      exact hne (hk.trans (h1.trans (h2.symm.trans (congrArg _ (add_assoc k 1 1)))))
    · obtain rfl : m = k + 2 := (by decide : ∀ m k : Fin 3, m + 2 = k + 1 → m = k + 2) m k hm
      refine hne ((congrArg (T.side g) ?_).trans (h2.trans h1.symm))
      exact (by decide : ∀ k : Fin 3, k = k + 2 + 1) k
  · exact h1 f k h2 (hk.symm.trans h2)

/-- A triangle that is folded has the matrix zero. -/
theorem triangleAdjacency_eq_zero {f : F} (hf : ¬ Function.Injective (T.side f)) (a b : E) :
    triangleAdjacency T f a b = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, T.side f k = T.side f (k + 1) := by
    by_contra hno
    push Not at hno
    exact hf (Surface.injective_of_forall_ne_add_one hno)
  have key : ∀ m a b, ¬ (T.side f m = T.standIn a ∧ T.side f (m + 1) = T.standIn b) := by
    rintro m a b ⟨h1, h2⟩
    rcases (by decide : ∀ m k : Fin 3, m = k ∨ m = k + 1 ∨ m + 1 = k) m k with rfl | rfl | rfl
    · exact standIn_ne hk a h1.symm
    · exact standIn_ne hk a (h1.symm.trans hk.symm)
    · exact standIn_ne hk b h2.symm
  rw [triangleAdjacency, Matrix.of_apply, enclosingLoop_eq, enclosingLoop_eq, if_neg, if_neg]
  · exact fun ⟨m, h⟩ => key m a b h
  · exact fun ⟨m, h⟩ => key m b a h.symm

omit [Fintype F] [DecidableEq E] in
/-- An edge of a triangle with three different sides is not folded. -/
theorem side_add_one_ne {f : F} (hf : Function.Injective (T.side f)) {k : Fin 3} {g : F} {m : Fin 3}
    (hg : T.side g m = T.side f k) : T.side g (m + 1) ≠ T.side f k := by
  intro hg'
  have h3 : ∀ m : Fin 3, m ≠ m + 1 := by decide
  have hgf : g ≠ f := by
    rintro rfl
    exact h3 m (hf (hg.trans hg'.symm))
  rcases T.eq_or_eq_of_side_eq (p := (g, m)) (q := (g, m + 1)) (r := (f, k))
    (fun h => h3 m (congrArg Prod.snd h)) hg hg' rfl with h | h
  exacts [hgf (congrArg Prod.fst h).symm, hgf (congrArg Prod.fst h).symm]

variable [Finite E]

/-- Two arcs stand at a side exactly when it is the loop of a self-folded triangle. -/
theorem length_eq_two_iff {f : F} (hf : Function.Injective (T.side f)) (k : Fin 3) :
    (T.standFor (T.side f k)).length = 2 ↔
      ∃ g m, T.side g m = T.side g (m + 1) ∧ T.side g (m + 2) = T.side f k := by
  obtain ⟨h1, h2⟩ := T.length_standFor hf (k := k) rfl
  refine ⟨h2, ?_⟩
  rintro ⟨g, m, hg, hg'⟩
  have h3 : ∀ m : Fin 3, m ≠ m + 1 ∧ m ≠ m + 2 ∧ m + 1 ≠ m + 2 := by decide
  have hgf : g ≠ f := by
    rintro rfl
    exact (h3 m).1 (hf hg)
  have ha : ¬ T.IsBoundaryEdge (T.side g m) := fun h =>
    (h3 m).1 (congrArg Prod.snd (h.unique (y₁ := (g, m)) (y₂ := (g, m + 1)) rfl hg.symm))
  have he : ¬ T.IsBoundaryEdge (T.side f k) := fun h =>
    hgf (congrArg Prod.fst (h.unique (y₁ := (g, m + 2)) (y₂ := (f, k)) hg' rfl))
  have hne : T.side g m ≠ T.side f k := fun h =>
    side_add_one_ne hf h (hg.symm.trans h)
  have hma : (⟨_, ha⟩ : {e : E // ¬ T.IsBoundaryEdge e}) ∈ T.standFor (T.side f k) :=
    T.mem_standFor.2 (T.eq_standIn_iff.2 (Or.inl ⟨g, m, rfl, hg.symm, hg'⟩)).symm
  have hme : (⟨_, he⟩ : {e : E // ¬ T.IsBoundaryEdge e}) ∈ T.standFor (T.side f k) :=
    T.mem_standFor.2 (T.eq_standIn_iff.2 (Or.inr ⟨fun _ _ => side_add_one_ne hf, rfl⟩)).symm
  refine le_antisymm h1 ?_
  by_contra hlt
  obtain h0 | ⟨x, hx⟩ : T.standFor (T.side f k) = [] ∨ ∃ x, T.standFor (T.side f k) = [x] := by
    generalize T.standFor (T.side f k) = L at hlt
    match L with
    | [] => exact Or.inl rfl
    | [x] => exact Or.inr ⟨x, rfl⟩
    | x :: y :: L => simp at hlt
  · rw [h0] at hma
    cases hma
  · rw [hx, List.mem_singleton] at hma hme
    exact hne (congrArg Subtype.val (hma.trans hme.symm))

/-- No arc stands at a side exactly when it is on the boundary. -/
theorem length_eq_zero_iff {f : F} (hf : Function.Injective (T.side f)) (k : Fin 3) :
    (T.standFor (T.side f k)).length = 0 ↔
      (Finset.univ.filter fun p : F × Fin 3 => T.side p.1 p.2 = T.side f k).card = 1 := by
  have hb : (Finset.univ.filter fun p : F × Fin 3 => T.side p.1 p.2 = T.side f k).card = 1 ↔
      T.IsBoundaryEdge (T.side f k) := by
    rw [Finset.card_eq_one, IsBoundaryEdge]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, (Finset.mem_filter.1 ((Finset.ext_iff.1 hp p).2 (Finset.mem_singleton_self p))).2,
        fun q hq => ?_⟩
      exact Finset.mem_singleton.1 (hp ▸ Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)
    · rintro ⟨p, hp, h⟩
      exact ⟨p, Finset.ext fun q => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨h q, fun h => h ▸ hp⟩⟩
  rw [hb, List.length_eq_zero_iff]
  constructor
  · intro h
    by_contra he
    have hme : (⟨_, he⟩ : {e : E // ¬ T.IsBoundaryEdge e}) ∈ T.standFor (T.side f k) :=
      T.mem_standFor.2 (T.eq_standIn_iff.2 (Or.inr ⟨fun _ _ => side_add_one_ne hf, rfl⟩)).symm
    rw [h] at hme
    cases hme
  · intro h
    refine List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_
    rcases T.eq_standIn_iff.1 (T.mem_standFor.1 ha).symm with ⟨g, m, h1, h2, h3⟩ | ⟨-, h1⟩
    · obtain rfl := congrArg Prod.fst (h.unique (y₁ := (g, m + 2)) (y₂ := (f, k)) h3 rfl)
      exact (by decide : ∀ m : Fin 3, m ≠ m + 1) m (hf (h1.trans h2.symm))
    · exact a.2 (h1 ▸ h)

omit [Fintype F] in
/-- The types of the blocks in the table of the proof are those of the puzzle pieces. -/
theorem faceTable_mem_pieceTypes : ∀ s₀ < 3, ∀ s₁ < 3, ∀ s₂ < 3,
    ((Cluster.Quiv.faceTable s₀ s₁ s₂).map fun b => BlockDecomposable.blockType b.1) ∈
      pieceTypes (Finset.univ.filter fun k : Fin 3 => ![s₀, s₁, s₂] k = 2).card
        (Finset.univ.filter fun k : Fin 3 => ![s₀, s₁, s₂] k = 0).card := by
  decide

/-- The names of the types of blocks correspond. -/
theorem blockType_kind (t : Cluster.BlockType) : BlockDecomposable.blockType (kind t) = t := by
  cases t <;> rfl

end TriangleBlocks

open TriangleBlocks

/-- **The blocks of a triangle** of an ideal triangulation which the proof lists are the blocks
that the triangle contributes to the block decomposition of the quiver. -/
theorem exists_isTriangleBlocks [Finite E] (f : F) :
    ∃ L : List (Cluster.Block {e : E // ¬ T.IsBoundaryEdge e}),
      L.map toQuiv = T.faceBlocks f ∧ IsTriangleBlocks T f L := by
  obtain ⟨hvalid, hsum, -⟩ := T.faceBlocks_spec f
  obtain ⟨L, hL⟩ : ∃ L, List.map toQuiv L = T.faceBlocks f := by
    have : T.faceBlocks f ∈ Set.range (List.map toQuiv) := by
      rw [Set.range_list_map]
      exact fun b hb => BlockDecomposition.exists_toQuiv (hvalid b hb)
    exact this
  refine ⟨L, hL, ?_, fun i j => ?_⟩
  · have htype : L.map (·.type) =
        (T.faceBlocks f).map fun b => BlockDecomposable.blockType b.kind := by
      rw [← hL, List.map_map]
      exact List.map_congr_left fun b _ => (blockType_kind b.type).symm
    rw [htype]
    by_cases hf : Function.Injective (T.side f)
    · rw [if_pos hf]
      let s : Fin 3 → ℕ := fun k => (T.standFor (T.side f k)).length
      have hs3 : ∀ k, s k < 3 := fun k => Nat.lt_succ_of_le (T.length_standFor hf rfl).1
      have hvec : ∀ k : Fin 3, ![s 0, s 1, s 2] k = s k := fun k => by fin_cases k <;> rfl
      have hm := faceTable_mem_pieceTypes (s 0) (hs3 0) (s 1) (hs3 1) (s 2) (hs3 2)
      rw [show (Finset.univ.filter fun k : Fin 3 => ![s 0, s 1, s 2] k = 2).card = loopSides T f
          from congrArg Finset.card (Finset.filter_congr fun k _ => by
            rw [hvec]; exact length_eq_two_iff hf k),
        show (Finset.univ.filter fun k : Fin 3 => ![s 0, s 1, s 2] k = 0).card = boundarySides T f
          from congrArg Finset.card (Finset.filter_congr fun k _ => by
            rw [hvec]; exact length_eq_zero_iff hf k)] at hm
      convert hm using 1
      cases harcs : T.faceArcs f with
      | nil =>
        obtain ⟨h01, h2⟩ := List.append_eq_nil_iff.1 harcs
        obtain ⟨h0, h1⟩ := List.append_eq_nil_iff.1 h01
        simp [s, faceBlocks, hf, harcs, h0, h1, h2, Cluster.Quiv.faceTable]
      | cons d t =>
        simp [s, faceBlocks, hf, harcs, Cluster.Quiv.labelBlocks, Cluster.Quiv.Block.map]
    · simp [faceBlocks, hf]
  · have hget : (List.ofFn fun i => toQuiv (L.get i)) = T.faceBlocks f := by
      rw [← hL]
      change List.ofFn (toQuiv ∘ L.get) = _
      rw [← List.map_ofFn, List.ofFn_get]
    refine (BlockDecomposition.blockSum_eq L.get i j).symm.trans ?_
    rw [hget, hsum]
    by_cases hf : Function.Injective (T.side f)
    · exact faceTerm_eq hf i j
    · rw [T.faceTerm_eq_zero hf, triangleAdjacency_eq_zero hf]

end Published3.Links
