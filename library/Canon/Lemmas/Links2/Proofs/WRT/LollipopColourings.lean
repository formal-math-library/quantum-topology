import Canon.Bridge.Proofs.GilmerMasbaum.TreeColourings
import Canon.Lemmas.Links2.Proofs.WRT.LollipopTree

/-!
# Small colourings of lollipop trees

The official small colourings `WRT.lollipopColourings G loop p` colour the edges of a lollipop tree
`G` in a disc with holes.  The proofs colour binary trees instead: a member of
`Canon.BHMVPlanar.TreeColouring τ m g` has `g` loops with colours below `m` and colours at the
vertices of a bracketing `τ` of the loops, and a member of `Canon.BHMVPlanar.LollipopPath k m g` has
the loops in a row, with the colours along the row.  At `p = 2 m + 1` they are the official small
colourings, edge by edge: the first of every lollipop tree, the second of those in a row.

## Main definitions

* `Published2.Links.Lollipop.row n`: the bracketing `((∘ ∘) ∘) ⋯ ∘` of `n + 1` leaves.

## Main results

* `Published2.Links.Lollipop.exists_treeColouring_equiv`: coloured trees, for every lollipop tree of
  genus at least two.
* `Published2.Links.Lollipop.exists_treeColouring_equiv_one`: coloured trees, for a single loop.
* `Published2.Links.Lollipop.exists_lollipopPath_equiv`: coloured paths are the coloured trees of
  the bracketing `row n`.
* `Published2.Links.Lollipop.exists_colouring_equiv_lollipopPath`: coloured paths, for a lollipop
  tree with its loops in a row.
-/

noncomputable section

open Set

namespace Published2.Links.Lollipop

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- **Small colourings are coloured trees.**  Let `G` be an official lollipop tree of genus `g ≥ 2`
without univalent vertices.  Seen from one of its edges the edges that are not loops form two binary
trees `L` and `R`, with the loops at their leaves in some order `π`, and the official small
colourings of `G` at `p = 2 m + 1` are the coloured trees of the proofs for the bracketing with the
branches `L` and `R`: the loop `t` of the coloured tree has the colour of the loop `π t` of `G`, the
vertices have the colours of the edges below them, and the leaves those of the sticks. -/
theorem exists_treeColouring_equiv (hG : WRT.IsLollipopTree G loop) (hg : 2 ≤ g)
    (hc : ∀ v, (G.halfEdges v).card ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (L R : Canon.EdgeTree nE g) (π : Fin g ≃ Fin g)
      (E : WRT.lollipopColourings G loop (2 * m + 1) ≃
        Canon.BHMVPlanar.TreeColouring (.node L.shape R.shape) m g),
      L.leaves ++ R.leaves = List.ofFn π ∧ (∀ e ∉ range loop, e ∈ L.edges ∨ e ∈ R.edges) ∧
      ∀ σ : WRT.lollipopColourings G loop (2 * m + 1),
        (∀ t, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t))) ∧
        (E σ).1.2 = .node 0 (L.colour σ.1) (R.colour σ.1) ∧
        ∀ t : Fin g, (E σ).1.2.leafColour t = WRT.stickColour G loop σ.1 (π t) := by
  obtain ⟨slot, hI⟩ := (exists_lollipopIncidence_iff hG.1 hG.2.1).2 ⟨hG, hg, hc⟩
  obtain ⟨L, R, hL, hR, hLR⟩ := hI.exists_rootEdge (by omega)
  obtain ⟨π, hπ, -⟩ := hI.exists_leafOrder hL hR hLR
  obtain ⟨E, hE⟩ := hI.exists_treeColourings (hG.2.2.closed hc) hm rfl hL hR hLR hπ
  exact ⟨L, R, π, E, hπ, fun e he => hI.mem_edges_or hL hR hLR he, hE⟩

/-- The official small colourings of a single loop at `p = 2 m + 1` are the coloured trees of the
proofs with one leaf, which has the colour `0`: the loop keeps its colour. -/
theorem exists_treeColouring_equiv_one {loop : Fin 1 → Fin nE} (hG : WRT.IsLollipopTree G loop)
    (hc : ∀ v, (G.halfEdges v).card ≠ 1) (m : ℕ) :
    ∃ E : WRT.lollipopColourings G loop (2 * m + 1) ≃ Canon.BHMVPlanar.TreeColouring .leaf m 1,
      ∀ σ, ((E σ).1.1 0 : ℕ) = σ.1 (loop 0) ∧ (E σ).1.2 = .leaf 0 ∧
        WRT.stickColour G loop σ.1 0 = 0 :=
  WRT.exists_treeColourings_one (hG.2.2.closed hc) rfl

/-- The bracketing `((∘ ∘) ∘) ⋯ ∘` of a row of `n + 1` leaves. -/
def row : ℕ → Canon.Bracketing
  | 0 => .leaf
  | n + 1 => .node (row n) .leaf

/-- The bracketing of a row of `n + 1` leaves with the colours `s` at the leaves and the colours `c`
along the row. -/
def rowTree (c s : ℕ → ℕ) : ℕ → Canon.ColourTree
  | 0 => .leaf (s 0)
  | n + 1 => .node (c (n + 2)) (rowTree c s n) (.leaf (s (n + 1)))

open Canon (Bracketing ColourTree)
open Canon.TL (truncatedCG)
open Canon.BHMVPlanar (LollipopPath TreeColouring)

/-- The bracketing under a coloured row. -/
theorem shape_rowTree (c s : ℕ → ℕ) : ∀ n, (rowTree c s n).shape = row n
  | 0 => rfl
  | n + 1 => by rw [rowTree, ColourTree.shape, shape_rowTree c s n]; rfl

/-- A row has one leaf more than inner vertices. -/
theorem size_row : ∀ n, (row n).size = n + 1
  | 0 => rfl
  | n + 1 => by rw [row, Bracketing.size, size_row n]; rfl

/-- The colours of the leaves of a coloured row. -/
theorem leafColour_rowTree (c s : ℕ → ℕ) : ∀ n, ∀ t ≤ n, (rowTree c s n).leafColour t = s t
  | 0, t, ht => by
    obtain rfl : t = 0 := by omega
    rfl
  | n + 1, t, ht => by
    rw [rowTree, ColourTree.leafColour, shape_rowTree, size_row]
    split_ifs with h
    · exact leafColour_rowTree c s n t (by omega)
    · obtain rfl : t = n + 1 := by omega
      simp [ColourTree.leafColour]

/-- A coloured row depends on the colours at its leaves and vertices. -/
theorem rowTree_inj {c c' s s' : ℕ → ℕ} : ∀ {n}, rowTree c s n = rowTree c' s' n ↔
    (∀ t ≤ n, s t = s' t) ∧ ∀ t, 2 ≤ t → t ≤ n + 1 → c t = c' t
  | 0 => by
    simp only [rowTree, ColourTree.leaf.injEq, Nat.le_zero, forall_eq]
    exact ⟨fun h => ⟨h, fun t h1 h2 => by omega⟩, And.left⟩
  | n + 1 => by
    simp only [rowTree, ColourTree.node.injEq, ColourTree.leaf.injEq, rowTree_inj (n := n)]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      refine ⟨fun t ht => ?_, fun t h2t ht => ?_⟩
      · rcases Nat.lt_or_ge n t with h | h
        · rwa [show t = n + 1 by omega]
        · exact h2 t h
      · rcases Nat.lt_or_ge (n + 1) t with h | h
        · rwa [show t = n + 2 by omega]
        · exact h3 t h2t h
    · rintro ⟨h1, h2⟩
      exact ⟨h2 _ (by omega) le_rfl, ⟨fun t ht => h1 t (by omega), fun t h ht => h2 t h (by omega)⟩,
        h1 _ le_rfl⟩

/-- A coloured row is admissible with the last colour at its root when its colours form a path. -/
theorem isAdmissible_rowTree {k : ℕ} {c s : ℕ → ℕ} (h0 : c 0 = 0) : ∀ {n},
    (∀ t ≤ n, truncatedCG k (c t) (s t) (c (t + 1)) = 1) →
      (rowTree c s n).IsAdmissible k ∧ (rowTree c s n).root = c (n + 1)
  | 0, h => by
    have := Canon.TL.truncatedCG_eq_one_iff.1 (h 0 le_rfl)
    rw [h0] at this
    simp only [rowTree, ColourTree.IsAdmissible, ColourTree.root]
    omega
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := isAdmissible_rowTree h0 (n := n) fun t ht => h t (by omega)
    have := h (n + 1) le_rfl
    refine ⟨⟨by rwa [h2], h1, ?_⟩, rfl⟩
    have := Canon.TL.truncatedCG_eq_one_iff.1 this
    simp only [ColourTree.IsAdmissible]
    omega

/-- Every admissible colouring of a row is a path. -/
theorem exists_eq_rowTree {k : ℕ} : ∀ {n} {T : ColourTree}, T.shape = row n → T.IsAdmissible k →
    ∃ c s : ℕ → ℕ, c 0 = 0 ∧ (∀ t, c t ≤ k) ∧ T = rowTree c s n ∧ c (n + 1) = T.root ∧
      ∀ t ≤ n, truncatedCG k (c t) (s t) (c (t + 1)) = 1
  | 0, .leaf a, _, h => by
    refine ⟨fun t => if t = 0 then 0 else a, fun _ => a, by simp, fun t => ?_, rfl,
      by simp [ColourTree.root], fun t ht => ?_⟩
    · show (if t = 0 then 0 else a) ≤ k
      split_ifs
      exacts [Nat.zero_le _, h]
    · obtain rfl : t = 0 := by omega
      have : a ≤ k := h
      rw [Canon.TL.truncatedCG_eq_one_iff]
      simp
      omega
  | n + 1, .node r T (.leaf a), hs, h => by
    simp only [ColourTree.shape, row, Bracketing.node.injEq, and_true] at hs
    obtain ⟨c, s, h0, hk, rfl, hr, hp⟩ := exists_eq_rowTree hs h.2.1
    have hrk : r ≤ k := h.root_le
    refine ⟨Function.update c (n + 2) r, Function.update s (n + 1) a, ?_, fun t => ?_, ?_, ?_,
      fun t ht => ?_⟩
    · rw [Function.update_of_ne (by omega), h0]
    · by_cases ht : t = n + 2
      · subst ht
        simpa using hrk
      · rw [Function.update_of_ne ht]
        exact hk t
    · rw [rowTree, Function.update_self, Function.update_self, ColourTree.node.injEq]
      refine ⟨rfl, rowTree_inj.2 ⟨fun t ht => ?_, fun t _ ht => ?_⟩, rfl⟩ <;>
        rw [Function.update_of_ne (by omega)]
    · simp [ColourTree.root]
    · rcases Nat.lt_or_ge n t with hn | hn
      · obtain rfl : t = n + 1 := by omega
        rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self, hr]
        exact h.1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hp t hn
  | n + 1, .node r T (.node _ _ _), hs, _ => by simp [ColourTree.shape, row] at hs
  | 0, .node _ _ _, hs, _ => by simp [ColourTree.shape, row] at hs
  | n + 1, .leaf _, hs, _ => by simp [ColourTree.shape, row] at hs

/-- The coloured row of a path of the proofs. -/
private theorem rowTree_mem {k m n : ℕ} (x : LollipopPath k m (n + 1)) :
    rowTree x.colours x.sticks n ∈
      (row n).colourings k (rowTree x.colours x.sticks n).leafColour 0 := by
  obtain ⟨h1, h2⟩ := isAdmissible_rowTree (n := n) x.colours_zero fun t ht =>
    x.truncatedCG_colours (Nat.lt_succ_of_le ht)
  exact Bracketing.mem_colourings.2 ⟨shape_rowTree _ _ _, h2.trans x.colours_self, h1,
    fun _ _ => rfl⟩

/-- **Coloured paths are coloured rows.**  The paths `Canon.BHMVPlanar.LollipopPath` of `n + 1`
loops are the coloured trees `Canon.BHMVPlanar.TreeColouring` of the bracketing `((∘ ∘) ∘) ⋯ ∘`: the
loops are the same, the leaves are the sticks, and the vertices have the colours of the path. -/
theorem exists_lollipopPath_equiv (m n : ℕ) :
    ∃ E : LollipopPath (2 * m - 1) m (n + 1) ≃ TreeColouring (row n) m (n + 1),
      ∀ x, (E x).1.1 = x.1.1 ∧ (E x).1.2 = rowTree x.colours x.sticks n := by
  let f : LollipopPath (2 * m - 1) m (n + 1) → TreeColouring (row n) m (n + 1) := fun x =>
    ⟨(x.1.1, rowTree x.colours x.sticks n), rowTree_mem x, fun t ht => by
      rw [leafColour_rowTree _ _ _ _ (Nat.le_of_lt_succ ht)]
      exact x.truncatedCG_sticks ht⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      obtain ⟨hs, hc⟩ := rowTree_inj.1 h2
      have h01 : ∀ z : LollipopPath (2 * m - 1) m (n + 1), z.colours 1 = z.sticks 0 := fun z => by
        have := Canon.TL.truncatedCG_eq_one_iff.1
          (z.truncatedCG_colours (t := 0) (by omega))
        rw [z.colours_zero, Nat.zero_add] at this
        omega
      refine LollipopPath.ext_of_eq (fun j => congrFun h1 j) (fun t ht => hs t (by omega))
        fun t ht => ?_
      rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | h2
      · rw [x.colours_zero, y.colours_zero]
      · rw [h01, h01, hs 0 (by omega)]
      · exact hc t h2 ht
    · rintro ⟨⟨a, T⟩, hT, hs⟩
      obtain ⟨hsh, h0, hadm, -⟩ := Bracketing.mem_colourings.1 hT
      obtain ⟨c, s, hc0, hk, rfl, hr, hp⟩ := exists_eq_rowTree hsh hadm
      have hsk : ∀ t ≤ n, s t < 2 * m - 1 + 1 := fun t ht => by
        have := Canon.TL.truncatedCG_eq_one_iff.1 (hp t ht)
        omega
      refine ⟨⟨(a, fun j => ⟨s j, hsk j (Nat.le_of_lt_succ j.isLt)⟩,
        fun t => ⟨c t, Nat.lt_succ_of_le (hk t)⟩), fun j => ?_,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hc0, hr.trans h0, fun t =>
            hp t (Nat.le_of_lt_succ t.isLt)⟩⟩, Subtype.ext (Prod.ext rfl (rowTree_inj.2
              ⟨fun t ht => ?_, fun t _ ht => ?_⟩))⟩
      · have := hs j j.isLt
        rwa [leafColour_rowTree _ _ _ _ (Nat.le_of_lt_succ j.isLt), Canon.BHMVPlanar.loopsExt,
          dif_pos j.isLt] at this
      · rw [LollipopPath.sticks, dif_pos (by omega)]
      · rw [LollipopPath.colours, dif_pos (by omega)]
  exact ⟨Equiv.ofBijective f hf, fun x => ⟨rfl, rfl⟩⟩

/-- **Small colourings of a row of lollipops are coloured paths.**  Let the banded graph `G` have
the incidences of a lollipop tree of genus `g`, let an edge part it into the trees `L` and `R`, and
let these form a row: `((∘ ∘) ∘) ⋯ ∘`.  Then the official small colourings of `G` at `p = 2 m + 1`
are the paths `Canon.BHMVPlanar.LollipopPath` of the proofs.  The colours of the loops, of their
sticks and of the edges along the row are the same. -/
theorem exists_colouring_equiv_lollipopPath {n : ℕ} {loop : Fin (n + 1) → Fin nE}
    {slot : Fin nE → Bool → Fin 3} (hG : WRT.IsLollipopTree G loop)
    (hI : Canon.LollipopIncidence G.ends loop slot) {L R : Canon.EdgeTree nE (n + 1)}
    (hL : L.Hangs G.ends loop slot) (hR : R.Hangs G.ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) (hrow : .node L.shape R.shape = row n)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (π : Fin (n + 1) ≃ Fin (n + 1))
      (E : WRT.lollipopColourings G loop (2 * m + 1) ≃ LollipopPath (2 * m - 1) m (n + 1)),
      L.leaves ++ R.leaves = List.ofFn π ∧ ∀ σ : WRT.lollipopColourings G loop (2 * m + 1),
        (∀ t, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t))) ∧
        (∀ t, ((E σ).1.2.1 t : ℕ) = WRT.stickColour G loop σ.1 (π t)) ∧
        .node 0 (L.colour σ.1) (R.colour σ.1) = rowTree (E σ).colours (E σ).sticks n := by
  obtain ⟨h2, h3, -⟩ := ((lollipopIncidence_iff hG.1 hG.2.1 slot).1 hI).2
  obtain ⟨π, hπ, -⟩ := hI.exists_leafOrder hL hR hLR
  have h := hI.exists_treeColourings (hG.2.2.closed h3) hm rfl hL hR hLR hπ
  rw [hrow] at h
  obtain ⟨E, hE⟩ := h
  obtain ⟨P, hP⟩ := exists_lollipopPath_equiv m n
  refine ⟨π, E.trans P.symm, hπ, fun σ => ?_⟩
  obtain ⟨h1, h2⟩ := hP (P.symm (E σ))
  rw [P.apply_symm_apply] at h1 h2
  obtain ⟨e1, e2, e3⟩ := hE σ
  refine ⟨fun t => ?_, fun t => ?_, e2.symm.trans h2⟩
  · rw [← e1, h1]
    rfl
  · rw [← e3, h2, leafColour_rowTree _ _ _ _ (Nat.le_of_lt_succ t.isLt), LollipopPath.sticks,
      dif_pos t.isLt]
    rfl

end Published2.Links.Lollipop
