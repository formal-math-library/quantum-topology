/-
Surfaces and arcs of a coloured step in the local model.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelParity

/-!
# Surfaces and arcs in the local model

The Euler characteristics of a coloured step and the places at which its pigments part are those
computed from the masks, once each edge of the model is contracted to the node at its start.

* `GlFoam.DrawnDiagram.IsBraidWord.eulerChar_step`: the Euler characteristics.
* `GlFoam.DrawnDiagram.modelRetract`: the node to which a point is contracted.
* `GlFoam.DrawnDiagram.IsBraidWord.parted_coloursAt_node`,
  `GlFoam.DrawnDiagram.IsBraidWord.parted_rim_iff`: parting at nodes and along edges.
-/

namespace GlFoam

open Triangulation BraidModel

namespace BraidModel

variable {C : Type*} {idx : C → ℕ}

/-- Two pigments are separated by a set exactly when their names are by its mask. -/
theorem Reads.separates_iff {T : Finset C} {s : ℕ} (h : Reads idx T s) (i j : C) :
    ¬(i ∈ T ↔ j ∈ T) ↔ separates (idx i) (idx j) s = true := by
  rw [h.mem_iff, h.mem_iff, separates]
  cases hasBit s (idx i) <;> cases hasBit s (idx j) <;> simp

/-- Sets part exactly when their masks do, empty sets and zero masks aside. -/
theorem parted_iff {N : ℕ} {idx : Fin N → ℕ} {X : Set (Finset (Fin N))} {L : List ℕ}
    (h₁ : ∀ T ∈ X, ∃ s ∈ L, Reads idx T s) (h₂ : ∀ s ∈ L, ∃ T, Reads idx T s ∧ (T ∈ X ∨ T = ∅))
    (i j : Fin N) : Parted X i j ↔ parted L (idx i) (idx j) = true := by
  have one : ∀ i j : Fin N, (∃ T ∈ X, i ∈ T ∧ j ∉ T) ↔
      L.any (fun s => hasBit s (idx i) && !hasBit s (idx j)) = true := fun i j => by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨T, hT, hi, hj⟩
      obtain ⟨s, hs, hr⟩ := h₁ T hT
      rw [hr.mem_iff] at hi hj
      exact ⟨s, hs, by simp [hi, hj]⟩
    · rintro ⟨s, hs, hb⟩
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hb
      obtain ⟨T, hr, hT⟩ := h₂ s hs
      have hi := (hr.mem_iff i).2 hb.1
      exact ⟨T, hT.resolve_right fun e => Finset.notMem_empty i (e ▸ hi), hi,
        fun hj => Bool.noConfusion (hb.2.symm.trans ((hr.mem_iff j).1 hj))⟩
  rw [Parted, parted, Bool.and_eq_true, one i j, one j i]

/-- Equal indicators are of equivalent conditions. -/
theorem iff_of_indicator {a b : Prop} [Decidable a] [Decidable b]
    (e : (if a then (1 : ℤ) else 0) = if b then 1 else 0) : a ↔ b := by
  split_ifs at e <;> first | omega | tauto

/-- Two conditions that change alike keep whether they agree. -/
theorem iff_iff_of_indicator {a b a' b' : Prop} [Decidable a] [Decidable b] [Decidable a']
    [Decidable b'] {z : ℤ} (e : (if a' then (1 : ℤ) else 0) = (if a then 1 else 0) + z)
    (e' : (if b' then (1 : ℤ) else 0) = (if b then 1 else 0) + z) : (a' ↔ b') ↔ (a ↔ b) := by
  split_ifs at e e' <;> first | omega | tauto

/-- A difference of counts is a sum over a list. -/
theorem card_get_sub_card_get {α : Type*} (L : List α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] :
    ((Finset.univ.filter fun j => p (L.get j)).card : ℤ) -
        (Finset.univ.filter fun j => q (L.get j)).card =
      (L.map fun x => (if p x then (1 : ℤ) else 0) - if q x then 1 else 0).sum := by
  rw [← Finset.sum_boole (fun j => p (L.get j)), ← Finset.sum_boole (fun j => q (L.get j)),
    ← Finset.sum_sub_distrib, ← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
  simp [List.get_eq_getElem]

end BraidModel

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {s : D.State} {g : D.Piece → ℕ}

open Classical in
/-- The selected pairs of a web on pieces are the ends of the selected pieces. -/
theorem mem_selectedPairs_pieceWeb (hg : D.IsThinning s g)
    (γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)) {Sel : Finset (Fin N) → Prop}
    (hSel : ¬Sel ∅) (z : Sym2 (ℝ × ℝ)) :
    z ∈ (D.pieceWeb hg).selectedPairs γ Sel ↔
      ∃ x, Sel (D.webColour g γ x) ∧ s(D.pieceTail x, D.pieceHead x) = z := by
  simp only [PlaneWeb.selectedPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨D.supportAt g e, by rwa [webColour_supportAt γ e], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, rfl⟩ := exists_supportAt (g := g) fun h0 => hSel
      (webColour_of_absent (g := g) γ h0 ▸ hx)
    exact ⟨e, by rwa [webColour_supportAt γ e] at hx, rfl⟩

/-- A piece with a pigment can be present. -/
theorem isValidPiece_of_mem_webColour (hg : D.IsThinning s g)
    {γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)} {x : D.Piece} {i : Fin N}
    (hi : i ∈ D.webColour g γ x) : D.IsValidPiece x := by
  by_contra hx
  rw [webColour_of_absent (g := g) γ (hg.of_not_valid hx)] at hi
  exact Finset.notMem_empty i hi

/-- The flow between the ends of a piece is its colour. -/
theorem flowColour_piece (hg : D.IsThinning s g)
    (γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)) {x : D.Piece} (hx : D.IsValidPiece x) :
    (D.pieceWeb hg).flowColour γ (D.pieceTail x) (D.pieceHead x) = D.webColour g γ x := by
  classical
  ext i
  rw [PlaneWeb.mem_flowColour, pigmentFlow_pieceWeb hg, D.sum_pieceSign (fun y hy => by
    simp [webColour_of_absent (g := g) γ (hg.of_not_valid hy)]) hx]
  simp

open Classical in
/-- **Euler characteristic along a walk.**  A surface selected in a coloured step round a walk is
told by the pieces of the walk and the points of the walk that it meets. -/
theorem eulerChar_walk {n : ℕ} [NeZero n] {s' : D.State} {g' : D.Piece → ℕ}
    (hg : D.IsThinning s g) (hg' : D.IsThinning s' g') {v : Fin n → D.Piece × Bool} {m : ℕ}
    {left : Bool}
    (hs : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') m (fun j => D.stepStart (v j)) left)
    (hclosed : ∀ j, D.stepEnd (v j) = D.stepStart (v (j + 1)))
    (hvalid : ∀ j, D.IsValidPiece (v j).1) (c : Colouring N hs.foam)
    {Sel : Finset (Fin N) → Prop} (hSel : ¬Sel ∅)
    (hclosedWeb : pairEuler ((D.pieceWeb hg).selectedPairs ((hs.slab 1).bottomPigments c) Sel) = 0)
    (hoff : ∀ x, (∀ j, (v j).1 ≠ x) → D.webColour g' ((hs.slab 1).topPigments c) x =
      D.webColour g ((hs.slab 1).bottomPigments c) x)
    (hfix : ¬Sel (c.1 hs.membraneFacet) → ∀ x,
      Sel (D.webColour g' ((hs.slab 1).topPigments c) x) ↔
        Sel (D.webColour g ((hs.slab 1).bottomPigments c) x)) :
    eulerChar (hs.slab 1).vertex (Finset.univ.filter fun t => Sel (c.pigments t)) =
      if Sel (c.1 hs.membraneFacet) then
        1 + (((Finset.univ.filter fun j =>
            Sel (D.webColour g ((hs.slab 1).bottomPigments c) (v j).1)).card : ℤ) -
          (Finset.univ.filter fun j => ∃ x, Sel (D.webColour g ((hs.slab 1).bottomPigments c) x) ∧
            (D.pieceTail x = D.stepStart (v j) ∨ D.pieceHead x = D.stepStart (v j))).card)
      else 0 := by
  set γ := (hs.slab 1).bottomPigments c
  set γ' := (hs.slab 1).topPigments c
  set P := fun j => D.stepStart (v j)
  set E := (D.pieceWeb hg).selectedPairs γ Sel with hE
  have hends : ∀ j, s(P j, P (j + 1)) = s(D.pieceTail (v j).1, D.pieceHead (v j).1) := fun j => by
    rw [← D.stepEnds, hclosed j]
  rw [hs.eulerChar_selection 1 c Sel, middleGraph]
  by_cases hS : Sel (c.1 hs.membraneFacet)
  · rw [if_pos hS, if_pos hS, if_pos hS]
    have hsub : (D.pieceWeb hg').selectedPairs γ' Sel ⊆ E ∪ polygonSides P := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := (mem_selectedPairs_pieceWeb hg' γ' hSel z).1 hz
      by_cases hj : ∃ j, (v j).1 = x
      · obtain ⟨j, rfl⟩ := hj
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hends j⟩)
      · simp only [not_exists] at hj
        exact Finset.mem_union_left _ ((mem_selectedPairs_pieceWeb hg γ hSel _).2
          ⟨x, hoff x hj ▸ hx, rfl⟩)
    rw [show E ∪ (D.pieceWeb hg').selectedPairs γ' Sel ∪ polygonSides P = E ∪ polygonSides P by
        rw [Finset.union_right_comm]; exact Finset.union_eq_left.2 hsub,
      pairEuler_union_sides hs.injective hs.three_le hclosedWeb]
    congr 2
    · rw [← Finset.filter_mem_eq_inter]
      refine (congrArg Nat.cast (Finset.card_bij (fun j _ => s(P j, P (j + 1))) (fun j hj => ?_)
        (fun j _ k _ e => ?_) fun z hz => ?_)).symm
      · exact Finset.mem_filter.2 ⟨(mem_selectedPairs_pieceWeb hg γ hSel _).2
          ⟨_, (Finset.mem_filter.1 hj).2, (hends j).symm⟩,
          Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩
      · exact Finset.injOn_of_card_image_eq
          (by rw [← polygonSides, card_polygonSides hs.injective hs.three_le, Finset.card_univ,
            Fintype.card_fin]) (Finset.mem_univ j) (Finset.mem_univ k) e
      · obtain ⟨hz₁, hz₂⟩ := Finset.mem_filter.1 hz
        obtain ⟨x, hx, rfl⟩ := (mem_selectedPairs_pieceWeb hg γ hSel z).1 hz₁
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hz₂
        refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hj⟩
        obtain ⟨i, hi⟩ : (D.webColour g γ x).Nonempty :=
          Finset.nonempty_iff_ne_empty.2 fun e => hSel (e ▸ hx)
        rwa [D.piece_eq_of_ends (hvalid j) (isValidPiece_of_mem_webColour hg hi)
          ((hends j).symm.trans hj)]
    · refine congrArg (Nat.cast ∘ Finset.card) (Finset.filter_congr fun j _ => ?_)
      simp only [mem_pairEnds, hE, mem_selectedPairs_pieceWeb hg γ hSel]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hm⟩
        exact ⟨x, hx, (Sym2.mem_iff.1 hm).imp Eq.symm Eq.symm⟩
      · rintro ⟨x, hx, hm⟩
        exact ⟨_, ⟨x, hx, rfl⟩, Sym2.mem_iff.2 (hm.imp Eq.symm Eq.symm)⟩
  · rw [if_neg hS, if_neg hS, if_neg hS, zero_add, Finset.union_empty]
    rw [show (D.pieceWeb hg').selectedPairs γ' Sel = E by
      ext z
      rw [hE, mem_selectedPairs_pieceWeb hg' γ' hSel, mem_selectedPairs_pieceWeb hg γ hSel]
      simp only [hfix hS], Finset.union_self, hclosedWeb]

variable {c : Fin 4 → Fin D.numCrossings}

open Classical in
/-- The node to which a point is contracted: a node goes to itself, a point inside an edge to the
node at its start. -/
noncomputable def modelRetract (D : DrawnDiagram) (c : Fin 4 → Fin D.numCrossings) (p : ℝ × ℝ) :
    Option (Fin 16) :=
  if hv : ∃ v, D.modelNode c v = p then some hv.choose
  else if hk : ∃ v : Fin 16, ∃ k < 21, source k = v ∧
      ∃ x ∈ (D.edgePath c k).dropLast, D.pieceHead x = p then some hk.choose
  else none

namespace IsBraidWord

variable (h : D.IsBraidWord c)
include h

/-- Inside an edge only its pieces meet. -/
theorem mem_edgePath_of_inner {k : ℕ} (hk : k < 21) {x : D.Piece}
    (hx : x ∈ (D.edgePath c k).dropLast) {z : D.Piece} (hz : D.IsValidPiece z)
    (hp : D.pieceTail z = D.pieceHead x ∨ D.pieceHead z = D.pieceHead x) :
    z ∈ D.edgePath c k := by
  obtain ⟨u, w, -, -, hrun⟩ := h.exists_edgeRun hk
  obtain ⟨e, he⟩ := hrun.inner x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.length_dropLast] at hi
  rw [List.getElem_dropLast] at he hp
  have hlink := (List.isChain_iff_getElem.1 hrun.chain) i (by omega)
  have hm : ∀ j (hj : j < (D.edgePath c k).length), D.IsValidPiece (D.edgePath c k)[j] :=
    fun j hj => hrun.valid _ (List.getElem_mem hj)
  rcases hp with hp | hp
  · rw [piece_eq_of_tail_head hz (hm (i + 1) (by omega)) (hp.trans he) (hlink.symm.trans he)]
    exact List.getElem_mem _
  · rw [piece_eq_of_head_head hz (hm i (by omega)) (hp.trans he) he]
    exact List.getElem_mem _

/-- An inner point is no node. -/
theorem inner_ne_modelNode {k : ℕ} (hk : k < 21) {x : D.Piece}
    (hx : x ∈ (D.edgePath c k).dropLast) (v : Fin 16) : D.modelNode c v ≠ D.pieceHead x := by
  obtain ⟨u, w, -, -, hrun⟩ := h.exists_edgeRun hk
  obtain ⟨e, he⟩ := hrun.inner x hx
  rw [he]
  exact (D.inner_ne_end _ (by simp [nodePlace, Fin.le_def]) e).2

/-- A node goes to itself. -/
theorem modelRetract_node (v : Fin 16) : D.modelRetract c (D.modelNode c v) = some v := by
  classical
  have hv : ∃ w, D.modelNode c w = D.modelNode c v := ⟨v, rfl⟩
  rw [modelRetract, dif_pos hv, h.modelNode_injective hv.choose_spec]

/-- An inner point goes to the start of its edge. -/
theorem modelRetract_inner {k : ℕ} (hk : k < 21) {x : D.Piece}
    (hx : x ∈ (D.edgePath c k).dropLast) {v : Fin 16} (hv : source k = v) :
    D.modelRetract c (D.pieceHead x) = some v := by
  classical
  have hex : ∃ v : Fin 16, ∃ k < 21, source k = v ∧
      ∃ y ∈ (D.edgePath c k).dropLast, D.pieceHead y = D.pieceHead x := ⟨v, k, hk, hv, x, hx, rfl⟩
  rw [modelRetract, dif_neg fun ⟨w, hw⟩ => h.inner_ne_modelNode hk hx w hw, dif_pos hex]
  obtain ⟨k', hk', hs, y, hy, e⟩ := hex.choose_spec
  have hm := h.mem_edgePath_of_inner hk hx (h.isValidPiece (by omega)
    (List.dropLast_subset _ hy)) (.inr e)
  obtain rfl := h.edge_unique (by omega) (by omega) (List.dropLast_subset _ hy) hm
  exact congrArg some (Fin.ext (hs.symm.trans hv))

omit h in
/-- What is contracted is a node or inside an edge. -/
theorem modelRetract_cases {p : ℝ × ℝ} {v : Fin 16} (hp : D.modelRetract c p = some v) :
    D.modelNode c v = p ∨ ∃ k < 21, source k = v ∧
      ∃ x ∈ (D.edgePath c k).dropLast, D.pieceHead x = p := by
  classical
  rw [modelRetract] at hp
  split_ifs at hp with h1 h2
  · exact Or.inl (Option.some.inj hp ▸ h1.choose_spec)
  · exact Or.inr (Option.some.inj hp ▸ h2.choose_spec)

/-- The ends of a piece of an edge go to its start or its end. -/
theorem modelRetract_ends {k : ℕ} (hk : k < 21) {x : D.Piece} (hx : x ∈ D.edgePath c k)
    {u w : Fin 16} (hu : u.val = source k) (hw : w.val = target k) :
    ∀ p, (p = D.pieceTail x ∨ p = D.pieceHead x) →
      D.modelRetract c p = some u ∨ D.modelRetract c p = some w := by
  have hrun := h.isEdgeRun hk hu hw
  rintro p (rfl | rfl)
  · rcases hrun.tail_cases hx with e | ⟨y, hy, e⟩
    · exact Or.inl (e ▸ h.modelRetract_node u)
    · exact Or.inl (e ▸ h.modelRetract_inner hk hy hu.symm)
  · rcases hrun.head_cases hx with e | hy
    · exact Or.inr (e ▸ h.modelRetract_node w)
    · exact Or.inl (h.modelRetract_inner hk hy hu.symm)

section Level

variable {hg : D.IsThinning s g} {γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)}
  {idx : Fin N → ℕ} {μ : List ℕ} (hγ : (D.pieceWeb hg).IsColouring γ)
  (hμ : D.ReadsEdges c idx (D.webColour g γ) μ)

include hγ hμ

omit hγ in
/-- **Parting at a node.** -/
theorem parted_coloursAt_node (v : Fin 16) (i j : Fin N) :
    Parted ((D.pieceWeb hg).coloursAt γ (D.modelNode c v)) i j ↔
      partedAt μ v (idx i) (idx j) = true := by
  refine parted_iff (fun T hT => ?_) (fun u hu => ?_) i j
  · obtain ⟨e, he, rfl⟩ := hT
    obtain ⟨k, hk, hkv, hm⟩ := h.exists_edgeAt (x := D.supportAt g e) he
    refine ⟨_, List.mem_map.2 ⟨k, hkv, rfl⟩, ?_⟩
    rw [← webColour_supportAt (g := g) γ e]
    exact hμ.reads k hk _ hm
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
    have hlt := (edgesAt_lt v.val v.isLt k hk).1
    have hm := h.nodePiece_mem hk
    refine ⟨_, hμ.reads k hlt _ hm, ?_⟩
    by_cases h0 : g (nodePiece c v k) = 0
    · exact Or.inr (webColour_of_absent γ h0)
    · obtain ⟨e, he⟩ := exists_supportAt h0
      refine Or.inl ⟨e, ?_, by rw [← he, webColour_supportAt γ e]⟩
      have key : ∀ v : Fin 16, ∀ k ∈ edgesAt v.val,
          ladderSource (slotAt (nodeCrossing v) k) = nodePlace v ∨
          ladderTarget (slotAt (nodeCrossing v) k) = nodePlace v := by decide +kernel
      show D.pieceTail (D.supportAt g e) = _ ∨ D.pieceHead (D.supportAt g e) = _
      rw [he]
      exact (key v k hk).imp (congrArg (D.node _)) (congrArg (D.node _))

omit hμ in
/-- Inside an edge the pigments do not part. -/
theorem not_parted_coloursAt_inner {k : ℕ} (hk : k < 21) {x : D.Piece}
    (hx : x ∈ (D.edgePath c k).dropLast) (i j : Fin N) :
    ¬Parted ((D.pieceWeb hg).coloursAt γ (D.pieceHead x)) i j := by
  refine not_parted_of_subsingleton fun T hT T' hT' => ?_
  have one : ∀ T ∈ (D.pieceWeb hg).coloursAt γ (D.pieceHead x),
      T = D.webColour g γ (D.firstPiece c k) := by
    rintro _ ⟨e, he, rfl⟩
    have hm := h.mem_edgePath_of_inner hk hx (z := D.supportAt g e)
      (D.isValidPiece_of_present fun h0 => thickness_supportAt e (hg.vanish _ h0)) he
    rw [← webColour_supportAt (g := g) γ e]
    exact h.eq_firstPiece ((isPieceColouring_webColour_iff hg).2 hγ) hg (by omega) hm
  rw [one T hT, one T' hT']

end Level

/-- Pairs joined along each piece of an edge join it all to its start. -/
theorem eqvGen_edgePath {R : ℝ × ℝ → ℝ × ℝ → Prop} {k : ℕ} (hk : k < 21) {u w : Fin 16}
    (hu : u.val = source k) (hw : w.val = target k)
    (hR : ∀ x ∈ D.edgePath c k, R (D.pieceTail x) (D.pieceHead x)) :
    (∀ x ∈ D.edgePath c k, Relation.EqvGen R (D.pieceTail x) (D.modelNode c u) ∧
      Relation.EqvGen R (D.pieceHead x) (D.modelNode c u)) ∧
      Relation.EqvGen R (D.modelNode c u) (D.modelNode c w) := by
  obtain ⟨⟨a, ha, hau⟩, ⟨b, hb, hbw⟩, hchain, -, -⟩ := h.isEdgeRun hk hu hw
  have key : ∀ (L : List D.Piece) (a : D.Piece), L.head? = some a →
      L.IsChain (fun x y => D.pieceHead x = D.pieceTail y) →
      (∀ x ∈ L, R (D.pieceTail x) (D.pieceHead x)) →
      ∀ x ∈ L, Relation.EqvGen R (D.pieceTail x) (D.pieceTail a) ∧
        Relation.EqvGen R (D.pieceHead x) (D.pieceTail a) := by
    intro L
    induction L with
    | nil => intro a ha; simp at ha
    | cons y L ih =>
      intro a ha hc hall x hx
      obtain rfl : y = a := Option.some.inj ha
      have hy : Relation.EqvGen R (D.pieceHead y) (D.pieceTail y) :=
        (Relation.EqvGen.rel _ _ (hall y List.mem_cons_self)).symm _ _
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨.refl _, hy⟩
      · cases L with
        | nil => simp at hx
        | cons z L =>
          rw [List.isChain_cons_cons] at hc
          obtain ⟨e₁, e₂⟩ := ih z rfl hc.2 (fun x hx => hall x (List.mem_cons_of_mem _ hx)) x hx
          rw [← hc.1] at e₁ e₂
          exact ⟨e₁.trans _ _ _ hy, e₂.trans _ _ _ hy⟩
  have hall := key _ a ha hchain hR
  rw [hau] at hall
  exact ⟨hall, (hbw ▸ (hall b (List.mem_of_getLast? hb)).2).symm _ _⟩

section Step

variable (hD : D.IsUncoloured) {r : D.State} {st : Step} {gl : List ℕ}
  [NeZero (D.edgeWalk c st.walk).length] (hgl : isWeb gl = true) (hst : st.fits gl = true)
  (hgl' : isWeb (st.web gl) = true)
  (y : Colouring N (h.isCycleStep hD r hgl hst hgl').foam)

/-- The colourings on the pieces of the ends of a coloured step differ by the flow of its walk. -/
theorem step_flow (x : D.Piece) (i : Fin N) :
    (if i ∈ D.webColour (D.modelThickness c r (st.web gl))
        (((h.isCycleStep hD r hgl hst hgl').slab 1).topPigments y) x then (1 : ℤ) else 0) =
      (if i ∈ D.webColour (D.modelThickness c r gl)
        (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y) x then 1 else 0) +
      if i ∈ y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet then
        D.walkFlow (D.edgeWalk c st.walk).get x else 0 :=
  (isPigmentStep_iff_walkFlow (h.isCycleStep hD r hgl hst hgl')
    (h.modelThickness_web r hgl hst) _ _ _).1
    ((h.isCycleStep hD r hgl hst hgl').isPigmentStep 1 y) x i

omit h hD hgl hst hgl' y [NeZero (D.edgeWalk c st.walk).length] in
/-- A step of a walk is a piece of one of its edges. -/
theorem mem_edgeWalk {u : D.Piece × Bool} (hu : u ∈ D.edgeWalk c st.walk) :
    ∃ e ∈ st.walk, u ∈ D.edgeSteps c e ∧ u.1 ∈ D.edgePath c e.1 := by
  obtain ⟨⟨k, b⟩, he, hu⟩ := List.mem_flatMap.1 hu
  refine ⟨_, he, hu, ?_⟩
  cases b <;>
    simp only [edgeSteps, Bool.false_eq_true, if_false, if_true, List.mem_map,
      List.mem_reverse] at hu <;>
    obtain ⟨a, ha, rfl⟩ := hu <;> exact ha

omit y in
include hD hgl hst hgl' in
/-- The walk is closed and its pieces can be present. -/
theorem walk_spec (r : D.State) (j : Fin (D.edgeWalk c st.walk).length) :
    D.IsValidPiece ((D.edgeWalk c st.walk).get j).1 ∧
      D.stepEnd ((D.edgeWalk c st.walk).get j) =
        D.stepStart ((D.edgeWalk c st.walk).get (j + 1)) := by
  obtain ⟨e, he, -, hm⟩ := mem_edgeWalk (List.get_mem _ j)
  exact ⟨h.isValidPiece (by have := ((IsBraidWord.fits_spec hst).2.2.2.1 e he).1; omega) hm,
    (h.isClearCorner_edgeWalk hD r hgl hst hgl' j).1⟩

variable {idx : Fin N → ℕ} {μ : List ℕ} {u : ℕ}
  (hμ : D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl)
    (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y)) μ)
  (hu : Reads idx (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) u)

include hμ hu

open Classical in
/-- **Euler characteristics of a step.**  Along an edge the walk meets a selected surface in a
segment, so only its first node counts. -/
theorem eulerChar_step {Sel : Finset (Fin N) → Prop} {sel : ℕ → Bool} (hSel : ¬Sel ∅)
    (hsel : ∀ T s, Reads idx T s → (Sel T ↔ sel s = true))
    (hclosedWeb : pairEuler ((h.modelWeb hD r hgl).selectedPairs
      (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y) Sel) = 0)
    (hfix : ¬Sel (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) → ∀ x,
      Sel (D.webColour (D.modelThickness c r (st.web gl))
          (((h.isCycleStep hD r hgl hst hgl').slab 1).topPigments y) x) ↔
        Sel (D.webColour (D.modelThickness c r gl)
          (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y) x)) :
    eulerChar ((h.isCycleStep hD r hgl hst hgl').slab 1).vertex
      (Finset.univ.filter fun t => Sel (y.pigments t)) = stepEuler sel st μ u := by
  set κ := D.webColour (D.modelThickness c r gl)
    (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y) with hκ
  refine (eulerChar_walk (h.isThinning_model hD r hgl).choose_spec
    (h.isThinning_model hD r hgl').choose_spec (h.isCycleStep hD r hgl hst hgl')
    (fun j => (h.walk_spec hD hgl hst hgl' r j).2) (fun j => (h.walk_spec hD hgl hst hgl' r j).1) y
    hSel hclosedWeb (fun x hx => Finset.ext fun i => ?_) hfix).trans ?_
  · have e := h.step_flow hD hgl hst hgl' y x i
    rw [D.walkFlow_of_notMem hx, ite_self, add_zero] at e
    exact iff_of_indicator e
  rw [stepEuler]
  refine if_congr (hsel _ _ hu) ?_ rfl
  rw [add_sub_assoc, ← sum_signs]
  refine congrArg (1 + ·) ((card_get_sub_card_get (D.edgeWalk c st.walk)
    (fun v => Sel (κ v.1)) (fun v => ∃ x, Sel (κ x) ∧
      (D.pieceTail x = D.stepStart v ∨ D.pieceHead x = D.stepStart v))).trans ?_)
  rw [edgeWalk, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  obtain ⟨k, b⟩ := e
  have hk : k < 21 := ((IsBraidWord.fits_spec hst).2.2.2.1 _ he).1
  have hread : ∀ {x}, x ∈ D.edgePath c k → (Sel (κ x) ↔ sel (μ.getD k 0) = true) :=
    fun {x} hx => hsel _ _ (hμ.reads k (by omega) x hx)
  have hvalid : ∀ {x}, Sel (κ x) → D.IsValidPiece x := fun {x} hx => by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 fun e => hSel (e ▸ hx)
    exact isValidPiece_of_mem_webColour (h.isThinning_model hD r hgl).choose_spec hi
  have hv : stepFrom (k, b) < 16 := by
    have := ends_lt k hk
    cases b <;> simp [stepFrom, this]
  obtain ⟨x₀, hx₀, -, hstart, -⟩ := (h.edgeSteps_ends (e := (k, b)) hk).1 ⟨_, hv⟩ rfl
  obtain ⟨L, hL⟩ : ∃ L, D.edgeSteps c (k, b) = x₀ :: L :=
    ⟨_, (List.cons_head?_tail hx₀).symm⟩
  have hin : ∀ w ∈ D.edgeSteps c (k, b), w.1 ∈ D.edgePath c k := fun w hw => by
    cases b <;> simp only [edgeSteps, Bool.false_eq_true, if_false, if_true, List.mem_map,
        List.mem_reverse] at hw <;>
      obtain ⟨a, ha, rfl⟩ := hw <;> exact ha
  have hinner : ∀ w ∈ L, ∃ x ∈ (D.edgePath c k).dropLast, D.stepStart w = D.pieceHead x := by
    intro w hw
    replace hL := congrArg List.tail hL
    rw [List.tail_cons] at hL
    rw [← hL] at hw
    cases b
    · simp only [edgeSteps, Bool.false_eq_true, if_false, ← List.map_tail, List.tail_reverse,
        List.mem_map, List.mem_reverse] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨x, hx, rfl⟩
    · simp only [edgeSteps, if_true, ← List.map_tail, List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      obtain ⟨_, _, -, -, hrun⟩ := h.exists_edgeRun hk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.length_tail] at hi
      refine ⟨(D.edgePath c k)[i], List.mem_iff_getElem.2
        ⟨i, by rw [List.length_dropLast]; omega, List.getElem_dropLast _⟩, ?_⟩
      rw [List.getElem_tail]
      exact ((List.isChain_iff_getElem.1 hrun.chain) i (by omega)).symm
  have hnode : (∃ x, Sel (κ x) ∧ (D.pieceTail x = D.modelNode c ⟨_, hv⟩ ∨
      D.pieceHead x = D.modelNode c ⟨_, hv⟩)) ↔
      (edgesAt (stepFrom (k, b))).any (fun k' => sel (μ.getD k' 0)) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hp⟩
      obtain ⟨k', hk', hkv, hm⟩ := h.exists_edgeAt hp
      exact ⟨k', hkv, (hsel _ _ (hμ.reads k' hk' x hm)).1 hx⟩
    · rintro ⟨k', hkv, hs⟩
      have key : ∀ v : Fin 16, ∀ k ∈ edgesAt v.val,
          ladderSource (slotAt (nodeCrossing v) k) = nodePlace v ∨
          ladderTarget (slotAt (nodeCrossing v) k) = nodePlace v := by decide +kernel
      exact ⟨nodePiece c ⟨_, hv⟩ k', (hsel _ _ (hμ.reads k' (edgesAt_lt _ hv k' hkv).1 _
          (h.nodePiece_mem (v := ⟨_, hv⟩) hkv))).2 hs,
        (key ⟨_, hv⟩ k' hkv).imp (congrArg (D.node _)) (congrArg (D.node _))⟩
  rw [Function.comp_apply, hL, List.map_cons, List.sum_cons]
  refine (congrArg₂ (· + ·) rfl (List.sum_eq_zero fun z hz => ?_)).trans ?_
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨x, hx, e⟩ := hinner w hw
    have hmem := hin w (hL ▸ List.mem_cons_of_mem _ hw)
    rw [sub_eq_zero]
    refine if_congr ⟨fun hs => ⟨x, (hread (List.dropLast_subset _ hx)).2 ((hread hmem).1 hs),
      .inr e.symm⟩, ?_⟩ rfl rfl
    rintro ⟨z, hz, hp⟩
    rw [e] at hp
    exact (hread hmem).2 ((hread (h.mem_edgePath_of_inner hk hx (hvalid hz) hp)).1 hz)
  · rw [add_zero, hstart]
    simp only [hread (hin x₀ (hL ▸ List.mem_cons_self)), hnode]
    rfl

/-- The monochrome surface in a step. -/
theorem eulerChar_monochrome_step (i : Fin N) :
    eulerChar ((h.isCycleStep hD r hgl hst hgl').slab 1).vertex (y.monochrome i) =
      stepEuler (hasBit · (idx i)) st μ u := by
  classical
  refine Eq.trans ?_ (h.eulerChar_step hD hgl hst hgl' y hμ hu (Sel := fun T => i ∈ T)
    (Finset.notMem_empty i) (fun T s hT => hT.mem_iff i) ?_ fun hS x => ?_)
  · rw [Colouring.monochrome]
    congr 1
    exact (Finset.filter_congr_decidable ..).symm
  · rw [PlaneWeb.selectedPairs, ← PlaneWeb.eulerOf_eq_pairEuler]
    convert PlaneWeb.IsColouring.eulerOf_monochrome 
      (((h.isCycleStep hD r hgl hst hgl').slab 1).isColouring_bottomPigments y) i
  · have e := h.step_flow hD hgl hst hgl' y x i
    rw [if_neg hS, add_zero] at e
    exact iff_of_indicator e

/-- The bichrome surface in a step. -/
theorem eulerChar_bichrome_step (i j : Fin N) :
    eulerChar ((h.isCycleStep hD r hgl hst hgl').slab 1).vertex (y.bichrome i j) =
      stepEuler (separates (idx i) (idx j)) st μ u := by
  classical
  refine Eq.trans ?_ (h.eulerChar_step hD hgl hst hgl' y hμ hu (Sel := fun T => ¬(i ∈ T ↔ j ∈ T))
    (by simp) (fun T s hT => hT.separates_iff i j) ?_ fun hS x => ?_)
  · rw [Colouring.bichrome]
    congr 1
    exact (Finset.filter_congr_decidable ..).symm
  · rw [PlaneWeb.selectedPairs, ← PlaneWeb.eulerOf_eq_pairEuler]
    convert PlaneWeb.eulerOf_bichrome 
      (((h.isCycleStep hD r hgl hst hgl').slab 1).isColouring_bottomPigments y) i j
  · have ei := h.step_flow hD hgl hst hgl' y x i
    have ej := h.step_flow hD hgl hst hgl' y x j
    rw [not_not] at hS
    rw [if_congr hS rfl rfl] at ei
    exact not_congr (iff_iff_of_indicator ei ej)

omit hμ hu y hD hgl hgl' [NeZero (D.edgeWalk c st.walk).length] in
include hst in
/-- The corners of a walk are contracted to nodes. -/
theorem modelRetract_walk (j : Fin (D.edgeWalk c st.walk).length) :
    ∃ v, D.modelRetract c (D.stepStart ((D.edgeWalk c st.walk).get j)) = some v := by
  obtain ⟨e, he, -, hm⟩ := mem_edgeWalk (List.get_mem _ j)
  have hk := ((IsBraidWord.fits_spec hst).2.2.2.1 e he).1
  obtain ⟨u, w, hu, hw, -⟩ := h.exists_edgeRun hk
  have := h.modelRetract_ends hk hm hu hw (D.stepStart ((D.edgeWalk c st.walk).get j))
    (by unfold stepStart; cases ((D.edgeWalk c st.walk).get j).2 <;> simp)
  exact this.elim (fun e => ⟨u, e⟩) fun e => ⟨w, e⟩

omit hμ hu in
/-- Parted rims lie over the pieces of the walk. -/
theorem exists_edge_of_parted_rim {i j : Fin N} {p q : ℝ × ℝ}
    (hB : Parted (rimColours (fun j => D.stepStart ((D.edgeWalk c st.walk).get j))
      (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y)
      (((h.isCycleStep hD r hgl hst hgl').slab 1).topPigments y)
      (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) p q) i j) :
    ∃ e ∈ st.walk, ∃ x ∈ D.edgePath c e.1, s(D.pieceTail x, D.pieceHead x) = s(p, q) := by
  obtain ⟨k, hk⟩ := exists_corner_of_parted_rimColours
    ((h.isCycleStep hD r hgl hst hgl').isPigmentStep 1 y) hB
  obtain ⟨e, he, -, hm⟩ := mem_edgeWalk (List.get_mem (D.edgeWalk c st.walk) k)
  refine ⟨e, he, _, hm, Eq.trans ?_ hk⟩
  rw [← (h.walk_spec hD hgl hst hgl' r k).2, D.stepEnds]

variable {μ' : List ℕ} (hμ' : D.ReadsEdges c idx (D.webColour (D.modelThickness c r (st.web gl))
  (((h.isCycleStep hD r hgl hst hgl').slab 1).topPigments y)) μ')

include hμ'

/-- **Parting along an edge.** -/
theorem parted_rim_iff {e : ℕ × Bool} (he : e ∈ st.walk) {x : D.Piece}
    (hx : x ∈ D.edgePath c e.1) {p q : ℝ × ℝ}
    (hpq : s(D.pieceTail x, D.pieceHead x) = s(p, q)) (i j : Fin N) :
    Parted (rimColours (fun j => D.stepStart ((D.edgeWalk c st.walk).get j))
      (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y)
      (((h.isCycleStep hD r hgl hst hgl').slab 1).topPigments y)
      (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) p q) i j ↔
      parted [μ.getD e.1 0, μ'.getD e.1 0, u] (idx i) (idx j) = true := by
  have hk : e.1 < 27 := by have := ((IsBraidWord.fits_spec hst).2.2.2.1 e he).1; omega
  have hvalid := h.isValidPiece hk hx
  have hflow : ∀ {s : D.State} {g : D.Piece → ℕ} (hg : D.IsThinning s g)
      (γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)),
      (D.pieceWeb hg).flowColour γ p q = D.webColour g γ x := fun hg γ => by
    rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact flowColour_piece hg γ hvalid
    · rw [← flowColour_piece hg γ hvalid]
      ext i
      rw [PlaneWeb.mem_flowColour, PlaneWeb.mem_flowColour, PlaneWeb.pigmentFlow_swap, neg_ne_zero]
  obtain ⟨k, hk'⟩ : ∃ k, (D.edgeWalk c st.walk).get k = (x, e.2) := by
    refine List.get_of_mem (List.mem_flatMap.2 ⟨e, he, ?_⟩)
    obtain ⟨e₁, b⟩ := e
    cases b <;> simp [edgeSteps, hx]
  have hcorner : ∃ k, s(D.stepStart ((D.edgeWalk c st.walk).get k),
      D.stepStart ((D.edgeWalk c st.walk).get (k + 1))) = s(p, q) := by
    refine ⟨k, ?_⟩
    rw [← (h.walk_spec hD hgl hst hgl' r k).2, D.stepEnds, hk', hpq]
  rw [parted_rimColours_iff]
  refine parted_iff (fun T hT => ?_) (fun s hs => ?_) i j
  · rcases hT with rfl | rfl | ⟨-, rfl⟩
    · exact ⟨_, List.mem_cons_self, hflow (h.isThinning_model hD r hgl).choose_spec _ ▸
        hμ.reads _ hk x hx⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        hflow (h.isThinning_model hD r hgl').choose_spec _ ▸ hμ'.reads _ hk x hx⟩
    · exact ⟨_, by simp, hu⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨_, hμ.reads _ hk x hx,
        .inl (.inl (hflow (h.isThinning_model hD r hgl).choose_spec _).symm)⟩
    · exact ⟨_, hμ'.reads _ hk x hx,
        .inl (.inr (.inl (hflow (h.isThinning_model hD r hgl').choose_spec _).symm))⟩
    · exact ⟨_, hu, .inl (.inr (.inr ⟨hcorner, rfl⟩))⟩

/-- The parted pairs along an edge join it to the node at its start. -/
theorem eqvGen_parted_rim {e : ℕ × Bool} (he : e ∈ st.walk) {v w : Fin 16}
    (hv : v.val = source e.1) (hw : w.val = target e.1) {i j : Fin N}
    (hp : parted [μ.getD e.1 0, μ'.getD e.1 0, u] (idx i) (idx j) = true) :
    (∀ x ∈ D.edgePath c e.1,
      Relation.EqvGen (fun p q => Parted (rimColours
          (fun j => D.stepStart ((D.edgeWalk c st.walk).get j))
          (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y)
          (((h.isCycleStep hD r hgl hst hgl').slab 1).topPigments y)
          (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) p q) i j)
        (D.pieceTail x) (D.modelNode c v) ∧
      Relation.EqvGen (fun p q => Parted (rimColours
          (fun j => D.stepStart ((D.edgeWalk c st.walk).get j))
          (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y)
          (((h.isCycleStep hD r hgl hst hgl').slab 1).topPigments y)
          (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) p q) i j)
        (D.pieceHead x) (D.modelNode c v)) ∧
      Relation.EqvGen (fun p q => Parted (rimColours
          (fun j => D.stepStart ((D.edgeWalk c st.walk).get j))
          (((h.isCycleStep hD r hgl hst hgl').slab 1).bottomPigments y)
          (((h.isCycleStep hD r hgl hst hgl').slab 1).topPigments y)
          (y.1 (h.isCycleStep hD r hgl hst hgl').membraneFacet) p q) i j)
        (D.modelNode c v) (D.modelNode c w) :=
  h.eqvGen_edgePath ((IsBraidWord.fits_spec hst).2.2.2.1 e he).1 hv hw fun _ hx =>
    (h.parted_rim_iff hD hgl hst hgl' y hμ hu hμ' he hx rfl i j).2 hp

end Step

end IsBraidWord

end DrawnDiagram

end GlFoam
