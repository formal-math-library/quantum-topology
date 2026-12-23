/-
Every normal surface is isotopic to a piecewise flat one.
-/
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells
import Canon.Lemmas.FurtherNotions.NormalSurface.Isotopy

/-!
# Flat normal surfaces

Let the points of a normal surface on each edge be moved so that they are equally spaced.  Then flat
discs with these corners fit together, and a normal surface is carried by an isotopy that preserves
every simplex to the surface made of them.

## Main results

* `TriangulationB.IsNormalSurface.exists_isotopy_flat`: the isotopy.
-/

open AbstractSimplicialComplex Set Function NormalSurface TetrahedralGluing
open NormalSurfaces NormalSurfaces.Retriangulate

namespace NormalSurface

variable {τ : Type} {N : ℕ} {σ : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}
  {Z : Set (stdSimplex ℝ (Fin N))}

/-- The two descriptions of a placed tetrahedron agree. -/
theorem placeMap_eq_map (hσ : ∀ t, Injective (σ t)) (t : τ) (y : stdSimplex ℝ (Fin 4)) :
    placeMap σ t y = (stdSimplex.map (σ t) y).1 := by
  funext i
  by_cases hi : ∃ b, σ t b = i
  · obtain ⟨b, rfl⟩ := hi
    exact (placeMap_apply_label hσ t _ b).trans (Checks.SimplexIsotopy.map_apply (hσ t) y b).symm
  · push Not at hi
    exact (placeMap_apply_of_notMem t _ hi).trans
      (Checks.SimplexIsotopy.map_apply_of_notMem y hi).symm

/-- The points on an edge are counted by the numbers of pieces in any tetrahedron at the edge. -/
theorem HasPieces.encard_edge (hσ : ∀ t, Injective (σ t)) (h : HasPieces σ x Z) {t : τ}
    {b c : Fin 4} (hbc : b ≠ c) :
    (Z ∩ Subtype.val ⁻¹' closedFace {σ t b, σ t c}).encard + 1 = edgeGaps x t b c := by
  obtain ⟨a, hab, hac⟩ := (by decide : ∀ b c : Fin 4, ∃ a, a ≠ b ∧ a ≠ c) b c
  obtain ⟨D, hD, hd, hZ⟩ := h.2 t
  obtain ⟨L, hL, hu⟩ := exists_isArcLayout_pieces hD hd a
  have h1 := hL.encard_inter_edgeOf hab.symm hac.symm hbc.symm
  rw [hu, inter_assoc, inter_eq_self_of_subset_right (edgeOf_subset_faceSet hab.symm hac.symm),
    ← hZ, ← preimage_closedFace_pair] at h1
  rw [show ({σ t b, σ t c} : Finset (Fin N)) = ({b, c} : Finset (Fin 4)).image (σ t) by simp,
    Checks.SimplexIsotopy.inter_closedFace_eq_image (hσ t),
    (Checks.SimplexIsotopy.map_injective (hσ t)).encard_image, h1, edgeGaps_eq_arcSum hbc hab hac]
  rfl

/-- **The numbers of the pieces of a surface without octagons** agree on common edges. -/
theorem HasPieces.isLabelledNumbers (hσ : ∀ t, Injective (σ t))
    (hσ' : ∀ t u, range (σ t) = range (σ u) → t = u) (h : HasPieces σ x Z)
    (hoct : ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0) : IsLabelledNumbers σ x where
  numbers := by
    refine ⟨fun t k l hk hl hkl => ?_, hoct⟩
    by_contra hne
    push Not at hne
    obtain ⟨D, hD, hd, -⟩ := h.2 t
    have hk7 : k.val < 7 := lt_of_not_ge fun h7 => hne.1 (hoct t k h7)
    exact not_disjoint_square_middle (s := ⟨k.val, hk7⟩) hk hl hkl.symm
      (hD ⟨k, ⟨0, Nat.pos_of_ne_zero hne.1⟩⟩) (hD ⟨l, ⟨0, Nat.pos_of_ne_zero hne.2⟩⟩)
      (hd fun e => hkl (congrArg Sigma.fst e).symm)
  label_injective := hσ
  eq_of_range_eq := hσ'
  edgeGaps_eq t u b c b' c' hb hc := by
    rcases eq_or_ne b c with rfl | hbc
    · obtain rfl : b' = c' := hσ u (hb.symm.trans hc)
      rw [edgeGaps_self, edgeGaps_self]
    · have hbc' : b' ≠ c' := fun e => hbc (hσ t (by rw [hb, hc, e]))
      have h1 := h.encard_edge hσ (t := u) hbc'
      rw [← hb, ← hc, h.encard_edge hσ hbc] at h1
      exact_mod_cast h1

/-- The flat discs of given numbers in the tetrahedra with the corners `σ t`. -/
def flatSet (σ : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : Set (stdSimplex ℝ (Fin N)) :=
  {w | ∃ t, ∃ y ∈ flatBand x t {0}, stdSimplex.map (σ t) y = w}

/-- In each tetrahedron the flat surface consists of the flat discs there. -/
theorem preimage_flatSet (h : IsLabelledNumbers σ x) (t : τ) :
    stdSimplex.map (σ t) ⁻¹' flatSet σ x = flatBand x t {0} := by
  ext y
  constructor
  · rintro ⟨u, z, hz, hzy⟩
    refine (h.mem_flatBand_iff (by simp) (by simp) ?_).1 hz
    rw [placeMap_eq_map h.label_injective, placeMap_eq_map h.label_injective, hzy]
  · exact fun hy => ⟨t, y, hy, rfl⟩

/-- **The flat surface is made of pieces** in the given numbers. -/
theorem hasPieces_flatSet (h : IsLabelledNumbers σ x) : HasPieces σ x (flatSet σ x) := by
  refine ⟨fun w ⟨t, y, _, hw⟩ => ⟨t, y, hw⟩, fun t => ?_⟩
  have hx := h.numbers.isFlatCoordinates
  have hlt : ∀ p : Σ k : Fin 10, Fin (x (t, k)), p.1.val < 7 := fun p => lt_of_not_ge fun h7 => by
    have h0 := p.2.pos
    rw [h.numbers.octagon t p.1 h7] at h0
    exact h0.false
  refine ⟨fun p => flatPiece x t ⟨p.1.val, hlt p⟩ p.2, fun p => ?_, fun p q hpq => ?_, ?_⟩
  · have h1 := hx.isPieceOfType_level (t := (t, false)) (k := ⟨p.1.val, hlt p⟩) p.2.2
      (r := 0) (by norm_num)
    have h2 : flatPiece x t ⟨p.1.val, hlt p⟩ p.2 = {y : stdSimplex ℝ (Fin 4) |
        discLevel x t ⟨p.1.val, hlt p⟩ y = (p.2 : ℕ) + 1 + 0} := by
      ext y
      rw [mem_flatPiece_iff, mem_ofPred_eq, add_zero]
    exact (congrArg (IsPieceOfType p.1) h2).mpr h1
  · refine hx.disjoint_flatPiece (t := (t, false)) (k := ⟨p.1.val, hlt p⟩) (k' := ⟨q.1.val, hlt q⟩)
      p.2.2 q.2.2 fun ⟨h1, h2⟩ => hpq ?_
    obtain ⟨k, i⟩ := p
    obtain ⟨l, j⟩ := q
    obtain rfl : k = l := Fin.ext (Fin.mk.inj_iff.1 h1)
    exact congrArg (Sigma.mk k) (Fin.ext h2)
  · rw [preimage_flatSet h, flatBand_singleton]
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, j, hj, hy⟩
      exact ⟨⟨k.castLE (by norm_num), ⟨j, hj⟩⟩, hy⟩
    · rintro ⟨p, hy⟩
      exact ⟨⟨p.1.val, hlt p⟩, p.2, p.2.2, hy⟩

end NormalSurface

namespace TriangulationB

open Checks.DiscTypes FurtherNotions.ElementaryDiscs

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {S : Set X}
  {x : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 10 → ℕ}
  {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}}

/-- The corners of a tetrahedron are its vertices. -/
theorem range_corner (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    range (T.corner s) = s.1 :=
  Finset.range_orderEmbOfFin s.1 s.2.2

/-- The numbers of the pieces of a normal surface agree on common edges. -/
theorem IsNormalSurface.isLabelledNumbers (hS : T.IsNormalSurface S) :
    IsLabelledNumbers T.corner (T.pieceNumbers S) :=
  hS.hasPieces.isLabelledNumbers corner_injective
    (fun s u h => Subtype.ext (Finset.coe_injective (by rwa [range_corner, range_corner] at h)))
    fun _ _ hk => dif_neg (not_lt.2 hk)

/-- The linear form that vanishes on a flat disc of given numbers. -/
noncomputable def flatForm (T : TriangulationB X)
    (x : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 10 → ℕ)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) (k : Fin 7) (j : ℕ) :
    Fin T.numVertices → ℝ :=
  extend (T.corner s) (fun b => discWeight x s k b - (j + 1)) 0

/-- The form vanishes on the flat disc. -/
theorem map_corner_mem_flatSection_iff {k : Fin 7} {j : ℕ} {y : stdSimplex ℝ (Fin 4)} :
    (stdSimplex.map (T.corner s) y).1 ∈ flatSection s.1 (T.flatForm x s k j) ↔
      y ∈ flatPiece x s k j := by
  have h1 : (stdSimplex.map (T.corner s) y).1 ∈ closedFace s.1 :=
    range_map (corner_injective s) (range_corner s) ▸ mem_range_self y
  have h2 : ∑ i, T.flatForm x s k j i * (stdSimplex.map (T.corner s) y).1 i =
      discLevel x s k y - (j + 1) := by
    refine (sum_mul_map (corner_injective s) _ y).trans ?_
    rw [flatForm, Function.extend_comp (corner_injective s), discLevel_eq_sum, affineValue]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, coord_sum, mul_one,
      mul_comm (y _)]
  rw [mem_flatPiece_iff, ← sub_eq_zero, ← h2]
  exact and_iff_right h1

/-- The flat surface meets a tetrahedron in the flat discs there. -/
theorem inter_simplex_eq_sUnion (hx : IsLabelledNumbers T.corner x) :
    T.toHomeomorph '' (Subtype.val ⁻¹' (Subtype.val '' flatSet T.corner x)) ∩ T.simplex s.1 =
      ⋃₀ range fun p : Σ k : Fin 7, Fin (x (s, k.castLE (by norm_num))) =>
        T.toHomeomorph '' (Subtype.val ⁻¹' flatSection s.1 (T.flatForm x s p.1 p.2)) := by
  ext z
  obtain ⟨z, rfl⟩ := T.toHomeomorph.surjective z
  simp only [sUnion_range, mem_iUnion, mem_inter_iff, simplex, mem_preimage,
    T.toHomeomorph.injective.mem_set_image]
  constructor
  · rintro ⟨⟨w, hw, hwz⟩, hz⟩
    obtain ⟨y, hy⟩ := (range_map (corner_injective s) (range_corner s)).superset hz
    have hwy : w = stdSimplex.map (T.corner s) y := Subtype.ext (hwz.trans hy.symm)
    have h1 : y ∈ flatBand x s {0} := by
      rw [← preimage_flatSet hx, mem_preimage, ← hwy]
      exact hw
    rw [flatBand_singleton] at h1
    simp only [mem_iUnion] at h1
    obtain ⟨k, j, hj, hyk⟩ := h1
    refine ⟨⟨k, ⟨j, hj⟩⟩, ?_⟩
    rw [← hy]
    exact map_corner_mem_flatSection_iff.2 hyk
  · rintro ⟨p, hp⟩
    obtain ⟨y, hy⟩ := (range_map (corner_injective s) (range_corner s)).superset hp.1
    have hy' : (stdSimplex.map (T.corner s) y).1 = z.1 := hy
    rw [← hy', map_corner_mem_flatSection_iff] at hp
    refine ⟨⟨stdSimplex.map (T.corner s) y, ⟨s, y, ?_, rfl⟩, hy⟩, hy ▸ ?_⟩
    · rw [flatBand_singleton]
      simp only [mem_iUnion]
      exact ⟨p.1, p.2, p.2.2, hp⟩
    · exact (range_map (corner_injective s) (range_corner s)).subset (mem_range_self y)

/-- The signs of the form at the corners. -/
theorem flatForm_neg_pos (hx : IsLabelledNumbers T.corner x) {k : Fin 7} {j : ℕ}
    (hj : j < x (s, k.castLE (by norm_num))) :
    (∀ v ∈ discCut s.1 k, T.flatForm x s k j v < 0) ∧
      ∀ v ∈ s.1 \ discCut s.1 k, 0 < T.flatForm x s k j v := by
  have h1 := hx.numbers.isFlatCoordinates.isLevelSplit (s, false) k
  have hcut : ∀ b, T.corner s b ∈ discCut s.1 k ↔ b ∈ separatedCorners k := fun b =>
    (orderEmbOfFin_mem_discCut s.1 s.2.2 k b).trans
      ((by decide : ∀ (k : Fin 7) (b : Fin 4), (b : ℕ) ∈ cutRanks k ↔ b ∈ separatedCorners k) k b)
  have hv : ∀ v ∈ s.1, ∃ b, T.corner s b = v := fun v hv => (range_corner s).superset hv
  have hf : ∀ b, T.flatForm x s k j (T.corner s b) = discWeight x s k b - (j + 1) :=
    (corner_injective s).extend_apply _ _
  have hj' : (j : ℝ) + 1 ≤ x (s, k.castLE (by norm_num)) := by exact_mod_cast hj
  refine ⟨fun v hvk => ?_, fun v hvk => ?_⟩
  · obtain ⟨b, rfl⟩ := hv v (Finset.mem_of_subset (discCut_subset s.1 k) hvk)
    have h2 : discWeight x s k b ≤ 0 := h1.nonpos b ((hcut b).1 hvk)
    rw [hf]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · obtain ⟨b, rfl⟩ := hv v (Finset.mem_sdiff.1 hvk).1
    have h2 : (x (s, k.castLE (by norm_num)) : ℝ) + 1 ≤ discWeight x s k b :=
      h1.le b fun h => (Finset.mem_sdiff.1 hvk).2 ((hcut b).2 h)
    rw [hf]
    linarith

/-- **Every normal surface is isotopic to a flat one.**  An isotopy that preserves every simplex
carries the surface to one whose pieces in the tetrahedra are flat elementary discs. -/
theorem IsNormalSurface.exists_isotopy_flat (hS : T.IsNormalSurface S) :
    ∃ K : unitInterval × X → X, IsSimplexIsotopy T K ∧
      ∀ s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4},
        ∀ δ ∈ pieces ((fun x => K (1, x)) '' S ∩ T.simplex s.1),
          ∃ (k : Fin 7) (c : Fin T.numVertices → ℝ), (∀ v ∈ discCut s.1 k, c v < 0) ∧
            (∀ v ∈ s.1 \ discCut s.1 k, 0 < c v) ∧ δ = T.toHomeomorph ''
              (Subtype.val ⁻¹' {x | x ∈ closedFace s.1 ∧ ∑ i, c i * x i = 0}) := by
  have : T2Space X := T.toHomeomorph.symm.isEmbedding.t2Space
  have hx := hS.isLabelledNumbers
  obtain ⟨H, hH, hHS⟩ := hS.hasPieces.exists_isFaceIsotopy corner_injective (hasPieces_flatSet hx)
  have hsub : Subtype.val '' flatSet T.corner (T.pieceNumbers S) ⊆ ⋃ s ∈ T.faces, closedFace s := by
    rintro _ ⟨_, ⟨s, y, -, rfl⟩, rfl⟩
    exact mem_iUnion₂.2 ⟨s.1, s.2.1,
      (range_map (corner_injective s) (range_corner s)).subset (mem_range_self y)⟩
  obtain ⟨K, hK, hKS⟩ := exists_isSimplexIsotopy_image_eq hH (hHS.trans
    (by rw [weightSet_image hsub, preimage_image_eq _ Subtype.val_injective]))
  refine ⟨K, hK, fun s δ ⟨z, hz, hδ⟩ => ?_⟩
  have hF : ∀ (k : Fin 7) j, flatSection s.1 (T.flatForm (T.pieceNumbers S) s k j) ⊆
      T.complex.stdRealization := fun k j w hw => closedFace_subset_realization _ s.2.1 hw.1
  rw [hKS, inter_simplex_eq_sUnion hx] at hz hδ
  obtain ⟨_, ⟨p, rfl⟩, hzp⟩ := hz
  refine ⟨p.1, _, (flatForm_neg_pos hx p.2.2).1, (flatForm_neg_pos hx p.2.2).2, hδ.trans ?_⟩
  refine connectedComponentIn_sUnion_eq (finite_range _) ?_ ?_ ?_ (mem_range_self p) hzp
  · rintro _ ⟨q, rfl⟩
    exact (isCompact_image_preimage T (hF _ _) (isCompact_flatSection _ _)).isClosed
  · rintro _ ⟨q, rfl⟩
    exact isPreconnected_image_preimage T (hF _ _) (convex_flatSection _ _).isPreconnected
  · rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, hw'⟩
    rw [T.toHomeomorph.injective.mem_set_image] at hw'
    obtain ⟨y, hy⟩ := (range_map (corner_injective s) (range_corner s)).superset hw.1
    have hy' : (stdSimplex.map (T.corner s) y).1 = w.1 := hy
    rw [mem_preimage, ← hy', map_corner_mem_flatSection_iff] at hw hw'
    by_contra hne
    refine disjoint_left.1 (hx.numbers.isFlatCoordinates.disjoint_flatPiece (t := (s, false)) q.2.2
      r.2.2 fun ⟨h1, h2⟩ => hne ?_) hw hw'
    obtain ⟨k, i⟩ := q
    obtain ⟨l, j⟩ := r
    obtain rfl : k = l := h1
    obtain rfl : i = j := Fin.ext h2
    rfl

end TriangulationB
