/-
The tetrahedra of an octahedral splitting in the pieces of the block model.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Fitted
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Pieces
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Split octahedra in the pieces of the block model

An octahedral splitting puts each tetrahedron into a piece of the block model with all parameters
zero, straightened on the null vectors at its four strands.  The gluings of the triangulation
become those of the pieces, and these null vectors decorate the shapes of the splitting.

## Main definitions

* `FurtherTheory.SplitOctahedra`: the numbering of an octahedral splitting.
* `FurtherTheory.SplitOctahedra.image`: the point of a piece of a point of a tetrahedron.

## Main results

* `FurtherTheory.SplitOctahedra.glue_neighbour`: glued points have one image.
* `FurtherTheory.SplitOctahedra.exists_fittedDecoration`: the decoration.
-/

noncomputable section

open Matrix Set Topology
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_sum_left minkowskiPairing_sum_right
  minkowskiPairing_add_left)
open Hyperbolic Hyperbolic.UpperHalfSpace
open FundamentalShadowLink (strandsAt strandBetween strandEnds equator rightAngleShape)
open TuraevViro TuraevViro.IdealDeveloping TuraevViro.GluedTetrahedra
open TuraevViro.IdealDeveloping.Octahedron

namespace FurtherTheory

variable {g : ℕ} {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M]
  {T : GluedTetrahedra M} {z : T.Tet → ℂ}

variable (D T z) in
/-- The numbering of an octahedral splitting: the block, the layer, the position around the
diagonal and the strands of the vertices of each tetrahedron. -/
structure SplitOctahedra where
  /-- The position of a tetrahedron. -/
  octa : T.Tet ≃ (Fin g × Bool) × Fin 4
  /-- The diagonal of each octahedron. -/
  diag : Fin g × Bool → Fin 3
  /-- The strands of the vertices. -/
  vert : T.Tet → Fin 4 → Fin 6
  orientedIdeal : T.IsOrientedIdeal
  injective_vert : ∀ t, Function.Injective (vert t)
  image_vert : ∀ t, Finset.univ.image (vert t) = tetVertices (diag (octa t).1) (octa t).2
  shape_eq : ∀ t a b (hab : a ≠ b), vert t a = axisEnd (diag (octa t).1) →
    vert t b = axisEnd (diag (octa t).1) + 3 →
      z t = rightAngleShape (TetEdge.parameterIndex ⟨{a, b}, Finset.card_pair hab⟩)
  equator_side : ∀ t a, vert t a ≠ axisEnd (diag (octa t).1) →
    vert t a ≠ axisEnd (diag (octa t).1) + 3 →
      (octa (T.neighbourSide t a).1).1 = (octa t).1 ∧
        ∀ b ≠ a, vert (T.neighbourSide t a).1 (T.gluingPerm t a b) = vert t b
  triangle_side : ∀ t a i, (vert t a = axisEnd (diag (octa t).1) ∨
      vert t a = axisEnd (diag (octa t).1) + 3) →
    (Finset.univ.erase a).image (vert t) = strandsAt i →
      (octa (T.neighbourSide t a).1).1 =
          ((D.partner ((octa t).1.1, i)).1, D.flipLayer ((octa t).1.1, i) (octa t).1.2) ∧
        ∀ b ≠ a, ∀ c ≠ i, vert t b = strandBetween i c →
          vert (T.neighbourSide t a).1 (T.gluingPerm t a b) =
            strandBetween (D.partner ((octa t).1.1, i)).2 (D.gluing ((octa t).1.1, i) c)
  hexagon_side : ∀ t a, (vert t a = axisEnd (diag (octa t).1) ∨
      vert t a = axisEnd (diag (octa t).1) + 3) →
    (∀ i, (Finset.univ.erase a).image (vert t) ≠ strandsAt i) →
      (octa (T.neighbourSide t a).1).1 = ((octa t).1.1, !(octa t).1.2) ∧
        ∀ b ≠ a, vert (T.neighbourSide t a).1 (T.gluingPerm t a b) = vert t b

variable (D T z) in
/-- An octahedral splitting has numberings. -/
theorem nonempty_splitOctahedra (h : D.IsOctahedralSplitting T z) :
    Nonempty (SplitOctahedra D T z) := by
  obtain ⟨hT, octa, d, vert, h⟩ := h
  exact ⟨⟨octa, d, vert, hT, fun t => (h t).1, fun t => (h t).2.1,
    fun t => (h t).2.2.1, fun t a => ((h t).2.2.2 a).1,
    fun t a i ha => (((h t).2.2.2 a).2 ha).1 i, fun t a ha => (((h t).2.2.2 a).2 ha).2⟩⟩

namespace SplitOctahedra

variable (σ : SplitOctahedra D T z) (Y : D.BlockModel (0 : ConnectedComponents D.link → ℝ))

/-- The piece of a tetrahedron. -/
def piece (t : T.Tet) : Fin g × Bool := (σ.octa t).1

/-- The null vectors at the vertices of a tetrahedron. -/
def strandVec (t : T.Tet) (a : Fin 4) : Fin 4 → ℝ :=
  Y.strandVector (σ.piece t).1 (σ.vert t a)

theorem strandVec_pairing (t : T.Tet) (a b : Fin 4) :
    minkowskiPairing (σ.strandVec Y t a) (σ.strandVec Y t b) =
      octPairing (σ.vert t a) (σ.vert t b) :=
  Y.strandVector_pairing _ _ _

theorem isDecoration (t : T.Tet) : IsDecoration (σ.strandVec Y t) where
  null a := by simp [strandVec_pairing, octPairing]
  future a := Y.strandVector_zero_pos _ _
  pos a b hab := by
    rw [strandVec_pairing, octPairing, if_neg ((σ.injective_vert t).ne hab)]
    split_ifs <;> norm_num

/-- The straightened point of a point of a tetrahedron. -/
def straight (t : T.Tet) (x : OpenTruncated) : Hyperbolic.UpperHalfSpace :=
  straighten (σ.isDecoration Y t) x

/-- The weight of a point at a vertex, scaled to the sheet. -/
def scaledWeight (t : T.Tet) (x : OpenTruncated) (b : Fin 4) : ℝ :=
  (√(minkowskiPairing (combination (σ.strandVec Y t) x)
    (combination (σ.strandVec Y t) x)))⁻¹ * weight x b

/-- The weights of a point on the strands. -/
def strandWeight (t : T.Tet) (x : OpenTruncated) (n : Fin 6) : ℝ :=
  ∑ b, if σ.vert t b = n then σ.scaledWeight Y t x b else 0

theorem scaledWeight_nonneg (t : T.Tet) (x : OpenTruncated) (b : Fin 4) :
    0 ≤ σ.scaledWeight Y t x b :=
  mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (weight_nonneg x b)

theorem scaledWeight_eq_zero_iff (t : T.Tet) (x : OpenTruncated) (b : Fin 4) :
    σ.scaledWeight Y t x b = 0 ↔ x.1 b = 0 := by
  rw [scaledWeight, mul_eq_zero, weight_eq_zero_iff]
  simp [(Real.sqrt_pos.2 (combination_sq_pos (σ.isDecoration Y t) x)).ne']

theorem strandWeight_nonneg (t : T.Tet) (x : OpenTruncated) (n : Fin 6) :
    0 ≤ σ.strandWeight Y t x n :=
  Finset.sum_nonneg fun b _ => by
    split_ifs
    exacts [σ.scaledWeight_nonneg Y t x b, le_rfl]

theorem strandWeight_vert (t : T.Tet) (x : OpenTruncated) (b : Fin 4) :
    σ.strandWeight Y t x (σ.vert t b) = σ.scaledWeight Y t x b := by
  simp [strandWeight, (σ.injective_vert t).eq_iff]

/-- The weights lie on the vertices of the support. -/
theorem exists_of_strandWeight_ne_zero {t : T.Tet} {x : OpenTruncated} {n : Fin 6}
    (h : σ.strandWeight Y t x n ≠ 0) : ∃ b, σ.vert t b = n ∧ x.1 b ≠ 0 := by
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hn : σ.vert t b = n
  · exact ⟨b, hn, fun h0 => hb (by rw [if_pos hn, (σ.scaledWeight_eq_zero_iff Y t x b).2 h0])⟩
  · exact absurd (if_neg hn) hb

theorem strandWeight_mem {t : T.Tet} {x : OpenTruncated} {n : Fin 6}
    (h : σ.strandWeight Y t x n ≠ 0) :
    n ∈ tetVertices (σ.diag (σ.piece t)) (σ.octa t).2 := by
  obtain ⟨b, rfl, -⟩ := σ.exists_of_strandWeight_ne_zero Y h
  rw [piece, ← σ.image_vert t]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ b)

theorem admissible_strandWeight (t : T.Tet) (x : OpenTruncated) :
    Octahedron.Admissible (σ.diag (σ.piece t)) (σ.strandWeight Y t x) :=
  admissible_of_support (σ.strandWeight_nonneg Y t x) fun _ h => σ.strandWeight_mem Y h

/-- The straightened point from its weights. -/
theorem sheetVector_straight (t : T.Tet) (x : OpenTruncated) :
    sheetVector (σ.straight Y t x) =
      ∑ n, σ.strandWeight Y t x n • Y.strandVector (σ.piece t).1 n := by
  simp only [strandWeight, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, straight, sheetVector_straighten,
    combination, Finset.smul_sum, scaledWeight, smul_smul]
  rfl

theorem cornerSum_strandWeight (t : T.Tet) (x : OpenTruncated) (i : Fin 4) :
    cornerSum (σ.strandWeight Y t x) i =
      (Y.tet (σ.piece t).1).faceCoord (σ.straight Y t x) i :=
  (Y.sheetVector_eq_sum_iff _ _ _).1 (σ.sheetVector_straight Y t x) i

theorem straight_mem_body (t : T.Tet) (x : OpenTruncated) :
    σ.straight Y t x ∈ (Y.tet (σ.piece t).1).body := by
  refine (Y.mem_body_iff _ _).2 fun i => ?_
  simp only [← cornerSum_strandWeight, sum_cornerSum]
  refine ⟨Finset.sum_nonneg fun n _ => σ.strandWeight_nonneg Y t x n,
    mul_le_mul_of_nonneg_left ?_ zero_le_two⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun n _ _ => σ.strandWeight_nonneg Y t x n

/-- **The point of a piece** of a point of a tetrahedron. -/
def image (t : T.Tet) (x : OpenTruncated) : D.Punctured (0 : ConnectedComponents D.link → ℝ) :=
  Y.glue (σ.piece t) ⟨σ.straight Y t x, σ.straight_mem_body Y t x⟩

theorem continuous_straight (t : T.Tet) : Continuous (σ.straight Y t) :=
  continuous_straighten (σ.isDecoration Y t)

theorem continuous_image (t : T.Tet) : Continuous (σ.image Y t) :=
  (Y.continuous_glue _).comp ((σ.continuous_straight Y t).subtype_mk _)

/-- Equal points of one piece are glued. -/
theorem glue_congr {p q : Fin g × Bool} (h : p = q) (X : Y.Piece p) (X' : Y.Piece q)
    (hX : X.1 = X'.1) : Y.glue p X = Y.glue q X' := by
  subst h
  rw [Subtype.ext hX]

/-- The side off a vertex without the vertex. -/
theorem image_erase (t : T.Tet) (a : Fin 4) :
    (Finset.univ.erase a).image (σ.vert t) =
      (tetVertices (σ.diag (σ.piece t)) (σ.octa t).2).erase (σ.vert t a) := by
  rw [Finset.image_erase (σ.injective_vert t), σ.image_vert]
  rfl

/-- Strands that keep their names give equal straightened points. -/
theorem straight_eq_of_vert {t t' : T.Tet} {π : Equiv.Perm (Fin 4)} {a : Fin 4} {x : OpenTruncated}
    (hx : x.1 a = 0) (hv : (σ.piece t').1 = (σ.piece t).1)
    (h : ∀ b ≠ a, σ.vert t' (π b) = σ.vert t b) :
    σ.straight Y t x = σ.straight Y t' (permTruncated π x) := by
  refine straighten_map (f := 1) (σ.isDecoration Y t) (σ.isDecoration Y t') fun b hb => ?_
  have hba : b ≠ a := fun e => hb (e ▸ hx)
  rw [linearOf_one, LinearMap.id_apply, strandVec, strandVec, hv, h b hba]

/-- A side through the axis keeps the piece. -/
theorem straight_equator {t : T.Tet} {a : Fin 4} {x : OpenTruncated} (hx : x.1 a = 0)
    (h1 : σ.vert t a ≠ axisEnd (σ.diag (σ.piece t)))
    (h2 : σ.vert t a ≠ axisEnd (σ.diag (σ.piece t)) + 3) :
    σ.piece (T.neighbourSide t a).1 = σ.piece t ∧
      σ.straight Y t x =
        σ.straight Y (T.neighbourSide t a).1 (permTruncated (T.gluingPerm t a) x) := by
  obtain ⟨hp, hv⟩ := σ.equator_side t a h1 h2
  exact ⟨hp, σ.straight_eq_of_vert Y hx (congrArg Prod.fst hp) hv⟩

/-- A hexagon keeps the block and changes the layer. -/
theorem straight_hexagon {t : T.Tet} {a : Fin 4} {x : OpenTruncated} (hx : x.1 a = 0)
    (ha : σ.vert t a = axisEnd (σ.diag (σ.piece t)) ∨
      σ.vert t a = axisEnd (σ.diag (σ.piece t)) + 3)
    (hs : ∀ i, (Finset.univ.erase a).image (σ.vert t) ≠ strandsAt i) :
    σ.piece (T.neighbourSide t a).1 = ((σ.piece t).1, !(σ.piece t).2) ∧
      σ.straight Y t x =
        σ.straight Y (T.neighbourSide t a).1 (permTruncated (T.gluingPerm t a) x) := by
  obtain ⟨hp, hv⟩ := σ.hexagon_side t a ha hs
  have hv' : (σ.piece (T.neighbourSide t a).1).1 = (σ.piece t).1 :=
    (congrArg Prod.fst hp :)
  exact ⟨hp, σ.straight_eq_of_vert Y hx hv' hv⟩

/-- A triangle carries the vectors by the matching. -/
theorem linearOf_across_strandVec {t : T.Tet} {a i : Fin 4}
    (ha : σ.vert t a = axisEnd (σ.diag (σ.piece t)) ∨
      σ.vert t a = axisEnd (σ.diag (σ.piece t)) + 3)
    (hs : (Finset.univ.erase a).image (σ.vert t) = strandsAt i) :
    ∀ b ≠ a, linearOf (Y.across (σ.piece t).1 i) (σ.strandVec Y t b) =
      σ.strandVec Y (T.neighbourSide t a).1 (T.gluingPerm t a b) := fun b hb => by
  obtain ⟨hp, hv⟩ := σ.triangle_side t a i ha hs
  have hmem : σ.vert t b ∈ strandsAt i :=
    hs ▸ Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
  obtain ⟨c, hc, hbc⟩ := Finset.mem_image.1 hmem
  have hci := (Finset.mem_erase.1 hc).1
  simp only [strandVec, piece] at *
  rw [← hbc, Y.linearOf_across_strandVector _ hci, hp, hv b hb c hci hbc.symm]

/-- A triangle goes to the block beyond it. -/
theorem straight_triangle {t : T.Tet} {a i : Fin 4} {x : OpenTruncated} (hx : x.1 a = 0)
    (ha : σ.vert t a = axisEnd (σ.diag (σ.piece t)) ∨
      σ.vert t a = axisEnd (σ.diag (σ.piece t)) + 3)
    (hs : (Finset.univ.erase a).image (σ.vert t) = strandsAt i) :
    σ.piece (T.neighbourSide t a).1 =
        ((D.partner ((σ.piece t).1, i)).1, D.flipLayer ((σ.piece t).1, i) (σ.piece t).2) ∧
      Y.across (σ.piece t).1 i (σ.straight Y t x) =
        σ.straight Y (T.neighbourSide t a).1 (permTruncated (T.gluingPerm t a) x) := by
  refine ⟨(σ.triangle_side t a i ha hs).1,
    straighten_map (σ.isDecoration Y t) (σ.isDecoration Y _) fun b hb => ?_⟩
  exact σ.linearOf_across_strandVec Y ha hs b fun e => hb (e ▸ hx)

/-- **Glued points have one image.** -/
theorem glue_neighbour {t : T.Tet} {a : Fin 4} {x : OpenTruncated} (hx : x.1 a = 0) :
    σ.image Y t x = σ.image Y (T.neighbourSide t a).1 (permTruncated (T.gluingPerm t a) x) := by
  have hsupp : ∀ n, σ.strandWeight Y t x n ≠ 0 →
      n ∈ (Finset.univ.erase a).image (σ.vert t) := fun n hn => by
    obtain ⟨b, rfl, hb⟩ := σ.exists_of_strandWeight_ne_zero Y hn
    exact Finset.mem_image_of_mem _
      (Finset.mem_erase.2 ⟨fun e => hb (e ▸ hx), Finset.mem_univ b⟩)
  by_cases ha : σ.vert t a = axisEnd (σ.diag (σ.piece t)) ∨
      σ.vert t a = axisEnd (σ.diag (σ.piece t)) + 3
  swap
  · obtain ⟨h1, h2⟩ := not_or.1 ha
    obtain ⟨hp, hX⟩ := σ.straight_equator Y hx h1 h2
    exact glue_congr Y hp.symm _ _ hX
  by_cases hs : ∃ i, (Finset.univ.erase a).image (σ.vert t) = strandsAt i
  · obtain ⟨i, hs⟩ := hs
    obtain ⟨hp, hX⟩ := σ.straight_triangle Y hx ha hs
    have hw : ((Y.tet (σ.piece t).1).vertexGram *ᵥ
        (Y.tet (σ.piece t).1).faceCoord (σ.straight Y t x)) i = 0 := by
      rw [Y.mulVec_faceCoord_eq_zero_iff]
      simp only [← cornerSum_strandWeight]
      exact (two_mul_cornerSum_eq_iff (σ.strandWeight_nonneg Y t x) i).2 fun n hn =>
        hs ▸ hsupp n hn
    rw [image, Y.glue_across ⟨_, σ.straight_mem_body Y t x⟩
      ⟨_, Y.across_mem _ i _ (σ.straight_mem_body Y t x) hw⟩ hw rfl]
    exact glue_congr Y hp.symm _ _ hX
  · push Not at hs
    obtain ⟨hp, hX⟩ := σ.straight_hexagon Y hx ha hs
    have hside := side_cases (σ.diag (σ.piece t)) (σ.octa t).2 (σ.vert t a) ha
    rw [← σ.image_erase] at hside
    rcases hside with ⟨i, hi⟩ | ⟨i, hi, -⟩
    · exact absurd hi (hs i)
    have h0 : (Y.tet (σ.piece t).1).faceCoord (σ.straight Y t x) i = 0 := by
      rw [← cornerSum_strandWeight, cornerSum_eq_zero_iff (σ.strandWeight_nonneg Y t x)]
      intro n hn
      by_contra h
      exact Finset.mem_compl.1 (hi ▸ hsupp n h) hn
    rw [image, Y.glue_layer ⟨_, σ.straight_mem_body Y t x⟩ h0 (σ.piece t).2 (!(σ.piece t).2)]
    exact glue_congr Y hp.symm _ _ hX

/-- Across every side the vectors keep their pairings. -/
theorem exists_step (t : T.Tet) (a : Fin 4) :
    ∃ A : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ b ≠ a,
      linearOf A (σ.strandVec Y t b) =
        σ.strandVec Y (T.neighbourSide t a).1 (T.gluingPerm t a b) := by
  have key : ∀ t', (σ.piece t').1 = (σ.piece t).1 →
      (∀ b ≠ a, σ.vert t' (T.gluingPerm t a b) = σ.vert t b) → ∀ b ≠ a,
        linearOf (1 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
          (σ.strandVec Y t b) = σ.strandVec Y t' (T.gluingPerm t a b) := fun t' hv h b hb => by
    rw [linearOf_one, LinearMap.id_apply, strandVec, strandVec, hv, h b hb]
  by_cases ha : σ.vert t a = axisEnd (σ.diag (σ.piece t)) ∨
      σ.vert t a = axisEnd (σ.diag (σ.piece t)) + 3
  swap
  · obtain ⟨h1, h2⟩ := not_or.1 ha
    obtain ⟨hp, hv⟩ := σ.equator_side t a h1 h2
    exact ⟨1, key _ (congrArg Prod.fst hp) hv⟩
  by_cases hs : ∃ i, (Finset.univ.erase a).image (σ.vert t) = strandsAt i
  · obtain ⟨i, hs⟩ := hs
    exact ⟨_, σ.linearOf_across_strandVec Y ha hs⟩
  · push Not at hs
    obtain ⟨hp, hv⟩ := σ.hexagon_side t a ha hs
    have hv' : (σ.piece (T.neighbourSide t a).1).1 = (σ.piece t).1 :=
      (congrArg Prod.fst hp :)
    exact ⟨1, key _ hv' hv⟩

/-- The pairings of the null vectors of the vertices of a shape. -/
theorem idealVertices_pairing (w : ℂ) (c c' : Fin 4) :
    minkowskiPairing (nullVector (idealVertices w c)) (nullVector (idealVertices w c')) =
      vertexNorm w c c' / 2 := by
  fin_cases c <;> fin_cases c' <;>
    simp [idealVertices, vertexNorm, Complex.normSq_sub, add_comm]

include σ in
/-- **The decoration** of the shapes, with the pairings of a regular octahedron. -/
theorem exists_fittedDecoration :
    ∃ F : FittedDecoration T z, ∀ t a b,
      minkowskiPairing (F.vec t a) (F.vec t b) =
        minkowskiPairing (σ.strandVec Y t a) (σ.strandVec Y t b) := by
  have hends : ∀ t, ∃ a b : Fin 4, a ≠ b ∧ σ.vert t a = axisEnd (σ.diag (σ.piece t)) ∧
      σ.vert t b = axisEnd (σ.diag (σ.piece t)) + 3 := fun t => by
    have h : ∀ n, n ∈ tetVertices (σ.diag (σ.piece t)) (σ.octa t).2 → ∃ a, σ.vert t a = n :=
      fun n hn => by simpa [piece, ← σ.image_vert t] using hn
    obtain ⟨a, ha⟩ := h (axisEnd (σ.diag (σ.piece t))) (by simp [tetVertices])
    obtain ⟨b, hb⟩ := h (axisEnd (σ.diag (σ.piece t)) + 3) (by simp [tetVertices])
    exact ⟨a, b, fun e => (axisEnd_ne _).1 (ha.symm.trans (e ▸ hb)), ha, hb⟩
  choose a b hab ha hb using hends
  have hz : ∀ t, z t =
      rightAngleShape (TetEdge.parameterIndex ⟨{a t, b t}, Finset.card_pair (hab t)⟩) :=
    fun t => σ.shape_eq t _ _ (hab t) (ha t) (hb t)
  choose s hs0 hs using fun t => exists_scale (hab t)
  have hpair : ∀ t c c', minkowskiPairing (s t c • nullVector (idealVertices (z t) c))
      (s t c' • nullVector (idealVertices (z t) c')) =
        octPairing (σ.vert t c) (σ.vert t c') := fun t c c' => by
    rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, idealVertices_pairing, ← mul_assoc,
      ← mul_div_assoc, hz t, hs t c c', octPairing]
    refine if_congr (σ.injective_vert t).eq_iff.symm rfl (if_congr ?_ rfl rfl)
    have hmem : ∀ c, σ.vert t c ∈ tetVertices (σ.diag (σ.piece t)) (σ.octa t).2 := fun c => by
      rw [piece, ← σ.image_vert t]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [hb, ha]
      · rw [ha, hb, (axisEnd_ne _).2]
    · intro h
      rcases opposite_mem_tetVertices _ _ _ (hmem c) (h ▸ hmem c') with e | e
      · rw [e, ← hb t] at h
        exact Or.inl ⟨σ.injective_vert t (e.trans (ha t).symm), σ.injective_vert t h⟩
      · rw [e, (axisEnd_ne _).2, ← ha t] at h
        exact Or.inr ⟨σ.injective_vert t (e.trans (hb t).symm), σ.injective_vert t h⟩
  refine ⟨⟨s, hs0, fun t => ?_, fun f c c' hc hc' => ?_⟩, fun t c c' => ?_⟩
  · rw [hz t]
    generalize TetEdge.parameterIndex _ = j
    fin_cases j <;> simp [rightAngleShape]
  · obtain ⟨A, hA⟩ := σ.exists_step Y (T.side (f, false)).1 (T.side (f, false)).2
    rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at hA
    rw [hpair, hpair, ← σ.strandVec_pairing Y, ← σ.strandVec_pairing Y, ← hA c hc, ← hA c' hc',
      minkowskiPairing_linearOf]
  · rw [σ.strandVec_pairing Y]
    exact hpair t c c'

/-- An isometry carries a decoration with the pairings of a regular octahedron to the vectors of
the tetrahedron. -/
theorem exists_isometry_vec {F : FittedDecoration T z}
    (hF : ∀ t a b, minkowskiPairing (F.vec t a) (F.vec t b) =
      minkowskiPairing (σ.strandVec Y t a) (σ.strandVec Y t b)) (t : T.Tet) :
    ∃ H : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      ∀ a, linearOf H (F.vec t a) = σ.strandVec Y t a := by
  let B := basisOfLinearIndependentOfCardEqFinrank (F.linearIndependent_vec t) (by simp)
  have hB : ∀ a, B a = F.vec t a := fun a => by simp [B]
  set L := B.constr ℝ (σ.strandVec Y t) with hLdef
  have hLB : ∀ a, L (F.vec t a) = σ.strandVec Y t a := fun a => by
    rw [← hB a, hLdef, Module.Basis.constr_basis]
  have hL : ∀ x y, minkowskiPairing (L x) (L y) = minkowskiPairing x y := fun x y => by
    rw [← B.sum_repr x, ← B.sum_repr y]
    simp only [map_sum, map_smul, hB, hLB, minkowskiPairing_sum_left, minkowskiPairing_sum_right,
      minkowskiPairing_smul_left, minkowskiPairing_smul_right, hF]
  obtain ⟨c, -, -, hc, -⟩ := exists_two_weight_pos middle
  obtain ⟨H, hH⟩ := exists_isometryEquiv_linearOf_eq hL
    (X₀ := straighten (F.isDecoration t) middle) (by
      rw [sheetVector_straighten, map_smul, Pi.smul_apply, smul_eq_mul]
      refine mul_pos (inv_pos.2 (Real.sqrt_pos.2 (combination_sq_pos (F.isDecoration t) _))) ?_
      simp only [combination, map_sum, map_smul, hLB]
      exact (σ.isDecoration Y t).sum_zero_pos (weight_nonneg middle) hc)
  exact ⟨H, fun a => by rw [hH, hLB]⟩

theorem linearIndependent_strandVec (t : T.Tet) : LinearIndependent ℝ (σ.strandVec Y t) := by
  obtain ⟨F, hF⟩ := σ.exists_fittedDecoration Y
  obtain ⟨H, hH⟩ := σ.exists_isometry_vec Y hF t
  rw [show σ.strandVec Y t = linearOf H ∘ F.vec t from funext fun a => (hH a).symm]
  exact (F.linearIndependent_vec t).map' _ (LinearMap.ker_eq_bot.2 (linearOf_injective H))

theorem isClosedEmbedding_straight (t : T.Tet) : IsClosedEmbedding (σ.straight Y t) :=
  isClosedEmbedding_straighten (σ.isDecoration Y t) (σ.linearIndependent_strandVec Y t)

theorem straight_injective (t : T.Tet) : Function.Injective (σ.straight Y t) :=
  (σ.isClosedEmbedding_straight Y t).injective

/-- A point with weights on the vertices of a tetrahedron is straightened from it. -/
theorem exists_straight_eq (t : T.Tet) {X : Hyperbolic.UpperHalfSpace} {m : Fin 6 → ℝ}
    (hm : ∀ n, 0 ≤ m n) (hsupp : ∀ n, m n ≠ 0 → n ∈ tetVertices (σ.diag (σ.piece t)) (σ.octa t).2)
    (hX : ∀ i, cornerSum m i = (Y.tet (σ.piece t).1).faceCoord X i) :
    ∃ x, σ.straight Y t x = X := by
  have hsum : sheetVector X = ∑ a, m (σ.vert t a) • σ.strandVec Y t a := by
    rw [(Y.sheetVector_eq_sum_iff _ _ _).2 hX, ← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.image (σ.vert t))) fun n _ hn => ?_,
      Finset.sum_image fun a _ b _ h => σ.injective_vert t h]
    · rfl
    · rw [σ.image_vert t] at hn
      rw [by_contra fun h => hn (hsupp n h), zero_smul]
  obtain ⟨x, hx, -⟩ := exists_straighten_eq (σ.isDecoration Y t) (fun a => hm _) hsum
  exact ⟨x, hx⟩

end SplitOctahedra

end FurtherTheory
