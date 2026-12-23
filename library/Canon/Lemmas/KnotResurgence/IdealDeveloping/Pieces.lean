/-
The blocks of the model with all parameters zero as regular ideal octahedra.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.NullVector
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Octahedron
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.KillingHopf
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelHolonomy
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelSpace

/-!
# The pieces of the complete structure

With all parameters zero the sums of the two dual vertices at the ends of a strand are null
vectors with the pairings of a regular ideal octahedron, the matchings across the triangles carry
them to each other, and the complete structure of the model places each piece by one isometry.

## Main definitions

* `FundamentalShadowLink.BlockModel.strandVector`: the ideal vertices of a piece.

## Main results

* `FundamentalShadowLink.BlockModel.linearOf_across_strandVector`: the gluing of the vertices.
* `FundamentalShadowLink.BlockModel.exists_piecePlacement`: the placed pieces.
-/

noncomputable section

open Matrix Set Topology
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_sum_left minkowskiPairing_sum_right
  minkowskiPairing_add_left)
open UpperHalfSpace.TruncatedTetrahedron (gramMatrix)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro.IdealDeveloping.Octahedron (cornerSum octPairing mem_strandsAt_iff)

namespace FundamentalShadowLink.BlockModel

variable {g : ℕ} {D : FundamentalShadowLink g}
  (Y : D.BlockModel (0 : ConnectedComponents D.link → ℝ)) (v : Fin g)

/-- The dual vertices of a block pair as those of a regular ideal octahedron. -/
theorem vertexGram_zero (i j : Fin 4) :
    (Y.tet v).vertexGram i j = if i = j then -(1 / 4) else 1 / 4 := by
  have hM : gramMatrix (Y.tet v).angles = of fun i j : Fin 4 => if i = j then (1 : ℝ) else -1 := by
    ext k l
    simp [gramMatrix, Y.angles_eq, edgeAngle]
  set M : Matrix (Fin 4) (Fin 4) ℝ := of fun i j : Fin 4 => if i = j then (1 : ℝ) else -1
  have hdet : M.det = -16 := by
    simp [M, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  have hadj : M.adjugate i j = if i = j then -4 else 4 := by
    fin_cases i <;> fin_cases j <;>
      simp [M, adjugate_fin_succ_eq_det_submatrix, det_succ_row_zero, Fin.sum_univ_succ,
        Fin.succAbove] <;> norm_num
  rw [vertexGram_eq_adjugate, Matrix.smul_apply, smul_eq_mul, hM, hdet, hadj]
  split_ifs <;> norm_num

/-- The pairings with the dual vertices from the face coordinates. -/
theorem mulVec_vertexGram_zero (c : Fin 4 → ℝ) (i : Fin 4) :
    ((Y.tet v).vertexGram *ᵥ c) i = ((∑ j, c j) - 2 * c i) / 4 := by
  simp only [mulVec, dotProduct, vertexGram_zero, Fin.sum_univ_four]
  fin_cases i <;> simp <;> ring

/-- The ideal vertex of a piece at a strand. -/
def strandVector (n : Fin 6) : Fin 4 → ℝ :=
  (Y.tet v).dualVertex (strandEnds n).1 + (Y.tet v).dualVertex (strandEnds n).2

/-- An ideal vertex pairs to one with the faces at its ends and to zero with the others. -/
theorem strandVector_unitNormal (n : Fin 6) (i : Fin 4) :
    minkowskiPairing (Y.strandVector v n) ((Y.tet v).unitNormal i) =
      if n ∈ strandsAt i then 1 else 0 := by
  rw [strandVector, minkowskiPairing_add_left,
    (Y.tet v).minkowskiPairing_dualVertex_unitNormal,
    (Y.tet v).minkowskiPairing_dualVertex_unitNormal]
  have hne : ∀ n, (strandEnds n).1 ≠ (strandEnds n).2 := by decide
  rcases eq_or_ne (strandEnds n).1 i with h1 | h1
  · rw [if_pos h1, if_neg fun h2 => hne n (h1.trans h2.symm),
      if_pos ((mem_strandsAt_iff n i).2 (Or.inl h1)), add_zero]
  rcases eq_or_ne (strandEnds n).2 i with h2 | h2
  · rw [if_neg h1, if_pos h2, if_pos ((mem_strandsAt_iff n i).2 (Or.inr h2)), zero_add]
  · rw [if_neg h1, if_neg h2, if_neg fun h => ((mem_strandsAt_iff n i).1 h).elim h1 h2, add_zero]

/-- **The ideal vertices pair as those of a regular octahedron.** -/
theorem strandVector_pairing (n n' : Fin 6) :
    minkowskiPairing (Y.strandVector v n) (Y.strandVector v n') = octPairing n n' := by
  have h : ∀ t s, minkowskiPairing ((Y.tet v).dualVertex t) ((Y.tet v).dualVertex s) =
      if t = s then -(1 / 4) else 1 / 4 := Y.vertexGram_zero v
  simp only [strandVector, minkowskiPairing_add_left,
    minkowskiPairing_comm ((Y.tet v).dualVertex _) (_ + _), h]
  fin_cases n <;> fin_cases n' <;> simp +decide [octPairing] <;> norm_num

/-- The ideal vertices point to the future. -/
theorem strandVector_zero_pos (n : Fin 6) : 0 < Y.strandVector v n 0 := by
  set T := Y.tet v
  set V := Y.strandVector v n
  have hnull : minkowskiPairing V V = 0 := by simp [V, strandVector_pairing, octPairing]
  have hpos : 0 < minkowskiPairing V T.axis := by
    simp only [V, strandVector, minkowskiPairing_add_left]
    rw [minkowskiPairing_comm, minkowskiPairing_comm (T.dualVertex (strandEnds n).2)]
    exact add_pos (T.axis_dualVertex_pos _) (T.axis_dualVertex_pos _)
  by_contra h
  push Not at h
  rcases h.lt_or_eq with h | h
  · have hn := _root_.UpperHalfSpace.minkowskiPairing_pos (x := -V)
      (by simp only [minkowskiPairing, Pi.neg_apply] at hnull ⊢; linarith) (by simpa using h)
      T.axis_self_pos T.axis_zero_pos
    simp only [minkowskiPairing, Pi.neg_apply] at hn hpos
    linarith
  · simp only [minkowskiPairing, h] at hnull
    have h1 : V 1 = 0 := by nlinarith [sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
    have h2 : V 2 = 0 := by nlinarith [sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
    have h3 : V 3 = 0 := by nlinarith [sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3)]
    simp only [minkowskiPairing, h, h1, h2, h3] at hpos
    norm_num at hpos

/-- The pairings of a combination of the ideal vertices with the faces. -/
theorem sum_strandVector_unitNormal (m : Fin 6 → ℝ) (i : Fin 4) :
    minkowskiPairing (∑ n, m n • Y.strandVector v n) ((Y.tet v).unitNormal i) = cornerSum m i := by
  simp only [minkowskiPairing_sum_left, minkowskiPairing_smul_left, strandVector_unitNormal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, cornerSum]

/-- **Weights with the face coordinates of a point give the point.** -/
theorem sheetVector_eq_sum_iff (X : Hyperbolic.UpperHalfSpace) (m : Fin 6 → ℝ) :
    sheetVector X = ∑ n, m n • Y.strandVector v n ↔
      ∀ i, cornerSum m i = (Y.tet v).faceCoord X i := by
  constructor
  · intro h i
    rw [UpperHalfSpace.TruncatedTetrahedron.faceCoord, h, sum_strandVector_unitNormal]
  · intro h
    rw [← (Y.tet v).sum_pairing_smul_dualVertex (sheetVector X),
      ← (Y.tet v).sum_pairing_smul_dualVertex (∑ n, m n • Y.strandVector v n)]
    simp only [sum_strandVector_unitNormal, h]
    rfl

/-- The piece in terms of the face coordinates. -/
theorem mem_body_iff (X : Hyperbolic.UpperHalfSpace) :
    X ∈ (Y.tet v).body ↔ ∀ i, 0 ≤ (Y.tet v).faceCoord X i ∧
      2 * (Y.tet v).faceCoord X i ≤ ∑ j, (Y.tet v).faceCoord X j := by
  refine forall_congr' fun i => and_congr_right fun _ => ?_
  rw [mulVec_vertexGram_zero, le_div_iff₀ four_pos, zero_mul, sub_nonneg]

/-- The truncations in terms of the face coordinates. -/
theorem mulVec_faceCoord_eq_zero_iff (X : Hyperbolic.UpperHalfSpace) (i : Fin 4) :
    ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) i = 0 ↔
      2 * (Y.tet v).faceCoord X i = ∑ j, (Y.tet v).faceCoord X j := by
  rw [mulVec_vertexGram_zero, div_eq_zero_iff, sub_eq_zero]
  simp [eq_comm]

/-- Two vectors that pair equally with every point of the sheet are equal. -/
theorem eq_of_forall_pairing_sheetVector {u w : Fin 4 → ℝ}
    (h : ∀ Z, minkowskiPairing (sheetVector Z) u = minkowskiPairing (sheetVector Z) w) :
    u = w := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun y _ => minkowskiPairing y (u - w)
      map_add' := fun y y' => by ext; simp [minkowskiPairing_add_left]
      map_smul' := fun c y => by ext; simp [minkowskiPairing_smul_left] }
  have hL : L = 0 := linearMap_ext_sheetVector fun Z => funext fun _ => by
    have := h Z
    simp only [minkowskiPairing] at this
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply,
      minkowskiPairing, Pi.sub_apply]
    linarith
  funext i
  have hi := congrFun (congrArg (fun L => L (Pi.single i 1)) hL) 0
  fin_cases i <;> simp [L, minkowskiPairing] at hi ⊢ <;> linarith

/-- **The matching across a triangle carries the ideal vertices there.** -/
theorem linearOf_across_strandVector {i c : Fin 4} (hc : c ≠ i) :
    linearOf (Y.across v i) (Y.strandVector v (strandBetween i c)) =
      Y.strandVector (D.partner (v, i)).1
        (strandBetween (D.partner (v, i)).2 (D.gluing (v, i) c)) := by
  set w := (D.partner (v, i)).1
  set σ := D.gluing (v, i)
  set T := Y.tet v
  set T' := Y.tet w
  set A := Y.across v i
  have hσi : (D.partner (v, i)).2 = σ i := (D.gluing_apply (v, i)).symm
  have hnormal : ∀ j, j ≠ i → linearOf A (T.unitNormal j) = T'.unitNormal (σ j) := fun j hj =>
    eq_of_forall_pairing_sheetVector fun Z => by
      obtain ⟨X, rfl⟩ := A.surjective Z
      conv_lhs => rw [← linearOf_sheetVector, minkowskiPairing_linearOf]
      exact (Y.across_coord v i X j hj).symm
  have hs : ∀ (u : Fin g) (j : Fin 4), √(-(Y.tet u).vertexGram j j) = 1 / 2 := fun u j => by
    rw [vertexGram_zero, if_pos rfl, neg_neg, show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num,
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hdual : linearOf A (T.dualVertex i) = -T'.dualVertex (σ i) :=
    eq_of_forall_pairing_sheetVector fun Z => by
      obtain ⟨X, rfl⟩ := A.surjective Z
      conv_lhs => rw [← linearOf_sheetVector, minkowskiPairing_linearOf,
        ← T.vertexGram_mulVec_faceCoord]
      have h := Y.across_trunc v i X
      rw [hs, hs] at h
      have h' : minkowskiPairing (sheetVector (A X)) (T'.dualVertex (σ i)) =
          -(T.vertexGram *ᵥ T.faceCoord X) i := by
        rw [← T'.vertexGram_mulVec_faceCoord]
        linarith
      simp only [minkowskiPairing, Pi.neg_apply] at h' ⊢
      linarith
  have hmem : ∀ (p q r : Fin 4), q ≠ p →
      (strandBetween p q ∈ strandsAt r ↔ r = p ∨ r = q) := by decide
  have hσc : σ c ≠ σ i := σ.injective.ne hc
  set V := Y.strandVector v (strandBetween i c)
  set W := Y.strandVector w (strandBetween (σ i) (σ c))
  rw [hσi]
  have hv : minkowskiPairing V (T.dualVertex i) = 0 := by
    simp only [V, strandVector, minkowskiPairing_add_left]
    show T.vertexGram _ i + T.vertexGram _ i = 0
    rcases TuraevViro.IdealDeveloping.Octahedron.strandEnds_strandBetween i c hc with e | e <;>
      rw [e] <;> simp [T, vertexGram_zero, hc]
  have hw : minkowskiPairing W (T'.dualVertex (σ i)) = 0 := by
    simp only [W, strandVector, minkowskiPairing_add_left]
    show T'.vertexGram _ _ + T'.vertexGram _ _ = 0
    rcases TuraevViro.IdealDeveloping.Octahedron.strandEnds_strandBetween (σ i) (σ c) hσc with
      e | e <;> rw [e] <;> simp [T', vertexGram_zero, hc]
  set d := linearOf A V - W with hd
  have hdj : ∀ s, s ≠ σ i → minkowskiPairing d (T'.unitNormal s) = 0 := fun s hs' => by
    obtain ⟨j, rfl⟩ := σ.surjective s
    have hj : j ≠ i := fun e => hs' (by rw [e])
    have h1 : minkowskiPairing (linearOf A V) (T'.unitNormal (σ j)) =
        minkowskiPairing W (T'.unitNormal (σ j)) := by
      rw [← hnormal j hj, minkowskiPairing_linearOf, hnormal j hj, strandVector_unitNormal,
        strandVector_unitNormal]
      refine if_congr ?_ rfl rfl
      rw [hmem _ _ _ hc, hmem _ _ _ hσc, σ.injective.eq_iff, σ.injective.eq_iff]
    simp only [hd, minkowskiPairing, Pi.sub_apply] at h1 ⊢
    linarith
  have hdi : minkowskiPairing d (T'.dualVertex (σ i)) = 0 := by
    have h1 : minkowskiPairing (linearOf A V) (linearOf A (T.dualVertex i)) = 0 := by
      rw [minkowskiPairing_linearOf, hv]
    rw [hdual] at h1
    simp only [hd, minkowskiPairing, Pi.sub_apply, Pi.neg_apply] at h1 hw ⊢
    linarith
  refine sub_eq_zero.1 (show d = 0 from ?_)
  have hexp := T'.sum_pairing_smul_dualVertex d
  rw [Finset.sum_eq_single (σ i) (fun s _ hs' => by rw [hdj s hs', zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)] at hexp
  rw [← hexp, minkowskiPairing_smul_left] at hdi
  have h0 : minkowskiPairing d (T'.unitNormal (σ i)) = 0 :=
    (mul_eq_zero.1 hdi).resolve_right (T'.minkowskiPairing_dualVertex_self_neg _).ne
  rw [← hexp, h0, zero_smul]

/-- With all parameters zero the cusps are the whole link, so no point of a piece lies on two
faces. -/
theorem eq_of_faceCoord_eq_zero {X : Hyperbolic.UpperHalfSpace} (hX : X ∈ (Y.tet v).body)
    {i j : Fin 4} (hi : (Y.tet v).faceCoord X i = 0) (hj : (Y.tet v).faceCoord X j = 0) :
    i = j := by
  by_contra hij
  have h := (Y.mem_body_iff v X).1 hX
  have hq := (Y.tet v).faceCoord_quadratic X
  simp only [dotProduct, mulVec_vertexGram_zero, Fin.sum_univ_four] at hq h
  fin_cases i <;> fin_cases j <;> first
    | exact hij rfl
    | (simp at hi hj
       rw [hi, hj] at hq h
       have := h 0; have := h 1; have := h 2; have := h 3
       simp at *
       nlinarith)

/-- A point of every piece is in the image of its chart. -/
theorem exists_chart_eq_of_mem {X : Hyperbolic.UpperHalfSpace} (hX : X ∈ (Y.tet v).body) :
    ∃ q, Y.chart v q = X :=
  exists_chart_eq hX fun _ _ hi hj => Y.eq_of_faceCoord_eq_zero v hX hi hj

/-- **The complete structure of the model places the pieces by isometries** and has finite
volume. -/
theorem exists_piecePlacement :
    ∃ (S : CompleteStructure Y.Space)
      (K : Fin g × Bool → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      S.volume < ⊤ ∧ ∀ p (X : Y.Piece p), S.proj (K p X.1) = Y.toSpace (Y.glue p X) := by
  have hK : Hyperbolic.deformedLinkVolume.cusps D.link 0 = D.link := by
    ext x
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, rfl⟩⟩
  let h₀ : D.Complement ≃ₜ D.Punctured 0 := Homeomorph.setCongr (congrArg (·ᶜ) hK.symm)
  have hsm : ∀ y : Y.Space, Hyperbolic.ConeModel.HasSmoothChart Y.Space y := fun y => by
    refine Y.isConeManifold_space.1 y fun hy => ?_
    rw [Y.singularSet_toSpace] at hy
    exact (Y.toSpace.symm y).2 ⟨hy, rfl⟩
  have : ConnectedSpace Y.Space :=
    (h₀.trans Y.toSpace).surjective.connectedSpace (h₀.trans Y.toSpace).continuous
  obtain ⟨S, hS⟩ := Hyperbolic.KillingHopf.exists_completeStructure_of_hasSmoothChart Y.Space hsm
  set π : Hyperbolic.UpperHalfSpace → D.Complement :=
    fun e => h₀.symm (Y.toSpace.symm (S.proj e)) with hπdef
  have hπ : IsCoveringMap π :=
    S.proj_isQuotientCoveringMap.isCoveringMap.homeomorph_comp (Y.toSpace.symm.trans h₀.symm)
  have hback : ∀ e, Y.toSpace (toPunctured (π e)) = S.proj e := fun e => by
    rw [show (toPunctured (π e) : D.Punctured 0) = Y.toSpace.symm (S.proj e) from Subtype.ext rfl,
      Homeomorph.apply_symm_apply]
  have hdev : ∀ e : Hyperbolic.UpperHalfSpace, ∃ U ∈ 𝓝 e, ∀ q ∈ U, ∀ q' ∈ U,
      dist (id q) (id q') = Y.metric.dist (toPunctured (π q)) (toPunctured (π q')) := fun e => by
    obtain ⟨r, hr, hiso, -⟩ := hS e
    refine ⟨Metric.ball e r, Metric.ball_mem_nhds e hr, fun q hq q' hq' => ?_⟩
    rw [id, id, ← hiso q hq q' hq', ← hback, ← hback]
    rfl
  have hlift : ∀ p : Fin g × Bool,
      ∃ h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
        ∀ X : Y.Piece p, S.proj (h X.1) = Y.toSpace (Y.glue p X) := fun p => by
    obtain ⟨e, he⟩ := S.proj_surj (Y.toSpace (toPunctured (D.pieceMap p.1 p.2 (hexCentre 0))))
    have he' : π e = D.pieceMap p.1 p.2 (hexCentre 0) := by
      simp only [hπdef, he, Homeomorph.symm_apply_apply]
      exact Subtype.ext rfl
    obtain ⟨L, hv, hb, -⟩ := PieceLift.exists_lift hπ p.1 p.2 (hexCentre 0) he'
    obtain ⟨h, hh⟩ := exists_develop hπ hdev L
    refine ⟨h, fun X => ?_⟩
    obtain ⟨q, hq⟩ := Y.exists_chart_eq_of_mem p.1 X.2
    obtain rfl : X = ⟨Y.chart p.1 q, chart_mem⟩ := Subtype.ext hq.symm
    rw [glue_chart, show (h (Y.chart p.1 q)) = L.toMap q by rw [← hv]; exact (hh q).symm, ← hback,
      L.proj, hv, hb]
  choose K hK' using hlift
  refine ⟨S, K, ?_, hK'⟩
  set F := ⋃ p : Fin g × Bool, K p '' (Y.tet p.1).body
  have hF : MeasurableSet F := MeasurableSet.iUnion fun p =>
    ((K p).toHomeomorph.isClosedMap _ (Y.tet p.1).isClosed_body).measurableSet
  refine (S.volume_le_of_forall_exists_mem hF fun e => ?_).trans_lt ?_
  · obtain ⟨p, X, hX⟩ := Y.exists_glue_eq (Y.toSpace.symm (S.proj e))
    have h : S.proj (K p X.1) = S.proj e := by rw [hK', hX, Homeomorph.apply_symm_apply]
    obtain ⟨γ, hγ, hγe⟩ := S.proj_eq_iff_exists_mem.1 h.symm
    exact ⟨γ, hγ, mem_iUnion.2 ⟨p, X.1, X.2, hγe.symm⟩⟩
  · refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun p _ => ?_)
    have himage : K p '' (Y.tet p.1).body = ⇑(K p)⁻¹ ⁻¹' (Y.tet p.1).body :=
      Equiv.image_eq_preimage_symm (K p).toEquiv _
    rw [himage, (measurePreserving_isometryEquiv (K p)⁻¹).measure_preimage
      (Y.tet p.1).isClosed_body.measurableSet.nullMeasurableSet, (Y.volume_interior p.1).2]
    exact (Y.tet p.1).hyperbolicMeasure_toSet_lt_top

end FundamentalShadowLink.BlockModel
