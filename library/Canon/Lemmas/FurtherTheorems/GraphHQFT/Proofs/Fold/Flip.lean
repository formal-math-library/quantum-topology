/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Frozen
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Sum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Degrees

/-!
# The flip of a diagonal of a region

Two triangles of a region make a quadrilateral with one of its diagonals.  The state sum with the
triangles at the other diagonal is one with the old triangles, where the weight is a sum over the
labels of the new diagonal and the states of the new triangles.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Fold.IsFlip`: two triangles are exchanged for two others.
* `FurtherTheorems.GraphHQFT.tetraWeight`: the weight of a tetrahedron.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Fold.sum_flip`: the two state sums.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
  AlgebraicTopology StateSum
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Classical

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The points on a side of a tetrahedron with the middle of an edge. -/
theorem edgeMiddle_apply_eq_zero_iff {x y i : Fin 4} (hxy : x < y) :
    edgeMiddle x y i = 0 ↔ i ≠ x ∧ i ≠ y := by
  rw [edgeMiddle_apply hxy.ne]
  split_ifs with h
  · simpa [or_iff_not_imp_left] using h
  · simpa using h

theorem tetraSide_vertex (i : Fin 4) (l : Fin 3) :
    tetraSide i (stdSimplex.vertex l) = stdSimplex.vertex (i.succAbove l) :=
  stdSimplex.map_vertex _ _

namespace Region.Fold

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}
  (h : P.Fold f) (D : P.Model)

/-- **Two triangles for two**: the old triangles are opposite the corners `a` and `b`, the new ones
opposite `c` and `d`. -/
structure IsFlip (a b c d : Fin 4) : Prop where
  lt : a < b
  lt' : c < d
  neg_iff : ∀ i, h.slant.coord i < 0 ↔ i = a ∨ i = b
  pos_iff : ∀ i, 0 < h.slant.coord i ↔ i = c ∨ i = d

/-- The middles of the edges on old triangles. -/
def oldEdges : Finset (stdSimplex ℝ (Fin 4)) :=
  Finset.univ.image fun p : {i // h.slant.coord i < 0} × Fin 3 =>
    tetraSide p.1 (sideMiddlePoint p.2)

/-- The middles of the old triangles. -/
def oldFaces : Finset (stdSimplex ℝ (Fin 4)) :=
  Finset.univ.image fun i : {i // h.slant.coord i < 0} => tetraSide i stdSimplex.barycenter

theorem mem_edgeCentres_cell {pos : Bool} {y : stdSimplex ℝ (Fin 4)} :
    y ∈ (h.cell D pos).edgeCentres ↔ ∃ u v, u < v ∧ edgeMiddle u v = y :=
  (h.cell D pos).mem_edgeCentres.trans
    ⟨fun ⟨_, u, v, huv, e⟩ => ⟨u, v, huv, e⟩, fun ⟨u, v, huv, e⟩ => ⟨(0 : Fin 1), u, v, huv, e⟩⟩

theorem mem_faceCentres_cell {pos : Bool} {y : stdSimplex ℝ (Fin 4)} :
    y ∈ (h.cell D pos).faceCentres ↔ ∃ i, faceMiddle i = y :=
  (h.cell D pos).mem_faceCentres.trans
    ⟨fun ⟨_, i, e⟩ => ⟨i, e⟩, fun ⟨i, e⟩ => ⟨(0 : Fin 1), i, e⟩⟩

theorem mem_vertexPoints_cell {pos : Bool} {y : stdSimplex ℝ (Fin 4)} :
    y ∈ (h.cell D pos).vertexPoints ↔ ∃ i, stdSimplex.vertex i = y :=
  (h.cell D pos).mem_vertexPoints.trans
    ⟨fun ⟨_, i, e⟩ => ⟨i, e⟩, fun ⟨i, e⟩ => ⟨(0 : Fin 1), i, e⟩⟩

theorem mem_oldEdges {y : stdSimplex ℝ (Fin 4)} : y ∈ h.oldEdges ↔
    (∃ u v, u < v ∧ edgeMiddle u v = y) ∧ ∃ i, h.slant.coord i < 0 ∧ y i = 0 := by
  simp only [oldEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, m⟩, rfl⟩
    refine ⟨⟨_, _, Fin.strictMono_succAbove i.1 (Fin.strictMono_succAbove m
      (by decide : (0 : Fin 2) < 1)), ?_⟩, i, i.2, tetraSide_apply_self _ _⟩
    rw [← map_edgeMiddle i.1.succAbove, edgeMiddle_succAbove]
    rfl
  · rintro ⟨⟨u, v, huv, rfl⟩, i, hi, h₀⟩
    obtain ⟨h₁, h₂⟩ := (edgeMiddle_apply_eq_zero_iff huv).1 h₀
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq h₁.symm
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq h₂.symm
    obtain ⟨m, hm⟩ := exists_sideMiddlePoint_eq ((Fin.strictMono_succAbove i).lt_iff_lt.1 huv)
    refine ⟨(⟨i, hi⟩, m), ?_⟩
    rw [hm]
    exact map_edgeMiddle i.succAbove u v

theorem mem_oldFaces {y : stdSimplex ℝ (Fin 4)} :
    y ∈ h.oldFaces ↔ ∃ i, h.slant.coord i < 0 ∧ faceMiddle i = y := by
  simp only [oldFaces, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop]
  rfl

theorem oldEdges_subset {pos : Bool} : h.oldEdges ⊆ (h.cell D pos).edgeCentres := fun _ hy =>
  (h.mem_edgeCentres_cell D).2 (h.mem_oldEdges.1 hy).1

theorem oldFaces_subset {pos : Bool} : h.oldFaces ⊆ (h.cell D pos).faceCentres := fun _ hy =>
  (h.mem_faceCentres_cell D).2 ((h.mem_oldFaces.1 hy).imp fun _ => And.right)

theorem card_vertexPoints_cell {pos : Bool} : (h.cell D pos).vertexPoints.card = 4 := by
  have e : (h.cell D pos).vertexPoints = Finset.univ.image (stdSimplex.vertex (S := ℝ)) := by
    ext y
    simp [h.mem_vertexPoints_cell]
  rw [e, Finset.card_image_of_injective _ stdSimplex.vertex_injective, Finset.card_fin]

section Degrees

variable {h D} {T : (P.withTriangles f).System φ} {pos : Bool} {l : Fin 3} {g : G}

/-- The degree of a side of the tetrahedron is that of the way along it. -/
theorem colourDeg_cell {i : Fin 4} {y z : T.Space} (p : Path y z) (hp : ∀ s, T.place (p s) =
    h.place D (tetraSide i (edgeCurve (l.succAbove 1) (l.succAbove 0) s))) :
    colourDeg (T.degree.comap (h.lift D T)) (h.cell D pos) (tetraSide i (sideMiddlePoint l)) =
      T.degree.deg p := by
  obtain ⟨u, v, r, hr, e⟩ := exists_colourDeg_eq_deg (T := h.cell D pos)
    (isGlued_oneCell (.refl _) (h.place_mem_rim_iff D) pos) (T.degree.comap (h.lift D T))
      ((0 : Fin 1), i) l
  refine e.trans (T.degree.deg_eq_of_apply_eq (r.map (h.lift D T).continuous) p fun s => ?_)
  exact T.isEmbedding.injective ((h.place_lift D T (r s)).trans
    ((congrArg (h.place D) (hr s)).trans (hp s).symm))

/-- **The sides of the new triangles** have their degrees in the region. -/
theorem colourDeg_new (hP' : (P.withTriangles f).IsProper) {j : ι}
    (hg : (P.withTriangles f).IsSideDegree φ j l g) {i : Fin 4} (hi : 0 < h.slant.coord i)
    (hj : f j = h.flat.comp (tetraSide i)) :
    colourDeg (T.degree.comap (h.lift D T)) (h.cell D pos) (tetraSide i (sideMiddlePoint l)) =
      g := by
  obtain ⟨u, v, r, hr, H⟩ := T.colourDeg_eq_deg hP' j l
  obtain ⟨z, hz⟩ := T.range_place.ge (hP'.face_mem j (sideMiddlePoint l))
  rw [← hg T z hz, H z hz]
  exact colourDeg_cell r fun s => (hr s).trans
    ((DFunLike.congr_fun hj _).trans (h.place_new D hi _).symm)

/-- **The sides of the old triangles** have their degrees before the push. -/
theorem colourDeg_old (hP : P.IsRegular) (hT : ∀ z, T.gauge z = 1)
    {i : {i // h.slant.coord i < 0}} (hg : P.IsSideDegree φ (h.index i) l g) :
    colourDeg (T.degree.comap (h.lift D T)) (h.cell D pos) (tetraSide i (sideMiddlePoint l)) =
      g := by
  obtain ⟨F⟩ := h.nonempty_filling hP
  let r := ((edgeCurve (l.succAbove 1) (l.succAbove 0)).map
    (tetraSide i.1).continuous).map (h.lift D T).continuous
  have hr : ∀ s, T.place (r s) =
      h.place D (tetraSide i (edgeCurve (l.succAbove 1) (l.succAbove 0) s)) := fun s =>
    h.place_lift D T _
  rw [colourDeg_cell r hr]
  exact (F.gluing D φ hP).left.deg_eq_of_isSideDegree hP hg T hT r fun s =>
    (hr s).trans (F.place_old D i _)

end Degrees

variable {h} {a b c d : Fin 4} (hf : h.IsFlip a b c d)

include hf

theorem IsFlip.edgeCentres_sdiff {pos : Bool} :
    (h.cell D pos).edgeCentres \ h.oldEdges = {edgeMiddle a b} := by
  ext y
  rw [Finset.mem_sdiff, Finset.mem_singleton, h.mem_edgeCentres_cell, h.mem_oldEdges]
  constructor
  · rintro ⟨⟨u, v, huv, rfl⟩, hn⟩
    have hn : ∀ i, i = a ∨ i = b → i = u ∨ i = v := fun i hi => by
      by_contra! hi'
      exact hn ⟨⟨u, v, huv, rfl⟩, i, (hf.neg_iff i).2 hi, (edgeMiddle_apply_eq_zero_iff huv).2 hi'⟩
    have ha := hn a (.inl rfl)
    have hb := hn b (.inr rfl)
    have hab := hf.lt
    have : u = a ∧ v = b := by omega
    rw [this.1, this.2]
  · rintro rfl
    refine ⟨⟨a, b, hf.lt, rfl⟩, fun ⟨_, i, hi, h₀⟩ => ?_⟩
    obtain ⟨h₁, h₂⟩ := (edgeMiddle_apply_eq_zero_iff hf.lt).1 h₀
    exact ((hf.neg_iff i).1 hi).elim h₁ h₂

theorem IsFlip.faceCentres_sdiff {pos : Bool} :
    (h.cell D pos).faceCentres \ h.oldFaces = {faceMiddle c, faceMiddle d} := by
  ext y
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, h.mem_faceCentres_cell]
  have key : ∀ i, faceMiddle i ∉ h.oldFaces ↔ i = c ∨ i = d := fun i => by
    rw [← hf.pos_iff i, h.mem_oldFaces]
    refine ⟨fun hn => (h.slant.coord_ne i).lt_or_gt.resolve_left fun hi => hn ⟨i, hi, rfl⟩, ?_⟩
    rintro hi ⟨j, hj, e⟩
    obtain rfl := (faceMiddle_eq_zero_iff i j).1 (e ▸ (faceMiddle_eq_zero_iff j j).2 rfl)
    exact hi.not_gt hj
  constructor
  · rintro ⟨⟨i, rfl⟩, hn⟩
    exact ((key i).1 hn).imp (congrArg _) (congrArg _)
  · rintro (rfl | rfl)
    · exact ⟨⟨_, rfl⟩, (key _).2 (.inl rfl)⟩
    · exact ⟨⟨_, rfl⟩, (key _).2 (.inr rfl)⟩

/-- The corners of the flat tetrahedron are different points. -/
theorem IsFlip.height_vertex (i : Fin 4) : h.slant.height (stdSimplex.vertex i) = 0 := by
  obtain ⟨j, hj, hji⟩ : ∃ j, (j = c ∨ j = d) ∧ j ≠ i := by
    by_cases hi : c = i
    · exact ⟨d, .inr rfl, hi ▸ hf.lt'.ne'⟩
    · exact ⟨c, .inl rfl, hi⟩
  exact Slant.height_eq_zero_iff.2 ⟨j, (hf.pos_iff j).2 hj, Pi.single_eq_of_ne hji _⟩

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [Nonempty R.Label]

/-- **The factor of a colouring of the old triangles.** -/
theorem IsFlip.norm_eq {g : {i // h.slant.coord i < 0} → Fin 3 → G}
    (l : Colouring (fun m => P.face (h.index m)) g R) {χ : P.around.W → R.Label}
    (hχ : ∀ m n, χ (P.face (h.index m) (sideMiddlePoint n)) = l.label m n) :
    l.norm = PivotalCategoryB.categoryDim k (R.S 1) ^ 4 *
      (∏ y ∈ h.oldEdges, R.weight (χ (h.flat y)))⁻¹ := by
  refine congrArg₂ (fun n z => PivotalCategoryB.categoryDim k (R.S 1) ^ n * z⁻¹) ?_ ?_
  · have e : (Finset.univ.image fun p : {i // h.slant.coord i < 0} × Fin 3 =>
        P.face (h.index p.1) (stdSimplex.vertex p.2)) =
          Finset.univ.image fun i : Fin 4 => h.flat (stdSimplex.vertex i) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨m, n⟩, rfl⟩
        exact ⟨m.1.succAbove n, by rw [h.face_index_apply, tetraSide_vertex]⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨j, hj, hji⟩ : ∃ j, (j = a ∨ j = b) ∧ i ≠ j := by
          by_cases hi : i = a
          · exact ⟨b, .inr rfl, hi ▸ hf.lt.ne⟩
          · exact ⟨a, .inl rfl, hi⟩
        obtain ⟨n, rfl⟩ := Fin.exists_succAbove_eq hji
        exact ⟨(⟨j, (hf.neg_iff j).2 hj⟩, n), by rw [h.face_index_apply, tetraSide_vertex]⟩
    rw [e, Finset.card_image_of_injective _ fun i j hij => stdSimplex.vertex_injective
      (h.eq_of_flat_eq hij (by rw [hf.height_vertex, hf.height_vertex])), Finset.card_fin]
  · refine prod_image_congr (fun p q => ?_) fun p => ?_
    · show P.face _ _ = P.face _ _ ↔ _
      rw [h.face_index_apply, h.face_index_apply]
      exact ⟨fun e => h.eq_of_flat_eq e (by
        rw [← h.length_tetraSide, ← h.length_tetraSide, h.length_congr e]), congrArg h.flat⟩
    · have hfac : (uncurry l.label).FactorsThrough
          (Colouring.side fun m => P.face (h.index m)) := fun p q e => l.label_eq _ _ _ _ e
      rw [hfac.extend_apply]
      exact congrArg R.weight ((hχ p.1 p.2).symm.trans (congrArg χ (h.face_index_apply _ _)))

end Region.Fold

end FurtherTheorems.GraphHQFT

end
