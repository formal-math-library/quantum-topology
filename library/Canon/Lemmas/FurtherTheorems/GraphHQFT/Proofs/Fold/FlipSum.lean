/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.SweepShapes
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Flip

/-!
# The state sum after a flip

The state sum of a region with two triangles at a diagonal of a quadrilateral in place of those at
the other diagonal is one with the old triangles.  The weight there is a sum over the labels of the
new diagonal and the states of the new triangles.

## Main definitions

* `FurtherTheorems.GraphHQFT.tetraWeight`: the weight of a tetrahedron.
* `FurtherTheorems.GraphHQFT.Region.Fold.flipWeight`: the weight before the flip.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Fold.IsFlip.sum_eq`: the two state sums.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
  AlgebraicTopology StateSum
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Classical

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

theorem update_congr_apply {α β : Type*} {u v : α → β} (p : α) (j : β) {z : α} (h : u z = v z) :
    update u p j z = update v p j z := by
  rw [update_apply, update_apply, h]

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- **The weight of a tetrahedron** for labels and states at its points. -/
def tetraWeight (pos : Bool) (μ : stdSimplex ℝ (Fin 4) → R.Label) (r : stdSimplex ℝ (Fin 4) → ℕ) :
    k :=
  (if pos then R.gp else R.gn) (μ (edgeMiddle 0 1)) (μ (edgeMiddle 0 2)) (μ (edgeMiddle 1 2))
    (μ (edgeMiddle 2 3)) (μ (edgeMiddle 1 3)) (μ (edgeMiddle 0 3)) (r (faceMiddle 0))
    (r (faceMiddle 1)) (r (faceMiddle 2)) (r (faceMiddle 3))

/-- The number of states of a side of a tetrahedron. -/
def sideRank (μ : stdSimplex ℝ (Fin 4) → R.Label) (i : Fin 4) : ℕ :=
  R.rank (μ (tetraSide i (sideMiddlePoint 0))) (μ (tetraSide i (sideMiddlePoint 1)))
    (μ (tetraSide i (sideMiddlePoint 2)))

namespace Region.Fold

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}
  {φ : FundamentalGroup.Concat X x ≃* G} {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}
  (h : P.Fold f) (D : P.Model)

variable {R} in
/-- **The weight before a flip**: a sum over the labels of the new diagonal, from `a` to `b`, and
the states of the new triangles, opposite `c` and `d`. -/
def flipWeight (a b c d : Fin 4) (pos : Bool) (g : G)
    (Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k) (χ : P.around.W → R.Label)
    (s : P.around.W → ℕ) : k :=
  ∑ j ∈ R.labelsOfDegree g, R.weight j *
    ∑ n ∈ Finset.range (sideRank R (update (χ ∘ h.flat) (edgeMiddle a b) j) c),
      ∑ n' ∈ Finset.range (sideRank R (update (χ ∘ h.flat) (edgeMiddle a b) j) d),
        tetraWeight R pos (update (χ ∘ h.flat) (edgeMiddle a b) j)
            (update (update (s ∘ h.flat) (faceMiddle c) n) (faceMiddle d) n') *
          Ψ (update χ (h.flat (edgeMiddle a b)) j)
            (update (update s (h.flat (faceMiddle c)) n) (h.flat (faceMiddle d)) n')

theorem stateSet_cell {I₀ : Type*} {J : Type*} (st : J → J → J → Finset I₀) {pos : Bool}
    (μ : stdSimplex ℝ (Fin 4) → J) (i : Fin 4) :
    stateSet (h.cell D pos) st μ (faceMiddle i) = st (μ (tetraSide i (sideMiddlePoint 0)))
      (μ (tetraSide i (sideMiddlePoint 1))) (μ (tetraSide i (sideMiddlePoint 2))) := by
  have e : ∀ m, (h.cell D pos).edgeCentre (0 : Fin 1) (i.succAbove (m.succAbove 0))
      (i.succAbove (m.succAbove 1)) = tetraSide i (sideMiddlePoint m) :=
    edgeCentre_succAbove (h.cell D pos) ((0 : Fin 1), i)
  rw [← e, ← e, ← e]
  exact stateSet_faceCentre (h.cell D pos) st μ (0 : Fin 1) i

/-- Points of height zero stay where they are. -/
theorem place_eq_flat {y : stdSimplex ℝ (Fin 4)} (hy : h.slant.height y = 0) :
    h.place D y = h.flat y := by
  rw [place_apply, hy, zero_div, D.place_collar_zero]
  rfl

theorem extend_update {A : Type*} {y : stdSimplex ℝ (Fin 4)} (hy : h.slant.height y = 0)
    (μ : stdSimplex ℝ (Fin 4) → A) (χ : P.around.W → A) (j : A) :
    extend (h.place D) (update μ y j) χ = update (extend (h.place D) μ χ) (h.flat y) j := by
  rw [← h.place_eq_flat D hy]
  have hi := h.injective_place D
  funext w
  by_cases hw : ∃ z, h.place D z = w
  · obtain ⟨z, rfl⟩ := hw
    rw [hi.extend_apply]
    by_cases hz : z = y
    · rw [hz, update_self, update_self]
    · rw [update_of_ne hz, update_of_ne (hi.ne hz), hi.extend_apply]
  · rw [extend_apply' _ _ _ hw, update_of_ne fun e => hw ⟨y, e.symm⟩, extend_apply' _ _ _ hw]

theorem extend_flat {A : Type*} (χ : P.around.W → A) {w : P.around.W} (hw : w ∈ P.rim) :
    extend (h.place D) (χ ∘ h.flat) χ w = χ w := by
  by_cases hw' : ∃ z, h.place D z = w
  · obtain ⟨z, rfl⟩ := hw'
    rw [(h.injective_place D).extend_apply, comp_apply,
      h.place_eq_flat D (Slant.height_eq_zero_iff.2 ((h.place_mem_iff D).1 hw))]
  · exact extend_apply' _ _ _ hw'

include h in
theorem face_mem_rim (j : ι) (q : stdSimplex ℝ (Fin 3)) : f j q ∈ P.rim := by
  rcases h.face_cases j with ⟨i, -, hj⟩ | ⟨i, -, hj⟩
  · rw [hj]
    exact mem_iUnion.2 ⟨i, mem_range_self q⟩
  · rw [hj]
    exact h.flat_mem _

variable {h R} {a b c d : Fin 4}

/-- The sum of the tetrahedron with frozen old triangles. -/
theorem IsFlip.mul_assignSum_eq (hf : h.IsFlip a b c d) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {pos : Bool}
    {ρ : PathDegree (stdSimplex ℝ (Fin 4)) G} {g : G}
    (hg : colourDeg ρ (h.cell D pos) (edgeMiddle a b) = g)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : (P.withTriangles f).IsWeight R Ψ)
    (χ : P.around.W → R.Label) (s : P.around.W → ℕ) :
    PivotalCategoryB.categoryDim k (R.S 1) ^ 4 *
        (∏ y ∈ h.oldEdges, R.weight (χ (h.flat y)))⁻¹ *
      ((PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ (h.cell D pos).vertexPoints.card *
        assignSum (fun p => R.labelsOfDegree (colourDeg ρ (h.cell D pos) p))
          ((h.cell D pos).edgeCentres \ h.oldEdges) (χ ∘ h.flat) fun μ =>
            (∏ p ∈ (h.cell D pos).edgeCentres, R.weight (μ p)) *
              assignSum (stateSet (h.cell D pos) (fun a b e => Finset.range (R.rank a b e)) μ)
                ((h.cell D pos).faceCentres \ h.oldFaces) (s ∘ h.flat) fun r =>
                  Ψ (extend (h.place D) μ χ) (extend (h.place D) r s) *
                    ∏ t, cellWeight (h.cell D pos) R.gp R.gn t μ r) =
      h.flipWeight a b c d pos g Ψ χ s := by
  have hcd : faceMiddle c ≠ faceMiddle d := fun e => hf.lt'.ne
    ((faceMiddle_eq_zero_iff d c).1 (e ▸ (faceMiddle_eq_zero_iff c c).2 rfl))
  refine (mul_assignSum_pair _ (h.card_vertexPoints_cell D) hc (h.oldEdges_subset D)
    (fun y hy => FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ _)
    (hf.edgeCentres_sdiff D) (hf.faceCentres_sdiff D) hcd _).trans ?_
  rw [hg]
  refine Finset.sum_congr rfl fun j _ => congrArg (R.weight j * ·) ?_
  rw [stateSet_cell, stateSet_cell]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
  rw [mul_comm]
  have hO : ∀ i, i = c ∨ i = d → h.slant.height (faceMiddle i) = 0 := fun i hi =>
    Slant.height_eq_zero_iff.2 ⟨i, (hf.pos_iff i).2 hi, (faceMiddle_eq_zero_iff i i).2 rfl⟩
  have hca : ∀ i, i = a ∨ i = b → c ≠ i := fun i hi e =>
    ((hf.neg_iff i).2 hi).not_gt ((hf.pos_iff i).2 (.inl e.symm))
  have hm : h.slant.height (edgeMiddle a b) = 0 := Slant.height_eq_zero_iff.2 ⟨c,
    (hf.pos_iff c).2 (.inl rfl), (edgeMiddle_apply_eq_zero_iff hf.lt).2
      ⟨hca a (.inl rfl), hca b (.inr rfl)⟩⟩
  refine congrArg₂ (· * ·) (Fin.prod_univ_one _) (hΨ (fun l m => ?_) fun l => ?_)
  · rw [h.extend_update D hm]
    exact update_congr_apply _ _ (h.extend_flat D χ (h.face_mem_rim l _))
  · rw [h.extend_update D (hO d (.inr rfl)), h.extend_update D (hO c (.inl rfl))]
    exact update_congr_apply _ _ (update_congr_apply _ _ (h.extend_flat D s (h.face_mem_rim l _)))

/-- **The state sum after a flip** is one with the old triangles. -/
theorem IsFlip.sum_eq [Nonempty R.Label] (hf : h.IsFlip a b c d) (hP : P.IsRegular)
    (hP' : (P.withTriangles f).IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (S : P.System φ)
    {e : Fin S.system.card × Fin 4} (he : S.system.mate e = none) {i : {i // h.slant.coord i < 0}}
    (hei : ∀ q, S.place (faceMapping S.system e q) = P.face (h.index i) q) {pos : Bool}
    (hs : S.system.outgoing e = !(pos == DualModel.isUpper i.1)) {l : ι} {m : Fin 3}
    (hl : f l = h.flat.comp (tetraSide c)) (hm : c.succAbove m = d) {g : G}
    (hg : (P.withTriangles f).IsSideDegree φ l m g)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : (P.withTriangles f).IsWeight R Ψ) :
    (P.withTriangles f).sum φ R Ψ = P.sum φ R (h.flipWeight a b c d pos g Ψ) := by
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨T, hT⟩ := hP'.exists_system φ
  obtain ⟨F⟩ := h.nonempty_filling hP
  choose δ hδ using hP.exists_isSideDegree φ
  have hcyc : ∀ y, h.place D y ∉ (h.block D).rim →
      Manifold.IsLocalCycleAt P.around.orientation.toOrientation
        (singularChainPush 3 (h.place D) (h.cell D pos).chain) (h.place D y) := fun y hy =>
    h.isLocalCycleAt D S hP he hei hs hy
  refine h.sum_eq D hP hP' hγ hc T hT hcyc hδ hΨ fun χ s hχ hs' o ho₁ ho₂ => ?_
  set ρ := T.degree.comap (h.lift D T)
  set κ := χ ∘ h.flat with hκ
  set τ := s ∘ h.flat with hτ
  have hκo : ∀ (i : {i // h.slant.coord i < 0}) n,
      κ (tetraSide i (sideMiddlePoint n)) = χ (P.face (h.index i) (sideMiddlePoint n)) :=
    fun i n => congrArg χ (h.face_index_apply i _).symm
  have hτo : ∀ i : {i // h.slant.coord i < 0},
      τ (faceMiddle i) = s (P.face (h.index i) stdSimplex.barycenter) :=
    fun i => congrArg s (h.face_index_apply i _).symm
  have hmem : ∀ {i : Fin 4}, i ≠ c → i ≠ d → i = a ∨ i = b := fun {i} h₁ h₂ =>
    (hf.neg_iff i).1 ((h.slant.coord_ne i).lt_or_gt.resolve_right fun hi =>
      ((hf.pos_iff i).1 hi).elim h₁ h₂)
  have hmid : tetraSide c (sideMiddlePoint m) = edgeMiddle a b := by
    have hlt := Fin.strictMono_succAbove c (Fin.strictMono_succAbove m
      (by decide : (0 : Fin 2) < 1))
    have h₀ := hmem (Fin.succAbove_ne c (m.succAbove 0))
      (hm ▸ (Fin.succAbove_right_injective (p := c)).ne (Fin.succAbove_ne m 0))
    have h₁ := hmem (Fin.succAbove_ne c (m.succAbove 1))
      (hm ▸ (Fin.succAbove_right_injective (p := c)).ne (Fin.succAbove_ne m 1))
    have hab := hf.lt
    have e : c.succAbove (m.succAbove 0) = a ∧ c.succAbove (m.succAbove 1) = b := by omega
    rw [← edgeMiddle_succAbove, ← e.1, ← e.2]
    exact map_edgeMiddle c.succAbove _ _
  have hcol : colourDeg ρ (h.cell D pos) (edgeMiddle a b) = g :=
    hmid ▸ colourDeg_new hP'.isProper hg ((hf.pos_iff c).2 (.inl rfl)) hl
  have key := systemSumWith_ite R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1))
    (h.cell D pos) (ρ := ρ)
    (h.oldEdges_subset D) (h.oldFaces_subset D) (κ := κ) (τ := τ)
    (Φ := fun μ r => Ψ (extend (h.place D) μ χ) (extend (h.place D) r s)) (fun y hy => by
      obtain ⟨⟨i, n⟩, -, rfl⟩ := Finset.mem_image.1 hy
      rw [colourDeg_old hP hT (hδ (h.index i) n), hκo]
      exact hχ _ n) (fun μ hμ y hy => by
      obtain ⟨i, hi, rfl⟩ := h.mem_oldFaces.1 hy
      have hμ' : ∀ n, μ (tetraSide i (sideMiddlePoint n)) =
          χ (P.face (h.index ⟨i, hi⟩) (sideMiddlePoint n)) := fun n =>
        (hμ _ (Finset.mem_image.2 ⟨(⟨i, hi⟩, n), Finset.mem_univ _, rfl⟩)).trans (hκo ⟨i, hi⟩ n)
      rw [stateSet_cell, hμ', hμ', hμ', Finset.mem_range, hτo ⟨i, hi⟩]
      exact hs' _) (fun μ μ' r r' hμ hr => by
      have hp := fun μ : stdSimplex ℝ (Fin 4) → R.Label =>
        h.patch_extend D μ (fun _ => Classical.arbitrary R.Label) χ
      have hp' := fun r : stdSimplex ℝ (Fin 4) → ℕ => h.patch_extend D r (fun _ => 0) s
      exact (congrArg₂ Ψ (hp μ) (hp' r)).symm.trans
        (((h.system D T hT pos hcyc).weight_congr (h.isProper_block D)
          (F.isWeight_patch_right D S hP.isProper hΨ χ s) hμ hr _ _).trans
            (congrArg₂ Ψ (hp μ') (hp' r'))))
  have hif : ∀ (μ : stdSimplex ℝ (Fin 4) → R.Label) (r : stdSimplex ℝ (Fin 4) → ℕ),
      ((∀ (i : {i // h.slant.coord i < 0}) n, μ (tetraSide i (sideMiddlePoint n)) = o.label i n) ∧
        ∀ i : {i // h.slant.coord i < 0}, r (tetraSide i stdSimplex.barycenter) = o.state i) ↔
      (∀ y ∈ h.oldEdges, μ y = κ y) ∧ ∀ y ∈ h.oldFaces, r y = τ y := fun μ r => by
    refine and_congr ⟨fun H y hy => ?_, fun H i n => ?_⟩ ⟨fun H y hy => ?_, fun H i => ?_⟩
    · obtain ⟨⟨i, n⟩, -, rfl⟩ := Finset.mem_image.1 hy
      exact (H i n).trans ((ho₁ i n).symm.trans (hκo i n).symm)
    · exact (H _ (Finset.mem_image.2 ⟨(i, n), Finset.mem_univ _, rfl⟩)).trans
        ((hκo i n).trans (ho₁ i n))
    · obtain ⟨i, hi, rfl⟩ := h.mem_oldFaces.1 hy
      exact (H ⟨i, hi⟩).trans ((ho₂ ⟨i, hi⟩).symm.trans (hτo ⟨i, hi⟩).symm)
    · exact (H _ (h.mem_oldFaces.2 ⟨i, i.2, rfl⟩)).trans ((hτo i).trans (ho₂ i))
  refine (congrArg (o.norm * ·) ((congrArg (systemSumWith ρ (h.cell D pos) _ _ _ _ _ _)
    (funext₂ fun μ r => congrArg (· * Ψ (extend (h.place D) μ χ) (extend (h.place D) r s))
      ?_)).trans key)).trans ?_
  · by_cases H : (∀ y ∈ h.oldEdges, μ y = κ y) ∧ ∀ y ∈ h.oldFaces, r y = τ y
    · rw [if_pos H, if_pos ((hif μ r).2 H)]
    · rw [if_neg H, if_neg fun H' => H ((hif μ r).1 H')]
  rw [hf.norm_eq o ho₁]
  exact hf.mul_assignSum_eq D hγ hc hcol hΨ χ s

end Region.Fold

end FurtherTheorems.GraphHQFT

end
