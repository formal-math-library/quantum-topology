/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Outgoing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Reading

/-!
# The state sum of a region after an exchange of triangles

The state sum with the new triangles is one with the old ones.  The weight is a sum over the labels
and states of the flat tetrahedron that are on no old triangle.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Fold.exists_sum_eq`: the two state sums.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
  AlgebraicTopology StateSum
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Classical

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A sum over assignments without the factors of the points that are kept. -/
theorem inv_mul_assignSum_prod {W J k : Type*} [Field k] [i₀ : DecidableEq W] {E K : Finset W}
    (hK : K ⊆ E) {d : J → k} {κ : W → J} (hd : ∀ x ∈ K, d (κ x) ≠ 0) (col : W → Finset J)
    (F : (W → J) → k) :
    (∏ x ∈ K, d (κ x))⁻¹ * assignSum col (E \ K) κ (fun χ => (∏ x ∈ E, d (χ x)) * F χ) =
      assignSum col (E \ K) κ fun χ => (∏ x ∈ E \ K, d (χ x)) * F χ := by
  rw [mul_assignSum]
  refine assignSum_congr fun χ _ h => ?_
  have h₁ := Finset.prod_ne_zero_iff.2 hd
  have h₂ : ∏ x ∈ K, d (χ x) = ∏ x ∈ K, d (κ x) := Finset.prod_congr rfl fun x hx => by
    rw [h x fun h' => (Finset.mem_sdiff.1 h').2 hx]
  rw [← Finset.prod_sdiff hK, h₂]
  field_simp

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ}

namespace Region.Fold

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}
  {φ : FundamentalGroup.Concat X x ≃* G} {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}
  (h : P.Fold f)

/-- The corners of the old triangles. -/
def oldVertices : Finset (stdSimplex ℝ (Fin 4)) :=
  Finset.univ.image fun p : {i // h.slant.coord i < 0} × Fin 3 =>
    tetraSide p.1 (stdSimplex.vertex p.2)

variable {h}

/-- **The factor of a colouring of the old triangles.** -/
theorem norm_eq [Nonempty R.Label] {g : {i // h.slant.coord i < 0} → Fin 3 → G}
    (l : Colouring (fun m => P.face (h.index m)) g R) {χ : P.around.W → R.Label}
    (hχ : ∀ m n, χ (P.face (h.index m) (sideMiddlePoint n)) = l.label m n) :
    l.norm = PivotalCategoryB.categoryDim k (R.S 1) ^ h.oldVertices.card *
      (∏ y ∈ h.oldEdges, R.weight (χ (h.flat y)))⁻¹ := by
  have hi : ∀ (i j : {i // h.slant.coord i < 0}) q r, h.flat (tetraSide i q) =
      h.flat (tetraSide j r) → tetraSide i q = tetraSide j r := fun i j q r e =>
    h.eq_of_flat_eq e (by rw [← h.length_tetraSide, ← h.length_tetraSide, h.length_congr e])
  refine congrArg₂ (fun n z => PivotalCategoryB.categoryDim k (R.S 1) ^ n * z⁻¹) ?_ ?_
  · rw [← Finset.card_image_of_injOn (s := h.oldVertices) (f := h.flat), oldVertices,
      Finset.image_image]
    · exact congrArg (fun g => (Finset.univ.image g).card)
        (funext fun p => h.face_index_apply p.1 _)
    · intro y hy z hz e
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hz
      exact hi _ _ _ _ e
  · refine prod_image_congr (fun p q => ?_) fun p => ?_
    · show P.face _ _ = P.face _ _ ↔ _
      rw [h.face_index_apply, h.face_index_apply]
      exact ⟨hi _ _ _ _, congrArg h.flat⟩
    · have hfac : (uncurry l.label).FactorsThrough
          (Colouring.side fun m => P.face (h.index m)) := fun p q e => l.label_eq _ _ _ _ e
      rw [hfac.extend_apply]
      exact congrArg R.weight ((hχ p.1 p.2).symm.trans (congrArg χ (h.face_index_apply _ _)))

/-- **The state sum after an exchange** is one with the old triangles.  The weight is a sum over the
labels and states of the tetrahedron that are on no old triangle. -/
theorem exists_sum_eq [Nonempty R.Label] (h : P.Fold f) (hP : P.IsRegular)
    (hP' : (P.withTriangles f).IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (S : P.System φ)
    {e : Fin S.system.card × Fin 4} (he : S.system.mate e = none) {i : {i // h.slant.coord i < 0}}
    (hei : ∀ q, S.place (faceMapping S.system e q) = P.face (h.index i) q) {pos : Bool}
    (hs : S.system.outgoing e = !(pos == DualModel.isUpper i.1)) :
    ∃ (D : P.Model) (d : stdSimplex ℝ (Fin 4) → G), (∀ {j m i l g}, 0 < h.slant.coord i →
        f j = h.flat.comp (tetraSide i) → (P.withTriangles f).IsSideDegree φ j l g →
          m = tetraSide i (sideMiddlePoint l) → d m = g) ∧
      ∀ {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}, (P.withTriangles f).IsWeight R Ψ →
        (P.withTriangles f).sum φ R Ψ = P.sum φ R fun χ s =>
          PivotalCategoryB.categoryDim k (R.S 1) ^ h.oldVertices.card *
            (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ 4 *
          assignSum (fun p => R.labelsOfDegree (d p)) ((h.cell D pos).edgeCentres \ h.oldEdges)
            (χ ∘ h.flat) fun μ =>
              (∏ p ∈ (h.cell D pos).edgeCentres \ h.oldEdges, R.weight (μ p)) *
                assignSum (stateSet (h.cell D pos) (fun a b e => Finset.range (R.rank a b e)) μ)
                  ((h.cell D pos).faceCentres \ h.oldFaces) (s ∘ h.flat) fun r =>
                    tetraWeight R pos μ r *
                      Ψ (extend (h.place D) μ χ) (extend (h.place D) r s) := by
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨T, hT⟩ := hP'.exists_system φ
  obtain ⟨F⟩ := h.nonempty_filling hP
  choose δ hδ using hP.exists_isSideDegree φ
  have hcyc : ∀ y, h.place D y ∉ (h.block D).rim →
      Manifold.IsLocalCycleAt P.around.orientation.toOrientation
        (singularChainPush 3 (h.place D) (h.cell D pos).chain) (h.place D y) := fun y hy =>
    h.isLocalCycleAt D S hP he hei hs hy
  refine ⟨D, colourDeg (T.degree.comap (h.lift D T)) (h.cell D pos), fun hi hj hg e =>
    e ▸ colourDeg_new hP'.isProper hg hi hj, fun {Ψ} hΨ => ?_⟩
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
  rw [norm_eq o ho₁, h.card_vertexPoints_cell, mul_mul_mul_comm]
  refine congrArg (_ * ·) ((inv_mul_assignSum_prod (h.oldEdges_subset D)
    (fun y _ => FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ _) _ _).trans
      (assignSum_congr fun μ _ _ => congrArg (_ * ·) (assignSum_congr fun r _ _ => ?_)))
  exact (mul_comm _ _).trans (congrArg (· * _) (Fin.prod_univ_one _))

/-- The values of the tetrahedron on a new triangle. -/
theorem extend_new (h : P.Fold f) (D : P.Model) {A : Type*} (μ : stdSimplex ℝ (Fin 4) → A)
    (χ : P.around.W → A) {l : ι} {i : Fin 4} (hi : 0 < h.slant.coord i)
    (hl : f l = h.flat.comp (tetraSide i)) (q : stdSimplex ℝ (Fin 3)) :
    extend (h.place D) μ χ (f l q) = μ (tetraSide i q) := by
  rw [hl, ← (h.injective_place D).extend_apply μ χ, h.place_new D hi]
  rfl

/-- The values of the tetrahedron do not change those on the other triangles. -/
theorem extend_old (h : P.Fold f) (D : P.Model) {A : Type*} {μ : stdSimplex ℝ (Fin 4) → A}
    {χ : P.around.W → A} (hμ : ∀ y, h.slant.length y = 0 → μ y = χ (h.flat y)) {l : ι} {j : P.Index}
    (hj : j ∉ range h.index) (hl : f l = P.face j) (q : stdSimplex ℝ (Fin 3)) :
    extend (h.place D) μ χ (f l q) = χ (P.face j q) := by
  rw [hl]
  by_cases hw : ∃ y, h.place D y = P.face j q
  · obtain ⟨y, hy⟩ := hw
    have hy' : P.face j q = h.flat y := by
      rw [← hy, h.place_eq_flat D (Slant.height_eq_zero_iff.2 ((h.place_mem_iff D).1
        (hy ▸ mem_iUnion.2 ⟨j, mem_range_self q⟩)))]
    rw [← hy, (h.injective_place D).extend_apply, hy, hy']
    exact hμ y (by_contra fun hn => h.face_ne_flat hj hn q hy')
  · exact extend_apply' _ _ _ hw

end Region.Fold

end FurtherTheorems.GraphHQFT

end
