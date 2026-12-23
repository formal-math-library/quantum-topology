/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Attach.Collar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Sides

/-!
# A system with a colouring of some of its faces frozen

## Main results

* `FurtherTheorems.GraphHQFT.faceMapping_mem_edgeCentres_iff` and others: the middles of the edges and
  faces of a glued system on one of its faces.
* `FurtherTheorems.GraphHQFT.Colouring.collarKernel_eq`: the sum over the other labels and states.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
open FieldTheoryResults.Orbifold (faceMapping cellCentre map_cellCentre cellCentre_singleton)
open scoped Classical

universe w w' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Centres

variable {V : Type} [TopologicalSpace V] {B : Set V} {A : TetraSystem V B} (hA : A.IsGlued)
  {a : Fin A.card × Fin 4} {q : stdSimplex ℝ (Fin 3)}

include hA

/-- The centre of a cell on a face is the centre of a part of the face. -/
theorem exists_cellCentre_eq {t : Fin A.card} {K : Finset (Fin 4)} (hK : K.Nonempty)
    (h : faceMapping A a q = A.cell t (cellCentre K)) :
    ∃ S : Finset (Fin 3), S.card = K.card ∧ q = cellCentre S := by
  obtain ⟨L, hL, e⟩ := (exists_cellCentre_of_eqvGen (hA (a.1, stdSimplex.map a.2.succAbove q)
    (t, cellCentre K) h) hK.card_pos).2 ⟨K, rfl, rfl⟩
  obtain ⟨S, hS, rfl⟩ :=
    exists_of_map_succAbove_eq_cellCentre (Finset.card_pos.1 (hK.card_pos.trans_eq hL.symm)) e
  exact ⟨S, hS.trans hL, rfl⟩

/-- **The middles of edges on a face** are those of its sides. -/
theorem faceMapping_mem_edgeCentres_iff :
    faceMapping A a q ∈ A.edgeCentres ↔ ∃ m, q = sideMiddlePoint m := by
  constructor
  · intro h
    obtain ⟨t, u, v, huv, e⟩ := A.mem_edgeCentres.1 h
    rw [edgeCentre, edgeMiddle_eq_cellCentre huv.ne] at e
    obtain ⟨S, hS, rfl⟩ := exists_cellCentre_eq hA (Finset.insert_nonempty u {v}) e.symm
    rw [Finset.card_pair huv.ne, Finset.card_eq_two] at hS
    obtain ⟨p, q, hpq, rfl⟩ := hS
    rcases hpq.lt_or_gt with hlt | hlt
    · rw [← edgeMiddle_eq_cellCentre hpq]
      exact (exists_sideMiddlePoint_eq hlt).imp fun _ => Eq.symm
    · rw [Finset.pair_comm, ← edgeMiddle_eq_cellCentre hpq.symm]
      exact (exists_sideMiddlePoint_eq hlt).imp fun _ => Eq.symm
  · rintro ⟨m, rfl⟩
    exact faceMapping_side_mem A a m

/-- **The barycentres of faces on a face.** -/
theorem faceMapping_mem_faceCentres_iff :
    faceMapping A a q ∈ A.faceCentres ↔ q = stdSimplex.barycenter := by
  constructor
  · intro h
    obtain ⟨t, j, e⟩ := A.mem_faceCentres.1 h
    have hj : faceMiddle j = cellCentre (Finset.univ.map (Fin.succAboveEmb j)) := by
      rw [← map_cellCentre _ Finset.univ_nonempty, ← barycenter_eq_cellCentre]
      rfl
    rw [faceCentre, hj] at e
    obtain ⟨S, hS, rfl⟩ := exists_cellCentre_eq hA Finset.univ_nonempty.map e.symm
    rw [Finset.card_map, Finset.card_univ, Finset.card_eq_iff_eq_univ] at hS
    rw [hS, ← barycenter_eq_cellCentre]
  · rintro rfl
    exact A.mem_faceCentres.2 ⟨a.1, a.2, rfl⟩

/-- **The vertices on a face.** -/
theorem faceMapping_mem_vertexPoints_iff :
    faceMapping A a q ∈ A.vertexPoints ↔ ∃ l, q = stdSimplex.vertex l := by
  constructor
  · intro h
    obtain ⟨t, i, e⟩ := A.mem_vertexPoints.1 h
    rw [← cellCentre_singleton] at e
    obtain ⟨S, hS, rfl⟩ := exists_cellCentre_eq hA (Finset.singleton_nonempty i) e.symm
    rw [Finset.card_singleton, Finset.card_eq_one] at hS
    obtain ⟨l, rfl⟩ := hS
    exact ⟨l, cellCentre_singleton l⟩
  · rintro ⟨l, rfl⟩
    refine A.mem_vertexPoints.2 ⟨a.1, a.2.succAbove l, ?_⟩
    show _ = TetraSystem.cell _ _ _
    rw [stdSimplex.map_vertex]

end Centres

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [Nonempty R.Label] {V : Type} [TopologicalSpace V] {B : Set V}
  {A : TetraSystem V B} {κ : Type} [Fintype κ] {tri : κ → C(stdSimplex ℝ (Fin 3), V)}
  {d : κ → Fin 3 → G}

/-- **A system with a colouring of some of its faces frozen**: the sum over the other labels and
states. -/
theorem Colouring.collarKernel_eq (c : Colouring tri d R) (hA : A.IsGlued)
    {face : κ → Fin A.card × Fin 4} (hf : ∀ i q, tri i q = faceMapping A (face i) q)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (hw : ∀ j, R.weight j ≠ 0)
    (σ : PathDegree V G) (hd : ∀ i m, colourDeg σ A (tri i (sideMiddlePoint m)) = d i m)
    {Φ : (V → R.Label) → (V → ℕ) → k}
    (hΦ : ∀ ⦃μ μ' r r'⦄, EqOn μ μ' ↑A.edgeCentres → EqOn r r' ↑A.faceCentres → Φ μ r = Φ μ' r')
    {κ₀ : V → R.Label} {τ₀ : V → ℕ} (hκ₀ : ∀ i m, κ₀ (tri i (sideMiddlePoint m)) = c.label i m)
    (hτ₀ : ∀ i, τ₀ (tri i stdSimplex.barycenter) = c.state i) :
    collarKernel A {v | ∃ i q, tri i q = v} σ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) Φ κ₀ τ₀ =
      c.norm * systemSumWith σ A R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) fun μ r =>
          (if (∀ i m, μ (tri i (sideMiddlePoint m)) = c.label i m) ∧
            ∀ i, r (tri i stdSimplex.barycenter) = c.state i then 1 else 0) * Φ μ r := by
  obtain ⟨inner, hin⟩ : ∃ inner : Set V, inner = {v | ∃ i q, tri i q = v} := ⟨_, rfl⟩
  have hmem : ∀ {v}, v ∈ inner ↔ ∃ i q, tri i q = v := fun {v} => by rw [hin, mem_ofPred_eq]
  rw [← hin]
  have hE : A.edgeCentres.filter (· ∈ inner) = Finset.univ.image (side tri) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hmem]
    constructor
    · rintro ⟨hv, i, q, rfl⟩
      rw [hf, faceMapping_mem_edgeCentres_iff hA] at hv
      obtain ⟨m, rfl⟩ := hv
      exact ⟨(i, m), rfl⟩
    · rintro ⟨⟨i, m⟩, rfl⟩
      refine ⟨?_, i, _, rfl⟩
      rw [side, hf]
      exact faceMapping_side_mem A _ m
  have hF : ∀ v, v ∈ A.faceCentres.filter (· ∈ inner) ↔ ∃ i, tri i stdSimplex.barycenter = v := by
    intro v
    rw [Finset.mem_filter, hmem]
    constructor
    · rintro ⟨hv, i, q, rfl⟩
      rw [hf, faceMapping_mem_faceCentres_iff hA] at hv
      exact ⟨i, by rw [hv]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨?_, i, _, rfl⟩
      rw [hf, faceMapping_mem_faceCentres_iff hA]
  have hV : A.vertexPoints.filter (· ∈ inner) =
      Finset.univ.image fun p : κ × Fin 3 => tri p.1 (stdSimplex.vertex p.2) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hmem]
    constructor
    · rintro ⟨hv, i, q, rfl⟩
      rw [hf, faceMapping_mem_vertexPoints_iff hA] at hv
      obtain ⟨l, rfl⟩ := hv
      exact ⟨(i, l), rfl⟩
    · rintro ⟨⟨i, l⟩, rfl⟩
      refine ⟨?_, i, _, rfl⟩
      rw [hf, faceMapping_mem_vertexPoints_iff hA]
      exact ⟨l, rfl⟩
  have hE' : ∀ v, v ∈ A.edgeCentres.filter (· ∈ inner) ↔
      ∃ i m, tri i (sideMiddlePoint m) = v := fun v => by
    rw [hE, Finset.mem_image]
    simp [side]
  rw [collarKernel_eq_systemSumWith _ _ _ _ _ _ hc inner (fun v hv => ?_) (fun v _ => hw _)
    (fun χ hχ v hv => ?_) hΦ, hV]
  · refine congrArg₂ (· * ·) (congrArg (_ * ·) (congrArg Inv.inv ?_)) (congrArg _
      (funext₂ fun μ r => congrArg (· * Φ μ r) ?_))
    · rw [hE]
      refine Finset.prod_congr rfl fun v hv => ?_
      obtain ⟨⟨i, m⟩, -, rfl⟩ := Finset.mem_image.1 hv
      have h : FactorsThrough (uncurry c.label) (side tri) := fun p p' e => c.label_eq _ _ _ _ e
      rw [h.extend_apply]
      exact congrArg R.weight (hκ₀ i m)
    · have h : ((∀ v ∈ A.edgeCentres.filter (· ∈ inner), μ v = κ₀ v) ∧
          ∀ v ∈ A.faceCentres.filter (· ∈ inner), r v = τ₀ v) ↔
          (∀ i m, μ (tri i (sideMiddlePoint m)) = c.label i m) ∧
            ∀ i, r (tri i stdSimplex.barycenter) = c.state i := by
        refine and_congr ⟨fun h i m => ?_, fun h v hv => ?_⟩ ⟨fun h i => ?_, fun h v hv => ?_⟩
        · exact (h _ ((hE' _).2 ⟨i, m, rfl⟩)).trans (hκ₀ i m)
        · obtain ⟨i, m, rfl⟩ := (hE' v).1 hv
          exact (h i m).trans (hκ₀ i m).symm
        · exact (h _ ((hF _).2 ⟨i, rfl⟩)).trans (hτ₀ i)
        · obtain ⟨i, rfl⟩ := (hF v).1 hv
          exact (h i).trans (hτ₀ i).symm
      by_cases h' : (∀ i m, μ (tri i (sideMiddlePoint m)) = c.label i m) ∧
          ∀ i, r (tri i stdSimplex.barycenter) = c.state i
      · rw [if_pos h', if_pos (h.2 h')]
      · rw [if_neg h', if_neg fun h'' => h' (h.1 h'')]
  · obtain ⟨i, m, rfl⟩ := (hE' v).1 hv
    rw [hκ₀, hd]
    exact c.label_mem i m
  · obtain ⟨i, rfl⟩ := (hF v).1 hv
    have hs : ∀ m, χ (A.edgeCentre (face i).1 ((face i).2.succAbove (m.succAbove 0))
        ((face i).2.succAbove (m.succAbove 1))) = c.label i m := fun m => by
      rw [edgeCentre_succAbove, ← hf, ← hκ₀]
      exact hχ _ ((hE' _).2 ⟨i, m, rfl⟩)
    rw [hτ₀, hf, show faceMapping A (face i) stdSimplex.barycenter =
      A.faceCentre (face i).1 (face i).2 from rfl, stateSet_faceCentre, Finset.mem_range]
    exact (c.state_lt i).trans_eq (congrArg₂ (fun a b => a b) (congrArg₂ R.rank (hs 0).symm
      (hs 1).symm) (hs 2).symm)

end FurtherTheorems.GraphHQFT

end
