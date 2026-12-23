/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Halfway
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.CellSum

/-!
# The state sum of a region while two triangles are cut in halves

## Main definitions

* `FurtherTheorems.GraphHQFT.firstWeight`: the weight before the first triangle is cut.
* `FurtherTheorems.GraphHQFT.secondWeight`: the weight before the second triangle is cut.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsPair.sum_first`: the first triangle is cut.
* `FurtherTheorems.GraphHQFT.Region.IsPair.sum_second`: the second triangle is cut.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
  AlgebraicTopology StateSum
open FieldTheoryResults.Orbifold (faceMapping)
open FurtherTheorems.GraphHQFT.Region (halfLabel halfWeight)
open scoped Classical

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Assign

variable {W J M : Type*} [CommSemiring M] [i₀ : DecidableEq W] {col : W → Finset J} {E : Finset W}
  {p q r : W} (b : W → J) (w : J → M) (F : (W → J) → M)

theorem assignSum_prod_one (hE : ∀ x, x ∈ E ↔ x = p) :
    assignSum col E b (fun μ => (∏ x ∈ E, w (μ x)) * F μ) =
      ∑ i ∈ col p, w i * F (update b p i) := by
  obtain rfl : i₀ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : E = {p} := Finset.ext fun x => (hE x).trans Finset.mem_singleton.symm
  simp only [assignSum_singleton, Finset.prod_singleton, update_self]

theorem assignSum_two (hE : ∀ x, x ∈ E ↔ x = p ∨ x = q) (hpq : p ≠ q) : assignSum col E b F =
    ∑ i ∈ col p, ∑ j ∈ col q, F (update (update b p i) q j) := by
  obtain rfl : i₀ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : E = {p, q} := Finset.ext fun x => (hE x).trans (by simp)
  rw [assignSum_insert (by simpa using hpq)]
  simp only [assignSum_singleton]

theorem assignSum_three (hE : ∀ x, x ∈ E ↔ x = p ∨ x = q ∨ x = r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : assignSum col E b F =
      ∑ i ∈ col p, ∑ j ∈ col q, ∑ l ∈ col r, F (update (update (update b p i) q j) r l) := by
  obtain rfl : i₀ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : E = {p, q, r} := Finset.ext fun x => (hE x).trans (by simp)
  rw [assignSum_insert (by simp [hpq, hpr])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [assignSum_insert (by simpa using hqr)]
  simp only [assignSum_singleton]

theorem assignSum_prod_three (hE : ∀ x, x ∈ E ↔ x = p ∨ x = q ∨ x = r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : assignSum col E b (fun μ => (∏ x ∈ E, w (μ x)) * F μ) =
      ∑ i ∈ col p, ∑ j ∈ col q, ∑ l ∈ col r,
        w i * w j * w l * F (update (update (update b p i) q j) r l) := by
  rw [assignSum_three b _ hE hpq hpr hqr]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => congrArg (· * _) ?_
  obtain rfl : E = {p, q, r} := Finset.ext fun x => (hE x).trans (by simp)
  rw [Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_insert (by simpa using hqr),
    Finset.prod_singleton, update_self, update_of_ne hqr, update_self, update_of_ne hpr,
    update_of_ne hpq, update_self, mul_assoc]

end Assign

/-- The middle of a half of the side that is cut. -/
def endEdge (front upper : Bool) : stdSimplex ℝ (Fin 4) :=
  tetraSide (apexCorner front) (sideMiddlePoint (bif upper then 0 else 2))

/-- The middle of the cut. -/
def cutEdge (front : Bool) : stdSimplex ℝ (Fin 4) :=
  tetraSide (endCorner front true) (sideMiddlePoint (bif front then 1 else 0))

/-- **The labels of a tetrahedron** between a triangle and its halves. -/
structure IsSplit {A : Type*} (front : Bool) (μ : stdSimplex ℝ (Fin 4) → A) (L : Fin 3 → A)
    (u : Bool → A) (z : A) : Prop where
  side : ∀ m, μ (tetraSide (midCorner front) (sideMiddlePoint m)) = L m
  end_eq : ∀ upper, μ (endEdge front upper) = u upper
  cut_eq : μ (cutEdge front) = z

namespace IsSplit

variable {A : Type*} {front : Bool} {μ : stdSimplex ℝ (Fin 4) → A} {L : Fin 3 → A} {u : Bool → A}
  {z : A}

theorem half (h : IsSplit front μ L u z) (upper : Bool) (m : Fin 3) :
    μ (tetraSide (endCorner front (!upper)) (sideMiddlePoint m)) =
      halfLabel front L u z upper m := by
  have h₀ := h.side
  have h₁ := h.end_eq
  have h₂ := h.cut_eq
  simp only [endEdge, cutEdge, tetraSide_sideMiddlePoint] at h₀ h₁ h₂ ⊢
  cases front <;> cases upper <;> fin_cases m
  exacts [h₂, h₀ 1, h₁ false, h₀ 0, h₂, h₁ true, h₁ false, h₂, h₀ 2, h₁ true, h₀ 1, h₂]

theorem gap (h : IsSplit front μ L u z) (m : Fin 3) :
    μ (tetraSide (apexCorner front) (sideMiddlePoint m)) =
      ![u true, L (cutSide front), u false] m := by
  have h₀ := h.side
  have h₁ := h.end_eq
  simp only [endEdge, tetraSide_sideMiddlePoint] at h₀ h₁ ⊢
  cases front <;> fin_cases m
  exacts [h₁ true, h₀ 2, h₁ false, h₁ true, h₀ 0, h₁ false]

end IsSplit

/-- The edges at the corner over the middle of the side. -/
theorem exists_edge_mid {front : Bool} {u v : Fin 4} (huv : u < v)
    (h : midCorner front = u ∨ midCorner front = v) :
    (∃ upper, edgeMiddle u v = endEdge front upper) ∨ edgeMiddle u v = cutEdge front := by
  have key : ∀ front u v, u < v → midCorner front = u ∨ midCorner front = v →
      (∃ upper : Bool,
        u = (apexCorner front).succAbove ((bif upper then 0 else 2 : Fin 3).succAbove 0) ∧
        v = (apexCorner front).succAbove ((bif upper then 0 else 2 : Fin 3).succAbove 1)) ∨
      u = (endCorner front true).succAbove ((bif front then 1 else 0 : Fin 3).succAbove 0) ∧
        v = (endCorner front true).succAbove ((bif front then 1 else 0 : Fin 3).succAbove 1) := by
    decide
  simp only [endEdge, cutEdge, tetraSide_sideMiddlePoint]
  rcases key front u v huv h with ⟨upper, h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨upper, by rw [← h₁, ← h₂]⟩
  · exact .inr (by rw [← h₁, ← h₂])

theorem endEdge_apply_eq_zero_iff {front upper : Bool} {i : Fin 4} :
    endEdge front upper i = 0 ↔ i ≠ midCorner front ∧ i ≠ endCorner front upper := by
  rw [endEdge, tetraSide_sideMiddlePoint, edgeMiddle_apply_eq_zero_iff
    (Fin.strictMono_succAbove _ (Fin.strictMono_succAbove _ (by decide)))]
  revert front upper i
  decide

theorem cutEdge_apply_eq_zero_iff {front : Bool} {i : Fin 4} :
    cutEdge front i = 0 ↔ i ≠ midCorner front ∧ i ≠ apexCorner front := by
  rw [cutEdge, tetraSide_sideMiddlePoint, edgeMiddle_apply_eq_zero_iff
    (Fin.strictMono_succAbove _ (Fin.strictMono_succAbove _ (by decide)))]
  revert front i
  decide

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

variable {R} in
theorem IsSplit.tetraWeight_eq {front : Bool} {μ : stdSimplex ℝ (Fin 4) → R.Label}
    {L : Fin 3 → R.Label} {u : Bool → R.Label} {z : R.Label} (h : IsSplit front μ L u z)
    (pos : Bool) (r : stdSimplex ℝ (Fin 4) → ℕ) : tetraWeight R pos μ r =
      halfWeight R front pos L u z (r (faceMiddle (midCorner front)))
        (r (faceMiddle (apexCorner front))) fun upper =>
          r (faceMiddle (endCorner front (!upper))) := by
  have h₀ := h.side
  have h₁ := h.end_eq
  have h₂ := h.cut_eq
  simp only [endEdge, cutEdge, tetraSide_sideMiddlePoint] at h₀ h₁ h₂
  cases front
  · have e₁ : μ (edgeMiddle 0 1) = u false := h₁ false
    have e₂ : μ (edgeMiddle 0 2) = L 2 := h₀ 2
    have e₃ : μ (edgeMiddle 1 2) = u true := h₁ true
    have e₄ : μ (edgeMiddle 2 3) = L 0 := h₀ 0
    have e₅ : μ (edgeMiddle 1 3) = z := h₂
    have e₆ : μ (edgeMiddle 0 3) = L 1 := h₀ 1
    rw [tetraWeight, e₁, e₂, e₃, e₄, e₅, e₆]
    rfl
  · have e₁ : μ (edgeMiddle 0 1) = L 2 := h₀ 2
    have e₂ : μ (edgeMiddle 0 2) = z := h₂
    have e₃ : μ (edgeMiddle 1 2) = u false := h₁ false
    have e₄ : μ (edgeMiddle 2 3) = u true := h₁ true
    have e₅ : μ (edgeMiddle 1 3) = L 0 := h₀ 0
    have e₆ : μ (edgeMiddle 0 3) = L 1 := h₀ 1
    rw [tetraWeight, e₁, e₂, e₃, e₄, e₅, e₆]
    rfl

/-- The sum over the states of the halves of a triangle. -/
def halfSum {front : Bool} (L : Fin 3 → R.Label) (u : Bool → R.Label) (z : R.Label)
    (F : (Bool → ℕ) → k) : k :=
  ∑ n₀ ∈ Finset.range (R.rank (halfLabel front L u z false 0) (halfLabel front L u z false 1)
      (halfLabel front L u z false 2)),
    ∑ n₁ ∈ Finset.range (R.rank (halfLabel front L u z true 0) (halfLabel front L u z true 1)
      (halfLabel front L u z true 2)), F fun upper => bif upper then n₁ else n₀

variable {R} in
/-- **The weight before the first triangle is cut**, for the labels and states of the triangles. -/
def firstWeight {I : Type*} (c : Bool → I) (front pos : Bool) (g : Bool → G) (e : G)
    (Ψ : ({i // i ∉ range c} ⊕ Bool × Bool → Fin 3 → R.Label) →
      ({i // i ∉ range c} ⊕ Bool × Bool → ℕ) → k) (S : I → Fin 3 → R.Label) (M : I → ℕ) : k :=
  let L := S (c false)
  (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ * ∑ u₀ ∈ R.labelsOfDegree (g false),
    ∑ u₁ ∈ R.labelsOfDegree (g true), ∑ z ∈ R.labelsOfDegree e,
      let u : Bool → R.Label := fun upper => bif upper then u₁ else u₀
      R.weight u₀ * R.weight u₁ * R.weight z *
        ∑ t ∈ Finset.range (R.rank u₁ (L (cutSide front)) u₀),
          halfSum R (front := front) L u z fun r => halfWeight R front pos L u z (M (c false)) t r *
            Ψ (Sum.elim (fun i => S i) fun a => match a with
                | (false, upper) => halfLabel front L u z upper
                | (true, false) => ![u₁, L (cutSide front), u₀]
                | (true, true) => S (c true))
              (Sum.elim (fun i => M i) fun a => match a with
                | (false, upper) => r upper
                | (true, false) => t
                | (true, true) => M (c true))

variable {R} in
/-- **The weight before the second triangle is cut**, for the labels and states of the triangles. -/
def secondWeight {I : Type*} (front pos : Bool) (e : G)
    (Ψ : (I ⊕ Bool × Bool → Fin 3 → R.Label) → (I ⊕ Bool × Bool → ℕ) → k)
    (S : I ⊕ Bool × Bool → Fin 3 → R.Label) (M : I ⊕ Bool × Bool → ℕ) : k :=
  let L := S (.inr (true, true))
  let u : Bool → R.Label := fun upper => S (.inr (true, false)) (bif upper then 0 else 2)
  ∑ z ∈ R.labelsOfDegree e, R.weight z * halfSum R (front := front) L u z fun r =>
    halfWeight R front pos L u z (M (.inr (true, true))) (M (.inr (true, false))) r *
      Ψ (Sum.elim (fun i => S (.inl i)) fun a => bif a.1 then halfLabel front L u z a.2 else
          S (.inr (false, a.2)))
        (Sum.elim (fun i => M (.inl i)) fun a => bif a.1 then r a.2 else M (.inr (false, a.2)))

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}
  {φ : FundamentalGroup.Concat X x ≃* G} {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}

/-- The labels that are no labels of old triangles, when the second triangle is cut. -/
theorem Fold.mem_sdiff_cut (h : P.Fold f) (D : P.Model) {front pos : Bool}
    (hw : ∀ i, h.slant.coord i < 0 ↔ i = midCorner front ∨ i = apexCorner front)
    (y : stdSimplex ℝ (Fin 4)) :
    y ∈ (h.cell D pos).edgeCentres \ h.oldEdges ↔ y = cutEdge front := by
  rw [Finset.mem_sdiff, h.mem_edgeCentres_cell, h.mem_oldEdges]
  constructor
  · rintro ⟨⟨u, v, huv, rfl⟩, hn⟩
    have hn : ∀ i, i = midCorner front ∨ i = apexCorner front → edgeMiddle u v i ≠ 0 :=
      fun i hi h₀ => hn ⟨⟨u, v, huv, rfl⟩, i, (hw i).2 hi, h₀⟩
    have hm := hn _ (.inl rfl)
    rw [Ne, edgeMiddle_apply_eq_zero_iff huv, not_and_or, not_ne_iff, not_ne_iff] at hm
    rcases exists_edge_mid huv hm with ⟨upper, e⟩ | e
    · refine absurd ?_ (hn _ (.inr rfl))
      rw [e, endEdge_apply_eq_zero_iff]
      exact (by decide : ∀ front upper, apexCorner front ≠ midCorner front ∧
        apexCorner front ≠ endCorner front upper) front upper
    · exact e
  · rintro rfl
    refine ⟨⟨_, _, Fin.strictMono_succAbove _ (Fin.strictMono_succAbove _ (by decide :
      (0 : Fin 2) < 1)), (tetraSide_sideMiddlePoint _ _).symm⟩, fun ⟨_, i, hi, h₀⟩ => ?_⟩
    obtain ⟨h₁, h₂⟩ := cutEdge_apply_eq_zero_iff.1 h₀
    exact ((hw i).1 hi).elim h₁ h₂

/-- The labels that are no labels of the old triangle, when the first triangle is cut. -/
theorem Fold.mem_sdiff_first (h : P.Fold f) (D : P.Model) {front pos : Bool}
    (hw : ∀ i, h.slant.coord i < 0 ↔ i = midCorner front) (y : stdSimplex ℝ (Fin 4)) :
    y ∈ (h.cell D pos).edgeCentres \ h.oldEdges ↔
      y = endEdge front false ∨ y = endEdge front true ∨ y = cutEdge front := by
  rw [Finset.mem_sdiff, h.mem_edgeCentres_cell, h.mem_oldEdges]
  constructor
  · rintro ⟨⟨u, v, huv, rfl⟩, hn⟩
    have hm : edgeMiddle u v (midCorner front) ≠ 0 := fun h₀ =>
      hn ⟨⟨u, v, huv, rfl⟩, _, (hw _).2 rfl, h₀⟩
    rw [Ne, edgeMiddle_apply_eq_zero_iff huv, not_and_or, not_ne_iff, not_ne_iff] at hm
    rcases exists_edge_mid huv hm with ⟨_ | _, e⟩ | e
    exacts [.inl e, .inr (.inl e), .inr (.inr e)]
  · have key : ∀ (i : Fin 4) (m : Fin 3), tetraSide i (sideMiddlePoint m) (midCorner front) ≠ 0 →
        (∃ u v, u < v ∧ edgeMiddle u v = tetraSide i (sideMiddlePoint m)) ∧
          ¬ ((∃ u v, u < v ∧ edgeMiddle u v = tetraSide i (sideMiddlePoint m)) ∧
            ∃ j, h.slant.coord j < 0 ∧ tetraSide i (sideMiddlePoint m) j = 0) := fun i m h₀ =>
      ⟨⟨_, _, Fin.strictMono_succAbove _ (Fin.strictMono_succAbove _ (by decide :
        (0 : Fin 2) < 1)), (tetraSide_sideMiddlePoint _ _).symm⟩, fun ⟨_, j, hj, h₁⟩ =>
          h₀ ((hw j).1 hj ▸ h₁)⟩
    rintro (rfl | rfl | rfl)
    · exact key _ _ fun h₀ => (endEdge_apply_eq_zero_iff (upper := false).1 h₀).1 rfl
    · exact key _ _ fun h₀ => (endEdge_apply_eq_zero_iff (upper := true).1 h₀).1 rfl
    · exact key _ _ fun h₀ => (cutEdge_apply_eq_zero_iff.1 h₀).1 rfl

/-- The states that are no states of old triangles. -/
theorem Fold.mem_faceCentres_sdiff (h : P.Fold f) (D : P.Model) {pos : Bool}
    (y : stdSimplex ℝ (Fin 4)) : y ∈ (h.cell D pos).faceCentres \ h.oldFaces ↔
      ∃ i, 0 < h.slant.coord i ∧ faceMiddle i = y := by
  rw [Finset.mem_sdiff, h.mem_faceCentres_cell, h.mem_oldFaces]
  constructor
  · rintro ⟨⟨i, rfl⟩, hn⟩
    exact ⟨i, (h.slant.coord_ne i).lt_or_gt.resolve_left fun hi => hn ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, fun ⟨j, hj, e⟩ => hi.not_gt (faceMiddle_injective e ▸ hj)⟩

/-- The corners of the old triangles. -/
theorem Fold.card_oldVertices (h : P.Fold f) : h.oldVertices.card =
    (Finset.univ.filter fun r => ∃ i ≠ r, h.slant.coord i < 0).card := by
  refine Eq.trans (congrArg Finset.card (Finset.ext fun y => ?_)) (Finset.card_image_of_injective _
    (stdSimplex.vertex_injective (S := ℝ)))
  simp only [Fold.oldVertices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, m⟩, rfl⟩
    exact ⟨_, ⟨i, (Fin.succAbove_ne _ _).symm, i.2⟩, (tetraSide_vertex _ _).symm⟩
  · rintro ⟨r, ⟨i, hi, hi'⟩, rfl⟩
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi.symm
    exact ⟨(⟨i, hi'⟩, m), tetraSide_vertex _ _⟩

namespace IsPair

variable {c : Bool → P.Index} {front : Bool} (h : P.IsPair c front)

/-- The pushed second triangle keeps its sign. -/
theorem isOutgoing_halfway (hP : P.IsRegular) {b : Bool} (hb : P.IsOutgoing φ (c true) b) :
    h.halfwayRegion.IsOutgoing φ (.inr (true, true)) b :=
  (h.firstFold hP).isOutgoing_old (h.isRegular_pushed hP)
    ((h.nonempty_pushIsotopy hP).some.isOutgoing hP hb) (h.pushed_apply true).symm

include h in
/-- The triangles have opposite signs. -/
theorem isOutgoing_not (hP : P.IsRegular) {o b : Bool} (hb : P.IsOutgoing φ (c o) b) :
    P.IsOutgoing φ (c (!o)) (!b) := by
  obtain ⟨n, ν, positive, mate, H⟩ := hP.isClosedPattern
  obtain ⟨σ, hσ, H⟩ := hP.exists_isOutgoing φ H
  have h₁ := H.direction (ν.symm (c o), cutSide front)
  have h₂ : (ν.symm (c !o), cutSide front) = mate (ν.symm (c o), cutSide front) := by
    refine (eq_or_eq_mate_of_side_eq H (ContinuousMap.ext fun q => Subtype.ext ?_)).resolve_left
      fun h₂ => Bool.not_ne_self o (h.injective (ν.symm.injective (congrArg Prod.fst h₂)))
    show P.face (ν (ν.symm _)) _ = P.face (ν (ν.symm _)) _
    rw [ν.apply_symm_apply, ν.apply_symm_apply]
    exact h.face_eq_not o (stdSimplex.map_succAbove_apply_self _ _)
  rw [← h₂] at h₁
  change ((!σ (ν (ν.symm _))) == _) = !((!σ (ν (ν.symm _))) == _) at h₁
  rw [ν.apply_symm_apply, ν.apply_symm_apply, (hσ (c o)).eq hP hb] at h₁
  have key : ∀ a b s : Bool, ((!b) == s) = !((!a) == s) → a = !b := by decide
  exact key _ _ _ h₁ ▸ hσ (c !o)

variable {R} [Nonempty R.Label]

/-- **The state sum with the halves of the first triangle.** -/
theorem sum_first (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph) {b : Bool}
    (hb : P.IsOutgoing φ (c true) b) {g : Bool → G} {e : G}
    (hg : ∀ upper, h.halfwayRegion.IsSideDegree φ (.inr (true, false)) (bif upper then 0 else 2)
      (g upper))
    (he : h.halfwayRegion.IsSideDegree φ (.inr (false, false)) (bif front then 1 else 0) e)
    (Ψ : (h.halfwayRegion.Index → Fin 3 → R.Label) → (h.halfwayRegion.Index → ℕ) → k) :
    h.halfwayRegion.sum φ R (fun χ s => Ψ (h.halfwayRegion.sides χ) (h.halfwayRegion.middles s)) =
      P.sum φ R fun χ s => firstWeight c front ((!b) == front) g e Ψ (P.sides χ) (P.middles s) := by
  have hP₀ := h.isRegular_pushed hP
  have hP₁ := h.isRegular_halfway hP hm
  obtain ⟨J⟩ := h.nonempty_pushIsotopy hP
  refine Eq.trans ?_ (J.sum_eq (φ := φ) (R := R) (Ψ := fun χ s => firstWeight c front
    ((!b) == front) g e Ψ (P.sides χ) (P.middles s)) (Ψ' := fun χ s => firstWeight c front
      ((!b) == front) g e Ψ (h.pushedRegion.sides χ) (h.pushedRegion.middles s))
        (fun χ χ' s s' hχ hs => congrArg₂ (firstWeight c front ((!b) == front) g e Ψ)
          (funext₂ hχ) (funext hs)) hP hγ hd
          (P.isWeight_read _) (h.pushedRegion.isWeight_read _))
  set F := h.firstFold hP
  obtain ⟨S, -⟩ := hP₀.exists_system φ
  obtain ⟨a, ha, hai⟩ := S.exists_faceMapping_eq hP₀.isProper (c false)
  have hmid : (creaseSlant front false).coord (midCorner front) < 0 :=
    (creaseSlant_neg_iff ..).2 (.inl rfl)
  obtain ⟨D, d, hd', key⟩ := F.exists_sum_eq (R := R) hP₀ hP₁ hγ hd S ha (i := ⟨_, hmid⟩) hai
    (pos := (!b) == front) (by
      rw [J.isOutgoing hP (h.isOutgoing_not hP hb) S a ha hai]
      cases b <;> cases front <;> rfl)
  refine (key (h.halfwayRegion.isWeight_read Ψ)).trans (congrArg _ (funext₂ fun χ s => ?_))
  have hneg : ∀ i, F.slant.coord i < 0 ↔ i = midCorner front := fun i =>
    (creaseSlant_neg_iff front false i).trans (or_iff_left fun h => Bool.false_ne_true h.1)
  have hpos : ∀ upper, 0 < F.slant.coord (endCorner front upper) := fun upper =>
    (creaseSlant_pos_iff ..).2 (.inl ⟨upper, rfl⟩)
  have hapex : 0 < F.slant.coord (apexCorner front) := (creaseSlant_pos_iff ..).2 (.inr ⟨rfl, rfl⟩)
  have hcard : F.oldVertices.card = 3 := by
    rw [F.card_oldVertices]
    simp only [hneg]
    exact (by decide : ∀ front, (Finset.univ.filter fun r => ∃ i ≠ r, i = midCorner front).card = 3)
      front
  have hae : ∀ upper, faceMiddle (apexCorner front) ≠ faceMiddle (endCorner front upper) :=
    fun upper => faceMiddle_injective.ne ((by decide : ∀ front upper, apexCorner front ≠
      endCorner front upper) _ _)
  have hne : faceMiddle (endCorner front true) ≠ faceMiddle (endCorner front false) :=
    faceMiddle_injective.ne ((by decide : ∀ front, endCorner front true ≠ endCorner front false) _)
  have hec : ∀ upper, endEdge front upper ≠ cutEdge front := fun upper e =>
    (cutEdge_apply_eq_zero_iff.1 (e ▸ tetraSide_apply_self _ _ :
      cutEdge front (apexCorner front) = 0)).2 rfl
  have hee : endEdge front false ≠ endEdge front true := fun e => by
    have h₀ : endEdge front false (endCorner front true) = 0 := endEdge_apply_eq_zero_iff.2
      ((by decide : ∀ front, endCorner front true ≠ midCorner front ∧
        endCorner front true ≠ endCorner front false) front)
    exact (endEdge_apply_eq_zero_iff.1 (e ▸ h₀)).2 rfl
  have hdg : ∀ upper, d (endEdge front upper) = g upper := fun upper =>
    hd' (j := .inr (true, false)) hapex (h.flat_apex false).symm (hg upper) rfl
  have hde : d (cutEdge front) = e := hd' (j := .inr (false, false)) (hpos true) rfl he rfl
  have hc : PivotalCategoryB.categoryDim k (R.S 1) ^ 3 *
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ 4 =
        (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ := by
    rw [pow_succ _ 3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd, one_pow, one_mul]
  rw [hcard, hc]
  refine congrArg (_ * ·) ((assignSum_prod_three _ _ _ (F.mem_sdiff_first D hneg) hee (hec _)
    (hec _)).trans ?_)
  rw [hdg, hdg, hde]
  refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
    Finset.sum_congr rfl fun z _ => congrArg (R.weight u₀ * R.weight u₁ * R.weight z * ·) ?_
  refine (assignSum_three _ _ (p := faceMiddle (apexCorner front))
    (q := faceMiddle (endCorner front true)) (r := faceMiddle (endCorner front false))
      (fun y => ?_) (hae _) (hae _) hne).trans ?_
  · rw [F.mem_faceCentres_sdiff D]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases (creaseSlant_pos_iff front false i).1 hi with ⟨_ | _, rfl⟩ | ⟨-, rfl⟩
      exacts [.inr (.inr rfl), .inr (.inl rfl), .inl rfl]
    · rintro (rfl | rfl | rfl)
      exacts [⟨_, hapex, rfl⟩, ⟨_, hpos true, rfl⟩, ⟨_, hpos false, rfl⟩]
  set μ := update (update (update (χ ∘ F.flat) (endEdge front false) u₀) (endEdge front true) u₁)
    (cutEdge front) z
  set L := h.pushedRegion.sides χ (c false)
  set u : Bool → R.Label := fun upper => bif upper then u₁ else u₀
  have hμ₁ : ∀ {y : stdSimplex ℝ (Fin 4)}, y (midCorner front) = 0 → μ y = χ (F.flat y) :=
    fun {y} hy => by
      have h₁ : ∀ upper, y ≠ endEdge front upper := fun upper e =>
        (endEdge_apply_eq_zero_iff.1 (e ▸ hy)).1 rfl
      exact (update_of_ne (fun e => (cutEdge_apply_eq_zero_iff.1 (e ▸ hy)).1 rfl) _ _).trans
        ((update_of_ne (h₁ _) _ _).trans (update_of_ne (h₁ _) _ _))
  have hμ : IsSplit front μ L u z := by
    refine ⟨fun m => (hμ₁ (tetraSide_apply_self _ _)).trans
      (congrArg χ (DFunLike.congr_fun (h.pushed_apply false) _).symm), ?_, update_self ..⟩
    rintro (_ | _)
    exacts [(update_of_ne (hec _) _ _).trans ((update_of_ne hee _ _).trans (update_self ..)),
      (update_of_ne (hec _) _ _).trans (update_self ..)]
  have hst : ∀ upper, stateSet (F.cell D ((!b) == front)) (fun a b e => Finset.range (R.rank a b e))
      μ (faceMiddle (endCorner front (!upper))) = Finset.range (R.rank
        (halfLabel front L u z upper 0) (halfLabel front L u z upper 1)
          (halfLabel front L u z upper 2)) := fun upper => by
    refine (F.stateSet_cell D _ μ _).trans ?_
    rw [hμ.half, hμ.half, hμ.half]
  have hst' : stateSet (F.cell D ((!b) == front)) (fun a b e => Finset.range (R.rank a b e)) μ
      (faceMiddle (apexCorner front)) = Finset.range (R.rank u₁ (L (cutSide front)) u₀) := by
    refine (F.stateSet_cell D _ μ _).trans ?_
    rw [hμ.gap, hμ.gap, hμ.gap]
    rfl
  refine Finset.sum_congr hst' fun t _ => Finset.sum_congr (hst false) fun n₀ _ =>
    Finset.sum_congr (hst true) fun n₁ _ => ?_
  set r := update (update (update (s ∘ F.flat) (faceMiddle (apexCorner front)) t)
    (faceMiddle (endCorner front true)) n₀) (faceMiddle (endCorner front false)) n₁
  have hr₁ : ∀ {y : stdSimplex ℝ (Fin 4)}, y (midCorner front) = 0 → r y = s (F.flat y) :=
    fun {y} hy => by
      have h₁ : ∀ i ≠ midCorner front, y ≠ faceMiddle i := fun i hi e =>
        hi ((faceMiddle_eq_zero_iff _ _).1 (e ▸ hy)).symm
      have h₂ : ∀ upper, y ≠ faceMiddle (endCorner front upper) := fun upper => h₁ _
        ((by decide : ∀ front upper, endCorner front upper ≠ midCorner front) _ _)
      exact (update_of_ne (h₂ _) _ _).trans ((update_of_ne (h₂ _) _ _).trans (update_of_ne (h₁ _
        ((by decide : ∀ front, apexCorner front ≠ midCorner front) _)) _ _))
  have hr₂ : r (faceMiddle (apexCorner front)) = t :=
    (update_of_ne (hae _) _ _).trans ((update_of_ne (hae _) _ _).trans (update_self ..))
  have hr₃ : ∀ upper, r (faceMiddle (endCorner front (!upper))) = bif upper then n₁ else n₀ := by
    rintro (_ | _)
    exacts [(update_of_ne hne _ _).trans (update_self ..), update_self ..]
  have hr₄ : r (faceMiddle (midCorner front)) = h.pushedRegion.middles s (c false) :=
    (hr₁ (tetraSide_apply_self _ _)).trans
      (congrArg s (DFunLike.congr_fun (h.pushed_apply false) _).symm)
  have hlen : ∀ {y}, F.slant.length y = 0 → y (midCorner front) = 0 := fun {y} hy => by
    by_contra h₀
    exact Slant.length_ne_zero (fun i hi => (hneg i).1 hi ▸ h₀) hy
  have hold : ∀ {j : P.Index}, j ≠ c false → j ∉ range F.index := fun hj ⟨_, e⟩ => hj e.symm
  refine congrArg₂ (· * ·) ((hμ.tetraWeight_eq _ _).trans ?_) (congrArg₂ Ψ
    (funext fun l => funext fun m => ?_) (funext fun l => ?_))
  · rw [hr₄, hr₂, funext hr₃]
  · rcases l with i | ⟨_ | _, _ | _⟩
    · exact F.extend_old D (fun y hy => hμ₁ (hlen hy)) (j := i.1) (hold fun e => i.2 ⟨_, e.symm⟩)
        (l := .inl i) (h.pushed_of_notMem i.2).symm _
    · exact (F.extend_new D μ χ (l := .inr (false, false)) (hpos true) rfl _).trans
        (hμ.half false m)
    · exact (F.extend_new D μ χ (l := .inr (false, true)) (hpos false) rfl _).trans
        (hμ.half true m)
    · exact (F.extend_new D μ χ (l := .inr (true, false)) hapex (h.flat_apex false).symm _).trans
        (hμ.gap m)
    · exact F.extend_old D (fun y hy => hμ₁ (hlen hy)) (j := c true) (hold h.ne)
        (l := .inr (true, true)) (h.pushed_apply true).symm _
  · rcases l with i | ⟨_ | _, _ | _⟩
    · exact F.extend_old D (fun y hy => hr₁ (hlen hy)) (j := i.1) (hold fun e => i.2 ⟨_, e.symm⟩)
        (l := .inl i) (h.pushed_of_notMem i.2).symm _
    · exact (F.extend_new D r s (l := .inr (false, false)) (hpos true) rfl _).trans (hr₃ false)
    · exact (F.extend_new D r s (l := .inr (false, true)) (hpos false) rfl _).trans (hr₃ true)
    · exact (F.extend_new D r s (l := .inr (true, false)) hapex (h.flat_apex false).symm _).trans
        hr₂
    · exact F.extend_old D (fun y hy => hr₁ (hlen hy)) (j := c true) (hold h.ne)
        (l := .inr (true, true)) (h.pushed_apply true).symm _

/-- **The state sum with the halves of the second triangle.** -/
theorem sum_second (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph) {b : Bool}
    (hb : P.IsOutgoing φ (c true) b) {e : G} (he : (P.cut c front).IsSideDegree φ
      (.inr (true, false)) (bif front then 1 else 0) e)
    (Ψ : ((P.cut c front).Index → Fin 3 → R.Label) → ((P.cut c front).Index → ℕ) → k) :
    (P.cut c front).sum φ R (fun χ s => Ψ ((P.cut c front).sides χ) ((P.cut c front).middles s)) =
      h.halfwayRegion.sum φ R fun χ s => secondWeight front (b == front) e Ψ
        (h.halfwayRegion.sides χ) (h.halfwayRegion.middles s) := by
  have hP₁ := h.isRegular_halfway hP hm
  have hP₂ := isRegular_cut hP h hm
  set F := h.secondFold hP hm
  obtain ⟨S, -⟩ := hP₁.exists_system φ
  obtain ⟨a, ha, hai⟩ := S.exists_faceMapping_eq hP₁.isProper (.inr (true, true))
  have hmid : (creaseSlant front true).coord (midCorner front) < 0 :=
    (creaseSlant_neg_iff ..).2 (.inl rfl)
  have hi : F.index ⟨midCorner front, hmid⟩ = .inr (true, true) :=
    congrArg (fun b => Sum.inr (true, b)) (decide_eq_true rfl)
  obtain ⟨D, d, hd', key⟩ := F.exists_sum_eq (R := R) hP₁ hP₂ hγ hd S ha (i := ⟨_, hmid⟩)
    (fun q => (hai q).trans (congrArg (h.halfwayRegion.face · q) hi.symm)) (pos := b == front) (by
      rw [h.isOutgoing_halfway hP hb S a ha hai]
      cases b <;> cases front <;> rfl)
  refine (key ((P.cut c front).isWeight_read Ψ)).trans (congrArg _ (funext₂ fun χ s => ?_))
  have hneg : ∀ i, F.slant.coord i < 0 ↔ i = midCorner front ∨ i = apexCorner front := fun i =>
    (creaseSlant_neg_iff front true i).trans (or_congr_right (and_iff_right rfl))
  have hpos : ∀ upper, 0 < F.slant.coord (endCorner front upper) := fun upper =>
    (creaseSlant_pos_iff ..).2 (.inl ⟨upper, rfl⟩)
  have hcard : F.oldVertices.card = 4 := by
    rw [F.card_oldVertices]
    simp only [hneg]
    exact (by decide : ∀ front, (Finset.univ.filter fun r => ∃ i ≠ r, i = midCorner front ∨
      i = apexCorner front).card = 4) front
  have hne : faceMiddle (endCorner front true) ≠ faceMiddle (endCorner front false) :=
    faceMiddle_injective.ne ((by decide : ∀ front, endCorner front true ≠ endCorner front false) _)
  have hdeg : d (cutEdge front) = e :=
    hd' (j := .inr (true, false)) (hpos true) (h.flat_end true false).symm he rfl
  rw [hcard, ← mul_pow, mul_inv_cancel₀ hd, one_pow, one_mul]
  refine (assignSum_prod_one _ _ _ (F.mem_sdiff_cut D hneg)).trans ?_
  rw [hdeg]
  refine Finset.sum_congr rfl fun z _ => congrArg (R.weight z * ·) ?_
  refine (assignSum_two _ _ (p := faceMiddle (endCorner front true))
    (q := faceMiddle (endCorner front false)) (fun y => ?_) hne).trans ?_
  · rw [F.mem_faceCentres_sdiff D]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨_ | _, rfl⟩ := ((creaseSlant_pos_iff front true i).1 hi).resolve_right
        fun h => Bool.false_ne_true h.1.symm
      exacts [.inr rfl, .inl rfl]
    · rintro (rfl | rfl)
      exacts [⟨_, hpos true, rfl⟩, ⟨_, hpos false, rfl⟩]
  set μ := update (χ ∘ F.flat) (cutEdge front) z
  set L := h.halfwayRegion.sides χ (.inr (true, true))
  set u : Bool → R.Label := fun upper =>
    h.halfwayRegion.sides χ (.inr (true, false)) (bif upper then 0 else 2)
  have hμ : IsSplit front μ L u z := by
    refine ⟨fun m => update_of_ne (fun e => ?_) _ _, fun upper => update_of_ne (fun e => ?_) _ _,
      update_self ..⟩
    · exact (cutEdge_apply_eq_zero_iff.1 (e ▸ tetraSide_apply_self _ _ :
        cutEdge front (midCorner front) = 0)).1 rfl
    · exact (cutEdge_apply_eq_zero_iff.1 (e ▸ tetraSide_apply_self _ _ :
        cutEdge front (apexCorner front) = 0)).2 rfl
  have hst : ∀ upper, stateSet (F.cell D (b == front)) (fun a b e => Finset.range (R.rank a b e)) μ
      (faceMiddle (endCorner front (!upper))) = Finset.range (R.rank (halfLabel front L u z upper 0)
        (halfLabel front L u z upper 1) (halfLabel front L u z upper 2)) := fun upper => by
    refine (F.stateSet_cell D _ μ _).trans ?_
    rw [hμ.half, hμ.half, hμ.half]
  refine Finset.sum_congr (hst false) fun n₀ _ => Finset.sum_congr (hst true) fun n₁ _ => ?_
  set r := update (update (s ∘ F.flat) (faceMiddle (endCorner front true)) n₀)
    (faceMiddle (endCorner front false)) n₁
  have hr : ∀ {i}, i ≠ endCorner front true → i ≠ endCorner front false →
      r (faceMiddle i) = s (F.flat (faceMiddle i)) := fun h₁ h₂ =>
    (update_of_ne (faceMiddle_injective.ne h₂) _ _).trans
      (update_of_ne (faceMiddle_injective.ne h₁) _ _)
  have hr' : ∀ upper, r (faceMiddle (endCorner front (!upper))) = bif upper then n₁ else n₀ := by
    rintro (_ | _)
    exacts [(update_of_ne hne _ _).trans (update_self ..), update_self ..]
  have hlen : ∀ {y : stdSimplex ℝ (Fin 4)}, y (midCorner front) ≠ 0 → y (apexCorner front) ≠ 0 →
      F.slant.length y ≠ 0 := fun h₁ h₂ => Slant.length_ne_zero fun i hi =>
    ((hneg i).1 hi).elim (fun e => e ▸ h₁) fun e => e ▸ h₂
  have hμ₀ : ∀ y, F.slant.length y = 0 → μ y = χ (F.flat y) := fun y hy => by
    refine update_of_ne ?_ _ _
    rintro rfl
    exact hlen (fun h₀ => (cutEdge_apply_eq_zero_iff.1 h₀).1 rfl)
      (fun h₀ => (cutEdge_apply_eq_zero_iff.1 h₀).2 rfl) hy
  have hr₀ : ∀ y, F.slant.length y = 0 → r y = s (F.flat y) := fun y hy => by
    have key : ∀ upper, y ≠ faceMiddle (endCorner front upper) := fun upper e =>
      hlen (fun h₀ => (by decide : ∀ front upper, midCorner front ≠ endCorner front upper) _ _
        ((faceMiddle_eq_zero_iff _ _).1 h₀)) (fun h₀ => (by decide : ∀ front upper,
          apexCorner front ≠ endCorner front upper) _ _ ((faceMiddle_eq_zero_iff _ _).1 h₀))
            (e ▸ hy)
    exact (update_of_ne (key _) _ _).trans (update_of_ne (key _) _ _)
  have hold : ∀ {l : {i // i ∉ range c} ⊕ Bool × Bool}, (∀ upper, l ≠ .inr (true, upper)) →
      l ∉ range F.index := fun hl hl' => by
    obtain ⟨b, e⟩ := h.mem_range_secondIndex.1 hl'
    exact hl b e
  refine congrArg₂ (· * ·) ((hμ.tetraWeight_eq _ _).trans ?_) (congrArg₂ Ψ
    (funext fun l => funext fun m => ?_) (funext fun l => ?_))
  · rw [hr ((by decide : ∀ front upper, midCorner front ≠ endCorner front upper) _ _)
      ((by decide : ∀ front upper, midCorner front ≠ endCorner front upper) _ _),
      hr ((by decide : ∀ front upper, apexCorner front ≠ endCorner front upper) _ _)
      ((by decide : ∀ front upper, apexCorner front ≠ endCorner front upper) _ _), funext hr']
    rfl
  · rcases l with i | ⟨_ | _, upper⟩
    · exact F.extend_old D hμ₀ (j := .inl i) (hold fun _ => nofun) (l := .inl i) rfl _
    · exact F.extend_old D hμ₀ (j := .inr (false, upper)) (hold fun _ => nofun)
        (l := .inr (false, upper)) (h.flat_end false upper).symm _
    · exact (F.extend_new D μ χ (l := .inr (true, upper)) (hpos _) (h.flat_end true upper).symm
        _).trans (hμ.half upper m)
  · rcases l with i | ⟨_ | _, upper⟩
    · exact F.extend_old D hr₀ (j := .inl i) (hold fun _ => nofun) (l := .inl i) rfl _
    · exact F.extend_old D hr₀ (j := .inr (false, upper)) (hold fun _ => nofun)
        (l := .inr (false, upper)) (h.flat_end false upper).symm _
    · exact (F.extend_new D r s (l := .inr (true, upper)) (hpos _) (h.flat_end true upper).symm
        _).trans (hr' upper)

end IsPair

end Region

end FurtherTheorems.GraphHQFT

end
