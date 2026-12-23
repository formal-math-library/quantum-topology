/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereWeights
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Complete
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Ring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Standard
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StrandFlip

/-!
# The vectors of half an arc are complete

A morphism is a sum over the labels and states of a cell: the vector of half an arc through the
cell, times the trace of the morphism with the covector.

## Main results

* `FurtherTheory.GraphHQFT.sum_trace_backThroughCell`: for the vectors through a cell.
* `FurtherTheory.GraphHQFT.sum_beadVector`: for the vectors of half an arc.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork DefectTQFT HQFT.StateSum
open FurtherTheorems.GraphHQFT (backThroughCell throughCell)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ}

section Cell

variable (hR : IsStandardReps R)

include hR

/-- A morphism in terms of the vectors of two triangles. -/
theorem sum_trace_covec_comp_covec {v A B h : R.Label} {g : G} (hg : g = h.1 * B.1)
    (f : R.obj v ⟶ R.obj A ⊗ R.obj h ⊗ R.obj B) :
    ∑ d ∈ R.labelsOfDegree g, R.weight d • ∑ i ∈ Finset.range (R.rank A v d),
      ∑ j ∈ Finset.range (R.rank h d B), StateSum.sphericalTrace k (R.obj v)
        (f ≫ R.obj A ◁ covec k (R.obj d) (R.obj h ⊗ R.obj B) j ≫
          covec k (R.obj v) (R.obj A ⊗ R.obj d) i) •
        (vec k (R.obj v) (R.obj A ⊗ R.obj d) i ≫
          R.obj A ◁ vec k (R.obj d) (R.obj h ⊗ R.obj B) j) = f := by
  conv_rhs => rw [← Category.comp_id f, ← MonoidalCategory.whiskerLeft_id,
    ← hR.sum_smul_sum_comp B h hg]
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
    Linear.comp_smul, MonoidalCategory.whiskerLeft_comp]
  refine Finset.sum_congr rfl fun d _ => congrArg _ ?_
  rw [Finset.sum_comm, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (hR.isDualPair A v d).1 (f ≫ R.obj A ◁ covec k (R.obj d) (R.obj h ⊗ R.obj B) j)
  rw [← Category.assoc f, Finset.sum_range]
  conv_rhs => rw [← h]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, StateSum.tracePairing_apply]

/-- **The bubble**: a vector and its covector, for all labels of the first edge. -/
theorem sum_vec_comp_covec_left (hγ : γ.IsGFusion k) (b c : R.Label) {g : G}
    (hg : g = b.1 * c.1⁻¹) :
    ∑ a ∈ R.labelsOfDegree g, R.weight a • ∑ i ∈ Finset.range (R.rank a b c),
      vec k (R.obj b) (R.obj a ⊗ R.obj c) i ≫ covec k _ _ i = R.weight c • 𝟙 (R.obj b) := by
  have h : ∀ a, ∀ i ∈ Finset.range (R.rank a b c), vec k (R.obj b) (R.obj a ⊗ R.obj c) i ≫
      covec k _ _ i = (R.weight b)⁻¹ • 𝟙 (R.obj b) := fun a i hi => by
    have h := FieldTheoryResults.SurgeryHQFT.comp_eq_smul R hγ a b c ⟨i, Finset.mem_range.1 hi⟩
      ⟨i, Finset.mem_range.1 hi⟩
    rw [if_pos rfl, hR.B_eq, hR.B'_eq] at h
    exact h
  simp only [fun a => Finset.sum_congr rfl (h a), Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, ← Finset.sum_smul, ← mul_assoc, ← Finset.sum_mul]
  rw [FieldTheoryResults.SurgeryHQFT.sum_weight_mul_rank R hγ b c hg,
    mul_inv_cancel_right₀ (FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ b)]

/-- A strand back through a cell and through it, for all states of two of its triangles. -/
theorem sum_trace_backThroughCell_aux {U V : C} {v A B h l c s : R.Label} {g : G}
    (hg : g = h.1 * B.1) (u : R.obj v ⟶ U ⊗ R.obj s) (x₃' : R.obj s ⟶ R.obj c ⊗ R.obj B)
    (κ' : U ⊗ R.obj c ⟶ R.obj c ⊗ V) (x₂' : R.obj c ⟶ R.obj A ⊗ R.obj l) {M : Finset ℕ}
    (y' : ℕ → (R.obj l ⊗ V ⟶ R.obj h)) (y : ℕ → (R.obj h ⟶ R.obj l ⊗ V))
    (x₂ : R.obj A ⊗ R.obj l ⟶ R.obj c) (κ : R.obj c ⊗ V ⟶ U ⊗ R.obj c)
    (x₃ : R.obj c ⊗ R.obj B ⟶ R.obj s) :
    ∑ d ∈ R.labelsOfDegree g, R.weight d • ∑ i ∈ Finset.range (R.rank A v d),
      ∑ j ∈ Finset.range (R.rank h d B), ∑ m ∈ M, StateSum.sphericalTrace k (R.obj v)
        (u ≫ backThroughCell x₃' κ' x₂' (y' m) (covec k (R.obj d) (R.obj h ⊗ R.obj B) j)
          (covec k (R.obj v) (R.obj A ⊗ R.obj d) i)) •
            throughCell (vec k (R.obj v) (R.obj A ⊗ R.obj d) i)
              (vec k (R.obj d) (R.obj h ⊗ R.obj B) j) (y m) x₂ κ x₃ =
    (u ≫ U ◁ x₃' ≫ (α_ U (R.obj c) (R.obj B)).inv ≫ κ' ▷ R.obj B ≫ x₂' ▷ V ▷ R.obj B ≫
      (α_ (R.obj A) (R.obj l) V).hom ▷ R.obj B ≫ (α_ (R.obj A) (R.obj l ⊗ V) (R.obj B)).hom) ≫
      R.obj A ◁ (∑ m ∈ M, y' m ≫ y m) ▷ R.obj B ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ R.obj B ≫
        x₂ ▷ V ▷ R.obj B ≫ κ ▷ R.obj B ≫ (α_ _ _ _).hom ≫ U ◁ x₃ := by
  simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum,
    Finset.sum_comm (t := M), Finset.smul_sum (s := M)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have key := congrArg (· ≫ R.obj A ◁ y m ▷ R.obj B ≫ (α_ _ _ _).inv ≫
      (α_ _ _ _).inv ▷ R.obj B ≫ x₂ ▷ V ▷ R.obj B ≫ κ ▷ R.obj B ≫ (α_ _ _ _).hom ≫ U ◁ x₃)
    (sum_trace_covec_comp_covec hR (A := A) hg ((u ≫ U ◁ x₃' ≫ (α_ U (R.obj c) (R.obj B)).inv ≫
      κ' ▷ R.obj B ≫ x₂' ▷ V ▷ R.obj B ≫ (α_ (R.obj A) (R.obj l) V).hom ▷ R.obj B ≫
        (α_ (R.obj A) (R.obj l ⊗ V) (R.obj B)).hom) ≫ R.obj A ◁ y' m ▷ R.obj B))
  simp only [Preadditive.sum_comp, Linear.smul_comp] at key
  refine Eq.trans ?_ (key.trans ?_)
  · simp only [backThroughCell, throughCell, Category.assoc]
  · simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]

/-- **Completeness of the cells of a strand.** -/
theorem sum_trace_backThroughCell (hγ : γ.IsGFusion k) {U V : C} {e g b : G}
    (hV : γ.component e V) {v s : R.Label} (hb : g * b = s.1)
    (κ : ∀ c : R.Label, R.obj c ⊗ V ⟶ U ⊗ R.obj c) (κ' : ∀ c : R.Label, U ⊗ R.obj c ⟶ R.obj c ⊗ V)
    (hκ : ∀ c ∈ R.labelsOfDegree g, κ' c ≫ κ c = 𝟙 _) (M : R.Label → R.Label → ℕ)
    (y : ∀ h l : R.Label, ℕ → (R.obj h ⟶ R.obj l ⊗ V))
    (y' : ∀ h l : R.Label, ℕ → (R.obj l ⊗ V ⟶ R.obj h))
    (hy : ∀ h, ∀ l ∈ R.labelsOfDegree 1, IsDualPair
      (StateSum.tracePairing (StateSum.sphericalTrace k) (R.obj h) (R.obj l ⊗ V))
        (fun m : Fin (M h l) => y h l m) fun m => y' h l m) (u : R.obj v ⟶ U ⊗ R.obj s) :
    ∑ l ∈ R.labelsOfDegree 1, R.weight l • ∑ h ∈ R.labelsOfDegree e, R.weight h •
      ∑ B ∈ R.labelsOfDegree b, R.weight B • ∑ c ∈ R.labelsOfDegree g, R.weight c •
        ∑ i₃ ∈ Finset.range (R.rank c s B), ∑ A ∈ R.labelsOfDegree g, R.weight A •
          ∑ i₂ ∈ Finset.range (R.rank A c l), ∑ d ∈ R.labelsOfDegree (e * b), R.weight d •
            ∑ i₀ ∈ Finset.range (R.rank A v d), ∑ i₁ ∈ Finset.range (R.rank h d B),
              ∑ m ∈ Finset.range (M h l), StateSum.sphericalTrace k (R.obj v) (u ≫ backThroughCell
                (vec k (R.obj s) (R.obj c ⊗ R.obj B) i₃) (κ' c)
                (vec k (R.obj c) (R.obj A ⊗ R.obj l) i₂) (y' h l m)
                (covec k (R.obj d) (R.obj h ⊗ R.obj B) i₁)
                (covec k (R.obj v) (R.obj A ⊗ R.obj d) i₀)) •
              throughCell (vec k (R.obj v) (R.obj A ⊗ R.obj d) i₀)
                (vec k (R.obj d) (R.obj h ⊗ R.obj B) i₁) (y h l m)
                (covec k (R.obj c) (R.obj A ⊗ R.obj l) i₂) (κ c)
                (covec k (R.obj s) (R.obj c ⊗ R.obj B) i₃) =
      PivotalCategoryB.categoryDim k (R.S 1) ^ 2 • u := by
  have hsq : PivotalCategoryB.categoryDim k (R.S 1) ^ 2 • u =
      ∑ l ∈ R.labelsOfDegree 1, R.weight l • R.weight l • ∑ B ∈ R.labelsOfDegree b,
        R.weight B • R.weight B • u := by
    simp only [smul_smul, ← Finset.sum_smul, ← mul_assoc, ← Finset.sum_mul, ← pow_two,
      R.sum_weight_sq hγ]
  rw [hsq]
  refine Finset.sum_congr rfl fun l hl => congrArg (R.weight l • ·) ?_
  have hl₁ := R.mem_labelsOfDegree.1 hl
  let P (B c A : R.Label) (i₃ i₂ : ℕ) : R.obj v ⟶ R.obj A ⊗ (R.obj l ⊗ V) ⊗ R.obj B :=
    u ≫ U ◁ vec k (R.obj s) (R.obj c ⊗ R.obj B) i₃ ≫ (α_ U (R.obj c) (R.obj B)).inv ≫
      κ' c ▷ R.obj B ≫ vec k (R.obj c) (R.obj A ⊗ R.obj l) i₂ ▷ V ▷ R.obj B ≫
        (α_ (R.obj A) (R.obj l) V).hom ▷ R.obj B ≫ (α_ (R.obj A) (R.obj l ⊗ V) (R.obj B)).hom
  let Q (B c A : R.Label) (i₃ i₂ : ℕ) : R.obj A ⊗ (R.obj l ⊗ V) ⊗ R.obj B ⟶ U ⊗ R.obj s :=
    (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ R.obj B ≫
      covec k (R.obj c) (R.obj A ⊗ R.obj l) i₂ ▷ V ▷ R.obj B ≫ κ c ▷ R.obj B ≫ (α_ _ _ _).hom ≫
        U ◁ covec k (R.obj s) (R.obj c ⊗ R.obj B) i₃
  let F (B c A : R.Label) (i₃ i₂ : ℕ) :
      (R.obj l ⊗ V ⟶ R.obj l ⊗ V) →ₗ[k] (R.obj v ⟶ U ⊗ R.obj s) :=
    { toFun t := P B c A i₃ i₂ ≫ R.obj A ◁ t ▷ R.obj B ≫ Q B c A i₃ i₂
      map_add' t t' := by simp
      map_smul' r t := by simp }
  let Φ : (R.obj l ⊗ V ⟶ R.obj l ⊗ V) →ₗ[k] (R.obj v ⟶ U ⊗ R.obj s) :=
    ∑ B ∈ R.labelsOfDegree b, R.weight B • ∑ c ∈ R.labelsOfDegree g, R.weight c •
      ∑ i₃ ∈ Finset.range (R.rank c s B), ∑ A ∈ R.labelsOfDegree g, R.weight A •
        ∑ i₂ ∈ Finset.range (R.rank A c l), F B c A i₃ i₂
  have hΦ : ∀ t, Φ t = ∑ B ∈ R.labelsOfDegree b, R.weight B • ∑ c ∈ R.labelsOfDegree g,
      R.weight c • ∑ i₃ ∈ Finset.range (R.rank c s B), ∑ A ∈ R.labelsOfDegree g, R.weight A •
        ∑ i₂ ∈ Finset.range (R.rank A c l),
          P B c A i₃ i₂ ≫ R.obj A ◁ t ▷ R.obj B ≫ Q B c A i₃ i₂ := fun t => by
    simp only [Φ, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  have h₁ : γ.component e (R.obj l ⊗ V) := by
    simpa [hl₁] using γ.tensor_mem (R.isLabelFamily.mem l) hV
  have h₂ : ∑ h ∈ R.labelsOfDegree e, R.weight h •
      Φ (∑ m ∈ Finset.range (M h l), y' h l m ≫ y h l m) = Φ (𝟙 _) := by
    rw [← FieldTheoryResults.SurgeryHQFT.sum_smul_sum_comp R h₁ (fun h (m : Fin (M h l)) => y h l m)
      (fun h m => y' h l m) fun h _ => hy h l hl, map_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [map_smul, Finset.sum_range]
  refine Eq.trans (Finset.sum_congr rfl fun h hh => congrArg (R.weight h • ·) ?_) (h₂.trans ?_)
  · rw [hΦ]
    refine Finset.sum_congr rfl fun B hB => congrArg _ (Finset.sum_congr rfl fun c _ => congrArg _
      (Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun A _ => congrArg _
        (Finset.sum_congr rfl fun i₂ _ => ?_)))
    exact sum_trace_backThroughCell_aux hR
      (by rw [R.mem_labelsOfDegree.1 hh, R.mem_labelsOfDegree.1 hB]) u _ _ _ _ _ _ _ _
  · rw [hΦ]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [R.mem_labelsOfDegree] at hB
    have h₃ : ∀ c ∈ R.labelsOfDegree g, ∀ i₃ : ℕ, ∑ A ∈ R.labelsOfDegree g,
        R.weight A • ∑ i₂ ∈ Finset.range (R.rank A c l), P B c A i₃ i₂ ≫
          R.obj A ◁ (𝟙 _) ▷ R.obj B ≫ Q B c A i₃ i₂ = R.weight l • (u ≫
            U ◁ (vec k (R.obj s) (R.obj c ⊗ R.obj B) i₃ ≫
              covec k (R.obj s) (R.obj c ⊗ R.obj B) i₃)) := fun c hc i₃ => by
      have key := congrArg (fun t => (u ≫ U ◁ vec k (R.obj s) (R.obj c ⊗ R.obj B) i₃ ≫
        (α_ U (R.obj c) (R.obj B)).inv ≫ κ' c ▷ R.obj B) ≫ t ▷ V ▷ R.obj B ≫ κ c ▷ R.obj B ≫
          (α_ _ _ _).hom ≫ U ◁ covec k (R.obj s) (R.obj c ⊗ R.obj B) i₃)
        (sum_vec_comp_covec_left hR hγ c l (g := g) (by
          rw [R.mem_labelsOfDegree.1 hc, hl₁, inv_one, mul_one]))
      have hκ' := congrArg (· ▷ R.obj B) (hκ c hc)
      simp only [comp_whiskerRight, id_whiskerRight] at hκ'
      simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
        Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, id_whiskerRight,
        Category.id_comp, Category.assoc, reassoc_of% hκ'] at key
      simp only [MonoidalCategory.whiskerLeft_comp, P, Q]
      rw [Iso.inv_hom_id_assoc] at key
      rw [← key]
      simp
    have h₄ := congrArg (fun t => u ≫ U ◁ t) (sum_vec_comp_covec_left hR hγ s B (g := g) (by
      rw [hB, ← hb, mul_inv_cancel_right]))
    simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
      Linear.comp_smul, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h₄
    rw [smul_comm (R.weight l), ← h₄]
    refine congrArg (R.weight B • ·) ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [smul_comm (R.weight l)]
    refine congrArg (R.weight c • ·) ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i₃ _ => h₃ c hc i₃

end Cell

variable [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {hS : IsGCentreConstruction γ S} (hR : IsStandard hS R)

include hR

/-- The vectors at the middle of an arc are dual bases. -/
theorem isDualPair_midVector (V : γ.GCentre) (hi lo : R.Label) (hlo : γ.component 1 (R.obj lo)) :
    IsDualPair (StateSum.tracePairing (StateSum.sphericalTrace k) (R.obj hi) (R.obj lo ⊗ V.1))
      (fun n : Fin (Module.finrank k (R.obj hi ⟶ V.1 ⊗ R.obj lo)) => midVector V hi lo n)
      fun n => midCovector V hi lo n := by
  have h := hR.isGFusion.isNonDegenerate
  simp only [midVector, midCovector, dif_pos hlo]
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have key := congrArg (· ≫ (V.2.β _ hlo).hom)
      (sum_trace_covec (k := k) h (f ≫ (V.2.β _ hlo).inv))
    simpa only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, StateSum.tracePairing_apply] using key
  · have key := congrArg ((V.2.β _ hlo).inv ≫ ·)
      (sum_trace_vec (k := k) h ((V.2.β _ hlo).hom ≫ f))
    simpa only [Preadditive.comp_sum, Linear.comp_smul, Category.assoc, Iso.inv_hom_id_assoc,
      StateSum.tracePairing_apply] using key

/-- **Completeness of the vectors of half an arc.** -/
theorem sum_beadVector {V : γ.GCentre} {e g b₀ : G} (hV : γ.component e V.1) {v s : R.Label}
    (hb : g * b₀ = s.1) (u : R.obj v ⟶ ((S.action.F g).obj V).1 ⊗ R.obj s) :
    ∑ l ∈ R.labelsOfDegree 1, ∑ h ∈ R.labelsOfDegree e, ∑ b ∈ R.labelsOfDegree b₀,
      ∑ c ∈ R.labelsOfDegree g, ∑ i₃ ∈ Finset.range (R.rank c s b),
        ∑ a ∈ R.labelsOfDegree g, ∑ i₂ ∈ Finset.range (R.rank a c l),
          ∑ d ∈ R.labelsOfDegree (e * b₀), ∑ i₀ ∈ Finset.range (R.rank a v d),
            ∑ i₁ ∈ Finset.range (R.rank h d b),
              ∑ m ∈ Finset.range (Module.finrank k (R.obj h ⟶ V.1 ⊗ R.obj l)),
                (R.weight l * R.weight h * R.weight b * R.weight c * R.weight a * R.weight d *
                  StateSum.sphericalTrace k (R.obj v) (u ≫ beadCovector V h l m hS hR.isGFusion g v
                    ⟨d, a, b, c, s, ![i₀, i₁, i₂, i₃]⟩)) •
                beadVector V h l m hS hR.isGFusion g v ⟨d, a, b, c, s, ![i₀, i₁, i₂, i₃]⟩ =
      PivotalCategoryB.categoryDim k (R.S 1) ^ 2 • u := by
  classical
  refine Eq.trans ?_ (sum_trace_backThroughCell ⟨hR.B_eq, hR.B'_eq⟩ hR.isGFusion hV hb
    (fun c => if h : γ.component g (R.obj c) then (hS.inverseBraiding h V).hom else 0)
    (fun c => if h : γ.component g (R.obj c) then (hS.inverseBraiding h V).inv else 0)
    (fun c hc => ?_) (fun h l => Module.finrank k (R.obj h ⟶ V.1 ⊗ R.obj l)) (midVector V)
    (midCovector V) (fun h l hl => isDualPair_midVector hR V h l ?_) u)
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : γ.component g (R.obj c) := R.component_obj_iff.2 (R.mem_labelsOfDegree.1 hc)
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₃ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul, dif_pos hc', dif_pos hc']
    exact congrArg₂ (· • ·) (congrArg (fun f => _ * StateSum.sphericalTrace k (R.obj v) (u ≫ f))
      (dif_pos hc')) (dif_pos hc')
  · have hc' : γ.component g (R.obj c) := R.component_obj_iff.2 (R.mem_labelsOfDegree.1 hc)
    rw [dif_pos hc', dif_pos hc', Iso.inv_hom_id]
  · exact R.component_obj_iff.2 (R.mem_labelsOfDegree.1 hl)

end FurtherTheory.GraphHQFT

end
