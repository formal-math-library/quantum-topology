/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FillingGlued
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkValue
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Exists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.MarkPath

/-!
# The state sum of a cobordism without graph

An X-cobordism is a region whose triangles are those of marks of its two bases.  With frozen
colourings of the marks its state sum is the value of a filling.

## Main results

* `FurtherTheorems.GraphHQFT.Region.sum_markFrozen`
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  FieldTheoryResults.DeltaSurface AlgebraicTopology
open DefectTQFT.SurgeryHQFT (fillingSystem)
open FieldTheoryResults.RimSystem (pathsDegree IsMarkValue markFrozen markFaces systemSumWith
  systemSumWith_markFrozen freeFaces_fillingSystem isGlued_fillingSystem isOriented_fillingSystem)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {W : XCobordism.{0} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

/-- The indicator of colourings of two marks is a product. -/
theorem ite_mul_ite_eq_markFrozen {R : Reps k γ} {c₀ : m₀.Col φ R} {c₁ : m₁.Col φ R}
    {χ : W.W → R.Label} {s : W.W → ℕ} {A B : Prop} {_ : Decidable A} {_ : Decidable B}
    (hA : IsMarkValue φ R m₁ W.incl₁ c₁ χ s ↔ A) (hB : IsMarkValue φ R m₀ W.incl₀ c₀ χ s ↔ B) :
    (if A then (1 : k) else 0) * (if B then 1 else 0) = markFrozen φ R c₀ c₁ χ s := by
  rw [markFrozen]
  by_cases h : A <;> by_cases h' : B <;> simp [hA, hB, h, h']

variable {hγ : γ.IsGFusion k} {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a)) [Nonempty (Reps.ofFamily hγ n S hS).Label]

/-- **The state sum of a cobordism without graph**, whose triangles are those of marks. -/
theorem Region.sum_markFrozen (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0) {A E : Set W.W}
    (hA : A = univ) (hE : E = ∅) {g : C(↥Eᶜ, X)} (hg : ∀ q, g q = W.charMap q)
    {η : ∀ q, Path (g q) x}
    (hη₀ : ∀ v h, ∃ h' : W.xBase₀.charMap (m₀.T.vertex v) = g ⟨W.incl₀ (m₀.T.vertex v), h⟩,
      ((η ⟨W.incl₀ (m₀.T.vertex v), h⟩).cast h' rfl).Homotopic (m₀.path v))
    (hη₁ : ∀ v h, ∃ h' : W.xBase₁.charMap (m₁.T.vertex v) = g ⟨W.incl₁ (m₁.T.vertex v), h⟩,
      ((η ⟨W.incl₁ (m₁.T.vertex v), h⟩).cast h' rfl).Homotopic (m₁.path v))
    {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), W.W)}
    (hf : range (fun i => ⇑(f i)) = markFaces m₀ m₁)
    (hP : (Region.mk W.toCobordism A E g η ι f).IsRegular) (F : Filling W m₀ m₁)
    (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS)) (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS)) :
    (markColouring m₀ φ _ c₀).norm * (Region.mk W.toCobordism A E g η ι f).sum φ
        (Reps.ofFamily hγ n S hS) (markFrozen φ (Reps.ofFamily hγ n S hS) c₀ c₁) =
      F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ := by
  classical
  subst hA hE
  obtain rfl : g = W.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext hg
  set P := Region.mk W.toCobordism univ ∅ _ η ι f
  have hrim : P.rim = (𝓡∂ (2 + 1)).boundary W.W := by
    refine Subset.antisymm (iUnion_subset fun i => ?_) fun p hp => ?_
    · rintro _ ⟨q, rfl⟩
      rcases hf.subset (mem_range_self i) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact W.range_union.subset (.inl ⟨_, congrFun hr q⟩)
      · exact W.range_union.subset (.inr ⟨_, congrFun hr q⟩)
    · rcases W.range_union.ge hp with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · obtain ⟨r, q, rfl⟩ := exists_toSingular_eq m₀ y
        obtain ⟨i, hi⟩ := hf.ge (.inl ⟨r, rfl⟩)
        exact mem_iUnion.2 ⟨i, q, congrFun hi q⟩
      · obtain ⟨r, q, rfl⟩ := exists_toSingular_eq m₁ y
        obtain ⟨i, hi⟩ := hf.ge (.inr ⟨r, rfl⟩)
        exact mem_iUnion.2 ⟨i, q, congrFun hi q⟩
  obtain ⟨T, hT, hor, hfree⟩ : ∃ T : TetraSystem W.W P.rim, T.IsGlued ∧
      T.IsOriented W.orientation.toOrientation ∧
        FieldTheoryResults.Orbifold.freeFaces T = markFaces m₀ m₁ := by
    rw [hrim]
    exact ⟨fillingSystem F, isGlued_fillingSystem F, isOriented_fillingSystem F,
      freeFaces_fillingSystem F⟩
  let η' : ∀ p, Path (W.charMap p) x := fun p => η ⟨p, id⟩
  let U : P.System φ :=
    { Space := W.W
      place := .id _
      isEmbedding := .id
      range_place := range_id
      system := T
      isGlued := hT
      isLocalCycleAt := fun z hz => by
        have hid : singularChainPush 3 (ContinuousMap.id W.W) T.chain = T.chain := by
          simp [TetraSystem.chain, map_sum, singularChainPush_single_ofMap]
        refine (congrArg (fun c => Manifold.IsLocalCycleAt W.orientation.toOrientation c z) hid).mpr
          ((Manifold.isFundamentalCycle_iff.1 hor).2.2 z ?_)
        have hz' : z ∈ ((𝓡∂ (2 + 1)).boundary W.W)ᶜ := fun h => hz (hrim.ge h)
        rwa [ModelWithCorners.compl_boundary] at hz'
      mem_freeFaces := fun h => by
        refine (Set.ext_iff.1 (hfree.trans hf.symm) h).trans ?_
        exact exists_congr fun i =>
          ⟨fun e q => (congrFun e q).symm, fun e => funext fun q => (e q).symm⟩
      degree := pathsDegree φ W.charMap η'
      gauge := 1
      gauge_vertex := fun _ _ _ _ => rfl
      degree_free := fun p => by
        rw [Pi.one_apply, Pi.one_apply, inv_one, one_mul, mul_one]
        rfl }
  have hw : P.IsWeight _ (markFrozen φ (Reps.ofFamily hγ n S hS) c₀ c₁) := by
    intro χ χ' s s' hχ hs
    have key {N : XManifold.{0} X x 2} (m : Mark x N) (incl : N.M → W.W) (c)
        (h : ∀ r : m.T.Simplex 2, ∃ i, f i = incl ∘ r.toSingular) :
        IsMarkValue φ (Reps.ofFamily hγ n S hS) m incl c χ s ↔ IsMarkValue φ _ m incl c χ' s' := by
      rw [isMarkValue_iff, isMarkValue_iff]
      refine and_congr (forall₂_congr fun r j => ?_) (forall_congr' fun r => ?_)
      · obtain ⟨i, hi⟩ := h r
        exact Eq.congr_left ((congrArg χ (congrFun hi _)).symm.trans
          ((hχ i j).trans (congrArg χ' (congrFun hi _))))
      · obtain ⟨i, hi⟩ := h r
        exact Eq.congr_left ((congrArg s (congrFun hi _)).symm.trans
          ((hs i).trans (congrArg s' (congrFun hi _))))
    exact if_congr (and_congr (key m₁ _ _ fun r => hf.ge (.inr ⟨r, rfl⟩))
      (key m₀ _ _ fun r => hf.ge (.inl ⟨r, rfl⟩))) rfl rfl
  have hvalue : U.value (Reps.ofFamily hγ n S hS) (markFrozen φ _ c₀ c₁) = _ :=
    (congrArg (systemSumWith _ _ _ _ _ _ _ _) (funext₂ fun χ s =>
      (congrArg₂ (markFrozen φ _ c₀ c₁) (funext fun p => injective_id.extend_apply χ _ p)
        (funext fun p => injective_id.extend_apply s _ p)))).trans
      (systemSumWith_markFrozen φ hγ hS hrim hD η' (fun v => hη₀ v _) (fun v => hη₁ v _) hT hor
        hfree F c₀ c₁)
  rw [sum_eq_value hP hγ hD U hw, hvalue, norm_markColouring m₀ φ hγ hS c₀, mul_comm, mul_assoc,
    mul_inv_cancel₀ (gradedWeight_ne_zero hS hγ hD _ _), mul_one]

end FurtherTheorems.GraphHQFT

end
