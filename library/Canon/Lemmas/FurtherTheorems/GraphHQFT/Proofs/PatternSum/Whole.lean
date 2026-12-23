/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Part

/-!
# Parts that are the whole region

A region embedded onto another, with its triangles onto those of the other, has the same state sum.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Part.IsWhole`: a part that is the whole region.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Part.IsWhole.sum_eq`: the state sums are equal.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface AlgebraicTopology
open FieldTheoryResults.Orbifold (freeFaces)
open scoped Manifold

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Part

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {Q P : Region X x}
  {φ : FundamentalGroup.Concat X x ≃* G} (f : Q.Part P φ)

/-- **A part that is the whole region**, with the same triangles. -/
structure IsWhole : Prop where
  carrier_subset : P.carrier ⊆ f.map '' Q.carrier
  exists_face : ∀ i, ∃ j, ∀ q, P.face j q = f.map (Q.face i q)
  face_cases : ∀ j, ∃ i, ∀ q, P.face j q = f.map (Q.face i q)

namespace IsWhole

variable {f} (h : f.IsWhole)

include h

theorem map_mem_rim_iff (hQ : Q.IsProper) {q : Q.around.W} (hq : q ∈ Q.carrier) :
    f.map q ∈ P.rim ↔ q ∈ Q.rim := by
  constructor
  · intro hr
    obtain ⟨j, r, e⟩ := mem_iUnion.1 hr
    obtain ⟨i, hi⟩ := h.face_cases j
    exact mem_iUnion.2 ⟨i, r, f.injOn (hQ.face_mem i r) hq ((hi r).symm.trans e)⟩
  · intro hr
    obtain ⟨i, r, rfl⟩ := mem_iUnion.1 hr
    obtain ⟨j, hj⟩ := h.exists_face i
    exact mem_iUnion.2 ⟨j, r, hj r⟩

variable (S : Q.System φ) (T : P.System φ)

theorem surjective_lift : Surjective (f.lift S T) := fun z => by
  obtain ⟨q, hq, e⟩ := h.carrier_subset (T.place_mem z)
  obtain ⟨y, rfl⟩ := S.range_place.ge hq
  exact ⟨y, T.isEmbedding.injective ((f.place_lift S T y).trans e)⟩

/-- The spaces of systems in the two regions. -/
def homeomorph [CompactSpace S.Space] : S.Space ≃ₜ T.Space :=
  have : T2Space T.Space := T.isEmbedding.t2Space
  (show Continuous (Equiv.ofBijective _ ⟨f.injective_lift S T, h.surjective_lift S T⟩) from
    (f.lift S T).continuous).homeoOfEquivCompactToT2

theorem place_homeomorph [CompactSpace S.Space] (z : S.Space) :
    T.place (h.homeomorph S T z) = f.map (S.place z) :=
  f.place_lift S T z

theorem image_homeomorph [CompactSpace S.Space] (hQ : Q.IsProper) :
    h.homeomorph S T '' (S.place ⁻¹' Q.rim) = T.place ⁻¹' P.rim := by
  ext z
  obtain ⟨y, rfl⟩ := (h.homeomorph S T).surjective z
  rw [(h.homeomorph S T).injective.mem_set_image, mem_preimage, mem_preimage,
    h.place_homeomorph, h.map_mem_rim_iff hQ (S.place_mem y)]

/-- **A system in a part that is the whole region**, as a system in the region. -/
def system [CompactSpace S.Space] (hQ : Q.IsProper) : P.System φ :=
  { T with
    system := _
    isGlued := by exact isGlued_map _ _ _ S.isGlued
    isLocalCycleAt := fun z hz => by
      obtain ⟨y, rfl⟩ := (h.homeomorph S T).surjective z
      rw [h.place_homeomorph] at hz ⊢
      have e : singularChainPush 3 T.place
          (S.system.map (h.homeomorph S T) (h.image_homeomorph S T hQ)).chain =
            singularChainPush 3 (f.onSpace S) S.system.chain := by
        simp only [TetraSystem.chain, TetraSystem.map, map_sum, singularChainPush_single_ofMap]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 2
        exact ContinuousMap.ext fun q => h.place_homeomorph S T _
      erw [e]
      exact f.isLocalCycleAt_place S fun hr => hz ((h.map_mem_rim_iff hQ (S.place_mem y)).2 hr)
    mem_freeFaces := fun g => (Set.ext_iff.1 (freeFaces_map S.system (h.homeomorph S T)
        (h.image_homeomorph S T hQ)) g).trans (by
      constructor
      · rintro ⟨g', hg', rfl⟩
        obtain ⟨i, hi⟩ := (S.mem_freeFaces g').1 hg'
        obtain ⟨j, hj⟩ := h.exists_face i
        exact ⟨j, fun q => (h.place_homeomorph S T _).trans ((congrArg f.map (hi q)).trans
          (hj q).symm)⟩
      · rintro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := h.face_cases j
        refine ⟨fun q => (h.homeomorph S T).symm (g q), (S.mem_freeFaces _).2 ⟨i, fun q => ?_⟩,
          funext fun q => (h.homeomorph S T).apply_symm_apply _⟩
        refine f.injOn (S.place_mem _) (hQ.face_mem i q) ?_
        rw [← h.place_homeomorph S T, Homeomorph.apply_symm_apply, hj, hi]) }

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [Nonempty R.Label]

/-- **A part that is the whole region has the same state sum.** -/
theorem sum_eq (hQ : Q.IsRegular) (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {Ψ : (Q.around.W → R.Label) → (Q.around.W → ℕ) → k} (hΨ : Q.IsWeight R Ψ) :
    P.sum φ R (fun χ s => Ψ (χ ∘ f.map) (s ∘ f.map)) = Q.sum φ R Ψ := by
  obtain ⟨T, hT⟩ := hP.exists_system φ
  obtain ⟨S, -⟩ := hQ.exists_system φ
  obtain ⟨D⟩ := hQ.nonempty_model
  have : CompactSpace S.Space := (S.toModel D).symm.compactSpace
  have hw : P.IsWeight R fun χ s => Ψ (χ ∘ f.map) (s ∘ f.map) := fun χ χ' s s' hχ hs => by
    refine hΨ (fun i m => ?_) fun i => ?_
    all_goals
      obtain ⟨j, hj⟩ := h.exists_face i
      simp only [comp_apply, ← hj, hχ, hs]
  rw [sum_eq_value hP hγ hc (h.system S T hQ.isProper) hw,
    sum_eq_value hQ hγ hc (f.pull S T hT) hΨ]
  refine (systemSumWith_map S.system (h.homeomorph S T) (h.image_homeomorph S T hQ.isProper)
    (ρ₁ := (f.pull S T hT).degree) _ _ _ _ _ _ S.isGlued (fun p => rfl) _).trans ?_
  refine congrArg (systemSumWith _ _ _ _ _ _ _ _) (funext₂ fun χ s => ?_)
  exact (f.weight_extend S T hQ.isProper hΨ _ _ _ _ _ _).trans (congrArg₂ (fun χ' s' => Ψ
    (extend S.place χ' _) (extend S.place s' _))
      (funext fun z => congrArg χ ((h.homeomorph S T).symm_apply_apply z))
      (funext fun z => congrArg s ((h.homeomorph S T).symm_apply_apply z)))

end IsWhole

end FurtherTheorems.GraphHQFT.Region.Part

end
