/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Whole
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Disjoint
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.EmptyGraph

/-!
# The state sums of isomorphic coloured graphs

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Restriction.value_eq`: isomorphic coloured graphs have
  the same state sum.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k}
  {R : Reps k γ} [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}

namespace ColouredCutGraph.Restriction

variable {P Q : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ} (E : P.Restriction Q)
  (h : Surjective E.place) (D : Q.Splits R) (m : Q.CutSlits R)

include h in
/-- **The weights of isomorphic graphs are equal.** -/
theorem weight_eq (χ : Q.space.W → R.Label) (s : Q.space.W → ℕ) : Q.weight D m χ s =
    P.weight (E.colouringIso.splits D) (E.cutSlits m) (χ ∘ E.place) (s ∘ E.place) := by
  let V : XCobordism.{0} X x 2 := ⟨Q.space, .const _ x, fun _ _ => rfl, fun _ _ => rfl⟩
  let O := ofXCobordism (Crossing.structure' hγ.anchor cr) φ V
  let F : O.graph.Part Q.graph :=
    ⟨Fin.elim0, fun c => c.elim0, fun a => a.1.elim0, fun a => a.1.elim0⟩
  let E' : F.ColouringIso O.colouring Q.colouring :=
    ⟨fun r => r.1.1.1.elim0, fun r => r.1.1.1.elim0, fun c => c.elim0, fun c => c.elim0,
      fun c => c.elim0⟩
  have hp : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ FieldTheoryResults.SurgeryHQFT.box := by
    norm_num [FieldTheoryResults.SurgeryHQFT.box]
  have hE := fun c => E.isRestriction.exists_coupon c _ hp (h _)
  refine (weight_eq_sum E.colouringIso E' ⟨E.isRestriction.injective_coupon.sumElim
    (fun c => c.elim0) fun _ c => c.elim0, fun c => (hE c).imp' .inl fun _ => id⟩
    (E.agreeOnSheets χ) (E.agreeOnSheets s) (χ₂ := χ) (s₂ := s) (fun c => c.elim0)
    (fun c => c.elim0) D m (N := Empty) Empty.elim ⟨?_, fun r => ?_⟩ (fun _ => E.cutSlits m)
    (fun _ r => r.1.1.1.elim0) (fun κ r hr => congrArg (SlitMap.ofIso _)
      (dif_pos (E.isRestriction.mem_cut_strand hr)).symm) fun _ r => r.1.1.1.elim0).trans
    ((Fintype.sum_unique _).trans ((congrArg _ (weight_ofXCobordism V _ _ _ _)).trans
      (mul_one _)))
  · exact (E.isRestriction.injective_whole.sumElim (fun r => r.1.1.1.1.elim0)
      fun _ r => r.1.1.1.1.elim0).sumElim (fun n => n.elim) fun _ n => n.elim
  · obtain ⟨c, hc⟩ := hE r.1.1.1.1
    obtain ⟨r', hr⟩ := E.isRestriction.exists_whole r hc
    exact ⟨.inl (.inl r'), hr⟩

variable [Nonempty R.Label] {T T₁ : Type} {f : T → C(stdSimplex ℝ (Fin 3), Q.space.W)}
  {f₁ : T₁ → C(stdSimplex ℝ (Fin 3), P.space.W)} {ζ : ∀ q, Path (Q.map q) x}
  {η : ∀ q, Path (P.map q) x}

include h in
/-- **The state sums of isomorphic graphs are equal.** -/
theorem value_eq (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hf₁ : ∀ t, E.place.comp (f₁ t) ∈ range f) (hf : ∀ t, ∃ t₁, E.place.comp (f₁ t₁) = f t)
    (hP : (P.region f₁ η).IsRegular) (hQ : (Q.region f ζ).IsRegular)
    (hη : ∀ i l, E.AgreeAt η ζ ((P.region f₁ η).face i (stdSimplex.vertex l)))
    {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΦ : (P.region f₁ η).IsWeight R Φ) :
    Q.value D m f ζ (fun χ s => Φ (χ ∘ E.place) (s ∘ E.place)) =
      P.value (E.colouringIso.splits D) (E.cutSlits m) f₁ η Φ := by
  have hp : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ FieldTheoryResults.SurgeryHQFT.box := by
    norm_num [FieldTheoryResults.SurgeryHQFT.box]
  have H : (E.regionPart (g := f) (ζ := ζ) hP hη).IsWhole :=
    { carrier_subset := fun q hq => by
        obtain ⟨q, rfl⟩ := h q
        exact ⟨q, E.isRestriction.preimage_exterior.subset hq, rfl⟩
      exists_face := by
        rintro (y | t)
        · exact ⟨.inl (E.part.cell y), E.isRestriction.cellFace_eq y⟩
        · obtain ⟨t', ht⟩ := hf₁ t
          exact ⟨.inr t', fun q => congrArg (fun g => g q) ht⟩
      face_cases := by
        rintro (⟨c, b, j, l⟩ | t)
        · obtain ⟨c, rfl⟩ := E.isRestriction.exists_coupon c _ hp (h _)
          let y : P.graph.Cell := ⟨c, b, j.cast (E.part.size_eq c).symm, l⟩
          exact ⟨.inl y, E.isRestriction.cellFace_eq y⟩
        · obtain ⟨t', ht⟩ := hf t
          exact ⟨.inr t', fun q => congrArg (fun g => g q) ht.symm⟩ }
  have hΨ : (P.region f₁ η).IsWeight R fun χ s =>
      Φ χ s * P.weight (E.colouringIso.splits D) (E.cutSlits m) χ s := fun χ χ' s s' hχ hs =>
    congrArg₂ (· * ·) (hΦ hχ hs) (P.isWeight_weight _ f₁ η hχ hs)
  refine Eq.trans (congrArg (Region.sum _ φ R) (funext₂ fun χ s => ?_))
    (H.sum_eq hP hQ hγ hc hΨ)
  exact congrArg (_ * ·) (E.weight_eq h D m χ s)

end ColouredCutGraph.Restriction

end FurtherTheorems.GraphHQFT

end
