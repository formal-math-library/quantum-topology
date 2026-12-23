/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Homotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Whole
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FittedRim

/-!
# The state sum of the exterior under an isomorphism

An isomorphism of `G`-graphs carries the exterior of the one graph to that of the other, up to an
isotopy.  The state sums are equal for weights that correspond.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.Fitting.sum_eq`
-/

open Set CategoryTheory TensorCat HQFT.StateSum
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open scoped Manifold

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening.Fitting

open FurtherTheory.GraphHQFT (GGraph)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {f : P.Iso Q} (F : Fitting f)
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Q.graph.supportᶜ, X)}
  {η : ∀ q, Path (g q) x} {θ : ∀ w, Path (g.comp (F.offGraph 0) w) x}
  (hθ : ∀ w, (θ w).Homotopic (((F.homotopy.evalAt w).map g.continuous).trans (η (F.offGraph 1 w))))
  {ι ι' κ : Type} {r : ι → C(stdSimplex ℝ (Fin 3), P.space.W)}
  {s : ι' → C(stdSimplex ℝ (Fin 3), Q.space.W)} {t : κ → C(stdSimplex ℝ (Fin 3), P.space.W)}
  (ht : ⋃ i, range (t i) = P.graph.exterior ∩ (𝓡∂ (2 + 1)).boundary P.space.W)

/-- **The exterior of the one graph as a part of the exterior of the other.** -/
def part : (P.graph.region (g.comp (F.offGraph 0)) θ (Sum.elim r t)).Part
    (Q.graph.region g η (Sum.elim s fun i => (F.moveMap 1).comp (t i))) φ :=
  Region.Part.ofHomotopy (F.move 1) (F.isHomeomorph_move 1).continuous.continuousOn
    (F.isHomeomorph_move 1).injective.injOn
    (fun _ hw => F.image_exterior.le (mem_image_of_mem _ hw))
    (fun q hq _ => F.isLocalCycleAt_restrict 1 (A := P.graph.exterior) (q := q) fun hb => hq <| by
      obtain ⟨i, p, h⟩ := mem_iUnion.1 (ht.ge ⟨q.2, hb⟩)
      exact mem_iUnion.2 ⟨.inr i, p, h⟩)
    (fun _ _ hw => (F.offGraph 1 ⟨_, hw⟩).2)
    { toFun := fun z => g (F.homotopy (z.1, Region.offInclusion z.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun w => congrArg g (F.homotopy.map_zero_left _)
      map_one_left := fun w => congrArg g (F.homotopy.map_one_left _) }
    fun q i l _ => hθ (Region.offInclusion q)

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [Nonempty R.Label]

include ht in
/-- **The state sum does not change under an isomorphism** if the weights correspond. -/
theorem sum_eq (hF : ∀ u, ∀ w ∈ P.graph.body, w ∈ (𝓡∂ (2 + 1)).boundary P.space.W →
      F.move u w = f.toDiffeomorph w)
    (hθ₁ : ∀ w : ↥P.graph.supportᶜ, (w : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W →
      (θ w).Homotopic (η (F.offGraph 0 w)))
    (hθ₂ : ∀ w : ↥P.graph.supportᶜ, (w : P.space.W) ∉ (𝓡∂ (2 + 1)).boundary P.space.W →
      (θ w).Homotopic (((F.homotopy.evalAt w).map g.continuous).trans (η (F.offGraph 1 w))))
    (hs : ∀ i q, s i q ∈ Q.graph.body) {e : ι ≃ ι'} (he : ∀ i q, s (e i) q = F.move 1 (r i q))
    {t' : κ → C(stdSimplex ℝ (Fin 3), Q.space.W)} (ht' : ∀ i q, t' i q = f.toDiffeomorph (t i q))
    (hP : (P.graph.region (g.comp (F.offGraph 0)) θ (Sum.elim r t)).IsRegular)
    (hQ : (Q.graph.region g η (Sum.elim s t')).IsRegular)
    (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {Ψ : (P.space.W → R.Label) → (P.space.W → ℕ) → k}
    {Ψ' : (Q.space.W → R.Label) → (Q.space.W → ℕ) → k}
    (hΨ : (P.graph.region (g.comp (F.offGraph 0)) θ (Sum.elim r t)).IsWeight R Ψ)
    (hΨ' : (Q.graph.region g η (Sum.elim s t')).IsWeight R Ψ')
    (h : ∀ ⦃χ χ' n n'⦄,
      (∀ i m, χ (r i (sideMiddlePoint m)) = χ' (s (e i) (sideMiddlePoint m))) →
      (∀ i m, χ (t i (sideMiddlePoint m)) = χ' (t' i (sideMiddlePoint m))) →
      (∀ i, n (r i stdSimplex.barycenter) = n' (s (e i) stdSimplex.barycenter)) →
      (∀ i, n (t i stdSimplex.barycenter) = n' (t' i stdSimplex.barycenter)) →
        Ψ χ n = Ψ' χ' n') :
    (Q.graph.region g η (Sum.elim s t')).sum φ R Ψ' =
      (P.graph.region (g.comp (F.offGraph 0)) θ (Sum.elim r t)).sum φ R Ψ := by
  obtain rfl : t' = fun i => (F.moveMap 0).comp (t i) :=
    funext fun i => ContinuousMap.ext fun q => (ht' i q).trans (F.move_zero _).symm
  obtain ⟨η', h₁, h₂⟩ := F.exists_paths g η
  obtain ⟨K⟩ := F.nonempty_rimIsotopy hF h₁ h₂ hs ht (fun i l => hQ.vertex_notMem (.inl i) l)
    fun i l => hP.vertex_notMem (.inr i) l
  have hθ : ∀ w, (θ w).Homotopic
      (((F.homotopy.evalAt w).map g.continuous).trans (η' (F.offGraph 1 w))) := fun w => by
    by_cases hw : (w : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W
    · exact (hθ₁ w hw).trans (h₁ w hw)
    · have hb := h₂ (F.offGraph 1 w) fun h => hw ((F.move_mem_boundary_iff 1).1 h)
      rw [hb]
      exact hθ₂ w hw
  let D := F.part (φ := φ) hθ (r := r) (s := s) ht
  have hD : D.IsWhole :=
    { carrier_subset := F.image_exterior.ge
      exists_face := by
        rintro (i | i)
        exacts [⟨.inl (e i), he i⟩, ⟨.inr i, fun _ => rfl⟩]
      face_cases := by
        rintro (i | i)
        · obtain ⟨i, rfl⟩ := e.surjective i
          exact ⟨.inl i, he i⟩
        · exact ⟨.inr i, fun _ => rfl⟩ }
  refine ((K.sum_eq (fun χ χ' n n' hχ hn => ?_) hQ hγ hc hΨ' fun χ χ' n n' hχ hn => ?_).symm.trans
    (hD.sum_eq hP (K.isRegular hQ) hγ hc hΨ))
  · exact (h (χ := χ' ∘ F.move 1) (n := n' ∘ F.move 1)
      (fun i m => (congrArg χ' (he i _)).symm.trans (hχ (.inl (e i)) m).symm)
      (fun i m => (hχ (.inr i) m).symm)
      (fun i => (congrArg n' (he i _)).symm.trans (hn (.inl (e i))).symm)
      fun i => (hn (.inr i)).symm).symm
  · refine hΨ (fun i m => ?_) fun i => ?_
    · obtain i | i := i
      exacts [(congrArg χ (he i _)).symm.trans ((hχ (.inl (e i)) m).trans (congrArg χ' (he i _))),
        hχ (.inr i) m]
    · obtain i | i := i
      exacts [(congrArg n (he i _)).symm.trans ((hn (.inl (e i))).trans (congrArg n' (he i _))),
        hn (.inr i)]

end FurtherTheorems.GraphHQFT.Thickening.Fitting

end
