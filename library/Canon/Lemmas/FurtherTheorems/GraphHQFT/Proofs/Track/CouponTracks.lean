/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Choice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Paths
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Linear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.LensSum

/-!
# The state sum for other tracks of the coupons

The state sum of a coloured graph with cut arcs does not change when the coupons get other tracks
and their morphisms are moved by the elements by which the tracks differ.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.value_withCouponTracks`: its state sum.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.value_eq_of_homotopic_off_top`: the paths at the tops of
  the coupons do not matter.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FieldTheoryResults.DeltaSurface
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ}
  [IsIdempotentComplete C] [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  [Nonempty R.Label] (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ)
  (T : ∀ c, Path x (P.map (P.graph.couponBase c))) (D : P.Splits R) (m : P.CutSlits R)

open scoped Classical in
/-- The state sum, for each choice of summands of the colours of the uncut arcs. -/
theorem value_eq_sum {I : Type} (f : I → C(stdSimplex ℝ (Fin 3), P.space.W))
    (η : ∀ q, Path (P.map q) x) (Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k) :
    P.value D m f η Φ = ∑ κ : ∀ r, (D r).ι, (P.region f η).sum φ R
      fun χ s => Φ χ s * P.slitWeight (P.slits D m κ) χ s := by
  have h := Region.sum_sum_mul (P := P.region f η) (φ := φ) (R := R)
    (Finset.univ : Finset (∀ r, (D r).ι)) (fun _ => 1)
    fun κ χ s => Φ χ s * P.slitWeight (P.slits D m κ) χ s
  simp only [one_mul] at h
  rw [← h]
  exact congrArg ((P.region f η).sum φ R) (funext₂ fun χ s => Finset.mul_sum _ _ _)

/-- The state sum for other tracks of the coupons, with the loops at the bottoms of the coupons that
belong to them and with any loops at the tops. -/
theorem value_withCouponTracks_trans (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {I : Type}
    {f : I → C(stdSimplex ℝ (Fin 3), P.space.W)}
    (hf : ∀ i q, f i q ∈ (𝓡∂ (2 + 1)).boundary P.space.W) {η : ∀ q, Path (P.map q) x}
    (hP : (P.region f η).IsRegular) {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k}
    (hΦ : SeesOnly f Φ) {ℓ : P.space.W → Path x x}
    (hℓ : ∀ q, (∀ p, P.graph.corner (.inl p) ≠ q) → ℓ q = Path.refl x)
    (hℓ' : ∀ c, φ (FundamentalGroup.Concat.mk (ℓ (P.graph.corner (.inl (c, false))))) =
      (P.colouring.couponElem T c)⁻¹) :
    (P.withCouponTracks T).value D m f (fun q => (η q).trans (ℓ q.1)) Φ = P.value D m f η Φ :=
  ((P.withCouponTracks T).value_eq_sum D m _ _ _).trans
    ((Finset.sum_congr rfl fun κ _ =>
      P.sum_slitWeight_withCouponTracks T hc hf hP hΦ (P.slits D m κ) hℓ hℓ').trans
        (P.value_eq_sum D m _ _ _).symm)

/-- **The state sum does not change when the coupons get other tracks** and their morphisms are
moved along. -/
theorem value_withCouponTracks (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {I : Type}
    {f : I → C(stdSimplex ℝ (Fin 3), P.space.W)}
    (hf : ∀ i q, f i q ∈ (𝓡∂ (2 + 1)).boundary P.space.W) {η η' : ∀ q, Path (P.map q) x}
    (hP : (P.region f η).IsRegular)
    (hη : ∀ v, (η ⟨P.graph.corner v, P.graph.corner_mem v⟩).Homotopic (P.colouring.cornerPath v))
    (hη' : ∀ v, (η' ⟨P.graph.corner v, P.graph.corner_mem v⟩).Homotopic
      ((P.withCouponTracks T).colouring.cornerPath v))
    (hηf : ∀ i l h, (η' ⟨f i (stdSimplex.vertex l), h⟩).Homotopic (η ⟨_, h⟩))
    {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΦ : SeesOnly f Φ) :
    (P.withCouponTracks T).value D m f η' Φ = P.value D m f η Φ := by
  have hreg : ((P.withCouponTracks T).region f fun q => (η q).trans (P.poleLoop T q.1)).IsRegular :=
    hP.withMap hP.graph_inter_subset hP.vertex_notMem
  refine (value_eq_of_homotopic hreg hc (fun v => ?_) (fun q i l hq => ?_) hΦ).trans
    (P.value_withCouponTracks_trans T D m hc hf hP hΦ (fun _ => P.poleLoop_of_ne T)
      fun c => P.class_poleLoop T (c, false))
  · exact ((hη v).hcomp (.refl _)).trans ((P.cornerPath_withCouponTracks T v).symm.trans
      (hη' v).symm)
  · obtain ⟨q, hq'⟩ := q
    obtain rfl : q = f i (stdSimplex.vertex l) := hq
    refine .trans ?_ (hηf i l hq').symm
    rw [P.poleLoop_of_ne T fun p h => ?_]
    · exact .trans_refl _
    · obtain ⟨_, _, h, -⟩ := P.graph.exists_of_corner_mem_boundary (v := .inl p) (h ▸ hf i _)
      exact nomatch h

open scoped Classical in
/-- **The state sum does not depend on the paths at the tops of the coupons.** -/
theorem value_eq_of_homotopic_off_top (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {I : Type}
    {f : I → C(stdSimplex ℝ (Fin 3), P.space.W)}
    (hf : ∀ i q, f i q ∈ (𝓡∂ (2 + 1)).boundary P.space.W) {η η' : ∀ q, Path (P.map q) x}
    (hP : (P.region f η).IsRegular)
    (hη : ∀ v, (∀ c, v ≠ .inl (c, true)) →
      (η ⟨P.graph.corner v, P.graph.corner_mem v⟩).Homotopic (η' _))
    (hηf : ∀ i l h, (η ⟨f i (stdSimplex.vertex l), h⟩).Homotopic (η' ⟨_, h⟩))
    {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΦ : SeesOnly f Φ) :
    P.value D m f η' Φ = P.value D m f η Φ := by
  have hT : ∀ c, φ (FundamentalGroup.Concat.mk (Path.refl x)) =
      (P.colouring.couponElem P.colouring.couponTrack c)⁻¹ := fun c => by
    rw [CutGraph.Colouring.couponElem, FurtherTheory.GraphHQFT.quot_self, inv_one]
    exact map_one φ
  have hmem : ∀ {q c}, P.graph.corner (.inl (c, true)) = q → q ∈ P.graph.supportᶜ :=
    fun h => h ▸ P.graph.corner_mem _
  let ℓ : P.space.W → Path x x := fun q =>
    if h : ∃ c, P.graph.corner (.inl (c, true)) = q then
      (η ⟨q, hmem h.choose_spec⟩).symm.trans (η' ⟨q, hmem h.choose_spec⟩) else Path.refl x
  have hℓ : ∀ q (hq : q ∈ P.graph.supportᶜ), ((∀ c, P.graph.corner (.inl (c, true)) ≠ q) →
      (η ⟨q, hq⟩).Homotopic (η' ⟨q, hq⟩)) →
      ((η ⟨q, hq⟩).trans (ℓ q)).Homotopic ((η' ⟨q, hq⟩).trans (Path.refl x)) := fun q hq h => by
    by_cases hc : ∃ c, P.graph.corner (.inl (c, true)) = q
    · rw [show ℓ q = _ from dif_pos hc]
      refine Path.Homotopic.Quotient.eq.1 ?_
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    · rw [show ℓ q = _ from dif_neg hc]
      exact (h fun c hq => hc ⟨c, hq⟩).hcomp (.refl _)
  have h₁ := P.value_withCouponTracks_trans _ D m hc hf hP hΦ (ℓ := ℓ)
    (fun q hq => dif_neg fun ⟨c, h⟩ => hq _ h) fun c => by
      rw [show ℓ (P.graph.corner (.inl (c, false))) = Path.refl x from
        dif_neg fun ⟨c', h⟩ => nomatch P.graph.corner_injective h]
      exact hT c
  have h₂ := P.value_withCouponTracks_trans _ D m hc hf
    (η := η') (hP.withMap hP.graph_inter_subset hP.vertex_notMem) hΦ (ℓ := fun _ => Path.refl x)
    (fun _ _ => rfl) hT
  have hreg : ((P.withCouponTracks P.colouring.couponTrack).region f fun q =>
      (η q).trans (ℓ q.1)).IsRegular := hP.withMap hP.graph_inter_subset hP.vertex_notMem
  refine h₂.symm.trans (Eq.trans ?_ h₁)
  refine value_eq_of_homotopic (P := P.withCouponTracks P.colouring.couponTrack)
    (η' := fun q => (η' q).trans (Path.refl x)) hreg hc
    (fun v => hℓ _ _ fun h => hη v fun c hv => h c (congrArg _ hv).symm) (fun q i l hq => ?_) hΦ
  obtain ⟨q, hq'⟩ := q
  obtain rfl : q = f i (stdSimplex.vertex l) := hq
  exact hℓ _ _ fun _ => hηf i l hq'

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end
