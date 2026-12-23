/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.OnModel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Value
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Lens

/-!
# The state sum for slits and other tracks of the coupons

A collar with loops is pushed in under the double of the page of each coupon.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.sum_slitWeight_withCouponTracks`: the state sum for
  slits at all strands.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar FieldTheoryResults.CutExterior
open FurtherTheory.GraphHQFT DefectTQFT.SurgeryHQFT
open FieldTheoryResults.Orbifold (faceMapping freeFaces)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ}
  [IsIdempotentComplete C] [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  [Nonempty R.Label] (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ)
  (T : ∀ c, Path x (P.map (P.graph.couponBase c)))

open scoped Classical in
/-- **The state sum for slits at all strands** does not change when the coupons get other tracks.
The loops at the bottoms of the coupons belong to the new tracks, those at the tops are free. -/
theorem sum_slitWeight_withCouponTracks (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {I : Type} {f : I → C(stdSimplex ℝ (Fin 3), P.space.W)}
    (hf : ∀ i q, f i q ∈ (𝓡∂ (2 + 1)).boundary P.space.W) {η : ∀ q, Path (P.map q) x}
    (hP : (P.region f η).IsRegular) {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k}
    (hΦ : SeesOnly f Φ) (m : ∀ r, SlitMap R (P.colouring.colour r)) {ℓ : P.space.W → Path x x}
    (hℓ : ∀ q, (∀ p, P.graph.corner (.inl p) ≠ q) → ℓ q = Path.refl x)
    (hℓ' : ∀ c, φ (FundamentalGroup.Concat.mk (ℓ (P.graph.corner (.inl (c, false))))) =
      (P.colouring.couponElem T c)⁻¹) :
    ((P.withCouponTracks T).region f fun q => (η q).trans (ℓ q.1)).sum φ R
        (fun χ s => Φ χ s * (P.withCouponTracks T).slitWeight m χ s) =
      (P.region f η).sum φ R fun χ s => Φ χ s * P.slitWeight m χ s := by
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨n, e, -⟩ := hP.isClosedPattern
  have : Finite (P.graph.Cell ⊕ I) := .of_equiv _ e
  have : Finite I := .of_injective (β := P.graph.Cell ⊕ I) Sum.inr Sum.inr_injective
  have : ∀ c, CompactSpace (wholeSegment (P.graph.size_pos c)).DoublePoint := fun c =>
    (wholeSegment (P.graph.size_pos c)).compactSpace_doublePoint
  have : T2Space D.bordism.carrier := D.bare.t2Space
  have hcov := isLensCover D hf
  obtain ⟨δ, hδ⟩ := hcov.exists_depth
  obtain ⟨g, ζ, hζ⟩ := exists_pathsDegree_extend (V := D.bordism) (D.preimage_graph_subset hP) φ
    (P.map.comp ((P.region f η).freeMap D.place)) fun q => η ((P.region f η).freeMap D.place q)
  let θ : ∀ z, Path (g z) x := fun z => (ζ z).trans (ℓ (D.place z))
  have hζθ : ∀ y, δ y = 0 →
      (ζ (D.bordism.inEnd y)).Homotopic (θ (D.bordism.inEnd y)) := fun y hy => by
    rw [show θ (D.bordism.inEnd y) = (ζ (D.bordism.inEnd y)).trans (Path.refl x) from
      congrArg (ζ (D.bordism.inEnd y)).trans (hℓ _ (corner_ne_of_depth hδ hy))]
    exact (Path.Homotopic.trans_refl _).symm
  have hrim : ∀ c i, ∃ a, (S.onModel D).mate a = none ∧
      (∀ q, faceMapping (S.onModel D) a q =
        D.bordism.inEnd (lensPlace D c ((P.graph.doublePattern c).tri i q))) ∧
      (S.onModel D).outgoing a = (P.graph.doublePattern c).positive i := fun c i => by
    obtain ⟨d, rfl⟩ := (wholeSegment (P.graph.size_pos c)).doubleIndex.surjective i
    obtain ⟨a, ha, hq, ho⟩ := exists_faceMapping_onModel (D := D) S hP c d
    refine ⟨a, ha, fun q => ?_, ho.trans (congrArg (wholeSegment (P.graph.size_pos c)).cellPositive
      ((wholeSegment (P.graph.size_pos c)).doubleIndex.symm_apply_apply d).symm)⟩
    rw [Segment.doublePattern_tri]
    exact hq q
  obtain ⟨U, η₁, hU, hUo, hUf, hin, -, hdeg, hsum⟩ := exists_lens_sum (V := D.bordism) (φ := φ)
    (T := S.onModel D) hcov hδ id (S.isGlued_onModel D) (S.isOriented_onModel D)
    (fun _ => faceMapping_onModel_cases hδ S) hrim g θ ζ hζθ
  -- the degrees of the collars
  set ρ := fun c => (holonomyDegree φ g η₁).comap
    (lensMap D.bordism P.graph.doublePattern (lensPlace D) c)
  let F : ∀ c, C((P.graph.doublePattern c).Space, D.cob.W) := fun c =>
    (lensInclusion D c).comp ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  let β : ∀ c z, Path (g (F c z)) x := fun c z => if z.1.2 = 0 then θ (F c z) else ζ (F c z)
  have hβ : ∀ c {a b}, a ∈ (P.graph.doublePattern c).ends → b ∈ (P.graph.doublePattern c).ends →
      ∀ p : Path a b, (ρ c).deg p = holonomy φ (g.comp (F c)) (β c a) (β c b) p :=
    fun c a b ha hb p => hdeg c (F c) (fun _ => rfl) (β c)
      (fun z hz => (if_pos hz : β c z = _) ▸ .refl _) (fun z hz => by
        by_cases h0 : z.1.2 = 0
        · rw [show β c z = θ (F c z) from if_pos h0]
          exact (hζθ _ ((hδ.eq c z.1.1).trans (by rw [← hz, h0, zero_div]))).symm
        · exact (if_neg h0 : β c z = ζ (F c z)) ▸ .refl _) ha hb p
  have hin₀ : ∀ c {a}, a ∈ range (P.graph.doublePattern c).inner → β c a = θ (F c a) := by
    rintro c _ ⟨y, rfl⟩
    exact if_pos rfl
  have hρ : ∀ c {a b}, a ∈ range (P.graph.doublePattern c).inner →
      b ∈ range (P.graph.doublePattern c).inner → ∀ p : Path a b, (ρ c).deg p =
        (holonomyDegree φ g θ).deg (p.map ((lensInclusion D c).continuous.comp
          (continuous_fst.comp continuous_subtype_val))) := fun c a b ha hb p =>
    (hβ c (.inl ha) (.inl hb) p).trans
      (congrArg₂ (holonomy φ (g.comp (F c)) · · p) (hin₀ c ha) (hin₀ c hb))
  have hg : ∀ c, colourDeg (ρ c) ((P.graph.doublePattern c).collarSystem id)
      ((wholeSegment (P.graph.size_pos c)).edgePoint [] (.inl false)) =
        P.colouring.couponElem T c := fun c => by
    obtain ⟨a, b, p, h, hp, ha, hb⟩ := exists_colourDeg_privateEdge (ρ c) false
    have ha' : a.1.1 = _ := (congrArg (fun z => z.1.1) p.source).symm.trans (hp 0)
    have hb' : b.1.1 = _ := (congrArg (fun z => z.1.1) p.target).symm.trans (hp 1)
    have hpole : D.place (F c a) = P.graph.corner (.inl (c, false)) :=
      (place_lensPlace D c a.1.1).trans (ha' ▸ P.graph.sheetDouble_doublePole c false)
    have hβa : β c a = (ζ (F c a)).trans (ℓ (D.place (F c a))) := if_pos ha
    have hβb : β c b = ζ (F c b) := if_neg (by rw [hb]; exact one_ne_zero)
    rw [h, hβ c ((P.graph.doublePattern c).mem_ends_iff.2 (.inl ha))
      ((P.graph.doublePattern c).mem_ends_iff.2 (.inr ?_)), hβa, hβb]
    · refine (holonomy_congr φ (g.comp (F c)) (.refl _) (Path.Homotopic.trans_refl _).symm
        (.refl _)).trans ((holonomy_trans_loops φ (g.comp (F c)) _ _ _ _ p).trans ?_)
      have h₁ : holonomy φ (g.comp (F c)) (ζ (F c a)) (ζ (F c b)) p = 1 :=
        (pathsDegree φ g ζ).deg_eq_one_of_const (p.map (F c).continuous) fun t =>
          congrArg (lensInclusion D c) ((hp t).trans ha'.symm)
      have h₂ : φ (FundamentalGroup.Concat.mk (Path.refl x)) = 1 := map_one φ
      rw [hpole, hℓ', inv_inv, h₁, h₂, mul_one, mul_one]
    · rw [hb, hb', moved_doublePole]
      rfl
  -- the weights
  let X₀ : (D.cob.W → R.Label) → P.space.W → R.Label := fun χ =>
    extend D.place χ fun _ => Classical.arbitrary R.Label
  let Y₀ : (D.cob.W → ℕ) → P.space.W → ℕ := fun s => extend D.place s fun _ => 0
  let Φ₁ : (D.bordism.carrier → R.Label) → (D.bordism.carrier → ℕ) → k := fun χ s =>
    Φ (X₀ χ) (Y₀ s) * ∏ r, P.strandWeight m (X₀ χ) r
  have hX₀ : ∀ {χ χ' : D.cob.W → R.Label}, EqOn χ χ' (lensRest D.bordism δ) →
      ∀ {q}, (∃ w ∈ lensRest D.bordism δ, D.place w = q) → X₀ χ q = X₀ χ' q := by
    rintro χ χ' h _ ⟨w, hw, rfl⟩
    exact (D.injective_place.extend_apply _ _ w).trans
      ((h hw).trans (D.injective_place.extend_apply _ _ w).symm)
  have hY₀ : ∀ {s s' : D.cob.W → ℕ}, EqOn s s' (lensRest D.bordism δ) →
      ∀ {q}, (∃ w ∈ lensRest D.bordism δ, D.place w = q) → Y₀ s q = Y₀ s' q := by
    rintro s s' h _ ⟨w, hw, rfl⟩
    exact (D.injective_place.extend_apply _ _ w).trans
      ((h hw).trans (D.injective_place.extend_apply _ _ w).symm)
  have hΦ₁ : IsRimFunctional (lensRest D.bordism δ) Φ₁ := fun χ χ' s s' h h' =>
    congrArg₂ (· * ·) (hΦ (fun i l => hX₀ h (exists_mem_lensRest hδ i _))
      fun i => hY₀ h' (exists_mem_lensRest hδ i _)) (Finset.prod_congr rfl fun r _ => by
        have e := fun u => hX₀ h (exists_slitSide_mem_lensRest hδ r u)
        rw [strandWeight, strandWeight, e, e])
  have key := hsum R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
    (PivotalCategoryB.categoryDim k (R.S 1)) hc
    (fun _ l _ => FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ l) Φ₁ hΦ₁
    fun c μ ν => pageWeight hγ cr m (P.colouring.hom c) (P.graph.size_pos c)
      (fun b z => μ (doublePoint (P.graph.size_pos c) b z))
      fun b z => ν (doublePoint (P.graph.size_pos c) b z)
  have hold := D.sum_eq (φ := φ) (R := R) hP hγ hc hU hUo
    (fun h => (Set.ext_iff.1 hUf h).trans (S.mem_freeFaces_onModel D h)) (η := ζ) hζ (θ := η₁)
    (fun z i l h => by
      let y := D.endHomeomorph.symm ⟨_, mem_iUnion.2 ⟨i, mem_range_self (stdSimplex.vertex l)⟩⟩
      obtain rfl : D.bordism.inEnd y = z := D.injective_place
        ((congrArg Subtype.val (D.endHomeomorph.apply_symm_apply _)).trans h.symm)
      exact (hin y).symm) (Ψ := fun χ s => Φ χ s * P.slitWeight m χ s)
    fun χ χ' s s' h h' => congrArg₂ (· * ·) (hΦ (fun t => h (.inr t)) fun t => h' (.inr t))
      (P.slitWeight_congr m (fun i => h (.inl i)) fun i => h' (.inl i))
  have hnew := D.sum_trans_loops (φ := φ) (R := R) hP hγ hc (S.isGlued_onModel D)
    (S.isOriented_onModel D) (S.mem_freeFaces_onModel D) hζ ℓ (θ := θ) (fun _ _ _ _ => .refl _)
    (Ψ := fun χ s => Φ χ s * (P.withCouponTracks T).slitWeight m χ s)
    fun χ χ' s s' h h' => congrArg₂ (· * ·) (hΦ (fun t => h (.inr t)) fun t => h' (.inr t))
      ((P.withCouponTracks T).slitWeight_congr m (fun i => h (.inl i)) fun i => h' (.inl i))
  have hnew' := systemSumWith_congr (S.onModel D) (holonomyDegree φ g θ) R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1))
    fun χ s hχ hs => (congrArg (Φ (X₀ χ) (Y₀ s) * ·)
      (slitWeight_withCouponTracks_extend T hP hc S m hρ hg hχ hs)).trans (mul_assoc _ _ _).symm
  have hold' := congrArg (systemSumWith (holonomyDegree φ g η₁) U R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1)))
    (funext₂ fun χ s => (mul_assoc (Φ (X₀ χ) (Y₀ s)) _ _).trans (congrArg (Φ (X₀ χ) (Y₀ s) * ·)
      (slitWeight_extend D m χ s
        (fun _ => Classical.arbitrary R.Label) fun _ => 0).symm))
  refine hnew.trans (hnew'.trans (Eq.trans (congrArg _ (funext₂ fun χ s => congrArg (Φ₁ χ s * ·)
    (Finset.prod_congr rfl fun c _ => ?_))) (key.symm.trans (hold'.trans hold.symm))))
  -- the two readings differ by the instances of membership alone
  refine congrArg (fun F => collarKernel ((P.graph.doublePattern c).collarSystem id) {z | z.1.2 = 0}
    (ρ c) R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
    (PivotalCategoryB.categoryDim k (R.S 1)) F _ _) (funext₂ fun μ ν => ?_)
  simp only [Finset.piecewise]

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end
