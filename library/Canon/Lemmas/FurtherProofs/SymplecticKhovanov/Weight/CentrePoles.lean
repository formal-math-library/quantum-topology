/-
The index of a disc over the bigon with one pole on whose centre functions vanish.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.GenericPoints
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotConditions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularSections

/-!
# Poles and conditions on the centre

Let functions vanish on the centre of discs over translates of the bigon, and let these conditions
be cut out transversally.  For almost every phase and height the two conditions on one pole of this
kind are independent of them, so the index of such a disc is at least the number of all the real
conditions.  If one of the functions is that of the poles, the pole lies at the centre.

## Main results

* `SeidelSmith.PointCondition.exists_nhds_ae_le_index`: the bound for values of a mean.
* `SeidelSmith.IsSuspension.ae_le_index`: **the bound for discs with one pole.**
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

section Centre

open PointCondition

variable {d k l : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : Type*} [Fintype κ]
  {g : κ → PointCondition d X} {h : MeanCondition d X k} {Q : Set (Fin k → ℝ)}
  {Θ : (Fin k → ℝ) → Fin l → ℝ}

/-- **Near a disc with regular conditions on the centre** almost every value of a smooth function of
a mean is independent of them, so the index of the discs with this value is not small. -/
theorem PointCondition.exists_nhds_ae_le_index [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hu : IsDiscBetween Tα Tβ J x y u)
    (hug : ∀ i, stripForm u centre ∈ (g i).fibre 0) (hreg : AreRegularAt g p Tα Tβ J x y u)
    (hc : h.IsDefinedAt (stripForm u)) (hQ : IsOpen Q) (hΘ : ContDiffOn ℝ ∞ Θ Q)
    (huQ : h.value (stripForm u) ∈ Q) :
    ∃ N ∈ 𝓝 u, ∀ᵐ c : Fin l → ℝ, ∀ w ∈ N, IsDiscBetween Tα Tβ J x y w →
      (∀ i, stripForm w centre ∈ (g i).fibre 0) → Θ (h.value (stripForm w)) = c →
        ∀ n, IsRegularOfIndex p Tα Tβ J x y w n → 2 * Fintype.card κ + l ≤ n := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := hT.exists_sectionChart hJ p hu.left_mem hu.right_mem
    hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hD, hv, -⟩ := h.contDiffOn_value (p := p) hp hp' hΦ
  let P := EuclideanSpace ℝ (Fin 0)
  obtain ⟨hD', hv', hd'⟩ := contDiffOn_centreValues (P := P) hΦ hp hp' g
  set v := fun η : StripSections d p => h.value fun q => Φ (q, CR.rep η q)
  set a := fun η : StripSections d p => centreValues g Φ ((0 : P), η)
  have hi : ContDiff ℝ ∞ fun η : StripSections d p => ((0 : P), η) :=
    contDiff_const.prodMk contDiff_id
  have hval : ∀ {w} {η : StripSections d p}, IsSectionOf Φ ρ η w → h.value (stripForm w) = v η :=
    fun hη => h.value_congr fun q hq => hη.2 _ (h.support_subset_strip hq)
  have hcen : ∀ {w} {η : StripSections d p}, IsSectionOf Φ ρ η w →
      (∀ i, stripForm w centre ∈ (g i).fibre 0) → a η = 0 := fun hη hw => funext fun i =>
    (congrArg (g i).toFun (hη.2 centre centre_mem_strip)).symm.trans (hw i).2
  have hξ' : ((0 : P), ξ) ∈ centreDomain P p g Φ V := fun i =>
    ⟨hΦ.rep_mem_source hξ centre_mem_strip, by
      rw [mem_preimage, ← hξ.2 centre centre_mem_strip]
      exact (hug i).1⟩
  have hder : ∀ v, fderiv ℝ a ξ v = fun i => (g i).form (Φ (centre, CR.rep ξ centre))
      (GLUB.fibreDeriv Φ (centre, CR.rep ξ centre) (CR.rep v centre)) := fun v =>
    (DFunLike.congr_fun (((hv'.contDiffAt (hD'.mem_nhds hξ')).differentiableAt
      (by simp)).hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right (0 : P) ξ)).fderiv v).trans
        (hd' _ hξ' (0, v))
  obtain ⟨N, hN, hae⟩ := exists_nhds_ae_surjective_level hp hp' hT hJ hfred hu hΦ hξ
    ((hv.continuousOn.isOpen_inter_preimage hD hQ).inter (hD'.preimage hi.continuous))
    (hv'.comp hi.contDiffOn fun η hη => hη.2)
    ⟨⟨fun q hq => ⟨hΦ.rep_mem_source hξ (h.support_subset_strip hq),
      hξ.2 q (h.support_subset_strip hq) ▸ hc q hq⟩, (hval hξ ▸ huQ : v ξ ∈ Q)⟩, hξ'⟩ (fun z => by
      obtain ⟨v, hv⟩ := hreg Φ Ψ V W ρ R hΦ ξ hξ z
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
      exact ⟨v, Prod.ext h1 ((hder v).trans (hξ.2 centre centre_mem_strip ▸ h2))⟩)
    (volume : Measure (Fin l → ℝ)) (hΘ.comp (hv.mono fun η hη => hη.1.1) fun η hη => hη.1.2)
  refine ⟨N, hN, hae.mono fun c hc w hw hwd hwg hwc n hn => ?_⟩
  obtain ⟨η, -, hη, hs⟩ := hc w hw hwd
  have h1 := hn.finrank_le hΦ hη (Λ := ((fderiv ℝ a η).prod (fderiv ℝ (Θ ∘ v) η)).toLinearMap)
    (hs ((hcen hη hwg).trans (hcen hξ hug).symm) ((congrArg Θ (hval hη)).symm.trans hwc))
  rwa [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun,
    Finset.sum_const, Complex.finrank_real_complex, smul_eq_mul, Finset.card_univ, mul_comm] at h1

end Centre

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {O : Set X} {O' : Set (X × PlanePair)} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : ℝ → X → X} {L₀ L₁ : Set X} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **The index of the discs over translates of the bigon** with one pole and conditions on the
centre, for almost every phase and height. -/
theorem IsSuspension.ae_le_index [T2Space X] [SecondCountableTopology X] {κ : Type*} [Fintype κ]
    {g : κ → PointCondition (d + (1 + 1)) (X × PlanePair)}
    (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
    (hO : Disjoint (Prod.fst ⁻¹' O) O') (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
    (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A)
    (hfred : HasFredholmDiscs p (restingSet L₀) (movingSet F L₁) A)
    [Countable ↥(restingSet L₀ ∩ movingSet F L₁)]
    (hz : ∀ x ∈ restingSet L₀ ∩ movingSet F L₁, ¬(x.1 ∈ O ∧ f x.1 = 0))
    (hreg : ∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      (∃ θ, IsOverBigon θ w) → (∀ i, stripForm w PointCondition.centre ∈ (g i).fibre 0) →
        PointCondition.AreRegularAt g p (restingSet L₀) (movingSet F L₁) A x y w) :
    ∀ᵐ c : Fin 2 → ℝ, ∀ {x y w n}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      (∀ i, stripForm w PointCondition.centre ∈ (g i).fibre 0) →
        w ∈ movedSections O ((1 + c 0 * Complex.I : ℂ) • f) (c 1) univ →
          IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y w n →
            2 * Fintype.card κ + 2 ≤ n := by
  have key : ∀ x y : ↥(restingSet L₀ ∩ movingSet F L₁), ∀ᵐ c : Fin 2 → ℝ, ∀ w ∈ {w |
      IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) y w ∧
        (∃ θ, IsOverBigon θ w) ∧ (∀ i, stripForm w PointCondition.centre ∈ (g i).fibre 0) ∧
          ∃ q : ℂ × ℂ, HasResidue (Prod.fst ⁻¹' O) (f ∘ Prod.fst) (stripForm w) q.1 q.2 ∧
            q.2.re ≠ 0},
        w ∈ poleDiscs (Prod.fst ⁻¹' O) ((1 + c 0 * Complex.I : ℂ) • (f ∘ Prod.fst)) bigonPlace (c 1)
          univ → ∀ n, IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) y w
            n → 2 * Fintype.card κ + 2 ≤ n := by
    intro x y
    refine ae_forall_mem_of_nhdsWithin fun u hu => ?_
    obtain ⟨hud, ⟨θ, hθ⟩, hug, q, hq, hq0⟩ := hu
    have hf' := IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO
    obtain ⟨e, he, hes, heC⟩ := exists_isGermOff_bigonTime (A := A)
      (hθ.bigonPlace_eq PointCondition.centre_mem_strip).1
        {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0}
    obtain ⟨h, hh⟩ := (IsSheared.isPlaceFunction hA fun ζ => hf (bend ζ)).exists_isGermOff hf' hJ.1
      hud.isHolomorphicDisk hq ⟨((hq.eq_zero_iff _ (Ioo_subset_Icc_self hq.re_mem)).2 rfl).1,
        (hθ.bigonPlace_eq ⟨Ioo_subset_Icc_self hq.re_mem, mem_univ _⟩).1⟩ 0
      (Complex.basisOneI.equivFunL : ℂ →L[ℝ] Fin 2 → ℝ)
      (Complex.basisOneI.equivFunL : ℂ →L[ℝ] Fin 2 → ℝ) he hes heC
    simp only [sub_zero] at hh
    have hnear : h.IsGermAt
        {w | IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) y w}
        (poleValues (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace fun w => ![bigonTime w]) u :=
      hh.isGermAt (isNearOff_nhds hf'.isClosed
        ((hud.isWhitneyDisk.1 StripPath.bottomPoint rfl).symm ▸ hz x x.2)
        ((hud.isWhitneyDisk.2.1 StripPath.topPoint rfl).symm ▸ hz y y.2))
          fun w hw => hw.isHolomorphicDisk
    obtain ⟨N, hN, hae⟩ := PointCondition.exists_nhds_ae_le_index hp hp' hT hJ hfred hud hug
      (hreg hud ⟨θ, hθ⟩ hug) hnear.1 isOpen_phaseValues
      (contDiffOn_phaseValues (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 0 → ℝ))) (by
        rwa [← hnear.2.self_of_nhdsWithin hud, mem_ofPred_eq, poleValues, splitValues_append,
          hq.residueAlong_eq, Pi.one_apply, mul_one])
    refine ⟨_, Filter.inter_mem self_mem_nhdsWithin (Filter.inter_mem
      (mem_nhdsWithin_of_mem_nhds hN) (nhdsWithin_mono u (fun w hw => hw.1) hnear.2)),
        hae.mono fun c hc w ⟨hwM, hwN, hwh⟩ hwP n hn => hc w hwN hwM.1 hwM.2.2.1 ?_ n hn⟩
    obtain ⟨s, r, -, -, hc'⟩ := exists_splitValues_eq (C := fun w => ![bigonTime w])
      (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 0 → ℝ)) hwP
    exact (congrArg _ hwh).symm.trans (hc'.trans (funext fun i => by fin_cases i <;> rfl))
  refine (ae_all_iff.2 fun x => ae_all_iff.2 fun y => key x y).mono
    fun c hc x y w n hw hwg hwP hn =>
      hc ⟨x, hw.left_mem⟩ ⟨y, hw.right_mem⟩ w ⟨hw, hwP.2, hwg, ?_⟩ hwP.1 n hn
  obtain ⟨a, s, r, -, h, -⟩ := hwP.1
  exact ⟨(a, _), h.of_const_smul (f := f ∘ Prod.fst) (one_add_mul_I_ne_zero (c 0)), by
    simpa using h.ne_zero⟩

end SeidelSmith
