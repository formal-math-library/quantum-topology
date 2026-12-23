/-
Almost every value of a smooth function of a mean is regular on regular holomorphic discs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.RegularValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Continuity
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Functional
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Members

/-!
# Regular values of means

Near a regular holomorphic disc the discs form a manifold, on which the mean of conditions is a
smooth function.  So almost every value of a smooth function of the mean is regular: there the
derivative of this function gives conditions that are cut out transversally.

## Main definitions

* `SeidelSmith.MeanCondition.map L`: linear functions of the conditions.

## Main results

* `SeidelSmith.MeanCondition.ae_exists_isRegularAt`,
  `SeidelSmith.MeanCondition.ae_exists_isRegularAt_level`: almost every value is regular, also on
  the discs on which other conditions are regular.
* `SeidelSmith.MeanCondition.IsRegularAt.le_index`: regular conditions are at most as many as the
  index.
-/

open Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf IsRegularDisc linearisation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith.MeanCondition

variable {d k l : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  (h : MeanCondition d X k)

/-- The conditions that are linear functions of given ones. -/
def map (L : (Fin k → ℝ) →L[ℝ] (Fin l → ℝ)) : MeanCondition d X l :=
  { h with
    coeff := fun q => L.comp (h.coeff q)
    continuous_coeff := continuous_const.clm_comp h.continuous_coeff }

/-- The mean of linear functions of the conditions. -/
theorem value_map (L : (Fin k → ℝ) →L[ℝ] (Fin l → ℝ)) {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : h.IsDefinedAt (stripForm w)) :
    (h.map L).value (stripForm w) = L (h.value (stripForm w)) :=
  L.integral_comp_comm (integrable_value hw)

variable {Tα Tβ : Set X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The derivative of the mean of linear functions of the conditions. -/
theorem slope_map {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hu : h.IsDefinedAt (stripForm u)) (L : (Fin k → ℝ) →L[ℝ] (Fin l → ℝ)) (v : StripSections d p) :
    ((h.map L).slope (stripForm u) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) =
      L (h.slope (stripForm u) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) := by
  have : IsFiniteMeasure h.weight := ⟨h.weight_univ_lt_top⟩
  have hs := h.support_subset_strip
  have h1 : ContinuousOn (fun q => (h.form q (Φ (q, CR.rep ξ q))).comp
      (GLUB.fibreDeriv Φ (q, CR.rep ξ q))) h.support :=
    (continuousOn_form_comp hΦ).comp (continuousOn_id.prodMk ((CR.continuousOn_rep ξ).mono hs))
      fun q hq => ⟨hΦ.rep_mem_source hξ (hs hq), by
        have := hu q hq
        rwa [hξ.2 q (hs hq)] at this⟩
  have h2 := ContinuousOn.integrableOn_compact (μ := h.weight) h.isCompact_support
    (h.continuous_coeff.continuousOn.clm_apply (h1.clm_apply ((CR.continuousOn_rep v).mono hs)))
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h.ae_mem_support] at h2
  refine L.integral_comp_comm (h2.congr (h.ae_mem_support.mono fun q hq => ?_))
  simp only [hξ.2 q (hs hq)]
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- If the conditions are cut out transversally in one chart family, they are in every other. -/
theorem isRegularAt_of_chart (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDiscBetween Tα Tβ J x y u)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hs : Function.Surjective fun v => (linearisation Φ J ξ v, h.slope (stripForm u) fun q =>
      GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))) :
    h.IsRegularAt p Tα Tβ J x y u := by
  intro Φ' Ψ' V' W' ρ' R' hΦ' ξ' hξ'
  obtain ⟨E, M, hM, hE⟩ := hT.exists_linearisation_change hJ hp hp' hu hΦ hΦ' hξ hξ'
  rintro ⟨f, z⟩
  obtain ⟨g, rfl⟩ := hM f
  obtain ⟨v, hv⟩ := hs (g, z)
  refine ⟨E v, Prod.ext ((hE v).1.trans (congrArg M (congrArg Prod.fst hv))) ?_⟩
  exact (h.slope_congr (fun _ _ => rfl) fun q hq =>
    (hE v).2 q (h.support_subset_strip hq)).trans (congrArg Prod.snd hv)

/-- An empty list of conditions is cut out at regular discs. -/
theorem isRegularAt_zero (h : MeanCondition d X 0) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDiscBetween Tα Tβ J x y u)
    (hreg : IsRegularDisc p J Tα Tβ x y u) : h.IsRegularAt p Tα Tβ J x y u := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, hz⟩ := hreg
  exact h.isRegularAt_of_chart hT hJ hp hp' hu hΦ hξ fun z => (hz.2 z.1).imp fun v hv =>
    Prod.ext hv (Subsingleton.elim _ _)

variable {m : ℕ} {Q : Set (Fin k → ℝ)} {Θ : (Fin k → ℝ) → Fin l → ℝ}

/-- **Near a disc with regular conditions** `L` almost every value of a smooth function `Θ` of the
mean is regular on the discs with these conditions: there every surjective linear function of the
conditions and of the derivative of `Θ` is cut out transversally. -/
theorem exists_nhds_ae_isRegularAt_level [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hu : IsDiscBetween Tα Tβ J x y u)
    (hc : h.IsDefinedAt (stripForm u)) {L : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hr : (h.map L).IsRegularAt p Tα Tβ J x y u) (hQ : IsOpen Q) (hΘ : ContDiffOn ℝ ∞ Θ Q)
    (huQ : h.value (stripForm u) ∈ Q) :
    ∃ O ∈ 𝓝 u, ∀ᵐ c : Fin l → ℝ, ∀ w ∈ O, IsDiscBetween Tα Tβ J x y w →
      L (h.value (stripForm w)) = L (h.value (stripForm u)) → Θ (h.value (stripForm w)) = c →
        h.value (stripForm w) ∈ Q ∧ ∀ n (B : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ)),
          (∀ b, ∃ a e, ∀ z, L z = a → fderiv ℝ Θ (h.value (stripForm w)) z = e → B z = b) →
            (h.map B).IsRegularAt p Tα Tβ J x y w := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := hT.exists_sectionChart hJ p hu.left_mem hu.right_mem
    hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hO, hg, hdg⟩ := h.contDiffOn_value (p := p) hp hp' hΦ
  set D := {η : StripSections d p | ∀ q ∈ h.support, (q, CR.rep η q) ∈ V ∧
    (q, Φ (q, CR.rep η q)) ∈ h.source}
  set g := fun η : StripSections d p => h.value fun q => Φ (q, CR.rep η q)
  have hval : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {η : StripSections d p}, IsSectionOf Φ ρ η w →
      ∀ q ∈ h.support, stripForm w q = Φ (q, CR.rep η q) := fun hη q hq =>
    hη.2 _ (h.support_subset_strip hq)
  have hgw : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {η : StripSections d p}, IsSectionOf Φ ρ η w →
      h.value (stripForm w) = g η := fun hη => h.value_congr (hval hη)
  have hξD : ξ ∈ D := fun q hq => ⟨hΦ.subset_source ⟨h.support_subset_strip hq, hξ.mem_ball _⟩,
    hval hξ q hq ▸ hc q hq⟩
  have hslope : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {η : StripSections d p}, IsSectionOf Φ ρ η w →
      η ∈ D → ∀ v, fderiv ℝ g η v =
        h.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep η q) (CR.rep v q) :=
    fun hη hηD v => (hdg _ hηD v).trans
      (h.slope_congr (fun q hq => (hval hη q hq).symm) fun _ _ => rfl)
  have hL : ∀ η ∈ D, ∀ v, fderiv ℝ (L ∘ g) η v = L (fderiv ℝ g η v) := fun η hη v =>
    DFunLike.congr_fun (L.hasFDerivAt.comp η ((hg.contDiffAt (hO.mem_nhds hη)).differentiableAt
      (by simp)).hasFDerivAt).fderiv v
  obtain ⟨N, hN, hae⟩ := exists_nhds_ae_surjective_level hp hp' hT hJ hfred hu hΦ hξ
    (hg.continuousOn.isOpen_inter_preimage hO hQ)
    (L.contDiff.comp_contDiffOn (hg.mono inter_subset_left)) ⟨hξD, by rwa [mem_preimage, ← hgw hξ]⟩
    (fun z => by
      obtain ⟨v, hv⟩ := hr Φ Ψ V W ρ R hΦ ξ hξ z
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
      exact ⟨v, Prod.ext h1 (((hL ξ hξD v).trans ((congrArg L (hslope hξ hξD v)).trans
        (h.slope_map hΦ hξ hc L v).symm)).trans h2)⟩)
    (volume : Measure (Fin l → ℝ)) (hΘ.comp (hg.mono inter_subset_left) fun η hη => hη.2)
  refine ⟨N, hN, hae.mono fun c hc w hw hwd hwL hwc => ?_⟩
  obtain ⟨η, hηO, hη, hs⟩ := hc w hw hwd
  refine ⟨hgw hη ▸ hηO.2, fun n B hB => ?_⟩
  have hdef : h.IsDefinedAt (stripForm w) := fun q hq => by
    rw [hval hη q hq]
    exact (hηO.1 q hq).2
  refine (h.map _).isRegularAt_of_chart hT hJ hp hp' hwd hΦ hη fun ⟨f, b⟩ => ?_
  obtain ⟨a, e, hae⟩ := hB b
  rw [hgw hη] at hae hwL hwc
  rw [hgw hξ] at hwL
  obtain ⟨v, hv⟩ := hs hwL hwc (f, a, e)
  obtain ⟨h1, h2, h3⟩ := (Prod.ext_iff.1 hv).imp_right Prod.ext_iff.1
  refine ⟨v, Prod.ext h1 ((h.slope_map hΦ hη hdef B v).trans ((congrArg B
    (hslope hη hηO.1 v).symm).trans (hae _ ((hL η hηO.1 v).symm.trans h2) (Eq.trans ?_ h3))))⟩
  rw [fderiv_comp η ((hΘ.contDiffAt (hQ.mem_nhds hηO.2)).differentiableAt (by simp))
    ((hg.contDiffAt (hO.mem_nhds hηO.1)).differentiableAt (by simp))]
  rfl

/-- **Almost every value is regular** for a smooth function `Θ` of a function that is locally a
mean, on the discs where the conditions `L` have a given value and are regular. -/
theorem ae_exists_isRegularAt_level [T2Space X] [SecondCountableTopology X] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) {M : Set C(closedBall (0 : ℂ) 1, X)}
    (hM : ∀ w ∈ M, IsDiscBetween Tα Tβ J x y w) {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
    {L : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)} {a₀ : Fin m → ℝ}
    (hG : ∀ w ∈ M, G w ∈ Q → L (G w) = a₀ → ∃ h : MeanCondition d X k, h.IsGermAt M G w ∧
      (h.map L).IsRegularAt p Tα Tβ J x y w) (hQ : IsOpen Q) (hΘ : ContDiffOn ℝ ∞ Θ Q) :
    ∀ᵐ c : Fin l → ℝ, ∀ w ∈ M, G w ∈ Q → L (G w) = a₀ → Θ (G w) = c →
      ∃ h : MeanCondition d X k, h.IsGermAt M G w ∧
        ∀ n (B : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ)),
          (∀ b, ∃ a e, ∀ z, L z = a → fderiv ℝ Θ (G w) z = e → B z = b) →
            (h.map B).IsRegularAt p Tα Tβ J x y w := by
  refine Filter.Eventually.mono (ae_forall_mem_of_nhdsWithin
    (S := {w ∈ M | G w ∈ Q ∧ L (G w) = a₀}) fun u hu => ?_) fun c hc w hw hwQ hwL =>
      hc w ⟨hw, hwQ, hwL⟩
  obtain ⟨h, hh, hr⟩ := hG u hu.1 hu.2.1 hu.2.2
  have hu' := hh.2.self_of_nhdsWithin hu.1
  obtain ⟨O, hO, hc⟩ := h.exists_nhds_ae_isRegularAt_level hp hp' hT hJ hfred (hM u hu.1) hh.1
    hr hQ hΘ (hu' ▸ hu.2.1)
  refine ⟨_, Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_mono u (fun w hw => hw.1)
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hO) ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_isDefinedAt hh.1)).and (eventually_eventually_nhdsWithin.2 hh.2)))),
        hc.mono fun c hc w hw hwc => ⟨h, hw.2.2, ?_⟩⟩
  have h1 := hw.2.2.2.self_of_nhdsWithin hw.1.1
  rw [h1]
  exact (hc w hw.2.1 (hM w hw.1.1) (h1 ▸ hu' ▸ hw.1.2.2.trans hu.2.2.symm) (h1 ▸ hwc)).2

/-- **Almost every value is regular** for a smooth function of a function that is locally a mean,
on a set of regular discs. -/
theorem ae_exists_isRegularAt [T2Space X] [SecondCountableTopology X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) {M : Set C(closedBall (0 : ℂ) 1, X)}
    (hM : ∀ w ∈ M, IsDiscBetween Tα Tβ J x y w ∧ IsRegularDisc p J Tα Tβ x y w)
    {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
    (hG : ∀ w ∈ M, G w ∈ Q → ∃ h : MeanCondition d X k, h.IsGermAt M G w) (hQ : IsOpen Q)
    (hΘ : ContDiffOn ℝ ∞ Θ Q) :
    ∀ᵐ c : Fin l → ℝ, ∀ w ∈ M, G w ∈ Q → Θ (G w) = c → ∃ h : MeanCondition d X k,
      h.IsGermAt M G w ∧ (h.map (fderiv ℝ Θ (G w))).IsRegularAt p Tα Tβ J x y w := by
  refine (ae_exists_isRegularAt_level (L := (0 : (Fin k → ℝ) →L[ℝ] (Fin 0 → ℝ))) (a₀ := 0) (G := G)
    hp hp' hT hJ hfred (fun w hw => (hM w hw).1) (fun w hw hwQ _ => (hG w hw hwQ).imp fun h hh =>
      ⟨hh, (h.map _).isRegularAt_zero hT hJ hp hp' (hM w hw).1 (hM w hw).2⟩) hQ hΘ).mono
        fun c hc w hw hwQ hwc => ?_
  obtain ⟨h, hh, hr⟩ := hc w hw hwQ (Subsingleton.elim _ _) hwc
  exact ⟨h, hh, hr _ _ fun b => ⟨0, b, fun z _ hz => hz⟩⟩

/-- Conditions that are cut out transversally are at most as many as the index of the disc. -/
theorem IsRegularAt.le_index [T2Space X] {h : MeanCondition d X k}
    (hr : h.IsRegularAt p Tα Tβ J x y u) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) (hc : h.IsDefinedAt (stripForm u)) {n : ℕ}
    (hreg : IsRegularOfIndex p Tα Tβ J x y u n) : k ≤ n := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := hT.exists_sectionChart hJ p hu.left_mem hu.right_mem
    hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨L, -, hL⟩ := exists_slopeForm hp hp' hΦ hξ hc
  rw [← Module.finrank_fin_fun ℝ (n := k)]
  refine hreg.finrank_le hΦ hξ (Λ := L.toLinearMap) fun z => ?_
  obtain ⟨v, hv⟩ := hr Φ Ψ V W ρ R hΦ ξ hξ z
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
  exact ⟨v, Prod.ext h1 ((hL v).trans h2)⟩

end SeidelSmith.MeanCondition
