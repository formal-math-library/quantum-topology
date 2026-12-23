/-
The sections of the discs that are cut out by conditions on a mean, as a function of one more mean.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OrbitSetting
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Coordinates
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.MemberCharts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Members
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Smooth

/-!
# The sections of the discs cut out by conditions

In a chart family around a disc the equation and the conditions are a smooth map on sections.
Where one more mean makes its derivative a bijection, it is a coordinate of the discs cut out by the
conditions.  So these discs are a line near each regular disc of index one more than the number of
conditions.

## Main results

* `SeidelSmith.IsCutOut.exists_section_inverse`: the sections as a function of the mean.
* `SeidelSmith.IsCutOut.exists_lineChart`: the chart.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FloerAnalysis.Continuation (equation)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {ξ : StripSections d p}
  {w : C(closedBall (0 : ℂ) 1, X)}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The section of a disc lies where the mean is smooth. -/
theorem MeanCondition.IsDefinedAt.section_mem {h : MeanCondition d X k}
    (hw : h.IsDefinedAt (stripForm w)) (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ w) :
    ∀ q ∈ h.support, (q, CR.rep ξ q) ∈ V ∧ (q, Φ (q, CR.rep ξ q)) ∈ h.source := fun q hq =>
  ⟨hc.subset_source ⟨h.support_subset_strip hq, hξ.mem_ball q⟩,
    hξ.2 q (h.support_subset_strip hq) ▸ hw q hq⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The mean at the section of a disc, and its derivative. -/
theorem MeanCondition.hasStrictFDerivAt_value (h : MeanCondition d X k) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ w)
    (hw : h.IsDefinedAt (stripForm w)) : ∃ L : StripSections d p →L[ℝ] Fin k → ℝ,
      HasStrictFDerivAt (fun η : StripSections d p => h.value fun q => Φ (q, CR.rep η q)) L ξ ∧
      ∀ v, L v = h.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q) := by
  obtain ⟨hO, hs, hd⟩ := h.contDiffOn_value hp hp' hc
  have h2 := hw.section_mem hc hξ
  refine ⟨_, (hs.contDiffAt (hO.mem_nhds h2)).hasStrictFDerivAt (by simp), fun v => ?_⟩
  rw [hd ξ h2]
  exact h.slope_congr (fun q hq => (hξ.2 q (h.support_subset_strip hq)).symm) fun _ _ => rfl

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Discs of the set that tend to one of them tend to it in the moduli space. -/
theorem IsCutOut.tendsto_val (hG : IsCutOut J φ G S) (w : S) : Tendsto Subtype.val (𝓝 w)
    (𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ] w.1) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ continuousAt_subtype_val
    (.of_forall fun u => hG.subset u.2)

section Line

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

/-- The equation vanishes at the section of a disc, and at sections of the discs near it that are
near this section. -/
theorem exists_zero_section (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ w) :
    equation (p := p) Φ (fun _ => J) ξ = 0 ∧ ∀ O ∈ 𝓝 ξ,
      ∀ᶠ u in 𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ] w, ∃ ζ ∈ O,
        IsSectionOf Φ ρ ζ u ∧ equation (p := p) Φ (fun _ => J) ζ = 0 := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  have hzero : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ, ∀ ζ : StripSections d p,
      IsSectionOf Φ ρ ζ v → equation (p := p) Φ (fun _ => J) ζ = 0 := fun v hv ζ hζ =>
    TR.stripMap_eq_zero_of_isSectionOf (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hc hS.isPath.1
      hv.2.2.2 hζ
  have hfred : (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ).IsFredholm := by
    rw [hS.straight.fderiv_eq hp hp' hc hw.2.1 (hS.isDecayingSection hc hw hξ) hξ.2]
    exact hS.straight.toIsTamedJoining.isFredholm hp hp' hF
      (hS.straight.isOver hc (hS.isDecayingSection hc hw hξ) hw.2.1 hξ.2)
  refine ⟨hzero w hw ξ hξ, fun O hO => ?_⟩
  have hev := Continuation.eventually_exists_close_section hp hp' hc (hS.straight.isStripCoeff hc)
    (fun v hv => ⟨hv.2.1, hS.discs v hv⟩) hzero ⟨w, hw⟩ hξ hfred hO
  filter_upwards [(eventually_nhds_subtype_iff _ ⟨w, hw⟩ fun u => ∃ η ∈ O, IsSectionOf Φ ρ η u).1
    hev, self_mem_nhdsWithin] with u ⟨ζ, hζ, hsec⟩ hu
  exact ⟨ζ, hζ, hsec, hzero u hu ζ hsec⟩

/-- **The inverse.**  Near a disc of a set cut out by conditions at which these and one more mean
complete the equation to a bijection, the sections are a function, differentiable at the disc, of
that mean. -/
theorem IsCutOut.exists_section_inverse [T2Space X] (hG : IsCutOut J φ G S) {w : S}
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ w.1)
    {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1)
    {g : MeanCondition d X 1} (hg : g.IsDefinedAt (stripForm w.1))
    (hb : Function.Bijective fun v : StripSections d p => (linearisation Φ J ξ v,
      (h.slope (stripForm w.1) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)),
      g.slope (stripForm w.1) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q))) :
    ∃ (γ : ℝ → StripSections d p) (η : StripSections d p),
      HasStrictDerivAt γ η (g.value (stripForm w.1) 0) ∧ γ (g.value (stripForm w.1) 0) = ξ ∧
      linearisation Φ J ξ η = 0 ∧
      (h.slope (stripForm w.1) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep η q)) = 0 ∧
      g.slope (stripForm w.1) (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep η q)) 0 = 1 ∧
      ∀ O ∈ 𝓝 ξ, ∀ᶠ u : S in 𝓝 w, γ (g.value (stripForm u.1) 0) ∈ O ∧
        IsSectionOf Φ ρ (γ (g.value (stripForm u.1) 0)) u.1 := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  obtain ⟨hU, heq⟩ := Continuation.isOpen_and_contDiffOn_equation (p := p) hp hp'
    (hS.straight.isStripCoeff hc)
  obtain ⟨Lh, hLh, hLh'⟩ := h.hasStrictFDerivAt_value hp hp' hc hξ hh.1
  obtain ⟨Lg, hLg, hLg'⟩ := g.hasStrictFDerivAt_value hp hp' hc hξ hg
  have hLg0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
    0).hasStrictFDerivAt.comp ξ hLg
  have hd := ((heq.contDiffAt (hU.mem_nhds hξ.1)).hasStrictFDerivAt (by simp)).prodMk
    (hLh.prodMk hLg0)
  have heL := hT.fderiv_equation hJ hp hp' hc hξ
  rw [heL] at hd
  set D := (linearisation Φ J ξ).prod (Lh.prod ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 1 => ℝ) 0).comp Lg)) with hD
  have hDv (v) : D v = (linearisation Φ J ξ v,
      (h.slope (stripForm w.1) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)),
      g.slope (stripForm w.1) (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) 0) := by
    rw [← hLh', ← hLg']
    rfl
  have hbD : Function.Bijective D := by
    have h1 := (Function.bijective_id.prodMap (Function.bijective_id.prodMap
      (Equiv.funUnique (Fin 1) ℝ).bijective)).comp hb
    exact (funext hDv : ⇑D = _) ▸ h1
  let e : StripSections d p ≃L[ℝ] Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) ×
      (Fin k → ℝ) × ℝ := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hbD.1)
        (LinearMap.range_eq_top.2 hbD.2)
  have hs : HasStrictFDerivAt (fun ζ : StripSections d p => (equation (p := p) Φ (fun _ => J) ζ,
      h.value (fun q => Φ (q, CR.rep ζ q)), g.value (fun q => Φ (q, CR.rep ζ q)) 0))
      (e : StripSections d p →L[ℝ] _) ξ := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd
  obtain ⟨γ, hγξ, hγ, hγu⟩ := exists_strict_curve hs
  have hval {m : ℕ} (h : MeanCondition d X m) {u : C(closedBall (0 : ℂ) 1, X)}
      {ζ : StripSections d p} (hζ : IsSectionOf Φ ρ ζ u) :
      h.value (fun q => Φ (q, CR.rep ζ q)) = h.value (stripForm u) :=
    h.value_congr fun q hq => (hζ.2 q (h.support_subset_strip hq)).symm
  rw [hval g hξ] at hγξ hγ
  have he : D (e.symm (0, 0, 1)) = (0, 0, 1) := e.apply_symm_apply _
  have he' := he
  rw [hDv] at he'
  refine ⟨γ, e.symm (0, 0, 1), hγ, hγξ, congrArg Prod.fst he', congrArg (fun z => z.2.1) he',
    congrArg (fun z => z.2.2) he', fun O hO => ?_⟩
  have hwM := hG.subset w.2
  have hM := hG.tendsto_val w
  have h0 := exists_zero_section hp hp' hα hβ hT hJ hF hwM hc hξ
  have hGw := hh.2.self_of_nhdsWithin hwM
  filter_upwards [hM.eventually (h0.2 _ (inter_mem hO hγu)),
    hM.eventually (hG.eventually_mem_iff _ w.2), hM.eventually hh.2] with u ⟨ζ, hζ, hsec, hu⟩ h1 h2
  have h3 := hζ.2 (hu.trans h0.1.symm) (by rw [hval h hsec, hval h hξ, ← h2, ← hGw, h1.1 u.2])
  rw [hval g hsec] at h3
  exact ⟨h3.symm ▸ hζ.1, h3.symm ▸ hsec⟩

/-- **A line chart** at a disc of index one more than the number of conditions. -/
theorem IsCutOut.exists_lineChart [T2Space X] (hG : IsCutOut J φ G S) (w : S)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w.1 (k + 1)) {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1)
    (hr : h.IsRegularAt p Tα Tβ J (a : X) a' w.1) :
    ∃ e : OpenPartialHomeomorph S ℝ, w ∈ e.source := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  have hwM := hG.subset w.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ₀, hξ₀⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hwM.2.1 hwM.2.2.2
  obtain ⟨hs, hfin, hn⟩ := hreg Φ Ψ V W ρ R hc ξ₀ hξ₀
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  obtain ⟨hU, heq⟩ := Continuation.isOpen_and_contDiffOn_equation (p := p) hp hp'
    (hS.straight.isStripCoeff hc)
  obtain ⟨hD, hv, -⟩ := h.contDiffOn_value hp hp' hc
  obtain ⟨L, hL, hL'⟩ := h.hasStrictFDerivAt_value hp hp' hc hξ₀ hh.1
  have hval {u : C(closedBall (0 : ℂ) 1, X)} {ζ : StripSections d p} (hζ : IsSectionOf Φ ρ ζ u) :
      h.value (fun q => Φ (q, CR.rep ζ q)) = h.value (stripForm u) :=
    h.value_congr fun q hq => (hζ.2 q (h.support_subset_strip hq)).symm
  obtain ⟨N₀, hN₀, hN₀o, hwN₀⟩ := eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((hG.eventually_mem_iff _ w.2).and hh.2))
  have hN := TR.eventually_forall_disc_mem hc hp hp' hwM.2.1 hξ₀
    (inter_mem (hN₀o.mem_nhds hwN₀) (hS.eventually_class w.1 hwM.2.1))
  set E : StripSections d p → Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) ×
      (Fin k → ℝ) := fun ζ => (equation (p := p) Φ (fun _ => J) ζ,
        h.value (fun q => Φ (q, CR.rep ζ q)) - G w.1)
  have hder : fderiv ℝ E ξ₀ = (linearisation Φ J ξ₀).prod L := by
    rw [← hT.fderiv_equation hJ hp hp' hc hξ₀]
    exact ((((heq.contDiffAt (hU.mem_nhds hξ₀.1)).differentiableAt (by simp)).hasFDerivAt).prodMk
      (hL.hasFDerivAt.sub_const _)).fderiv
  have hsE : Function.Surjective ((linearisation Φ J ξ₀).toLinearMap.prod L.toLinearMap) :=
    fun z => by
      obtain ⟨v, hv⟩ := hr Φ Ψ V W ρ R hc ξ₀ hξ₀ z
      exact ⟨v, (congrArg (Prod.mk (linearisation Φ J ξ₀ v)) (hL' v)).trans hv⟩
  obtain ⟨h1, h2⟩ := finrank_ker_prod_add (linearisation Φ J ξ₀).toLinearMap L.toLinearMap hsE
  have hk : (fderiv ℝ E ξ₀).ker = ((linearisation Φ J ξ₀).toLinearMap.prod L.toLinearMap).ker := by
    rw [hder]
    rfl
  have : FiniteDimensional ℝ (fderiv ℝ E ξ₀).ker := by rwa [hk]
  suffices hs : ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 1)), w ∈ e.source from
    let ⟨e, he⟩ := hs
    ⟨e.transHomeomorph ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)), he⟩
  refine exists_chart_of_sections (r := ∞) (by simp) (hU.inter hD) (F := E)
    ((heq.mono inter_subset_left).prodMk ((hv.mono inter_subset_right).sub contDiffOn_const))
    (fun (v : S) ζ => IsSectionOf Φ ρ ζ v.1 ∧ v.1 ∈ N₀ ∧ ζ ∈ _) (u := w) ⟨hξ₀, hwN₀, ?_⟩
    (fun v ζ hζ => ⟨⟨hζ.1.1, hζ.2.2⟩, ?_⟩)
    (fun v ζ η hζ hη => TR.eq_of_isSectionOf hc hp hp' hζ.1 hη.1)
    (fun v v' ζ hv hv' => Subtype.ext
      (hv.1.disc_unique (hG.subset v.2).2.1 (hG.subset v'.2).2.1 hv'.1))
    isOpen_interior (mem_interior_iff_mem_nhds.2 hN) ?_ ?_ ?_ (by rw [hder]; exact hsE) ?_
  · exact hh.1.section_mem hc hξ₀
  · have h3 := hN₀ v.1 hζ.2.1 (hG.subset v.2)
    exact Prod.ext (exists_zero_section hp hp' hα hβ hT hJ hF (hG.subset v.2) hc hζ.1).1
      (sub_eq_zero.2 ((hval hζ.1).trans (h3.2.symm.trans (h3.1.1 v.2))))
  · intro ζ hζ hζU h0
    obtain ⟨u, hu, huh, hsec⟩ := TR.exists_disc_of_stripMap_eq_zero
      (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hp hp' hc (c := 0) hJ.1 a.2 a'.2 hζU.1
      (congrArg Prod.fst h0)
    obtain ⟨huN, huφ⟩ := interior_subset hζ u hu hsec
    have h3 := hN₀ u huN ⟨hwM.1, hu, (huφ hu).trans hwM.2.2.1, huh⟩
    exact ⟨⟨u, h3.1.2 (h3.2.trans ((hval hsec).symm.trans (sub_eq_zero.1 (congrArg Prod.snd h0))))⟩,
      hsec, huN, hζU.2⟩
  · intro v ζ hζ _ O hO
    filter_upwards [(hG.tendsto_val v).eventually ((exists_zero_section hp hp' hα hβ hT hJ hF
      (hG.subset v.2) hc hζ.1).2 _ (inter_mem hO (hD.mem_nhds hζ.2.2))),
      (continuous_subtype_val.tendsto v).eventually (hN₀o.mem_nhds hζ.2.1)]
      with u ⟨η, hη, hsec, _⟩ hu
    exact ⟨η, hη.1, hsec, hu, hη.2⟩
  · intro v ζ hζ _ O hO
    obtain ⟨O', hO', hsub⟩ := (mem_nhds_subtype _ v O).1 hO
    filter_upwards [TR.eventually_forall_disc_mem hc hp hp' (hG.subset v.2).2.1 hζ.1 hO']
      with η hη u hu
    exact hsub (hη u.1 (hG.subset u.2).2.1 hu.1)
  · rw [hk]
    rw [Module.finrank_fin_fun] at h2
    omega

end Line

end SeidelSmith
