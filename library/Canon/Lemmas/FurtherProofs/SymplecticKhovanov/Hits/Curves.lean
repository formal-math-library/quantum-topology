/-
Curves of discs in a set cut out by conditions, and the values of functions along them.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Charts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Orientation

/-!
# Curves of discs

Through each disc of an oriented one-manifold of discs there is a curve in the direction of the
coordinates, with differentiable sections in a chart family.  The values of a function along such a
curve are differentiable in the parameter and the point of the strip together.

## Main results

* `SeidelSmith.hasFDerivAt_comp_section`: the values of a function along a curve of sections.
* `SeidelSmith.IsCutOut.exists_curve`: a curve in the direction of the coordinates.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

section Values

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : ℝ → StripSections d p} {η : StripSections d p}
  {s₀ : ℝ} {q₀ : ℝ × ℝ}

/-- The value of a curve of sections at an inner point, as a function of the parameter and the
point. -/
theorem hasFDerivAt_rep (hp : 2 < p) (hp' : p ≠ ⊤) (hγ : HasDerivAt γ η s₀) (hq : q₀ ∈ openStrip)
    (hd : DifferentiableAt ℝ (CR.rep (γ s₀)) q₀) :
    HasFDerivAt (fun x : ℝ × (ℝ × ℝ) => CR.rep (γ x.1) x.2)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (CR.rep η q₀) +
        (fderiv ℝ (CR.rep (γ s₀)) q₀).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (s₀, q₀) := by
  obtain ⟨C, hC0, hC⟩ := TR.exists_norm_rep_le (d := d) (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) hp hp'
  have hs : ∀ᶠ x : ℝ × (ℝ × ℝ) in 𝓝 (s₀, q₀), x.2 ∈ strip :=
    (continuous_snd.continuousAt (x := (s₀, q₀))).eventually
      (mem_of_superset (isOpen_openStrip.mem_nhds hq) TR.openStrip_subset_strip)
  have h₀ : HasFDerivAt (fun x : ℝ × (ℝ × ℝ) => CR.rep (γ s₀) x.2)
      ((fderiv ℝ (CR.rep (γ s₀)) q₀).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (s₀, q₀) :=
    hd.hasFDerivAt.comp (s₀, q₀) hasFDerivAt_snd
  have h₁ : HasFDerivAt (fun x : ℝ × (ℝ × ℝ) => CR.rep (γ x.1 - γ s₀ - (x.1 - s₀) • η) x.2)
      (0 : ℝ × (ℝ × ℝ) →L[ℝ] (Fin d → ℂ)) (s₀, q₀) := by
    rw [hasFDerivAt_iff_isLittleO]
    simp only [sub_self, zero_smul, map_zero, Pi.zero_apply, sub_zero, zero_apply]
    have h2 : (fun x : ℝ × (ℝ × ℝ) => γ x.1 - γ s₀ - (x.1 - s₀) • η) =o[𝓝 (s₀, q₀)]
        fun x => x.1 - s₀ :=
      (hasDerivAt_iff_isLittleO.1 hγ).comp_tendsto continuous_fst.continuousAt
    refine (Asymptotics.IsBigO.trans_isLittleO (.of_bound C ?_) h2).trans_isBigO
      (.of_bound 1 (.of_forall fun x => ?_))
    · exact hs.mono fun x hx => hC _ _ hx
    · rw [one_mul]
      exact norm_fst_le (x - (s₀, q₀))
  have h₂ : HasFDerivAt (fun x : ℝ × (ℝ × ℝ) => (x.1 - s₀) • CR.rep η x.2)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (CR.rep η q₀)) (s₀, q₀) := by
    have hc : Tendsto (fun x : ℝ × (ℝ × ℝ) => CR.rep η x.2) (𝓝 (s₀, q₀)) (𝓝 (CR.rep η q₀)) :=
      ((CR.continuousOn_rep η).continuousAt (mem_of_superset (isOpen_openStrip.mem_nhds hq)
        TR.openStrip_subset_strip)).tendsto.comp (continuous_snd.tendsto (s₀, q₀))
    rw [hasFDerivAt_iff_isLittleO]
    simp only [sub_self, zero_smul, sub_zero, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', Prod.fst_sub, ← smul_sub]
    refine ((Asymptotics.isBigO_refl (fun x : ℝ × (ℝ × ℝ) => x.1 - s₀) _).smul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hc))).trans_isBigO
        (.of_bound 1 (.of_forall fun x => ?_))
    rw [one_mul, smul_eq_mul, mul_one]
    exact norm_fst_le (x - (s₀, q₀))
  refine ((h₀.add h₁).add h₂).congr_fderiv (by rw [add_zero, add_comm]) |>.congr_of_eventuallyEq
    (.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  rw [map_sub, map_sub, map_smul]
  simp only [Pi.sub_apply, Pi.smul_apply]
  abel

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : X → Z}

/-- The value of a function along a curve of discs that are sections of a chart family, as a
function of the parameter and the point of the strip. -/
theorem hasFDerivAt_comp_section (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hγ : HasDerivAt γ η s₀)
    (hu : IsSectionOf Φ ρ (γ s₀) u) (hq : q₀ ∈ openStrip)
    (hd : DifferentiableAt ℝ (CR.rep (γ s₀)) q₀)
    (hg : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Z) g (stripForm u q₀)) :
    HasFDerivAt (fun x : ℝ × (ℝ × ℝ) => g (Φ (x.2, CR.rep (γ x.1) x.2)))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (derivAt g (stripForm u q₀)
          (GLUB.fibreDeriv Φ (q₀, CR.rep (γ s₀) q₀) (CR.rep η q₀))) +
        (fderiv ℝ (g ∘ stripForm u) q₀).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (s₀, q₀) := by
  have hqs := TR.openStrip_subset_strip hq
  have hV : (q₀, CR.rep (γ s₀) q₀) ∈ V := hc.rep_mem_source hu hqs
  have he : Φ (q₀, CR.rep (γ s₀) q₀) = stripForm u q₀ := (hu.2 q₀ hqs).symm
  have hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q₀, CR.rep (γ s₀) q₀) :=
    (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hV)).mdifferentiableAt (by simp)
  have hG : DifferentiableAt ℝ (g ∘ Φ) (q₀, CR.rep (γ s₀) q₀) :=
    (MDifferentiableAt.comp (I' := 𝓘(ℝ, Fin d → ℂ)) _ (he ▸ hg) hΦ).differentiableAt
  -- the derivative along the fibre
  have h1 : fderiv ℝ (g ∘ Φ) (q₀, CR.rep (γ s₀) q₀) (0, CR.rep η q₀) = derivAt g (stripForm u q₀)
      (GLUB.fibreDeriv Φ (q₀, CR.rep (γ s₀) q₀) (CR.rep η q₀)) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp (I' := 𝓘(ℝ, Fin d → ℂ)) _ (he ▸ hg) hΦ, ← he]
    rfl
  -- the derivative along the disc
  have h2 : (fderiv ℝ (g ∘ Φ) (q₀, CR.rep (γ s₀) q₀)).comp ((ContinuousLinearMap.id ℝ _).prod
      (fderiv ℝ (CR.rep (γ s₀)) q₀)) = fderiv ℝ (g ∘ stripForm u) q₀ := by
    refine ((hG.hasFDerivAt.comp q₀ ((hasFDerivAt_id q₀).prodMk
      hd.hasFDerivAt)).congr_of_eventuallyEq ?_).fderiv.symm
    filter_upwards [isOpen_openStrip.mem_nhds hq] with q hq
    exact congrArg g (hu.2 q (TR.openStrip_subset_strip hq))
  refine (HasFDerivAt.comp (g := g ∘ Φ) (s₀, q₀) hG.hasFDerivAt (hasFDerivAt_snd.prodMk
    (hasFDerivAt_rep hp hp' hγ hq hd))).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [← h1, ← h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.id_apply, ← map_smul, ← map_add, Prod.smul_mk, smul_zero, Prod.mk_add_mk,
    zero_add]

end Values

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {ξ : StripSections d p}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}

/-- **A curve in the direction of the coordinates** through a disc of a set cut out by conditions.
It has sections that are differentiable at the disc, and one more condition changes along it with
the sign that it has together with the conditions. -/
theorem IsCutOut.exists_curve (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w) (w : S)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ w.1) :
    ∃ (κ : ℝ → S) (γ : ℝ → StripSections d p) (η : StripSections d p), κ 0 = w ∧
      (∀ᶠ s in 𝓝 0, ContinuousAt κ s) ∧
      GLUB.IsDirectedAt (positiveCoordinates o J φ G S) κ 1 0 ∧ γ 0 = ξ ∧ HasDerivAt γ η 0 ∧
      (∀ᶠ s in 𝓝 0, IsSectionOf Φ ρ (γ s) (κ s).1) ∧
      ∀ (h : MeanCondition d X k) (g : (ℝ × ℝ → Fin d → ℂ) → Fin 1 → ℝ)
        (l : StripSections d p →ₗ[ℝ] Fin 1 → ℝ) (ε : ℤ),
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1 → ε ≠ 0 →
        (∀ v, l v = g fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) →
        HasFieldSign o J φ w.1 (fun v => Fin.append (h.slope (stripForm w.1) v) (g v)) ε →
        (SignType.sign (l η 0) : ℤ) = ε := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  have hwM := hG.subset w.2
  obtain ⟨hC, hM⟩ := hG.isOrientingFamily_positiveCoordinates (o := o) hp hp' hα hβ hT hJ hF h𝒥 hreg
  obtain ⟨f, hf, hwf⟩ := hC.exists_mem w
  obtain ⟨h, g, hh, hg, he, hs⟩ := hf.2.2.2 w hwf
  obtain ⟨Lh, -, hLh⟩ := h.hasStrictFDerivAt_value hp hp' hc hξ hh.1
  obtain ⟨Lg, -, hLg⟩ := g.hasStrictFDerivAt_value hp hp' hc hξ hg
  obtain ⟨γ, η, hγ, hγξ, hη, hη0, hη1, hsec⟩ := hG.exists_section_inverse hp hp' hα hβ hT hJ hF hc
    hξ hh hg (bijective_of_hasFieldSign hp hp' hα hβ hT hJ hF hh.1 hg hwM hc hξ
      ((hreg w.1 w.2).1 _ _ _ _ _ _ hc ξ hξ).1 one_ne_zero hs)
  have : Nonempty S := ⟨w⟩
  have hline : ∀ t : ℝ, ∃ Φ : OpenPartialHomeomorph ℝ ℝ, t ∈ Φ.source := fun t =>
    ⟨.refl ℝ, mem_univ t⟩
  have ht₀ : f.2 w = g.value (stripForm w.1) 0 := he.self_of_nhds
  set t₀ := g.value (stripForm w.1) 0
  have hO := GLUB.isOpen_image_of_injOn_line hM hline hf.1 hf.2.1 hf.2.2.1
  have hcont := GLUB.continuousOn_invFunOn_line hM hline hf.1 hf.2.1 hf.2.2.1
  set κ : ℝ → S := fun s => Function.invFunOn f.2 f.1 (t₀ + s) with hκ
  have hadd : Continuous fun s : ℝ => t₀ + s := by fun_prop
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), t₀ + s ∈ f.2 '' f.1 :=
    hadd.continuousAt.eventually_mem (hO.mem_nhds ⟨w, hwf, by rw [ht₀, add_zero]⟩)
  have hκ0 : κ 0 = w := by
    simp only [hκ, add_zero, ← ht₀]
    exact hf.2.2.1.leftInvOn_invFunOn hwf
  have hκc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt κ s := hmem.mono fun s hs =>
    ContinuousAt.comp (f := fun s => t₀ + s) (hcont.continuousAt (hO.mem_nhds hs))
      hadd.continuousAt
  have hval : ∀ᶠ s in 𝓝 (0 : ℝ), κ s ∈ f.1 ∧ f.2 (κ s) = t₀ + s := hmem.mono fun s hs =>
    ⟨Function.invFunOn_mem hs, Function.invFunOn_eq hs⟩
  have hκw : Tendsto κ (𝓝 0) (𝓝 w) := hκ0 ▸ hκc.self_of_nhds.tendsto
  refine ⟨κ, fun s => γ (t₀ + s), η, hκ0, hκc, ?_, (congrArg γ (add_zero t₀)).trans hγξ, ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hval
    rw [Real.ball_eq_Ioo] at hball
    refine hC.isDirectedAt hf (hκ0.symm ▸ hwf) hκc.self_of_nhds (.inl rfl) hδ
      fun s hs s' hs' hss => ?_
    simpa [(hball s hs).2, (hball s' hs').2] using hss
  · exact HasDerivAt.comp_const_add t₀ 0 (by rw [add_zero]; exact hγ.hasDerivAt)
  · filter_upwards [hκw.eventually (hsec _ univ_mem), hval, hκw.eventually he] with s h1 h2 h3
    rw [← h2.2, h3]
    exact h1.2
  · intro h' g' l ε hh' hε hl hsign
    have key : ∀ {g' : (ℝ × ℝ → Fin d → ℂ) → Fin 1 → ℝ} {l : StripSections d p →ₗ[ℝ] Fin 1 → ℝ},
        (∀ v, l v = g' fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) →
        HasFieldSign o J φ w.1 (fun v => Fin.append (h'.slope (stripForm w.1) v) (g' v)) 1 →
        0 < l η 0 := fun {g' l} hl hsign =>
      pos_of_hasFieldSign hp hp' hα hβ hT hJ hF hwM hc hξ one_ne_zero hs hsign
        (L := Lh.toLinearMap) (l := Lg.toLinearMap) (l' := l) hLh (fun v hv =>
          (hLh v).trans (hh.slope_eq hT hJ hS hc hwM hξ (hreg w.1 w.2).1 hh' hv)) hLg hl hη
        ((hLh η).trans hη0) (by
          change 0 < Lg η 0
          rw [hLg, hη1]
          exact one_pos)
    rcases hsign.eq_one_or with rfl | rfl | rfl
    · rw [sign_pos (key hl hsign)]
      rfl
    · have h1 := key (g' := fun v => -g' v) (l := -l) (fun v => by simp [hl]) hsign.neg_last
      rw [sign_neg (by simpa using h1)]
      rfl
    · exact absurd rfl hε

end SeidelSmith
