/-
The sign of the discs with a small pole near a hit.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.ComplexParameter
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.NearHit
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleDisc
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleLinear
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.KernelPoints
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignRules

/-!
# The sign near a hit

A disc that crosses the exceptional set of a blow-down at one point is a limit of discs with a pole.
Conditions on the discs with a pole that vary continuously up to the limit, and there are conditions
on the disc together with the residue of the pole, have the sign of the conditions on the disc.

## Main results

* `SeidelSmith.BlowDown.IsHitChart.hasFieldSign_of_stripMap_eq_zero`: the sign at one disc.
* `SeidelSmith.BlowDown.IsHitChart.eventually_hasFieldSign`: the sign near a hit.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FloerAnalysis.Continuation (equation memberRep)
open FarFloer.Signs (IsOrbitSetting)

noncomputable section

namespace SeidelSmith

/-- A subspace with `n` linear coordinates has dimension `n`. -/
theorem finrank_of_bijective {U : Type*} [AddCommGroup U] [Module ℝ U] {n : ℕ} {K : Submodule ℝ U}
    (E : U →ₗ[ℝ] (Fin n → ℝ)) {l : K → Fin n → ℝ} (hE : ∀ v : K, E v = l v)
    (hl : Function.Bijective l) : FiniteDimensional ℝ K ∧ Module.finrank ℝ K = n := by
  have h : Function.Bijective (E.domRestrict K) := by
    convert hl using 1
    exact funext hE
  exact ⟨FiniteDimensional.of_injective (E.domRestrict K) h.1,
    by simpa using (LinearEquiv.ofBijective (E.domRestrict K) h).finrank_eq⟩

section Surjective

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {K : FramedTori (d := d) Tα Tβ} {S : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {v : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}

/-- At a disc where some conditions have a sign the linearised equation is onto. -/
theorem HasFieldSign.surjective {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ε : ℤ}
    (h : HasFieldSign o J φ v Λ ε) (hS : IsOrbitSetting p K J S φ)
    (hc : IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (hξ : IsSectionOf Φ ρ ξ v) :
    Function.Surjective (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ) := by
  obtain ⟨-, r, Q, -, hr, hmap, hlin, hb, -, -⟩ := h
  have hr' := hS.isOver_chartRep hc hv hξ
  have hb' := Orientation.isFraming_transport (c := 0) hr (Orientation.isSmoothlyOver_of_isOver hr')
    (fun q hq => by rw [sub_zero, hmap q hq]; exact (hξ.2 q hq).symm) hS.isPath hlin
    (hS.isLinearization_chartRep hc hv hξ) hb
  obtain ⟨-, hQ, -, -, -⟩ := (SingularInstanton.Border.isFraming_mk_iff _ _ _).1 hb'
  choose q ℓ hq hℓ using hQ
  have h1 := (isFraming_pointForms_iff hS.two_lt hS.ne_top hS.extendsLocally
    hS.straight.toIsTamedJoining hr' hq (ℓ := ℓ) fun ξ i => congrFun (hℓ i) ξ).1 (by
      rw [Orientation.fieldOperator_familyLead_const]
      exact hb')
  rw [hS.straight.fderiv_eq hS.two_lt hS.ne_top hc hv.2.1 (hS.isDecayingSection hc hv hξ) hξ.2]
  exact fun z => (h1.2 (z, 0)).imp fun _ h => congrArg Prod.fst h

end Surjective

namespace BlowDown.IsHitChart

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A number and a section that solve the linearised equation at all points but the hit are in the
kernel. -/
theorem fderiv_stripMap_eq_zero (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤)
    {t : ℂ} {η : StripSections d p} (hη : ∃ r' < ρ, ∀ q, ‖CR.rep η q‖ ≤ r')
    (hηs : ContDiffOn ℝ ∞ (CR.rep η) openStrip) {a : ℝ × ℝ}
    (ha : ∀ q, StripRep.distFrom c q ≤ r → (B.fst (B.toFun (Φ (q, CR.rep η q))) = 0 ↔ q = a))
    {s : ℂ} {ζ : StripSections d p} (hζ : ContDiffOn ℝ ∞ (CR.rep ζ) openStrip)
    (hout : ∀ q ∈ HeegaardFloer.strip, 2 * r < StripRep.distFrom c q →
      (memberRep Φ (fun _ => J) (CR.rep η)).operator J (CR.rep ζ) q = 0)
    (hin : ∀ q, StripRep.distFrom c q < 3 * r →
      variation B.toFun (memberRep Φ (fun _ => J) (CR.rep η))
        ((memberRep Φ (fun _ => J) (CR.rep η)).operator J (CR.rep ζ)) q =
          -((s * poleSlope c r q) • B.vector)) :
    fderiv ℝ (TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r)) (t, η) (s, ζ) = 0 := by
  refine Lp.ext ((h.fderiv_stripMap_ae hT hJ hp hp' t hη hηs s hζ).trans
    (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
  obtain ⟨r', hr', hle⟩ := hη
  have hball : ∀ q, CR.rep η q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hle q).trans_lt hr')
  filter_upwards [ae_restrict_mem CR.measurableSet_strip,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton a))] with q hq hqa
  rw [Pi.zero_apply]
  rcases lt_or_ge (2 * r) (StripRep.distFrom c q) with hqr | hqr
  · rw [hout q hq hqr, poleField_eq_zero h.pos (.inr hqr), add_zero]
  · have hq3 : StripRep.distFrom c q < 3 * r := by linarith [h.pos]
    have h1 : B.fst (B.toFun (Φ (q, CR.rep η q))) ≠ 0 := by
      rcases le_total (StripRep.distFrom c q) r with hq1 | hq1
      · exact fun h0 => hqa ((ha q hq1).1 h0)
      · exact h.fst_ne_zero q hq1 hq3.le _ (hball q)
    have h2 : Function.Injective (B.fibreForm Φ (q, CR.rep η q)) := by
      obtain ⟨h3, h4⟩ := h.mem_source hq3.le (hball q)
      rw [h.fibreForm_eq hq3.le (hball q)]
      exact (B.bijective_derivAt h4 (.inl h1)).1.comp (h.isInvertible _ h3).injective
    refine h2 ?_
    rw [map_add, h.fibreForm_poleField hq3.le (hball q), map_zero, h.fibreForm_eq hq3.le (hball q)]
    exact (congrArg (· + (s * poleSlope c r q) • B.vector) (hin q hq3)).trans (neg_add_cancel _)

end BlowDown.IsHitChart

namespace BlowDown.IsHitChart

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {c : ℝ × ℝ} {r : ℝ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {x y : ↥(Tα ∩ Tβ)} {φ φ' : WhitneyClass Tα Tβ (x : X) y}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The sign of a disc with a pole**, from forms at points that frame the linearised equation at
the solution. -/
theorem hasFieldSign_of_stripMap_eq_zero (h𝒥 : J ∈ 𝒥)
    (h : B.IsHitChart Θ Tα Tβ (x : X) y c r Φ Ψ V W ρ R) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) {t : ℂ} {η : StripSections d p}
    (hη : ∃ r' < ρ, ∀ q, ‖CR.rep η q‖ ≤ r')
    (h0 : TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (t, η) = 0)
    (hd : Continuation.IsDecayingSection ρ (CR.rep η))
    (hr : (memberRep Φ (fun _ => J) (CR.rep η)).IsOver φ) {a : ℝ × ℝ} {m : ℂ}
    (ha : StripRep.distFrom c a < r)
    (ha0 : ∀ q, StripRep.distFrom c q ≤ r → (B.fst (B.toFun (Φ (q, CR.rep η q))) = 0 ↔ q = a))
    (hm : m ≠ 0) (hder : HasDerivAt (planeForm (B.fst ∘ B.toFun) fun q => Φ (q, CR.rep η q)) m
      (Complex.equivRealProdCLM.symm a)) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hcut : EmbeddedKahler.IsCutOutWithIndex J φ' u (n + 2))
    (hpole : B.IsPoleChange Θ c r (poleCut c r) t (fun q => Φ (q, CR.rep η q)) (stripForm u))
    {P : Fin n → ℝ × ℝ} {ℓ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hP : ∀ i, P i ∈ HeegaardFloer.strip ∧ 2 * r < StripRep.distFrom c (P i))
    (hf : (pointBorder P ℓ).IsFraming ((memberRep Φ (fun _ => J) (CR.rep η)).operator J)
      (stripSections d) (stripTargets d) (stripForms d))
    {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin (n + 2) → ℝ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hΛ : ∀ b : ℂ × StripSections d p,
      fderiv ℝ (TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r)) (t, η) b = 0 →
      ∀ ζ : ℝ × ℝ → Fin d → ℂ,
        (∀ q ∈ HeegaardFloer.strip, 2 * r < StripRep.distFrom c q →
          ζ q = GLUB.fibreDeriv Φ (q, CR.rep η q) (CR.rep b.2 q)) →
        (∀ q, StripRep.distFrom c q < 3 * r → B.form (stripForm u q) (ζ q) =
          B.fibreForm Φ (q, CR.rep η q) (CR.rep b.2 q) + (poleCut c r q * b.1) • B.vector) →
        Λ ζ = A.mulVec (Fin.append (fun i => ℓ i (CR.rep b.2 (P i))) ![b.1.re, b.1.im])) :
    HasFieldSign o J φ' u Λ (o.sign φ J (memberRep Φ (fun _ => J) (CR.rep η)) (pointBorder P ℓ) *
      (SignType.sign A.det : ℤ)) := by
  obtain ⟨R', hab⟩ := h.exists_isStripCoeff hT hJ
  obtain ⟨hs, heq⟩ := TR.contDiffOn_rep_of_stripMap_eq_zero hp hp' hab (c := t) (ξ := η)
    ⟨mem_univ _, hη⟩ h0
  have hball : ∀ q, CR.rep η q ∈ ball (0 : Fin d → ℂ) ρ := fun q => by
    obtain ⟨r', hr', hle⟩ := hη
    exact mem_ball_zero_iff.2 ((hle q).trans_lt hr')
  have hsec : ∀ ζ ∈ stripSections d, ∀ q ∈ openStrip, DifferentiableAt ℝ ζ q := fun ζ hζ q hq =>
    ((hζ.1.2.1.mono TR.openStrip_subset_strip).contDiffAt
      (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp)
  refine hpole.hasFieldSign h𝒥 hJ.1 hu hr (fun _ _ => rfl) (fun ζ hζ q hq hqr =>
    Transverse.isLinearizedAt_chartRep h.toIsDiscChart hJ.1 hd.contDiffOn
      (fun q hq => hd.norm_lt hq) hζ hq ?_) (fun ζ hζ q hq => h.fderiv_variation hJ hq hball
        ((hs.contDiffAt (isOpen_openStrip.mem_nhds (h.mem_openStrip hq.le))).differentiableAt
          (by simp)) (heq q (h.interior q hq.le)) (hsec ζ hζ q (h.mem_openStrip hq.le))) ha
            (fun q hq => ha0 q hq.le) hm hder hcut hP hf fun ζ hζ s η' hout hin => ?_
  · have h1 := heq q hq.1
    rwa [BlowDown.poleZero, poleField_eq_zero h.pos (.inr hqr), add_zero] at h1
  · have hrep : CR.rep (Orientation.sectionEmb (p := p) hp' ⟨ζ, hζ⟩) = ζ :=
      Orientation.rep_sectionEmb hp' _
    have h1 := hΛ (s, Orientation.sectionEmb hp' ⟨ζ, hζ⟩) (h.fderiv_stripMap_eq_zero hT hJ hp hp' hη
      hs ha0 (by
        rw [hrep]
        exact hζ.1.2.1.mono TR.openStrip_subset_strip) (fun q hq hqr => by
          rw [hrep]
          exact (hout q hq hqr).1) fun q hq => by
            rw [hrep]
            exact (hin q hq).1) η'
    simp only [hrep] at h1
    exact h1 (fun q hq hqr => (hout q hq hqr).2) fun q hq => (hin q hq).2.trans (congrArg (· + _)
      (DFunLike.congr_fun (h.fibreForm_eq hq.le (hball q)) (ζ q)).symm)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {K : FramedTori (d := d) Tα Tβ} {S : ℝ}
  {v : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}

/-- **The sign near a hit.**  Let conditions on a number and a section vary continuously, and let
them be, at a disc with one hit, conditions on discs with the sign `ε` together with a multiple of
the number.  Then for the discs with a small pole near this disc they have the sign `ε` too. -/
theorem eventually_hasFieldSign (h𝒥 : ∀ L, IsTamedPath Tα Tβ L → L ∈ 𝒥)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hS : IsOrbitSetting p K J S φ)
    (h : B.IsHitChart Θ Tα Tβ (x : X) y c r Φ Ψ V W ρ R)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (hξ : IsSectionOf Φ ρ ξ v)
    (hc : ∀ q, StripRep.distFrom c q ≤ r → (B.fst (B.toFun (stripForm v q)) = 0 ↔ q = c)) {m : ℂ}
    (hm : m ≠ 0) (hder : HasDerivAt (planeForm (B.fst ∘ B.toFun) (stripForm v)) m
      (Complex.equivRealProdCLM.symm c))
    {Λ₀ : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} {ε : ℤ} (hΛ₀ : HasFieldSign o J φ v Λ₀ ε) (hε : ε ≠ 0)
    {E : ℂ × StripSections d p → ℂ × StripSections d p →L[ℝ] (Fin (n + 2) → ℝ)}
    (hE : ContinuousAt E (0, ξ)) {μ : ℂ} (hμ : μ ≠ 0)
    (hE₀ : ∀ ζ, linearisation Φ J ξ ζ = 0 → E (0, ξ) (0, ζ) = Fin.append
      (Λ₀ fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep ζ q)) 0)
    (hE₁ : ∀ a, E (0, ξ) a (Fin.natAdd n 0) = (a.1 * μ).re ∧
      E (0, ξ) a (Fin.natAdd n 1) = (a.1 * μ).im) :
    ∀ᶠ a in 𝓝 ((0 : ℂ), ξ),
      TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) a = 0 →
      ∀ (φ' : WhitneyClass Tα Tβ (x : X) y) (u), IsDiscBetween Tα Tβ J (x : X) y u →
      EmbeddedKahler.IsCutOutWithIndex J φ' u (n + 2) →
      B.IsPoleChange Θ c r (poleCut c r) a.1 (fun q => Φ (q, CR.rep a.2 q)) (stripForm u) →
      ∀ Λ : (ℝ × ℝ → Fin d → ℂ) → Fin (n + 2) → ℝ,
        (∀ b : ℂ × StripSections d p,
          fderiv ℝ (TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r)) a b = 0 →
          ∀ η : ℝ × ℝ → Fin d → ℂ,
            (∀ q ∈ HeegaardFloer.strip, 2 * r < StripRep.distFrom c q →
              η q = GLUB.fibreDeriv Φ (q, CR.rep a.2 q) (CR.rep b.2 q)) →
            (∀ q, StripRep.distFrom c q < 3 * r → B.form (stripForm u q) (η q) =
              B.fibreForm Φ (q, CR.rep a.2 q) (CR.rep b.2 q) + (poleCut c r q * b.1) • B.vector) →
            Λ η = E a b) →
        HasFieldSign o J φ' u Λ ε := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hF := hS.extendsLocally
  have hK := hS.straight
  have hD' := h.toIsDiscChart
  have hI : Orientation.complexPath d X ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := d) (X := X) J ▸ h𝒥 _ (hJ.scaled (left_mem_Icc.2 zero_le_one))
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  obtain ⟨R', hab⟩ := h.exists_isStripCoeff hT hJ
  have hopen := TR.isOpen_stripDomain (d := d) (p := p) hp hp' (isOpen_univ (X := ℂ)) ρ
  have hdom : ((0 : ℂ), ξ) ∈ TR.stripDomain univ ρ := ⟨mem_univ _, hξ.1⟩
  have hDc := (((TR.contDiffOn_stripMap hp hp' hab).contDiffAt
    (hopen.mem_nhds hdom)).fderiv_right (m := 0) (by simp)).continuousAt
  have hlin := hT.fderiv_equation hJ hp hp' hD' hξ
  have hsur := hΛ₀.surjective hS hD' hv hξ
  have hbij := hΛ₀.bijective hT hJ hS hD' hv hξ hε
  rw [← hlin] at hE₀ hbij
  -- coordinates of the kernel by values at points off the disc
  obtain ⟨hfin, hfr⟩ := finrank_of_bijective (LinearMap.funLeft ℝ ℝ (Fin.castAdd 2) ∘ₗ
    (E (0, ξ)).toLinearMap ∘ₗ LinearMap.inr ℝ ℂ (StripSections d p)) (fun ζ => funext fun i => by
      have h1 := congrFun (hE₀ ζ.1 ζ.2) (Fin.castAdd 2 i)
      rwa [Fin.append_left] at h1) hbij
  obtain ⟨P, ℓ, hP, hℓ⟩ := exists_pointForms_kernel hS hD' hv hξ hfr (A := {q | 2 * r <
    StripRep.distFrom c q}) (isOpen_lt continuous_const (continuous_distFrom c))
      ⟨(1 / 2, c.2 + (2 * r + 1)), by
        refine (lt_add_one (2 * r)).trans_le ((le_abs_self _).trans (le_trans (le_of_eq ?_)
          (abs_sub_le_distFrom c _)))
        simp, ⟨by norm_num, mem_univ _⟩⟩
  have hPs : ∀ i, P i ∈ HeegaardFloer.strip := fun i => TR.openStrip_subset_strip (hP i).2
  let g : StripSections d p →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i =>
    Orientation.evalForm hp hp' ⟨P i, hPs i⟩ (ℓ i)
  have hb : Function.Bijective fun ζ : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ ζ, fun i => ℓ i (CR.rep ζ (P i))) :=
    (bijective_prod_iff_ker (D := (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ).toLinearMap) hsur
      g.toLinearMap).2 hℓ
  have hzero := fun {η : StripSections d p} (hη : ∃ r' < ρ, ∀ q, ‖CR.rep η q‖ ≤ r') ζ =>
    h.fderiv_stripMap_zero hT hJ hp hp' hη ζ
  obtain ⟨A₀, hA₀, hev⟩ := exists_eventually_sign_append hDc hE (e := g)
    (l := fun ζ => Λ₀ fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep ζ q)) hμ
    (by simp only [hzero hξ.1]; exact hb) (by
      simp only [hzero hξ.1]
      exact ⟨mapsTo_univ _ _, fun ζ hζ ζ' hζ' hl => congrArg Subtype.val
        (hbij.1 (a₁ := ⟨ζ, hζ⟩) (a₂ := ⟨ζ', hζ'⟩) hl), fun z _ => (hbij.2 z).elim fun ζ hl =>
          ⟨ζ.1, ζ.2, hl⟩⟩)
    (by simpa only [hzero hξ.1] using hE₀) hE₁
  obtain rfl := hΛ₀.unique hJ.1 (hasFieldSign_of_pointForms hPs hS hD' h𝒥 hJ hv hξ hb fun ζ hζ =>
    hA₀ ζ ((hzero hξ.1 ζ).trans hζ))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and (hopen.mem_nhds hdom))
  have hf := hS.isDecayingSection hD' hv hξ
  have hover : ∀ g, Continuation.IsDecayingSection ρ g → (memberRep Φ (fun _ => J) g).IsOver φ :=
    fun g hg => by
      rw [← hv.2.2.1]
      exact hK.isOver_of_ball hD' x.2 y.2 hg hf.isBallSection hv.2.1 hξ.2
  have hfr : ∀ η, (0, η) ∈ ball ((0 : ℂ), ξ) δ → Continuation.IsDecayingSection ρ (CR.rep η) →
      (pointBorder P ℓ).IsFraming
        (Orientation.fieldOperator (Orientation.familyLead (memberRep Φ (fun _ => J) (CR.rep η))
          fun _ => J) (memberRep Φ (fun _ => J) (CR.rep η)).potential)
        (stripSections d) (stripTargets d) (stripForms d) := fun η hη hd =>
    isFraming_pointBorder hPs hS hD' hd (by
      have h1 := (hball _ hη).1.1
      simp only [hzero (hball _ hη).2.2] at h1
      exact h1)
  -- the hit of the solutions nearby
  have hin : ∀ q, StripRep.distFrom c q ≤ r → q ∈ openStrip := fun q hq =>
    h.mem_openStrip (hq.trans (by linarith [h.pos]))
  have hhit := h.eventually_exists_hit hT hJ hp hp' hξ.1
    ((stripMap_zero ξ).trans (TR.stripMap_eq_zero_of_isSectionOf
      (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hD' hJ.1.1 hv.2.2.2 hξ)) (fun q hq => by
        rw [← hξ.2 q (TR.openStrip_subset_strip (hin q hq))]
        exact hc q hq) hm (hder.congr_of_eventuallyEq (by
          filter_upwards [Complex.equivRealProdCLM.continuous.continuousAt.eventually
            (isOpen_openStrip.mem_nhds (hin (Complex.equivRealProdCLM
              (Complex.equivRealProdCLM.symm c)) (by simp [StripRep.distFrom, h.pos.le])))]
            with z hz using congrArg (B.fst ∘ B.toFun)
              (hξ.2 _ (TR.openStrip_subset_strip hz)).symm))
  filter_upwards [ball_mem_nhds ((0 : ℂ), ξ) hδ,
    (continuous_snd.tendsto ((0 : ℂ), ξ)).eventually hhit] with b hb hb1 h0 φ' u hu hcut hpole Λ hΛ
  obtain ⟨z, m', hz, hz0, hm', hder'⟩ := hb1 b.1 h0
  obtain ⟨⟨-, A, hA, hAE⟩, had⟩ := hball b hb
  obtain ⟨hs, -⟩ := TR.contDiffOn_rep_of_stripMap_eq_zero hp hp' hab (c := b.1) (ξ := b.2) had h0
  have hd : Continuation.IsDecayingSection ρ (CR.rep b.2) :=
    isDecayingSection_of_eq_outside hD' hp hp' x.2 y.2 (hT.smooth_of_isDiscBetween hJ hu) had.2 hs
      (r := 2 * r) (fun q hq => h.mem_openStrip (hq.trans (by linarith [h.pos]))) hpole.eq_outside
  have hball' : ∀ {η}, (0, η) ∈ ball ((0 : ℂ), ξ) δ ↔ η ∈ ball ξ δ := fun {η} => by
    simp [← ball_prod_same, hδ]
  have hb2 : b.2 ∈ ball ξ δ := ((ball_prod_same (0 : ℂ) ξ δ).symm.subset hb).2
  have hfr' := hfr b.2 (hball'.2 hb2) hd
  rw [Orientation.fieldOperator_familyLead_const] at hfr'
  rw [← hA, ← Continuation.familySign_segment hI hF hK hD' hf hd hover fun τ hτ => by
    have hrep : CR.rep ((1 - τ) • ξ + τ • b.2) =
        fun q => (1 - τ) • CR.rep ξ q + τ • CR.rep b.2 q := by
      funext q
      simp
    have := hfr ((1 - τ) • ξ + τ • b.2) (hball'.2 (convex_ball ξ δ (mem_ball_self hδ) hb2
      (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ))) (hrep ▸ hf.segment hd hτ)
    rwa [hrep] at this, Orientation.familySign_const hI hF hJ (h𝒥 J hJ)
      (fun c hc => h𝒥 _ (hJ.scaled hc)) (hover _ hd) hfr']
  exact h.hasFieldSign_of_stripMap_eq_zero (h𝒥 J hJ) hT hJ hp hp' had.2 h0 hd (hover _ hd) hz hz0
    hm' hder' hu.isHolomorphicDisk hcut hpole (fun i => ⟨hPs i, (hP i).1⟩) hfr' fun a ha ζ h1 h2 =>
      (hΛ a ha ζ h1 h2).trans (hAE a ha)

end BlowDown.IsHitChart

end SeidelSmith
