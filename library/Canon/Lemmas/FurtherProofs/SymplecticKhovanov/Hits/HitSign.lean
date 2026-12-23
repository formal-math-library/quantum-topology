/-
The signs of the discs with a small residue near a hit.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.HitResidue
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.NearSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SegmentSign

/-!
# Signs near a hit

The discs near a hit whose pole has a given height and a small positive residue are isolated by the
conditions and by three forms in the residue.  Along the solutions of the equation with a parameter
these forms are functions of the height and of the residue.  So the sign of such a disc is that of
the conditions and the height of the zero at the hit.

## Main results

* `SeidelSmith.BlowDown.IsHit.eventually_hasFieldSign`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections linearisation stripMap chartLead)
open FarFloer.Signs (IsOrbitSetting)

noncomputable section

namespace SeidelSmith

/-- Three more numbers, one after two. -/
theorem append_three {k : ℕ} (x : Fin k → ℝ) (a b c : ℝ) :
    (Fin.append x ![a, b, c] : Fin (k + 3) → ℝ) =
      (Fin.append (Fin.append x fun _ : Fin 1 => a) ![b, c] : Fin (k + 1 + 2) → ℝ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    exact ((Fin.append_left (Fin.append x fun _ : Fin 1 => a) ![b, c] (Fin.castAdd 1 i)).trans
      (Fin.append_left _ _ i)).symm
  · rw [Fin.append_right]
    fin_cases i
    · exact ((Fin.append_left (Fin.append x fun _ : Fin 1 => a) ![b, c] (Fin.natAdd k 0)).trans
        (Fin.append_right _ _ 0)).symm
    · exact (Fin.append_right (Fin.append x fun _ : Fin 1 => a) ![b, c] 0).symm
    · exact (Fin.append_right (Fin.append x fun _ : Fin 1 => a) ![b, c] 1).symm

/-- Conditions, one more number and a complex number as one vector. -/
theorem exists_appendMap (k : ℕ) : ∃ A : ((Fin k → ℝ) × ℝ) × ℂ →L[ℝ] (Fin (k + 1 + 2) → ℝ),
    ∀ z, A z = Fin.append (Fin.append z.1.1 fun _ : Fin 1 => z.1.2) ![z.2.re, z.2.im] := by
  refine ⟨ContinuousLinearMap.pi fun i =>
    Fin.addCases (m := k + 1) (n := 2) (Fin.addCases (m := k) (n := 1)
      (fun i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.fst ℝ _ _)))
      fun _ => (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
      ![Complex.reCLM.comp (ContinuousLinearMap.snd ℝ _ _),
        Complex.imCLM.comp (ContinuousLinearMap.snd ℝ _ _)] i, fun z => funext fun i => ?_⟩
  refine Fin.addCases (m := k + 1) (n := 2) (fun i => Fin.addCases (m := k) (n := 1)
    (fun i => ?_) (fun i => ?_) i) (fun i => ?_) i
  · simp only [ContinuousLinearMap.coe_pi', Fin.addCases_right, Fin.append_right]
    fin_cases i <;> rfl
  · simp only [ContinuousLinearMap.coe_pi', Fin.addCases_left, Fin.append_left]
    rfl
  · simp only [ContinuousLinearMap.coe_pi', Fin.addCases_left, Fin.addCases_right,
      Fin.append_left, Fin.append_right]
    rfl

theorem append_residue {k : ℕ} {t s : ℝ} (ht : t ≠ 0) (z : ((Fin k → ℝ) × ℝ) × ℂ) :
    let x : Fin (k + 3) → ℝ := Fin.append z.1.1 ![z.2.im, z.2.im * s + t * z.1.2, z.2.re]
    (Fin.append (Fin.append (fun i : Fin k => x (Fin.castAdd 3 i)) fun _ : Fin 1 =>
      t⁻¹ * (x (Fin.natAdd k 1) - x (Fin.natAdd k 0) * s))
        ![x (Fin.natAdd k 2), x (Fin.natAdd k 0)] : Fin (k + 1 + 2) → ℝ) =
      Fin.append (Fin.append z.1.1 fun _ : Fin 1 => z.1.2) ![z.2.re, z.2.im] := by
  intro x
  have h (i : Fin 3) : x (Fin.natAdd k i) = ![z.2.im, z.2.im * s + t * z.1.2, z.2.re] i :=
    Fin.append_right _ _ i
  have h' : (fun i : Fin k => x (Fin.castAdd 3 i)) = z.1.1 := funext fun i => Fin.append_left _ _ i
  simp only [h, h']
  congr 2
  funext i
  simp [ht]

/-- The sign of conditions and of three forms in a residue, from the residue and the height of the
pole. -/
theorem HasFieldSign.of_residue {d k : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {u : C(closedBall (0 : ℂ) 1, X)} {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin (k + 3) → ℝ} {ε : ℤ} {t s : ℝ}
    (ht : 0 < t) (h : HasFieldSign o J φ u (fun η => Fin.append (Fin.append
      (fun i : Fin k => Λ η (Fin.castAdd 3 i)) fun _ : Fin 1 =>
        t⁻¹ * (Λ η (Fin.natAdd k 1) - Λ η (Fin.natAdd k 0) * s))
          ![Λ η (Fin.natAdd k 2), Λ η (Fin.natAdd k 0)]) ε) : HasFieldSign o J φ u Λ ε := by
  obtain ⟨C, hC, hC'⟩ := exists_matrix_append (1 : Matrix (Fin k) (Fin k) ℝ)
    !![0, 0, 1; t, 0, s; 0, 1, 0]
  have h4 := h.mulVec (n := k + 3) C
  rw [hC, Matrix.det_one, one_mul, Matrix.det_fin_three] at h4
  convert h4 using 1
  · funext η
    rw [← append_three, hC', Matrix.one_mulVec]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp
        ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [sign_pos ht]

namespace BlowDown

section Solutions

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O U : Set X} {f l : X → ℂ} {e : X} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r τ : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections d p}
  {v : C(closedBall (0 : ℂ) 1, X)} {a m : StripSections d p → ℂ} {g : MeanCondition d X k}
  {θ : MeanCondition d X 1} {H : MeanCondition d X (k + 3)}

/-- **A disc with a small pole near the hit**, for a solution of the equation: the conditions, the
place of the pole and the residue are the coordinates of the solution. -/
theorem IsHit.eventually_conditions (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hf : IsClosed {x | x ∈ O ∧ f x = 0}) (ha : B.IsZeroPlace c r Φ ξ a m)
    (hg : g.IsDefinedAt (stripForm v)) (hgs : ∀ q ∈ g.support ∪ θ.support,
      3 * r < StripRep.distFrom c q)
    (hplace : ∀ u, IsDiscBetween Tα Tβ J x y u → ∀ q ∈ HeegaardFloer.strip, stripForm u q ∈ U ∧
      l (stripForm u q) = q.1 + (q.2 + θ.value (stripForm u) 0) * Complex.I) (τ : ℝ) :
    ∀ᶠ b in 𝓝 ((0 : ℂ), ξ), ∀ u, IsDiscBetween Tα Tβ J x y u →
      B.IsPoleChange Θ c r (poleCut c r) b.1 (fun q => Φ (q, CR.rep b.2 q)) (stripForm u) →
        (g.IsDefinedAt (stripForm u) ∧ g.value (stripForm u) = (hitMap Φ g θ a m b).1.1) ∧
        (StripRep.distFrom c (Complex.equivRealProdCLM (a b.2)) < r ∧
          HasResidue O f (stripForm u) (a b.2) (hitMap Φ g θ a m b).2 ∧
          l (stripForm u (Complex.equivRealProdCLM (a b.2))) =
            (a b.2).re + (hitMap Φ g θ a m b).1.2 * Complex.I) ∧
        B.IsOffRing Θ U l c r τ u ∧ ∀ q, StripRep.distFrom c q ≤ 3 * r →
          B.fst (B.toFun (stripForm u q)) ≠ 0 ∨ B.snd (B.toFun (stripForm u q)) ≠ 0 := by
  have hr := h.pos
  obtain ⟨hO, -, -⟩ := g.contDiffOn_value hp hp' h.toIsDiscChart
  have hgv : ∀ z ∈ g.support, (z, CR.rep ξ z) ∈ V ∧ (z, Φ (z, CR.rep ξ z)) ∈ g.source :=
    fun z hz => ⟨h.subset_source ⟨g.support_subset_strip hz, h.isSectionOf.mem_ball z⟩,
      h.isSectionOf.2 z (g.support_subset_strip hz) ▸ hg z hz⟩
  filter_upwards [h.eventually_hasResidue hp hp' hJ hf ha,
    (continuous_snd.tendsto ((0 : ℂ), ξ)).eventually (hO.mem_nhds hgv)] with b h2 h3 u hu hpole
  obtain ⟨h4, h5, h6⟩ := h2 u hu.isHolomorphicDisk hpole
  have hout : ∀ q ∈ HeegaardFloer.strip, 2 * r ≤ StripRep.distFrom c q →
      stripForm u q = Φ (q, CR.rep b.2 q) := hpole.eq_outside
  have hgu : ∀ q ∈ g.support, stripForm u q = Φ (q, CR.rep b.2 q) := fun q hq =>
    hout q (g.support_subset_strip hq) (by linarith [hgs q (.inl hq)])
  have hθu : ∀ q ∈ θ.support, stripForm u q = Φ (q, CR.rep b.2 q) := fun q hq =>
    hout q (θ.support_subset_strip hq) (by linarith [hgs q (.inr hq)])
  have hin : ∀ q, StripRep.distFrom c q ≤ 3 * r → q ∈ HeegaardFloer.strip := fun q hq =>
    TR.openStrip_subset_strip (h.mem_openStrip hq)
  refine ⟨⟨fun q hq => hgu q hq ▸ (h3 q hq).2, g.value_congr hgu⟩, ⟨h4, h5, ?_⟩,
    { mem := fun q hq => (hplace u hu q (hin q hq)).1
      ne := fun q hq h11 => (h.interior q hq).1.ne' (by
        have h12 := congrArg Complex.re h11
        simpa [(hplace u hu q (hin q hq)).2] using h12)
      mem_source := fun q hq hq' => hout q (hin q hq') hq.le ▸ hpole.mem_chart q hq'
      fst_ne_zero := fun q hq hq' =>
        hout q (hin q hq') hq.le ▸ hpole.fst_ne_zero q (by linarith) hq' }, h6⟩
  rw [(hplace u hu _ (hin _ (by linarith))).2, θ.value_congr hθu]
  simp [hitMap]

/-- The value at the solutions near the hit. -/
theorem IsHit.eventually_value_eq (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hf : IsClosed {x | x ∈ O ∧ f x = 0}) (ha : B.IsZeroPlace c r Φ ξ a m)
    (hg : g.IsDefinedAt (stripForm v)) (hgs : ∀ q ∈ g.support ∪ θ.support,
      3 * r < StripRep.distFrom c q)
    (hplace : ∀ u, IsDiscBetween Tα Tβ J x y u → ∀ q ∈ HeegaardFloer.strip, stripForm u q ∈ U ∧
      l (stripForm u q) = q.1 + (q.2 + θ.value (stripForm u) 0) * Complex.I)
    (hH : B.IsResidueMean Θ U l c r τ g H) :
    ∀ᶠ b in 𝓝 ((0 : ℂ), ξ), stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) b = 0 →
      b.1 ≠ 0 → H.IsDefinedAt (fun q => Φ (q, CR.rep b.2 q)) ∧
        H.value (fun q => Φ (q, CR.rep b.2 q)) = Fin.append (hitMap Φ g θ a m b).1.1
          ![(hitMap Φ g θ a m b).2.im, (hitMap Φ g θ a m b).2.im * (a b.2).re +
            (hitMap Φ g θ a m b).2.re * ((hitMap Φ g θ a m b).1.2 - τ),
              (hitMap Φ g θ a m b).2.re] := by
  filter_upwards [h.eventually_exists_disc hp hp' hT hJ,
    h.eventually_conditions hp hp' hJ.1 hf ha hg hgs hplace τ] with b h1 h2 h0 hb
  obtain ⟨u, hu, hpole⟩ := h1 h0 hb
  obtain ⟨⟨hgu, hgv⟩, ⟨h4, h5, hl⟩, hring, h6⟩ := h2 u hu hpole
  have hHu : ∀ q ∈ H.support, stripForm u q = Φ (q, CR.rep b.2 q) := fun q hq =>
    hpole.eq_outside q (H.support_subset_strip hq) (hH.lt_distFrom q hq).le
  refine ⟨fun q hq => by
    have := hH.isDefinedAt u hgu hring q hq
    rwa [hHu q hq] at this, ?_⟩
  rw [← H.value_congr hHu, hH.value_eq u hgu hring hu.isHolomorphicDisk (fun q hq =>
      ⟨hpole.mem_source q hq, h6 q hq⟩) (a b.2) _ (by linarith [h.pos]) h5, hl, hgv]
  congr 1
  funext i
  fin_cases i
  · rfl
  · simp
    ring
  · rfl

/-- The derivative along the solutions near the hit. -/
theorem IsHit.eventually_slope_eq (h : B.IsHit Θ Tα Tβ x y c r Φ Ψ V W ρ R v ξ) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hf : IsClosed {x | x ∈ O ∧ f x = 0}) (ha : B.IsZeroPlace c r Φ ξ a m)
    (hg : g.IsDefinedAt (stripForm v)) (hgs : ∀ q ∈ g.support ∪ θ.support,
      3 * r < StripRep.distFrom c q)
    (hplace : ∀ u, IsDiscBetween Tα Tβ J x y u → ∀ q ∈ HeegaardFloer.strip, stripForm u q ∈ U ∧
      l (stripForm u q) = q.1 + (q.2 + θ.value (stripForm u) 0) * Complex.I)
    (hH : B.IsResidueMean Θ U l c r τ g H) (hd : ContDiffAt ℝ ∞ (hitMap Φ g θ a m) (0, ξ))
    (hcurve : ∀ᶠ b in 𝓝 ((0 : ℂ), ξ),
      stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) b = 0 →
      ∀ w, fderiv ℝ (stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r)) b w = 0 →
        ∃ γ : ℝ → ℂ × StripSections d p, γ 0 = b ∧ HasDerivAt γ w 0 ∧
          ∀ᶠ t in 𝓝 0, stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) (γ t) = 0) :
    ∀ᶠ b in 𝓝 ((0 : ℂ), ξ), stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) b = 0 →
      b.1 ≠ 0 → (hitMap Φ g θ a m b).2.im = 0 → (hitMap Φ g θ a m b).1.2 = τ →
      ∀ w, fderiv ℝ (stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r)) b w = 0 →
        (H.slope (fun q => Φ (q, CR.rep b.2 q)) fun q =>
          GLUB.fibreDeriv Φ (q, CR.rep b.2 q) (CR.rep w.2 q)) =
          Fin.append (fderiv ℝ (hitMap Φ g θ a m) b w).1.1
            ![(fderiv ℝ (hitMap Φ g θ a m) b w).2.im,
              (fderiv ℝ (hitMap Φ g θ a m) b w).2.im * (a b.2).re +
                (hitMap Φ g θ a m b).2.re * (fderiv ℝ (hitMap Φ g θ a m) b w).1.2,
              (fderiv ℝ (hitMap Φ g θ a m) b w).2.re] := by
  have ha1 : ∀ᶠ b in 𝓝 ((0 : ℂ), ξ), DifferentiableAt ℝ a b.2 :=
    (continuous_snd.tendsto ((0 : ℂ), ξ)).eventually (((ha.contDiffAt_place.of_le
      (m := 1) (by simp)).eventually (by simp)).mono fun _ hb => hb.differentiableAt (by simp))
  have hd1 : ∀ᶠ b in 𝓝 ((0 : ℂ), ξ), DifferentiableAt ℝ (hitMap Φ g θ a m) b :=
    ((hd.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hb =>
      hb.differentiableAt (by simp)
  obtain ⟨ρ', hρ', hξ⟩ := h.isSectionOf.1
  have hmem : ((0 : ℂ), ξ) ∈ TR.stripDomain univ ρ := ⟨mem_univ _, h.isSectionOf.1⟩
  filter_upwards [(h.eventually_value_eq hp hp' hT hJ hf ha hg hgs hplace hH).eventually_nhds, ha1,
    hd1, hcurve, (TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set ℂ))
      ρ).mem_nhds hmem] with b h1 h2 h3 h4 h5 h0 hb him hτ w hw
  obtain ⟨γ, rfl, hγ, hγ0⟩ := h4 h0 w hw
  obtain ⟨-, ρ'', hρ'', h5⟩ := h5
  have hγc : Tendsto γ (𝓝 0) (𝓝 (γ 0)) := hγ.continuousAt
  have hsnd : HasDerivAt (fun t => (γ t).2) w.2 0 := hγ.snd
  have hv := h.toIsHitChart.hasDerivAt_value hp hp' H (η := (γ 0).2) (fun z hz =>
    ⟨mem_ball_zero_iff.2 ((h5 z).trans_lt hρ''), (h1.self_of_nhds h0 hb).1 z hz⟩) hsnd rfl
  have hS : ∀ᶠ t in 𝓝 (0 : ℝ), (H.value fun z => Φ (z, CR.rep (γ t).2 z)) =
      Fin.append (hitMap Φ g θ a m (γ t)).1.1
          ![(hitMap Φ g θ a m (γ t)).2.im, (hitMap Φ g θ a m (γ t)).2.im * (a (γ t).2).re +
            (hitMap Φ g θ a m (γ t)).2.re * ((hitMap Φ g θ a m (γ t)).1.2 - τ),
              (hitMap Φ g θ a m (γ t)).2.re] := by
    filter_upwards [hγ0, hγc.eventually h1, hγc.eventually
      ((isOpen_ne.preimage continuous_fst).mem_nhds hb)] with t h6 h7 h8
    exact (h7 h6 h8).2
  have hD : HasDerivAt (fun t => hitMap Φ g θ a m (γ t)) (fderiv ℝ (hitMap Φ g θ a m) (γ 0) w) 0 :=
    h3.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ rfl
  have hA : HasDerivAt (fun t => a (γ t).2) (fderiv ℝ a (γ 0).2 w.2) 0 :=
    h2.hasFDerivAt.comp_hasDerivAt_of_eq 0 hsnd rfl
  refine (hv.congr_of_eventuallyEq (hS.mono fun _ h => h.symm)).unique (hasDerivAt_pi.2 fun i => ?_)
  have him' : HasDerivAt (fun t => (hitMap Φ g θ a m (γ t)).2.im) _ 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hD.snd
  have hre' : HasDerivAt (fun t => (hitMap Φ g θ a m (γ t)).2.re) _ 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hD.snd
  have hare : HasDerivAt (fun t => (a (γ t).2).re) _ 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hA
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    exact hasDerivAt_pi.1 hD.fst.fst i
  · simp only [Fin.append_right]
    fin_cases i
    · exact him'
    · refine ((him'.mul hare).add (hre'.mul (hD.fst.snd.sub_const τ))).congr_deriv ?_
      simp [him, hτ]
    · exact hre'

end Solutions

section Sign

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O U : Set X} {f l : X → ℂ} {e : X} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {c : ℝ × ℝ} {r τ : ℝ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R S : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : FramedTori (d := d) Tα Tβ} {ξ : StripSections d p} {v : C(closedBall (0 : ℂ) 1, X)}
  {a m : StripSections d p → ℂ} {g : MeanCondition d X k} {θ : MeanCondition d X 1}
  {H : MeanCondition d X (k + 3)}

/-- If the conditions and the height of the zero have a sign at a hit, they are coordinates of the
kernel of the linearised equation, which is onto. -/
theorem IsHit.bijective_of_hasFieldSign (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hS : IsOrbitSetting p K J S φ)
    (h : B.IsHit Θ Tα Tβ (x : X) y c r Φ Ψ V W ρ R v ξ)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) {ε : ℤ} (hε : ε ≠ 0)
    (hsign : HasFieldSign o J φ v (fun w => Fin.append (g.slope (stripForm v) w) fun i =>
      hitHeight (B.fst ∘ B.toFun) (stripForm v) (Complex.equivRealProdCLM.symm c) w +
        θ.slope (stripForm v) w i) ε) :
    Function.Surjective (linearisation Φ J ξ) ∧
      FiniteDimensional ℝ (linearisation Φ J ξ).ker ∧
      Function.Bijective fun w : (linearisation Φ J ξ).ker =>
        (g.slope (stripForm v) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep w.1 q),
          hitHeight (B.fst ∘ B.toFun) (stripForm v) (Complex.equivRealProdCLM.symm c)
            (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep w.1 q)) +
          θ.slope (stripForm v) (fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep w.1 q)) 0) := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hbij := hsign.bijective hT hJ hS h.toIsDiscChart hv h.isSectionOf hε
  obtain ⟨hsur, hfin, -⟩ := hT.isRegularOfIndex hJ hJ.complex.1 x.2 y.2 hv hp hp' (n := k + 1)
    (by
      obtain ⟨-, r, Q, -, hr, hmap, hlin, hb, -, -⟩ := hsign
      exact ⟨r, _, hr.1, fun q hq => (hmap q hq).trans
        (Transverse.diskExtension_stripPoint v q).symm, hlin, rfl, rfl, hb⟩) Φ Ψ V W ρ R
          h.toIsDiscChart ξ h.isSectionOf
  refine ⟨hsur, hfin, fun w w' hw => hbij.1 ?_, fun z => ?_⟩
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using congrFun (congrArg Prod.fst hw) i
    · have h1 := congrArg Prod.snd hw
      fin_cases i
      simpa using h1
  · obtain ⟨w, hw⟩ := hbij.2 (Fin.append z.1 fun _ => z.2)
    refine ⟨w, Prod.ext (funext fun i => ?_) ?_⟩
    · simpa using congrFun hw (Fin.castAdd 1 i)
    · simpa using congrFun hw (Fin.natAdd k 0)

/-- **The sign of the discs with a small positive residue near a hit** is that of the hit. -/
theorem IsHit.eventually_hasFieldSign (h𝒥 : ∀ L, IsTamedPath Tα Tβ L → L ∈ 𝒥)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hS : IsOrbitSetting p K J S φ)
    (h : B.IsHit Θ Tα Tβ (x : X) y c r Φ Ψ V W ρ R v ξ)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)
    (hf : IsClosed {x | x ∈ O ∧ f x = 0}) (ha : B.IsZeroPlace c r Φ ξ a m)
    (hg : g.IsDefinedAt (stripForm v)) (hθ : θ.IsDefinedAt (stripForm v))
    (hgs : ∀ q ∈ g.support ∪ θ.support, 3 * r < StripRep.distFrom c q)
    (hplace : ∀ u, IsDiscBetween Tα Tβ J (x : X) y u → ∀ q ∈ HeegaardFloer.strip,
      stripForm u q ∈ U ∧ l (stripForm u q) = q.1 + (q.2 + θ.value (stripForm u) 0) * Complex.I)
    (hH : B.IsResidueMean Θ U l c r τ g H) {ε : ℤ} (hε : ε ≠ 0)
    (hsign : HasFieldSign o J φ v (fun w => Fin.append (g.slope (stripForm v) w) fun i =>
      hitHeight (B.fst ∘ B.toFun) (stripForm v) (Complex.equivRealProdCLM.symm c) w +
        θ.slope (stripForm v) w i) ε) :
    ∀ᶠ b in 𝓝 ((0 : ℂ), ξ), stripMap (chartLead Φ fun _ => J) (B.poleZero Φ c r) b = 0 →
      b.1 ≠ 0 → (hitMap Φ g θ a m b).2.im = 0 → 0 < (hitMap Φ g θ a m b).2.re →
      (hitMap Φ g θ a m b).1.2 = τ → ∀ (φ' : WhitneyClass Tα Tβ (x : X) y) (u),
        IsDiscBetween Tα Tβ J (x : X) y u → EmbeddedKahler.IsCutOutWithIndex J φ' u (k + 1 + 2) →
        B.IsPoleChange Θ c r (poleCut c r) b.1 (fun q => Φ (q, CR.rep b.2 q)) (stripForm u) →
        HasFieldSign o J φ' u (H.slope (stripForm u)) ε := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  obtain ⟨hsur, hfin, hbij⟩ := h.bijective_of_hasFieldSign hT hJ hS hv hε hsign
  obtain ⟨hc, P, hP, hP'⟩ := h.contDiffAt_hitMap hp hp' hT hJ hsur ha hg hθ
  obtain ⟨-, hcurve⟩ := h.exists_coordinates hp hp' hT hJ hsur ha hg hθ hbij
  have hslope := h.eventually_slope_eq hp hp' hT hJ hf ha hg hgs hplace hH hc hcurve
  obtain ⟨A, hA⟩ := exists_appendMap k
  have hder : HasDerivAt (SymplecticKhovanov.planeForm (B.fst ∘ B.toFun) (stripForm v))
      (deriv (SymplecticKhovanov.planeForm (B.fst ∘ B.toFun) (stripForm v))
        (Complex.equivRealProdCLM.symm c)) (Complex.equivRealProdCLM.symm c) :=
    (differentiableAt_of_deriv_ne_zero h.deriv_ne_zero).hasDerivAt
  have hE : ContinuousAt (fun b => A.comp (fderiv ℝ (hitMap Φ g θ a m) b)) (0, ξ) :=
    (ContinuousLinearMap.compL ℝ (ℂ × StripSections d p) (((Fin k → ℝ) × ℝ) × ℂ)
      (Fin (k + 1 + 2) → ℝ) A).continuous.continuousAt.comp
        (hc.fderiv_right (m := 0) (by simp)).continuousAt
  have hmain := h.toIsHitChart.eventually_hasFieldSign h𝒥 hT hJ hS hv h.isSectionOf
    (fun q hq => h.eq_zero_iff q (by linarith [h.pos])) h.deriv_ne_zero hder hsign hε hE
    ha.inverse_ne_zero (fun ζ hζ => by
      rw [ContinuousLinearMap.comp_apply, hA, hP]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', map_zero, hP' ζ hζ]
      congr 1
      · funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp
        · fin_cases i
          simp
      · funext i
        fin_cases i <;> rfl) fun b => by
      simp only [ContinuousLinearMap.comp_apply, hA, Fin.append_right, hP]
      simp [mul_comm]
  filter_upwards [hmain, hslope] with b h1 h2 h0 hb him hre hτ φ' u hu hcut hpole
  refine HasFieldSign.of_residue (s := (a b.2).re) hre (h1 h0 φ' u hu hcut hpole _
    fun w hw η hη _ => ?_)
  have h3 : H.slope (stripForm u) η = _ := (H.slope_congr (fun q hq => hpole.eq_outside q
    (H.support_subset_strip hq) (hH.lt_distFrom q hq).le) fun q hq =>
      hη q (H.support_subset_strip hq) (hH.lt_distFrom q hq)).trans (h2 h0 hb him hτ w hw)
  rw [ContinuousLinearMap.comp_apply, hA, h3]
  exact append_residue hre.ne' _

end Sign

end BlowDown

end SeidelSmith
