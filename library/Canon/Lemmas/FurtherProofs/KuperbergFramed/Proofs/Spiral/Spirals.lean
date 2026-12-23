/-
Framings with spirals at the base points of the upper circles.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramedIn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Place
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StrictCode

/-!
# Spirals at the base points of the upper circles

A framing which is presented by a Heegaard diagram can be changed by spirals at the base points of
the upper circles. The diagram with its base points stays the same and presents the new framing. At
the crossings of a circle with `e` spirals the exponent of the antipode grows by `2 e` and that of
the tilt falls by `e`, and the number of the framing grows by `4 e`.

## Main results

* `FurtherProofs.KuperbergFramed.exists_spirals`: for the codes of framed diagrams.
* `FurtherProofs.KuperbergFramed.IsFramedIn.exists_spiral`: the numbers which spirals give.
* `FurtherProofs.KuperbergFramed.exists_spirals_of_isLooselyPresented`: for framed diagrams whose
  circles cross transversally.
-/

open Set Filter Module Topology Kuperberg Manifold Manifold3.KKT TranslationFilling
open IsPresentedFraming (IsPresentedIn)
open scoped Manifold ContDiff Topology Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h : M → ℝ} {g : ℕ} {α β : Fin g → Circle → M} {χ' : VecThree → M} {H₁ H₂ : Set M} {X : Type*}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The unit normal where the first vector of the frame is normal to the surface and points up. -/
theorem unitNormal_of_isCombingZero {p : M} (hz : IsCombingZero F h p)
    (hpos : 0 < frameGradient F h p 0) : unitNormal F h p = EuclideanSpace.single 0 1 := by
  have h1 : gradVec F h p = frameGradient F h p 0 • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i
    · simp [gradVec_apply]
    · simp [gradVec_apply, hz.1]
    · simp [gradVec_apply, hz.2]
  rw [unitNormal, h1, norm_smul, Real.norm_of_nonneg hpos.le, smul_smul]
  simp [hpos.ne']

/-- One spiral, for presented diagrams. -/
theorem exists_spiral {lower upper : Fin g → ℝ × List X} {n t n' t' : X → ℤ}
    (hc : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hp : IsPresentedIn o F H₁ H₂ α β χ') (j₀ : Fin g) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hn : ∀ j, ∀ x ∈ (upper j).2, n' x = n x - 2 * (Pi.single j₀ σ : Fin g → ℤ) j ∧
      t' x = t x + (Pi.single j₀ σ : Fin g → ℤ) j) :
    ∃ q : M → ℍ[ℝ], Continuous q ∧ (∀ x, Quaternion.normSq (q x) = 1) ∧
      IsFramedHeegaardCode o (frameMul F fun x => rotor (q x)) H₁ H₂ α β lower upper n' t' ∧
      IsPresentedIn o (frameMul F fun x => rotor (q x)) H₁ H₂ α β χ' ∧ ∀ p, HasFramingNumber o F p →
        HasFramingNumber o (frameMul F fun x => rotor (q x)) (p - 4 * σ) := by
  obtain ⟨h, ϑl, ψl, ϑu, ψu, hC, hZ, hR⟩ := isFramedHeegaardCode_iff.1 hc
  obtain ⟨hχ', hinj, hpres, hsgn, hoff, hmodel, ⟨Θ, hΘ⟩, Θ', hΘ'⟩ := hp
  obtain ⟨χ, hP⟩ := eventually_isSpiralPlace hC hχ'.continuous (fun v hv j z => (hoff v hv j z).2)
    j₀
  obtain ⟨r₀, hP₀⟩ := hP.exists
  have hbase : unitNormal F h (χ 0) = EuclideanSpace.single 0 1 := by
    obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, -, h1, h2, h3⟩, -⟩ := hC.upper j₀
    rw [← hP₀.base, one_mul] at h3
    rw [← hP₀.base] at h1 h2
    exact unitNormal_of_isCombingZero ⟨h1, h2⟩ h3
  have hu : {p | 0 ≤ (1 : ℝ) * h p} = H₂ := by simp [hC.eq_upper]
  have hl : {p | (1 : ℝ) * h p ≤ 0} = H₁ := by simp [hC.eq_lower]
  have hu' : {p | (-1 : ℝ) * h p ≤ 0} = H₂ := by simp [hC.eq_upper]
  have hl' : {p | 0 ≤ (-1 : ℝ) * h p} = H₁ := by simp [hC.eq_lower]
  rw [← hu, ← hl] at hΘ
  rw [← hu', ← hl', ← neg_div] at hΘ'
  have hmem : ∀ {r : ℝ}, 0 < r → χ 0 ∈ χ '' Metric.closedBall 0 (12 * r) := fun hr =>
    mem_image_of_mem χ (Metric.mem_closedBall_self (by positivity))
  have hnot : χ 0 ∉ χ' '' Metric.closedBall 0 1 := by
    rintro ⟨v, hv, hv0⟩
    exact (hoff v (mem_closedBall_zero_iff.1 hv) j₀ 1).2 (hv0.trans hP₀.base)
  have hlow := eventually_isFan_lower hC.isFraming hC.contMDiff hP₀.chart hbase
    (hP.mono fun r hr => hr.field) hχ'.continuous hΘ'
    (fun i hi => hC.upper_base_ne j₀ i 1 (hi.symm.trans hP₀.base)) hnot
  obtain ⟨r, hPr, hlow⟩ := (hP.and hlow).exists
  have hr := hPr.field.pos
  have hupp := eventually_isFan_upper hC.isFraming hC.contMDiff hPr.chart hPr.field hχ'.continuous
    hΘ (fun j y hy hyj => ?_) (fun y hy => ?_) σ
  · obtain ⟨δ, hupp, hδ⟩ := (hupp.and (Ioc_mem_nhdsGT one_pos)).exists
    have hout : ∀ p ∉ χ '' Metric.closedBall 0 (12 * r), spiralFrame F h χ r δ σ p = F p :=
      fun p hp => hPr.spiralFrame_eq hδ.1 hδ.2 hp
    refine ⟨spiralQuat χ (fun y => unitNormal F h (χ y)) r δ σ,
      continuous_spiralQuat hPr.chart hPr.field hδ.1 hδ.2 σ,
      normSq_spiralQuat hPr.chart hPr.field hδ.1, isFramedHeegaardCode_iff.2 ⟨h, _, _, _, _,
      hPr.isCombed hδ.1 hδ.2 hC, ?_, ?_⟩, ⟨hχ', hinj, hpres, hsgn, hoff, fun v hv => ?_, ⟨Θ, ?_⟩,
      Θ', ?_⟩, fun p hp => hPr.hasFramingNumber hδ.1 hδ.2 hσ hp⟩
    · refine hZ.of_screw (a := fun p => σ * spiralAmount χ r p) hC.isFraming hC.contMDiff
        (fun p hp h0 => ?_) (continuous_const.mul (continuous_spiralAmount hPr.chart hr))
        (fun p hp w => ?_) (isFraming_spiralFrame hPr.chart hPr.field hδ.1 hC.isFraming hδ.2)
      · obtain ⟨i, hi⟩ := hC.regular p hp
        exact hi (by rw [← gradVec_apply, h0]; rfl)
      · rw [← spiralQuat_eq_screw hPr.chart hPr.field hδ.1 hp.le]
        exact spiralFrame_apply hPr.chart hPr.field hδ.1 p w
    · refine hR.add_upper (fun i z => hout _ (hPr.lower i z)) (fun i z j s hs => ?_) hn
      rw [← hs, hPr.spiralAmount_eq (hPr.lower i z)]
      simp
    · have h1 := hout _ (hPr.ball v hv)
      rw [spiralFrame] at h1
      rw [h1]
      exact hmodel v hv
    · rwa [← hu, ← hl]
    · rw [← hu', ← hl', ← neg_div]
      exact hlow δ hδ.1 hδ.2 σ
  · refine hPr.chart.2.1 ?_
    by_cases hj : j = j₀
    · rw [hyj, hj, hPr.base]
    · exact absurd (hyj ▸ mem_image_of_mem χ hy) (hPr.upper j hj 1)
  · rintro ⟨v, hv, hvy⟩
    exact hPr.ball v (mem_closedBall_zero_iff.1 hv) (hvy ▸ mem_image_of_mem χ hy)

omit [CompactSpace M] in
/-- **The diagram loosely presents the framing with the spiral.** -/
theorem IsSpiralPlace.isLooselyPresented {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}
    {j₀ : Fin g} {χ : VecThree → M} {r : ℝ} (hP : IsSpiralPlace o F h α β χ' j₀ χ r)
    (hC : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) (hp : IsLooselyPresented o F h α β χ')
    (σ : ℤ) : IsLooselyPresented o (spiralFrame F h χ r 1 σ) h α β χ' := by
  have hr := hP.field.pos
  have hball : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → ∀ p ∈ χ' '' startBall ε,
      p ∉ χ '' Metric.closedBall 0 (12 * r) := by
    rintro ε hε _ ⟨v, hv, rfl⟩
    exact hP.ball v (norm_le_one_of_mem_startBall hε hv)
  refine ⟨hp.chart, hp.off, ?_, ?_⟩
  · refine hp.lower.spiral_lower hC.contMDiff
      (fun i => (hC.isHeegaardDiagram.lower_isEmbedding i).continuous) hP.chart hP.field one_pos
      le_rfl ?_
    rintro p (⟨i, rfl⟩ | hp)
    exacts [hP.lower i 1, hball (.inr rfl) p hp]
  · refine hp.upper.spiral_upper (fun i => (hC.isHeegaardDiagram.upper_isEmbedding i).continuous)
      hP.chart hP.field one_pos ?_
    rintro p (⟨j, rfl⟩ | hp) hps
    · by_cases hj : j = j₀
      · subst hj
        have h1 : β j 1 ∈ spiralShell χ r 1 := hps
        rw [← hP.base] at h1
        exact apply_zero_notMem_spiralShell hP.chart hr h1
      · exact hP.upper j hj 1 (spiralShell_subset hr le_rfl hps)
    · exact hball (.inl rfl) p hp (spiralShell_subset hr le_rfl hps)

/-- One spiral, for loosely presented diagrams. -/
theorem exists_spiral_of_isLooselyPresented {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}
    {lower upper : Fin g → List X} {n t n' t' : X → ℤ}
    (hC : IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu ψu)
    (hp : IsLooselyPresented o F h α β χ') (hR : IsReading α β ϑl ψl ϑu ψu lower upper n t)
    (j₀ : Fin g) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hn : ∀ j, ∀ x ∈ upper j, n' x = n x - 2 * (Pi.single j₀ σ : Fin g → ℤ) j ∧
      t' x = t x + (Pi.single j₀ σ : Fin g → ℤ) j) :
    ∃ (q : M → ℍ[ℝ]) (ϑu' ψu' : Fin g → ℝ → ℝ), Continuous q ∧
      (∀ x, Quaternion.normSq (q x) = 1) ∧
      IsCombed o (frameMul F fun x => rotor (q x)) {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu'
        ψu' ∧ IsLooselyPresented o (frameMul F fun x => rotor (q x)) h α β χ' ∧
      IsReading α β ϑl ψl ϑu' ψu' lower upper n' t' ∧ ∀ p, HasFramingNumber o F p →
        HasFramingNumber o (frameMul F fun x => rotor (q x)) (p - 4 * σ) := by
  obtain ⟨χ, hP⟩ := eventually_isSpiralPlace hC hp.chart.1.continuous
    (fun v hv j z => (hp.off v hv j z).2) j₀
  obtain ⟨r, hP⟩ := hP.exists
  refine ⟨spiralQuat χ (fun y => unitNormal F h (χ y)) r 1 σ, _, _,
    continuous_spiralQuat hP.chart hP.field one_pos le_rfl σ,
    normSq_spiralQuat hP.chart hP.field one_pos, hP.isCombed one_pos le_rfl hC,
    hP.isLooselyPresented hC hp σ, hR.add_upper (fun i z j s hs => ?_) hn,
    fun p hp => hP.hasFramingNumber one_pos le_rfl hσ hp⟩
  rw [← hs, hP.spiralAmount_eq (hP.lower i z)]
  simp

/-- A property of families of integers which holds for sums can be checked for the unit vectors and
their opposites. -/
theorem forall_of_add_of_single {Q : (Fin g → ℤ) → Prop} (h0 : Q 0)
    (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hs : ∀ j, ∀ s : ℤ, s = 1 ∨ s = -1 → Q (Pi.single j s)) (e : Fin g → ℤ) : Q e := by
  rw [← Finset.univ_sum_single e]
  refine Finset.sum_induction _ Q hadd h0 fun j _ => ?_
  induction e j using Int.induction_on with
  | zero => simpa using h0
  | succ n ih => exact Pi.single_add (f := fun _ => ℤ) j n 1 ▸ hadd _ _ ih (hs j 1 (.inl rfl))
  | pred n ih =>
    rw [sub_eq_add_neg]
    exact Pi.single_add (f := fun _ => ℤ) j (-n) (-1) ▸ hadd _ _ ih (hs j (-1) (.inr rfl))

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- Two turns one after the other. -/
theorem frameMul_rotor_frameMul {q q' : M → ℍ[ℝ]} (hq : ∀ x, Quaternion.normSq (q x) = 1)
    (hq' : ∀ x, Quaternion.normSq (q' x) = 1) :
    frameMul (frameMul F fun x => rotor (q x)) (fun x => rotor (q' x)) =
      frameMul F fun x => rotor (q x * q' x) := by
  have hb : ∀ {q : M → ℍ[ℝ]}, (∀ x, Quaternion.normSq (q x) = 1) →
      ∀ x, Function.Bijective (rotor (q x)) := fun hq x =>
    bijective_of_det_pos (by rw [det_rotor, hq, one_pow]; exact one_pos)
  rw [frameMul_frameMul (hb hq) (hb hq')]
  simp only [rotor_mul]

/-- **Spirals at the base points of the upper circles**, for presented diagrams. -/
theorem exists_spirals {lower upper : Fin g → ℝ × List X} {n t n' t' : X → ℤ}
    (hc : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hp : IsPresentedIn o F H₁ H₂ α β χ') (e : Fin g → ℤ)
    (hn : ∀ j, ∀ x ∈ (upper j).2, n' x = n x + 2 * e j ∧ t' x = t x - e j) :
    ∃ q : M → ℍ[ℝ], Continuous q ∧ (∀ x, Quaternion.normSq (q x) = 1) ∧
      IsFramedHeegaardCode o (frameMul F fun x => rotor (q x)) H₁ H₂ α β lower upper n' t' ∧
      IsPresentedIn o (frameMul F fun x => rotor (q x)) H₁ H₂ α β χ' ∧ ∀ p, HasFramingNumber o F p →
        HasFramingNumber o (frameMul F fun x => rotor (q x)) (p + 4 * ∑ j, e j) := by
  obtain ⟨j, hj⟩ : ∃ j : X → Fin g, ∀ j₀ x, x ∈ (upper j₀).2 ↔ j x = j₀ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, j, _, _, _, _, _, _, hj⟩ := isFramedHeegaardCode_iff.1 hc
    exact ⟨j, fun j₀ => (hj j₀).2⟩
  obtain rfl : n' = fun x => n x + 2 * e (j x) := funext fun x => (hn _ x ((hj _ x).2 rfl)).1
  obtain rfl : t' = fun x => t x - e (j x) := funext fun x => (hn _ x ((hj _ x).2 rfl)).2
  clear hn
  revert F n t
  refine forall_of_add_of_single (Q := fun e => ∀ {F : (p : M) → VecThree ≃ₗ[ℝ]
    TangentSpace (𝓡 3) p} {n t : X → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t →
    IsPresentedIn o F H₁ H₂ α β χ' → ∃ q : M → ℍ[ℝ], Continuous q ∧
      (∀ x, Quaternion.normSq (q x) = 1) ∧ IsFramedHeegaardCode o (frameMul F fun x => rotor (q x))
        H₁ H₂ α β lower upper (fun x => n x + 2 * e (j x)) (fun x => t x - e (j x)) ∧
      IsPresentedIn o (frameMul F fun x => rotor (q x)) H₁ H₂ α β χ' ∧ ∀ p, HasFramingNumber o F p →
        HasFramingNumber o (frameMul F fun x => rotor (q x)) (p + 4 * ∑ j, e j)) ?_ ?_ ?_ e
  · intro F n t hc hp
    have h1 : (frameMul F fun _ : M => rotor 1) = F := funext fun p => frameMul_eq_self rotor_one
    refine ⟨fun _ => 1, continuous_const, fun _ => map_one _, ?_⟩
    rw [h1]
    exact ⟨by simpa using hc, hp, fun p hp => by simpa using hp⟩
  · intro a b ha hb F n t hc hp
    obtain ⟨q, hq, hq1, hG, hGp, hGn⟩ := ha hc hp
    obtain ⟨q', hq', hq1', hG', hGp', hGn'⟩ := hb hG hGp
    rw [frameMul_rotor_frameMul hq1 hq1'] at hG' hGp' hGn'
    refine ⟨fun x => q x * q' x, hq.mul hq', fun x => by rw [map_mul, hq1, hq1', one_mul], ?_, hGp',
      fun p hp => ?_⟩
    · convert hG' using 2
      · simp only [Pi.add_apply]
        ring
      · simp only [Pi.add_apply]
        ring
    · convert hGn' _ (hGn p hp) using 1
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      push_cast
      ring
  · intro j₀ s hs F n t hc hp
    obtain ⟨q, hq, hq1, hG, hGp, hGn⟩ := exists_spiral (σ := -s) (n' := fun x => n x + 2 *
      (Pi.single j₀ s : Fin g → ℤ) (j x)) (t' := fun x => t x - (Pi.single j₀ s : Fin g → ℤ) (j x))
      hc hp j₀ (hs.symm.imp neg_eq_iff_eq_neg.2 fun h => neg_inj.2 h) fun j₁ x hx => by
        rw [(hj _ _).1 hx, Pi.single_neg, Pi.neg_apply]
        constructor <;> ring
    refine ⟨q, hq, hq1, hG, hGp, fun p hp => ?_⟩
    convert hGn p hp using 1
    rw [Finset.sum_pi_single']
    simp

/-- **Any number of spirals** at the base point of one upper circle. -/
theorem IsFramedIn.exists_spiral (hF : IsFramedIn o F H₁ H₂ α β χ') (hg : 0 < g) {p : ℝ}
    (hp : HasFramingNumber o F p) (n : ℤ) :
    ∃ q : M → ℍ[ℝ], Continuous q ∧ (∀ x, Quaternion.normSq (q x) = 1) ∧
      IsFramedIn o (frameMul F fun x => rotor (q x)) H₁ H₂ α β χ' ∧
      HasFramingNumber o (frameMul F fun x => rotor (q x)) (p + 4 * n) := by
  obtain ⟨hF, c, lower, upper, m, t, hc⟩ := hF
  obtain ⟨j, hj⟩ : ∃ j : Fin c → Fin g, ∀ j₀ x, x ∈ (upper j₀).2 ↔ j x = j₀ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, j, _, _, _, _, _, _, hj⟩ := isFramedHeegaardCode_iff.1 hc
    exact ⟨j, fun j₀ => (hj j₀).2⟩
  obtain ⟨q, hq, hq1, hG, hGp, hGn⟩ := exists_spirals hc hF (Pi.single ⟨0, hg⟩ n)
    (n' := fun x => m x + 2 * (Pi.single ⟨0, hg⟩ n : Fin g → ℤ) (j x))
    (t' := fun x => t x - (Pi.single ⟨0, hg⟩ n : Fin g → ℤ) (j x)) fun j₀ x hx => by
      rw [(hj j₀ x).1 hx]
      exact ⟨rfl, rfl⟩
  refine ⟨q, hq, hq1, ⟨hGp, c, lower, upper, _, _, hG⟩, ?_⟩
  have h1 := hGn p hp
  rwa [Finset.sum_pi_single', if_pos (Finset.mem_univ _)] at h1

/-- **Spirals at the base points of the upper circles**, for loosely presented diagrams. -/
theorem exists_spirals_of_isLooselyPresented {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}
    {lower upper : Fin g → List X} {n t n' t' : X → ℤ}
    (hC : IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu ψu)
    (hp : IsLooselyPresented o F h α β χ') (hR : IsReading α β ϑl ψl ϑu ψu lower upper n t)
    (e : Fin g → ℤ) (hn : ∀ j, ∀ x ∈ upper j, n' x = n x + 2 * e j ∧ t' x = t x - e j) :
    ∃ (q : M → ℍ[ℝ]) (ϑu' ψu' : Fin g → ℝ → ℝ), Continuous q ∧
      (∀ x, Quaternion.normSq (q x) = 1) ∧
      IsCombed o (frameMul F fun x => rotor (q x)) {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu'
        ψu' ∧ IsLooselyPresented o (frameMul F fun x => rotor (q x)) h α β χ' ∧
      IsReading α β ϑl ψl ϑu' ψu' lower upper n' t' ∧ ∀ p, HasFramingNumber o F p →
        HasFramingNumber o (frameMul F fun x => rotor (q x)) (p + 4 * ∑ j, e j) := by
  obtain ⟨j, hj⟩ : ∃ j : X → Fin g, ∀ j₀ x, x ∈ upper j₀ ↔ j x = j₀ := by
    obtain ⟨_, j, _, _, _, _, _, _, hj⟩ := hR
    exact ⟨j, fun j₀ => (hj j₀).2⟩
  obtain rfl : n' = fun x => n x + 2 * e (j x) := funext fun x => (hn _ x ((hj _ x).2 rfl)).1
  obtain rfl : t' = fun x => t x - e (j x) := funext fun x => (hn _ x ((hj _ x).2 rfl)).2
  clear hn
  revert F ϑu ψu n t
  refine forall_of_add_of_single (Q := fun e => ∀ {F : (p : M) → VecThree ≃ₗ[ℝ]
    TangentSpace (𝓡 3) p} {ϑu ψu : Fin g → ℝ → ℝ} {n t : X → ℤ},
    IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu ψu →
    IsLooselyPresented o F h α β χ' → IsReading α β ϑl ψl ϑu ψu lower upper n t →
    ∃ (q : M → ℍ[ℝ]) (ϑu' ψu' : Fin g → ℝ → ℝ), Continuous q ∧
      (∀ x, Quaternion.normSq (q x) = 1) ∧
      IsCombed o (frameMul F fun x => rotor (q x)) {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu'
        ψu' ∧ IsLooselyPresented o (frameMul F fun x => rotor (q x)) h α β χ' ∧
      IsReading α β ϑl ψl ϑu' ψu' lower upper (fun x => n x + 2 * e (j x))
        (fun x => t x - e (j x)) ∧ ∀ p, HasFramingNumber o F p →
        HasFramingNumber o (frameMul F fun x => rotor (q x)) (p + 4 * ∑ j, e j)) ?_ ?_ ?_ e
  · intro F ϑu ψu n t hC hp hR
    have h1 : (frameMul F fun _ : M => rotor 1) = F := funext fun p => frameMul_eq_self rotor_one
    refine ⟨fun _ => 1, ϑu, ψu, continuous_const, fun _ => map_one _, ?_⟩
    rw [h1]
    exact ⟨hC, hp, by simpa using hR, fun p hp => by simpa using hp⟩
  · intro a b ha hb F ϑu ψu n t hC hp hR
    obtain ⟨q, ϑu', ψu', hq, hq1, hGC, hGp, hGR, hGn⟩ := ha hC hp hR
    obtain ⟨q', ϑ, ψ, hq', hq1', hGC', hGp', hGR', hGn'⟩ := hb hGC hGp hGR
    rw [frameMul_rotor_frameMul hq1 hq1'] at hGC' hGp' hGn'
    refine ⟨fun x => q x * q' x, ϑ, ψ, hq.mul hq', fun x => by rw [map_mul, hq1, hq1', one_mul],
      hGC', hGp', ?_, fun p hp => ?_⟩
    · convert hGR' using 2
      · simp only [Pi.add_apply]
        ring
      · simp only [Pi.add_apply]
        ring
    · convert hGn' _ (hGn p hp) using 1
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      push_cast
      ring
  · intro j₀ s hs F ϑu ψu n t hC hp hR
    obtain ⟨q, ϑ, ψ, hq, hq1, hGC, hGp, hGR, hGn⟩ := exists_spiral_of_isLooselyPresented (σ := -s)
      (n' := fun x => n x + 2 * (Pi.single j₀ s : Fin g → ℤ) (j x))
      (t' := fun x => t x - (Pi.single j₀ s : Fin g → ℤ) (j x)) hC hp hR j₀
      (hs.symm.imp neg_eq_iff_eq_neg.2 fun h => neg_inj.2 h) fun j₁ x hx => by
        rw [(hj _ _).1 hx, Pi.single_neg, Pi.neg_apply]
        constructor <;> ring
    refine ⟨q, ϑ, ψ, hq, hq1, hGC, hGp, hGR, fun p hp => ?_⟩
    convert hGn p hp using 1
    rw [Finset.sum_pi_single']
    simp

end FurtherProofs.KuperbergFramed

end
