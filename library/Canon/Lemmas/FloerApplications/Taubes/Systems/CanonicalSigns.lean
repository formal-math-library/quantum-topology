/-
The signs of canonical framings of ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.CylinderFamilies
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndFramings
import Canon.Lemmas.FloerApplications.Taubes.Systems.SlowSystems
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OneMovingLimit

/-!
# Signs of canonical framings

The loop of an elliptic end can be deformed to a complex linear one.

## Main result

* `FarFloer.Taubes.AreLoopSigns.hasEndSign_canonical`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Function GaugeAnalysis Manifold MeasureTheory
open FurtherProofs.InstantonKnot Set
open SingularInstanton (Border relSign)
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

section Border

variable {P : ℝ → ℝ → ℂ →L[ℝ] ℂ} {A : ℝ → ℂ →L[ℝ] ℂ}

/-- **One complex border frames all operators** along a deformation. -/
private theorem exists_isFraming_endBorder (hP : IsEllipticDeformation P A) : ∃ k : ℤ,
    (endBorder (fun t => (complexPart (A t) 1).re) k).IsComplexFraming
      (cylinderOperator (switchedPotential (P 1) fun t => complexPart (A t)))
      (fun f s t => I * f s t) (fun f s t => I * f s t) cylinderFields cylinderFields
        cylinderForms ∧
    ∀ y ∈ Icc (0 : ℝ) 1, (endBorder (fun t => (complexPart (A t) 1).re) k).IsFraming
      (cylinderOperator (switchedPotential (P y) fun t => complexPart (A t))) cylinderFields
        cylinderFields cylinderForms := by
  obtain ⟨rfl, hc, hr, hI⟩ := id hP
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hr' (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      IsSymmetricLoop (P y) ∧ IsNondegeneratePotential (P y) := by
    obtain ⟨h1, h2, h3, h4⟩ := hr y hy
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  have hC := isSymmetricLoop_complexPart (hr' 0 h0).1
  have hre {L : ℝ → ℂ →L[ℝ] ℂ} (hL : IsSymmetricLoop L) (hLI : ∀ t z, L t (I * z) = I * L t z) :
      ContDiff ℝ ∞ (fun t => (L t 1).re) ∧ Periodic (fun t => (L t 1).re) 1 ∧
        L = fun t => ((L t 1).re : ℂ) • .id ℝ ℂ :=
    ⟨reCLM.contDiff.comp (hL.contDiff.clm_apply contDiff_const),
      fun t => congrArg (fun K : ℂ →L[ℝ] ℂ => (K 1).re) (hL.periodic t), funext fun t =>
        eq_scalar_of_commutes (hLI t) (im_apply_one_of_commutes (hL.inner_apply t) (hLI t))⟩
  obtain ⟨hσ, hσp, hσe⟩ := hre hC fun t => complexPart_commutes (P 0 t)
  obtain ⟨hq, hqp, hqe⟩ := hre (hr' 1 h1).1 hI
  obtain ⟨hn, hrot⟩ := rotatesBelow_of_isEllipticDeformation hP fun t => congrFun hqe t
  have hG := isFraming_endBorder_scalar hq hqp hσ hσp hn (hqe ▸ hrot 1 h1)
  rw [← hσe, ← hqe] at hG
  obtain ⟨f, hf, -⟩ := exists_isFraming_switched (hr' 0 h0).1 (hr' 0 h0).2 hC
  obtain ⟨s, hs, ht⟩ := exists_transportSign_switched hc.continuousOn hr' hC hf hG
  obtain ⟨h2, h3⟩ := exists_framing_of_transportSign (U0 := cylinderSubmodule)
    (T0 := cylinderSubmodule) ht (by rcases hs with rfl | rfl <;> decide)
  refine ⟨_, ⟨_, _, _, _, _, rfl, fun u _ i => rfl, hG⟩, fun y hy => ?_⟩
  obtain ⟨g, hg, hg'⟩ := h3 y hy
  obtain ⟨h4, h5, h6, -⟩ := hr y hy
  refine isFraming_of_injective (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
    (SingularInstanton.IsLinearOn.isLinearMap (U0 := cylinderSubmodule)
      (isLinearOn_cylinderOperator _)) hg (by omega) hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1
        fun x hx he => ?_
  rw [hσe] at he
  exact endBorder_injective (isSwitched_switchedPotential h4 h5 h6 hσ hσp) (hrot y hy) x hx he

/-- The vectors of this border have compact support. -/
private theorem endBorder_ψ_eq_zero (σ : ℝ → ℝ) (k : ℤ) (j : Fin (endBorder σ k).m) {s : ℝ}
    (hs : 3 < |s|) (t : ℝ) : (endBorder σ k).ψ j s t = 0 := by
  have h1 : deriv (fun s' : ℝ => (Real.smoothTransition (s' + 3) : ℂ)) s = 0 := by
    rcases lt_abs.1 hs with h | h
    · refine (EventuallyEq.deriv_eq ?_).trans (deriv_const s (1 : ℂ))
      filter_upwards [lt_mem_nhds h] with x hx
      rw [Real.smoothTransition.one_of_one_le (by linarith), ofReal_one]
    · refine (EventuallyEq.deriv_eq ?_).trans (deriv_const s (0 : ℂ))
      filter_upwards [gt_mem_nhds (lt_neg.1 h)] with x hx
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), ofReal_zero]
  simp only [endBorder, Border.ofComplex, Border.ψ]
  split_ifs <;> simp [h1]

/-- **A complex border for canonical framings** along a deformation. -/
private theorem exists_isFraming_of_isCanonicalFraming (hP : IsEllipticDeformation P A)
    {g : Border CylinderField CylinderField} (hg : IsCanonicalFraming A g) :
    g.IsFraming (cylinderOperator (switchedPotential A fun t => complexPart (A t)))
        cylinderFields cylinderFields cylinderForms ∧
      ∃ G : Border CylinderField CylinderField,
        (∀ j s, 3 < |s| → ∀ t, G.ψ j s t = 0) ∧
        G.IsComplexFraming (cylinderOperator (switchedPotential (P 1) fun t => complexPart (A t)))
          (fun f s t => I * f s t) (fun f s t => I * f s t) cylinderFields cylinderFields
            cylinderForms ∧
        (∀ y ∈ Icc (0 : ℝ) 1, G.IsFraming
          (cylinderOperator (switchedPotential (P y) fun t => complexPart (A t))) cylinderFields
            cylinderFields cylinderForms) ∧
        relSign (cylinderOperator (switchedPotential A fun t => complexPart (A t)))
          cylinderFields cylinderFields cylinderForms g G = 1 := by
  obtain ⟨k, h1, h2⟩ := exists_isFraming_endBorder hP
  obtain ⟨P', hP', hg⟩ := hg
  obtain ⟨k', h3, h4, -, h5⟩ := exists_endBorder_relSign_eq_one hP' hg
  have hk : k' = k := by
    have e := Border.IsFraming.index_eq (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
      (SingularInstanton.IsLinearOn.isLinearMap (U0 := cylinderSubmodule)
        (isLinearOn_cylinderOperator _)) h4 (hP.1 ▸ h2 0 ⟨le_rfl, zero_le_one⟩)
    simp only [endBorder, Border.ofComplex, Border.n, Border.m] at e
    omega
  subst hk
  exact ⟨h3, _, fun j s hs t => endBorder_ψ_eq_zero _ _ j hs t, h1, h2, h5⟩

end Border

/-- Operators with the same first map have relative signs. -/
private theorem AreLoopSigns.mul_signBy
    {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
    {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg) {ℓ : CylinderSystem}
    (hℓ : ℓ.IsRegular) {m n : ℕ}
    {R : CylinderSobolev × (Fin m → ℝ) →L[ℝ] CylinderSquare × (Fin n → ℝ)}
    (hR : corner R = periodicMap ℓ.term) (hR' : R.IsInvertible) :
    σ₀ (ℓ.limit 1) (ℓ.limit (-1)) R * ℓ.signBy σ₀ = sign R ℓ.operator := by
  have h1 : corner R ∈ loopOperators
      ⟨ℓ.limit 1, hℓ.isSymmetricLoop 1, hℓ.isNondegeneratePotential 1⟩
      ⟨ℓ.limit (-1), hℓ.isSymmetricLoop (-1), hℓ.isNondegeneratePotential (-1)⟩ := by
    rw [hR]
    exact hℓ.periodicMap_mem
  exact (hσ.isNormalLine.orients _ _).mul_eq_sign h1 (hℓ.corner_mem rfl rfl) hR' hℓ.isInvertible

section Signs

variable {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} {A B : ℝ → ℂ →L[ℝ] ℂ} {r δ : ℝ} (h : IsEndPotential S A B)
  (hn : ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
    IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) (hr : r ∈ Ioo 0 δ)
  {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg)
  {g G : Border CylinderField CylinderField}

include h hn hr hσ

/-- Framings with the same orientation have the same sign. -/
private theorem hasSign_of_relSign_eq_one
    (hg : g.IsFraming (cylinderOperator S) cylinderFields cylinderFields cylinderForms)
    (hG : G.IsFraming (cylinderOperator S) cylinderFields cylinderFields cylinderForms)
    (hψ : ∀ j, G.ψ j ∈ decayingFields δ)
    (hgG : relSign (cylinderOperator S) cylinderFields cylinderFields cylinderForms g G = 1)
    {L : ℤˣ → ℝ → ℂ →L[ℝ] ℂ} {b : ValueBorder (ℝ × ℝ)} (hb : b.IsTest)
    (hℓ : CylinderSystem.IsRegular ⟨fun q => S q.1 q.2 - r • .id ℝ ℂ, L, b⟩) :
    (weightedSquare hr.1 hr.2).HasSign (periodicMap fun q => S q.1 q.2 - r • .id ℝ ℂ)
      (σ₀ (L 1) (L (-1))) G
        (relSign (cylinderOperator S) cylinderFields cylinderFields univ g (b.weightedCylinder r) *
          CylinderSystem.signBy σ₀ ⟨fun q => S q.1 q.2 - r • .id ℝ ℂ, L, b⟩) := by
  have hδ := hr.1.trans hr.2
  have hD := h.realises_weightedSquare hn hr.1 hr.2
  have hF := CylinderSystem.isFredholm_of_mem hℓ.periodicMap_mem
  have hlin : IsLinearMap ℝ fun u : cylinderSubmodule => cylinderOperator S u :=
    SingularInstanton.IsLinearOn.isLinearMap (U0 := cylinderSubmodule)
      (isLinearOn_cylinderOperator S)
  have huniv {f : Border CylinderField CylinderField} {U T : Set CylinderField}
      (hf : f.IsFraming (cylinderOperator S) U T cylinderForms) :
      f.IsFraming (cylinderOperator S) U T univ := ⟨hf.1, fun _ => trivial, hf.2.2⟩
  have h1 := huniv ((h.gains hn hδ).isFraming (decayingFields_le hδ) hG hψ)
  have h2 := h.isFraming_weightedCylinder hn hr hb hℓ
  have h3 := h.isFraming hn hδ (isLinearMap_weightedCylinder hb r) h2
  obtain ⟨_, R, hR, rfl⟩ := hD.exists_hasSign hF h1 (σ₀ (L 1) (L (-1)))
  refine ⟨R, hR, ?_⟩
  have hi {f g : Border CylinderField CylinderField}
      (hf : f.IsFraming (cylinderOperator S) cylinderFields cylinderFields univ)
      (hg : g.IsFraming (cylinderOperator S) cylinderFields cylinderFields univ) :
      f.n + g.m = g.n + f.m :=
    Border.IsFraming.index_eq (U0 := cylinderSubmodule) (T0 := cylinderSubmodule) hlin hf hg
  let ρ := relSign (cylinderOperator S) cylinderFields cylinderFields univ
  have h4 : ρ g G * ρ G (b.weightedCylinder r) = ρ g (b.weightedCylinder r) :=
    SingularInstanton.relSign_mul (U0 := cylinderSubmodule) (T0 := cylinderSubmodule) hlin
      (huniv hg) (huniv hG) h3 (hi (huniv hg) (huniv hG)) (hi (huniv hG) h3)
  have h5 : ρ g G = 1 :=
    (relSign_eq_univ (U0 := cylinderSubmodule) (T0 := cylinderSubmodule) hg hG).symm.trans hgG
  have h6 : ρ G (b.weightedCylinder r) = sign R _ :=
    (relSign_eq_of_le (decayingFields_le hδ) (huniv hG) h3 h1 h2).symm.trans
      (WeakSpaces.Reads.relSign_eq hD hF h1 h2 hR (hℓ.reads hr.1 hr.2 hb))
  have h7 : ρ G (b.weightedCylinder r) = σ₀ (L 1) (L (-1)) R * CylinderSystem.signBy σ₀ _ :=
    h6.trans (hσ.mul_signBy hℓ hR.toHasVectors.corner_eq hR.isInvertible).symm
  change _ = ρ g _ * _
  rw [← h4, h5, one_mul, h7, mul_assoc, hσ.signBy_mul_self hℓ, mul_one]

/-- **Complex borders** of complex linear operators have the sign one. -/
private theorem hasSign_one
    (hG : G.IsComplexFraming (cylinderOperator S) (fun f s t => I * f s t) (fun f s t => I * f s t)
      cylinderFields cylinderFields cylinderForms) (hψ : ∀ j, G.ψ j ∈ decayingFields δ)
    (hA : ∀ t z, A t (I * z) = I * A t z) (hB : ∀ t z, B t (I * z) = I * B t z)
    (hS : ∀ s t z, S s t (I * z) = I * S s t z) {A' B' : Loop}
    (hA' : A'.1 = fun t => A t - r • .id ℝ ℂ) (hB' : B'.1 = fun t => B t - r • .id ℝ ℂ) :
    (weightedSquare hr.1 hr.2).HasSign (periodicMap fun q => S q.1 q.2 - r • .id ℝ ℂ)
      (σ₀ A'.1 B'.1) G 1 := by
  have hδ := hr.1.trans hr.2
  have hmem := h.periodicMap_mem hA' hB'
  have hI : mulI ∘L mulI = -.id ℝ ℂ := ContinuousLinearMap.ext fun z => by
    simp [mulI, ← mul_assoc]
  have hr' (L : ℂ →L[ℝ] ℂ) (hL : ∀ z, L (I * z) = I * L z) (z : ℂ) :
      (L - r • .id ℝ ℂ) (I * z) = I * (L - r • .id ℝ ℂ) z := by
    simp [hL, mul_sub, mul_left_comm]
  have hval (u : decayingFields δ) : ∃ v : decayingFields δ, (v : CylinderField) =
      (fun s t => I * u.1 s t) ∧ (weightedSquare hr.1 hr.2).value v =
        squareI circleMetric.cylinder ((weightedSquare hr.1 hr.2).value u) := by
    have h1 : (fun s t => I * u.1 s t : CylinderField) ∈ decayingFields δ :=
      ⟨⟨contDiff_const.mul u.2.1.smooth, fun s t => congrArg (I * ·) (u.2.1.periodic s t)⟩,
        fun a ha => by simpa using u.2.2 a ha⟩
    refine ⟨⟨_, h1⟩, rfl, Lp.ext ?_⟩
    filter_upwards [(memLp_expWeight hr.1 hr.2 h1).coeFn_toLp,
      (memLp_expWeight hr.1 hr.2 u.2).coeFn_toLp,
      mulI.coeFn_compLpL ((weightedSquare hr.1 hr.2).value u)] with p h2 h3 h4
    exact h2.trans ((mul_left_comm _ _ _).trans (h4.trans (congrArg mulI h3)).symm)
  obtain ⟨k, l, ψ, Q, M, hG, hQ, h1⟩ := hG
  obtain ⟨R, hR, h2⟩ := (h.realises_weightedSquare hn hr.1 hr.2).hasSign_complexSigns
    (CylinderSystem.isFredholm_of_mem hmem) (comp_self_of_jetValue hI jetValue_jetsI)
    (compLpL_comp_self hI) (periodicMap_comp_jetsI fun p => hr' _ (hS p.1 p.2)) jetValue_jetsI
    hval (c := G) (Q₀ := cylinderForms)
    ⟨k, l, ψ, Q, M, hG, fun u hu => hQ u (decayingFields_le hδ hu),
      (h.gains hn hδ).isFraming (decayingFields_le hδ) h1 hψ⟩
  have h3 : corner R ∈ loopOperators A' B' := by
    rw [hR.toHasVectors.corner_eq]
    exact hmem
  exact ⟨R, hR, ((hσ.isNormalLine.eq_given (fun t => hA'.symm ▸ hr' _ (hA t))
    (fun t => hB'.symm ▸ hr' _ (hB t)) R h3 hR.isInvertible).trans (one_mul _)).symm.trans h2⟩

end Signs

section Slow

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {r₀ N r : ℝ} {Q : ℝ → ℝ → ℂ →L[ℝ] ℂ} {E : ℝ × ℝ → ℤ}

/-- **Slow changes between two loops** of a family, the first of which moves. -/
private theorem exists_slowFamily (hN : 0 ≤ N) (hr : r ∈ Icc 0 r₀)
    (hQ : Continuous fun q : ℝ × ℝ => Q q.1 q.2) (hQp : ∀ y ∈ Icc 0 N, IsSymmetricLoop (Q y))
    (hE : AreSlowSigns σ₀ (Icc 0 r₀ ×ˢ Icc 0 N) (fun x t => Q x.2 t - x.1 • .id ℝ ℂ) E)
    {A : ℝ → Loop} {B : Loop}
    (hA : ∀ y ∈ Icc (0 : ℝ) 1, (A y).1 = fun t => Q (N * y) t - r • .id ℝ ℂ)
    (hB : B.1 = fun t => Q N t - r • .id ℝ ℂ) :
    ∃ S : ℝ → CylinderSobolev × (Fin 0 → ℝ) →L[ℝ] CylinderSquare × (Fin 0 → ℝ),
      ContinuousOn S (Icc 0 1) ∧ ∀ y ∈ Icc (0 : ℝ) 1, corner (S y) ∈ loopOperators (A y) B ∧
        (S y).IsInvertible ∧ σ₀ (A y).1 B.1 (S y) = E (r, N * y) * E (r, N) := by
  obtain ⟨-, c, hc, h1⟩ := hE
  obtain ⟨χ, hχ, hχ', R, hR⟩ := exists_slow zero_le_one (c := c / (N + 1)) (by positivity) 1
  let w (y s : ℝ) : ℝ := N * (y + (1 - y) * χ s)
  have hw {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (s : ℝ) : w y s ∈ Icc 0 N := by
    obtain ⟨h2, h3⟩ := (hχ' s).1
    have h4 := sub_nonneg.2 hy.2
    exact ⟨mul_nonneg hN (add_nonneg hy.1 (mul_nonneg h4 h2)), mul_le_of_le_one_right hN (by
      nlinarith)⟩
  let ℓ (y : ℝ) : CylinderSystem := ⟨fun p => Q (w y p.1) p.2 - r • .id ℝ ℂ,
    fun σ t => Q (if σ = 1 then N * y else N) t - r • .id ℝ ℂ, 0, 0, Fin.elim0, Fin.elim0⟩
  have h2 (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : (ℓ y).IsRegular ∧
      (ℓ y).signBy σ₀ = E (r, N * y) * E (r, N) := by
    refine h1 (fun s => (r, w y s)) (fun σ => (r, if σ = 1 then N * y else N))
      (contDiff_const.prodMk (contDiff_const.mul (contDiff_const.add (contDiff_const.mul hχ))))
      (fun s => ⟨⟨hr, hw hy s⟩, ?_⟩) ⟨R, fun σ s hs => ?_⟩
    · have h2 : HasDerivAt (fun s => (r, w y s)) (0, N * ((1 - y) * deriv χ s)) s :=
        (hasDerivAt_const s r).prodMk ((((hχ.differentiable (by simp) s).hasDerivAt.const_mul
          (1 - y)).const_add y).const_mul N)
      have h3 : |1 - y| ≤ 1 := abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have h4 := (hχ' s).2
      rw [le_div_iff₀ (by positivity)] at h4
      rw [h2.deriv, Prod.norm_def, norm_zero, norm_mul, norm_mul, Real.norm_of_nonneg hN]
      refine max_le hc.le ?_
      have h5 := norm_nonneg (deriv χ s)
      have h6 := mul_le_of_le_one_left h5 h3
      change N * (|1 - y| * _) ≤ c
      nlinarith
    · refine congrArg (Prod.mk r) ?_
      change N * (y + (1 - y) * χ s) = _
      rw [hR σ s hs]
      split_ifs <;> ring
  refine ⟨fun y => (ℓ y).operator, ?_, fun y hy => ?_⟩
  · have h3 : ContinuousOn (fun y => periodicMap (ℓ y).term) (Icc 0 1) :=
      continuousOn_periodicMap ?_ ?_
    · exact (h3.prod_mapL ℝ continuousOn_const).congr fun y hy => operator_eq_withoutBorder _ _
    · intro y hy
      obtain ⟨h3, -⟩ := h2 y hy
      obtain ⟨R, hR⟩ := h3.exists_eq
      obtain ⟨C, hC⟩ := exists_forall_norm_le_of_ends h3.continuous h3.periodic (R := R)
        (fun s t hs => (hR 1 s t (by simpa)).trans (hR 1 R t (by simp)).symm) fun s t hs =>
          (hR (-1) s t (by simpa using le_neg_of_le_neg hs)).trans (hR (-1) (-R) t (by simp)).symm
      exact memLp_top_of_bound (aestronglyMeasurable_onCylinder h3.continuous) C
        (.of_forall fun _ => hC _)
    · intro y₀ hy₀ ε hε
      obtain ⟨v, hv, h3⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mem_uniformity_of_prod (s := Icc 0 1)
          (f := fun y (q : ℝ × ℝ) => Q (N * (y + (1 - y) * q.1)) q.2)
          (hQ.comp (f := fun q : ℝ × ℝ × ℝ => (N * (q.1 + (1 - q.1) * q.2.1), q.2.2))
            (by fun_prop)).continuousOn hy₀ (Metric.dist_mem_uniformity hε)
      filter_upwards [hv, self_mem_nhdsWithin] with y hy hyI p
      obtain ⟨t, ht, e⟩ := ((hQp _ (hw hyI p.1)).periodic.sub
        (hQp _ (hw hy₀ p.1)).periodic).exists_mem_Ico₀ one_pos p.2
      have h4 := h3 y hy (χ p.1, t) ⟨(hχ' p.1).1, Ico_subset_Icc_self ht⟩
      rw [sub_sub_sub_cancel_right]
      exact (congrArg norm e).trans_le ((dist_eq_norm _ _).symm.trans_le h4.le)
  · obtain ⟨h3, h4⟩ := h2 y hy
    have h5 : (A y).1 = (ℓ y).limit 1 := (hA y hy).trans (by simp [ℓ])
    have h6 : B.1 = (ℓ y).limit (-1) := hB.trans (by simp [ℓ])
    refine ⟨h3.corner_mem h5 h6, h3.isInvertible, ?_⟩
    rw [h5, h6]
    exact h4

/-- The loops of a family, shifted by a small number. -/
private theorem exists_shiftedLoops (hN : 0 ≤ N) (hQ : Continuous fun q : ℝ × ℝ => Q q.1 q.2)
    (hQr : ∀ y ∈ Icc 0 N, IsSymmetricLoop (Q y) ∧
      IsNondegeneratePotential fun t => Q y t - r • .id ℝ ℂ) :
    ∃ A : ℝ → Loop, (Continuous fun y => loopTerm (A y).1) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, (A y).1 = fun t => Q (N * y) t - r • .id ℝ ℂ := by
  have h1 (u : ℝ) (hu : u ∈ Icc 0 N) : ∃ A : Loop, A.1 = fun t => Q u t - r • .id ℝ ℂ :=
    ⟨⟨_, isSymmetricLoop_sub_smul (hQr u hu).1 r, (hQr u hu).2⟩, rfl⟩
  choose L hL using h1
  have hπ (y : ℝ) : N * projIcc (0 : ℝ) 1 zero_le_one y ∈ Icc 0 N := by
    obtain ⟨h1, h2⟩ := (projIcc (0 : ℝ) 1 zero_le_one y).2
    exact ⟨mul_nonneg hN h1, mul_le_of_le_one_right hN h2⟩
  refine ⟨fun y => L _ (hπ y), continuous_loopTerm (a := fun q => (L _ (hπ q.1)).1 q.2) ?_
    (fun y => (L _ (hπ y)).2.1.contDiff) fun y => (L _ (hπ y)).2.1.periodic, fun y hy => ?_⟩
  · simp only [hL]
    exact (hQ.comp (f := fun q : ℝ × ℝ => (N * projIcc (0 : ℝ) 1 zero_le_one q.1, q.2))
      (by fun_prop)).sub continuous_const
  · rw [hL, projIcc_of_mem zero_le_one hy]

/-- Slow changes between complex linear loops have the sign one. -/
private theorem mul_eq_one_of_complex {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg)
    (hN : 0 ≤ N) (hr : r ∈ Icc 0 r₀) (hQN : ∀ t z, Q N t (I * z) = I * Q N t z)
    (hE : AreSlowSigns σ₀ (Icc 0 r₀ ×ˢ Icc 0 N) (fun x t => Q x.2 t - x.1 • .id ℝ ℂ) E) :
    E (0, N) * E (r, N) = 1 := by
  obtain ⟨-, c, hc, h1⟩ := hE
  obtain ⟨χ, hχ, hχ', R, hR⟩ := exists_slow hr.1 hc 1
  obtain ⟨h2, h3⟩ := h1 (fun s => (χ s, N)) (fun σ => (if σ = 1 then 0 else r, N))
    (hχ.prodMk contDiff_const) (fun s => by
      have h2 : HasDerivAt (fun s => (χ s, N)) (deriv χ s, 0) s :=
        (hχ.differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s N)
      rw [h2.deriv, Prod.norm_def, norm_zero]
      exact ⟨⟨⟨(hχ' s).1.1, (hχ' s).1.2.trans hr.2⟩, hN, le_rfl⟩, max_le (hχ' s).2 hc.le⟩)
    ⟨R, fun σ s hs => congrArg (·, N) (hR σ s hs)⟩
  have h4 := hσ.signBy_eq_one h2 (b := ⟨0, 0, Fin.elim0, Fin.elim0⟩)
    (congrArg₂ (ValueBorder.mk 0 0) (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    fun p z => by simp [hQN, mul_sub, mul_left_comm]
  rw [h3] at h4
  simpa using h4

end Slow

/-- The equation which gives the sign of a framing. -/
private theorem HasEndSign.exists_isRegular
    {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
    {r : ℝ} {A C : ℝ → ℂ →L[ℝ] ℂ} {g : Border CylinderField CylinderField} {s : ℤ}
    (h : HasEndSign σ₀ r A g s) (hC : C = fun t => complexPart (A t)) :
    ∃ b : ValueBorder (ℝ × ℝ), b.IsTest ∧ ∃ L : ℤˣ → ℝ → ℂ →L[ℝ] ℂ,
      L 1 = (fun t => A t - r • .id ℝ ℂ) ∧ L (-1) = (fun t => C t - r • .id ℝ ℂ) ∧
      CylinderSystem.IsRegular ⟨fun q => switchedPotential A C q.1 q.2 - r • .id ℝ ℂ, L, b⟩ ∧
      relSign (cylinderOperator (switchedPotential A C)) cylinderFields cylinderFields univ g
        (b.weightedCylinder r) * CylinderSystem.signBy σ₀
          ⟨fun q => switchedPotential A C q.1 q.2 - r • .id ℝ ℂ, L, b⟩ = s := by
  subst hC
  obtain ⟨b, hb, hℓ, hs⟩ := h
  exact ⟨b, hb, _, by simp, by simp, hℓ, hs⟩

/-- **Signs of canonical framings** are those of slow changes to complex linear loops. -/
theorem AreLoopSigns.hasEndSign_canonical
    {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
    {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg) {A : ℝ → ℂ →L[ℝ] ℂ}
    {g : Border CylinderField CylinderField} (hg : IsCanonicalFraming A g) {r₀ N : ℝ} (hr₀ : 0 < r₀)
    (hN : 0 ≤ N) {Q : ℝ → ℝ → ℂ →L[ℝ] ℂ} (hQ : Continuous fun q : ℝ × ℝ => Q q.1 q.2)
    (hQ0 : Q 0 = A) (hQN : ∀ t z, Q N t (I * z) = I * Q N t z)
    (hQA : ∀ x ∈ Icc 0 r₀, ∀ y ∈ Icc 0 N, IsSymmetricLoop (Q y) ∧
      IsNondegeneratePotential fun t => Q y t - x • .id ℝ ℂ) {E : ℝ × ℝ → ℤ}
    (hE : AreSlowSigns σ₀ (Icc 0 r₀ ×ˢ Icc 0 N) (fun x t => Q x.2 t - x.1 • .id ℝ ℂ) E) :
    ∃ r₁ > 0, ∀ r ∈ Ioo 0 r₁, ∀ s, HasEndSign σ₀ r A g s → s * (E (r, 0) * E (0, N)) = 1 := by
  subst hQ0
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hNy (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : N * y ∈ Icc 0 N :=
    ⟨mul_nonneg hN hy.1, mul_le_of_le_one_right hN hy.2⟩
  have hQs (y : ℝ) (hy : y ∈ Icc 0 N) : IsSymmetricLoop (Q y) := (hQA 0 ⟨le_rfl, hr₀.le⟩ y hy).1
  have hP : IsEllipticDeformation (fun y => Q (N * y)) (Q 0) := by
    refine ⟨by simp, hQ.comp (f := fun q : ℝ × ℝ => (N * q.1, q.2)) (by fun_prop), fun y hy => ?_,
      by simpa using hQN⟩
    obtain ⟨h2, h3⟩ := hQA 0 ⟨le_rfl, hr₀.le⟩ _ (hNy y hy)
    refine ⟨h2.contDiff, h2.periodic, h2.inner_apply, ?_⟩
    have h4 (t : ℝ) : Q (N * y) t - (0 : ℝ) • .id ℝ ℂ = Q (N * y) t := by module
    rwa [funext h4] at h3
  obtain ⟨hgf, G, hG, hGc, hGf, hgG⟩ := exists_isFraming_of_isCanonicalFraming hP hg
  have hC := isSymmetricLoop_complexPart (hQs 0 ⟨le_rfl, hN⟩)
  obtain ⟨C, hC'⟩ : ∃ C, C = fun t => complexPart (Q 0 t) := ⟨_, rfl⟩
  rw [← hC'] at hC hGc hgf hgG
  replace hGf (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : G.IsFraming
      (cylinderOperator (switchedPotential (Q (N * y)) C)) cylinderFields cylinderFields
        cylinderForms := hC' ▸ hGf y hy
  obtain ⟨δ, hδ, hδC⟩ := exists_nondegenerate_sub hC.contDiff hC.periodic hC.inner_apply
  refine ⟨min r₀ δ, lt_min hr₀ hδ, fun r hr s hs => ?_⟩
  obtain ⟨b, hb, L, hL, hL', hℓ, rfl⟩ := hs.exists_isRegular hC'
  have hrr : r ∈ Icc 0 r₀ := ⟨hr.1.le, hr.2.le.trans (min_le_left _ _)⟩
  have hn (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (c : ℝ) (hc : c ∈ Ioc 0 (min r₀ δ)) :
      IsNondegeneratePotential (fun t => Q (N * y) t - c • .id ℝ ℂ) ∧
        IsNondegeneratePotential fun t => C t - c • .id ℝ ℂ :=
    ⟨(hQA c ⟨hc.1.le, hc.2.trans (min_le_left _ _)⟩ _ (hNy y hy)).2,
      hδC c hc.1.ne' ((abs_of_pos hc.1).trans_le (hc.2.trans (min_le_right _ _)))⟩
  have hS (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      IsEndPotential (switchedPotential (Q (N * y)) C) (Q (N * y)) C :=
    isEndPotential_switchedPotential (hQs _ (hNy y hy)) hC
  have hψ (j : Fin G.m) : G.ψ j ∈ decayingFields (min r₀ δ) :=
    mem_decayingFields_of_forall_eq_zero (isPeriodicField_of_mem ((hGf 0 h0).1 j)) (R := 3)
      fun s t hs => hG j s hs t
  have hfam := realisesFamily_weightedSquare (I := Icc (0 : ℝ) 1)
    (S := fun y => switchedPotential (Q (N * y)) C) hS (fun y₀ hy₀ ε hε => by
      filter_upwards [eventually_forall_norm_sub_le (I := Icc (0 : ℝ) 1) (P := fun y => Q (N * y))
        hP.2.1.continuousOn (fun y hy => (hQs _ (hNy y hy)).periodic) hy₀ hε] with y hy s t
      rw [switchedPotential, switchedPotential, add_sub_add_right_eq_sub]
      refine (congrArg norm (smul_sub _ _ _).symm).trans_le ((norm_smul _ _).trans_le
        ((mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)).trans (hy t)))
      · linarith [Real.smoothTransition.le_one (-s)]
      · linarith [Real.smoothTransition.nonneg (-s)]) hn hr.1 hr.2
  obtain ⟨A, hAc, hA⟩ := exists_shiftedLoops hN hQ (hQA r hrr)
  obtain ⟨B, hB⟩ : ∃ B : Loop, B.1 = fun t => C t - r • .id ℝ ℂ :=
    ⟨⟨_, isSymmetricLoop_sub_smul hC r, (hn 0 h0 r ⟨hr.1, hr.2.le⟩).2⟩, rfl⟩
  obtain ⟨S, hS1, hS2⟩ := exists_slowFamily hN hrr hQ hQs hE hA (B := A 1)
    (by rw [hA 1 h1, mul_one])
  have h2 := hasSign_of_relSign_eq_one (hS 0 h0) (hn 0 h0) hr hσ (g := g) (G := G)
    (by rwa [mul_zero]) (hGf 0 h0) hψ (by rwa [mul_zero]) hb (L := L) (by rwa [mul_zero])
  have hQ1 (t : ℝ) (z : ℂ) : Q (N * 1) t (I * z) = I * Q (N * 1) t z := by rw [mul_one, hQN]
  have hCI (t : ℝ) (z : ℂ) : C t (I * z) = I * C t z := by rw [hC', complexPart_commutes]
  have h3 := hasSign_one (hS 1 h1) (hn 1 h1) hr hσ hGc hψ hQ1 hCI (fun s t z => by
    simp only [switchedPotential, add_apply, smul_apply, hQ1, hCI, mul_add, mul_smul_comm])
      (hA 1 h1) hB
  have h4 : (A 0).1 = L 1 := by rw [hA 0 h0, hL, mul_zero]
  rw [← h4, hL', ← hB] at h2
  have h5 := hσ.areLineSigns.mul_eq_mul_of_hasSign (A := A) (t := B) (t' := A 1) hfam
    (fun y hy => ((hS y hy).gains (hn y hy) (lt_min hr₀ hδ)).isFraming
      (decayingFields_le (lt_min hr₀ hδ)) (hGf y hy) hψ) hAc.continuousOn
    (fun y hy => (hS y hy).periodicMap_mem (hA y hy) hB) hS1 (fun y hy => (hS2 y hy).1)
    (fun y hy => (hS2 y hy).2.1) h2 h3
  have h6 := (hS2 0 h0).2.2.trans (by rw [mul_zero])
  have h7 := (hS2 1 h1).2.2.trans (by rw [mul_one, hE.1 (r, N) ⟨hrr, hN, le_rfl⟩])
  have h8 := h5.trans (congrArg₂ (· * ·) h6 h7)
  have h9 := hE.1 (r, 0) ⟨hrr, le_rfl, hN⟩
  have h10 := mul_eq_one_of_complex hσ hN hrr hQN hE
  rw [mul_one, mul_zero] at h8
  rw [h8]
  linear_combination E (r, N) * E (0, N) * h9 + h10

end FarFloer.Taubes
