/-
Gauge fixing near an irreducible pair, in order two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Component
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Dirac
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Product
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Slice

/-!
# Gauge fixing near an irreducible pair, in order two

Near a pair of a form and a spinor, whose spinor is not zero far out, every pair of class `L²_2` is
carried to the slice by a gauge transformation near one, and the transform is of class `L²_2`.

## Main result

* `FurtherProofs.MonopoleKnot.exists_isGaugeBetween_second`: gauge fixing for pairs of class
  `L²_2`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal NNReal
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The product of a spinor and a one-form, turned by `i`. -/
private def turnForm :
    ℍ[ℝ] →ₗ[ℝ] (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  mapForm 4 ∘ₗ (LinearMap.lsmul ℝ ℍ[ℝ]).flip ∘ₗ phase Complex.I

private theorem norm_turnForm (p : ℍ[ℝ]) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    ‖turnForm p a‖ = ‖a‖ * ‖p‖ :=
  norm_mapForm (norm_nonneg p) (fun r => (norm_smul r (phase Complex.I p)).trans (by
    rw [norm_phase, Complex.norm_I, mul_one])) a

/-- The trace of a form with two indices. -/
private theorem norm_traceForm_le (a : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) :
    ‖traceForm a‖ ≤ (4 : ℝ≥0) * ‖a‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ (fun i => ‖a i i‖) ‖a‖
    fun i _ => (PiLp.norm_apply_le _ i).trans (PiLp.norm_apply_le _ i)).trans_eq (by simp))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u v w : M → PairSpace} {g : M → ℂ}

private theorem isParallelPairing_turnForm (S : SpincBundle T) :
    IsParallelPairing S.plus (MetricBundle.trivial T ℝ).forms S.plus.forms turnForm :=
  (S.plus.isParallelPairing_smul.flip.comp S.isParallel_plus).forms

/-- The derivative of the spinor of the transform. -/
private theorem gradient_snd (hg : IsGaugeBetween T u v w g) (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) (x : M) : S.plus.gradient (fun y => (w y).snd) x =
      (mapForm 4 ∘ₗ phase) (g x - 1) (S.plus.gradient (fun y => (u y).snd) x) +
        (mapForm 4 ∘ₗ phase) (g x) (S.plus.gradient (fun y => (v y).snd) x +
          turnForm (u x).snd (gaugeForm T g x) + turnForm (v x).snd (gaugeForm T g x)) := by
  have hd : MDifferentiable I 𝓘(ℝ, ℂ) g := hg.contMDiff.mdifferentiable (by simp)
  have h1 := MetricBundle.isDiffAt_trivial (T := T).2 (hd x)
  have h2 : (MetricBundle.trivial T ℂ).IsDiffAt (fun y => g y - 1) x :=
    MetricBundle.isDiffAt_trivial.2
      ((hg.contMDiff.sub (contMDiff_const (c := 1))).mdifferentiable (by simp) x)
  have hu2 := (MetricBundle.isSmooth_prod.1 hu).2.isDiffAt x
  have hv2 := (MetricBundle.isSmooth_prod.1 hv).2.isDiffAt x
  have h3 (p : ℍ[ℝ]) (i : Fin 4) : mapForm 4 (phase.flip p) (mapForm 4 ((LinearMap.lsmul ℝ ℂ).flip
      (Complex.I * g x)) (gaugeForm T g x)) i = phase (g x) (turnForm p (gaugeForm T g x) i) := by
    change phase (gaugeForm T g x i • (Complex.I * g x)) p =
      phase (g x) (gaugeForm T g x i • phase Complex.I p)
    rw [map_smul, LinearMap.smul_apply, phase_mul, phase_comm, map_smul]
  simp only [hg.snd_eq]
  rw [MetricBundle.gradient_add (S.isParallelPairing_phase.isDiffAt h2 hu2)
    (S.isParallelPairing_phase.isDiffAt h1 hv2), S.isParallelPairing_phase.gradient h2 hu2,
    S.isParallelPairing_phase.gradient h1 hv2, gradient_sub_one hd,
    gradient_circle hd hg.norm_eq_one]
  ext i : 1
  simp only [PiLp.add_apply, h3, LinearMap.comp_apply, mapForm_apply, map_add]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {C : ℝ≥0} {τ : M → ℝ}

/-- The form of the gauge transformation is of class `L²_2`. -/
private theorem exists_isSecondJet_gaugeForm (hτ : IsSecondExhaustion T τ)
    (hN : (MetricBundle.trivial T ℝ).forms.IsCurvatureBound C)
    (hN' : (MetricBundle.trivial T ℝ).forms.forms.IsCurvatureBound C)
    (hφ : S.plus.IsBounded fun x => (u x).snd)
    (hφC : ∀ x, ‖(u x).snd‖ ≤ (1 + C : ℝ≥0) ∧
      ‖S.plus.gradient (fun y => (u y).snd) x‖ ≤ (1 + C : ℝ≥0))
    (hg : IsGaugeBetween T u v w g) (hv : S.pairs.IsSmooth v) (hw : SpincBundle.fixing T u w = 0)
    {J : (MetricBundle.trivial T ℝ).forms.secondJets} {G : (MetricBundle.trivial T ℝ).forms.jets}
    {K : S.plus.jets}
    (hJ : (MetricBundle.trivial T ℝ).forms.IsSecondJet J.1 (fun x => (v x).fst))
    (hG : (MetricBundle.trivial T ℝ).forms.IsJet G.1 (gaugeForm T g))
    (hK : S.plus.IsJet K.1 (fun x => (w x).snd)) :
    ∃ Q : (MetricBundle.trivial T ℝ).forms.secondJets,
      (MetricBundle.trivial T ℝ).forms.IsSecondJet Q.1 (gaugeForm T g) ∧
        ‖Q‖ ≤ 4 * ‖J‖ + 3 * (1 + C) * ‖K‖ + 32 * (1 + C) * ‖G‖ := by
  have hB := S.plus.isParallelPairing_inner.comp S.isParallel_plus
  set R : (MetricBundle.trivial T ℝ).jets :=
    MetricBundle.mapJets (MetricBundle.trivial T ℝ).isParallel_traceForm
      ((MetricBundle.trivial T ℝ).forms.gradientJet J) + MetricBundle.pairJets hB hφ K
  have h1 : (MetricBundle.trivial T ℝ).IsJet R.1
      ((MetricBundle.trivial T ℝ).divergence (gaugeForm T g)) := by
    rw [funext (hg.divergence_gaugeForm hv hw)]
    exact (hJ.snd.mapJet (MetricBundle.trivial T ℝ).isParallel_traceForm).add (hK.pairJet hB hφ)
  have h2 : (MetricBundle.trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0 G =
      (MetricBundle.trivial T ℝ).values.jetValue
        (MetricBundle.mapJets (MetricBundle.trivial T ℝ).isParallel_valueComponent R) := by
    refine Lp.ext ?_
    filter_upwards [hG.coeFn_diracOperator (valueSymbol ℝ),
      (h1.mapJet (MetricBundle.trivial T ℝ).isParallel_valueComponent).fst_ae_eq] with x h3 h4
    refine h3.trans ((hg.sum_valueSymbol_gaugeForm x).trans
      (Eq.trans (PiLp.ext fun i => ?_) h4.symm))
    refine Eq.trans ?_ (valueComponent_apply 0 i _).symm
    cases i using Fin.cases <;> simp
  choose Q hQ hQG using (MetricBundle.trivial T ℝ).isParallelSymbol_valueSymbol.exists_secondJets
    isDiracSymbol_valueSymbol hN hN' hτ h2
  refine ⟨Q, (isSmooth_gaugeForm hg.contMDiff hg.norm_eq_one).isSecondJet (J := Q) ?_, hQG.trans ?_⟩
  · rw [hQ]
    exact hG.fst_ae_eq
  · have h3 := MetricBundle.norm_mapJets_le (c := 1)
      (MetricBundle.trivial T ℝ).isParallel_valueComponent
      (fun p => (norm_valueComponent 0 p).trans_le (one_mul _).ge) R
    have h4 := MetricBundle.norm_mapJets_le (MetricBundle.trivial T ℝ).isParallel_traceForm
      norm_traceForm_le ((MetricBundle.trivial T ℝ).forms.gradientJet J)
    have h5 := MetricBundle.norm_pairJets_le (b := 1) hB (fun p q =>
      (abs_real_inner_le_norm (phase Complex.I p) q).trans_eq (by
        rw [norm_phase, Complex.norm_I, mul_one, NNReal.coe_one, one_mul])) hφ hφC K
    have h6 : ‖(MetricBundle.trivial T ℝ).forms.gradientJet J‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
    have h7 : ‖R‖ ≤ _ := norm_add_le _ _
    push_cast at h3 h4 h5 ⊢
    linarith [norm_nonneg G]

/-- The part of the derivative of the spinor which is turned by the gauge transformation. -/
private theorem exists_isJet_turned (hS : PropertyP.IsSobolevPiece I T.frame univ C)
    {φ ψ : M → ℍ[ℝ]} {γ : M → PiLp 2 fun _ : Fin 4 => ℝ} (hφ : S.plus.IsBounded φ)
    (hφC : ∀ x, ‖φ x‖ ≤ (1 + C : ℝ≥0) ∧ ‖S.plus.gradient φ x‖ ≤ (1 + C : ℝ≥0))
    {J : S.plus.secondJets} {G : (MetricBundle.trivial T ℝ).forms.secondJets}
    (hJ : S.plus.IsSecondJet J.1 ψ) (hG : (MetricBundle.trivial T ℝ).forms.IsSecondJet G.1 γ) :
    ∃ K : S.plus.forms.jets, S.plus.forms.IsJet K.1 (fun x => S.plus.gradient ψ x +
        turnForm (φ x) (γ x) + turnForm (ψ x) (γ x)) ∧
      ‖K‖ ≤ ‖J‖ + 3 * (1 + C) * ‖G‖ + 3 * (1 + C) ^ 2 * (‖J‖ * ‖G‖) := by
  have hB := isParallelPairing_turnForm S
  have h1 (p : ℍ[ℝ]) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
      ‖turnForm p a‖ ≤ (1 : ℝ≥0) * ‖p‖ * ‖a‖ := by
    rw [norm_turnForm, NNReal.coe_one, one_mul, mul_comm]
  have h2 : S.plus.forms.IsJet (MetricBundle.secondProduct hS hB J G).1
      (fun x => turnForm (ψ x) (γ x)) := by
    refine (hB.isSmooth hJ.fst.isSmooth hG.fst.isSmooth).isJet ?_
    filter_upwards [MetricBundle.coeFn_jetValue_secondProduct hS hB J G, hJ.fst.fst_ae_eq,
      hG.fst.fst_ae_eq] with x h3 h4 h5
    rw [h3]
    exact congrArg₂ (fun p a => turnForm p a) h4 h5
  refine ⟨S.plus.gradientJet J + MetricBundle.pairJets hB hφ
    ((MetricBundle.trivial T ℝ).forms.toJet G) + MetricBundle.secondProduct hS hB J G,
    (hJ.snd.add (hG.fst.pairJet hB hφ)).add h2, ?_⟩
  have h3 : ‖S.plus.gradientJet J‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
  have h4 := MetricBundle.norm_pairJets_le hB h1 hφ hφC ((MetricBundle.trivial T ℝ).forms.toJet G)
  have h5 := MetricBundle.norm_secondProduct_le hS hB h1 J G
  have h6 : ‖(MetricBundle.trivial T ℝ).forms.toJet G‖ ≤ ‖G‖ := WithLp.norm_fst_le _ G.1
  refine norm_add₃_le.trans (add_le_add (add_le_add h3 (h4.trans ?_)) (h5.trans_eq ?_))
  · push_cast
    rw [one_mul]
    gcongr
  · push_cast
    ring

/-- The spinor of the transform is of class `L²_2`. -/
private theorem exists_isSecondJet_snd (hτ : IsSecondExhaustion T τ)
    (hS : PropertyP.IsSobolevPiece I T.frame univ C) (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v)
    (hφ : S.plus.forms.IsBounded (S.plus.gradient fun y => (u y).snd))
    (hφC : ∀ x, ‖S.plus.gradient (fun y => (u y).snd) x‖ ≤ (1 + C : ℝ≥0) ∧
      ‖S.plus.forms.gradient (S.plus.gradient fun y => (u y).snd) x‖ ≤ (1 + C : ℝ≥0))
    (hg : IsGaugeBetween T u v w g) {L : (MetricBundle.trivial T ℂ).jets}
    {G : (MetricBundle.trivial T ℝ).forms.jets} {K : S.plus.jets} {N : S.plus.forms.jets}
    (hL : (MetricBundle.trivial T ℂ).IsJet L.1 (fun x => g x - 1))
    (hG : (MetricBundle.trivial T ℝ).forms.IsJet G.1 (gaugeForm T g))
    (hK : S.plus.IsJet K.1 (fun x => (w x).snd))
    (hN : S.plus.forms.IsJet N.1 (fun x => S.plus.gradient (fun y => (v y).snd) x +
        turnForm (u x).snd (gaugeForm T g x) + turnForm (v x).snd (gaugeForm T g x))) :
    ∃ Q : S.plus.secondJets, S.plus.IsSecondJet Q.1 (fun x => (w x).snd) ∧
      ‖Q‖ ≤ ‖K‖ + (3 * (1 + C) * ‖L‖ + (2 * ‖N‖ + (1 + C) ^ 2 * (‖G‖ * ‖N‖))) := by
  have hP := S.isParallelPairing_phase.forms
  have hP1 (z : ℂ) (a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : ‖(mapForm 4 ∘ₗ phase) z a‖ = ‖a‖ * ‖z‖ :=
    norm_mapForm (norm_nonneg z) (norm_phase z) a
  choose R hR hRN using exists_isJet_circle hτ.toIsExhaustion hP hP1 hg.contMDiff hg.norm_eq_one hN
    (((MetricBundle.trivial T ℝ).forms.isEmbedded hS).eLpNorm_le hG)
    ((S.plus.forms.isEmbedded hS).eLpNorm_le hN)
  have h1 := (hL.pairJet hP.flip hφ).add hR
  have h2 : S.plus.forms.IsJet (MetricBundle.pairJets hP.flip hφ L + R).1
      (S.plus.gradient fun y => (w y).snd) := by
    rw [funext (gradient_snd hg hu hv)]
    exact h1
  choose Q hQ hQK using MetricBundle.exists_isSecondJet hτ hK h2
  have h3 := MetricBundle.norm_pairJets_le (b := 1) hP.flip (fun a z => by
    rw [LinearMap.flip_apply, hP1, NNReal.coe_one, one_mul]) hφ hφC L
  refine ⟨Q, hQ, hQK.trans (add_le_add_right ((norm_add_le _ _).trans
    (add_le_add (h3.trans_eq ?_) (hRN.trans_eq ?_))) _)⟩ <;>
  · push_cast
    ring

private theorem second_le {a j l g k p s n : ℝ} (ha : 1 ≤ a) (hj : 0 ≤ j)
    (hδ : 32 * a ^ 7 * j ≤ 1) (hl : l ≤ 2 ^ 3 * a ^ 2 * j) (hg : g ≤ 2 ^ 7 * a ^ 4 * j)
    (hk : k ≤ 2 ^ 5 * a ^ 3 * j) (hp : p ≤ 2 * j) (hs0 : 0 ≤ s)
    (hs : s ≤ 4 * (2 * j) + 3 * a * k + 32 * a * g) (hn0 : 0 ≤ n)
    (hn : n ≤ p + 3 * a * s + 3 * a ^ 2 * (p * s)) :
    2 * (2 * j + s + (k + (3 * a * l + (2 * n + a ^ 2 * (g * n))))) ≤ 2 ^ 19 * a ^ 6 * j := by
  have hm {m n : ℕ} (h : m ≤ n) : a ^ m * j ≤ a ^ n * j :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha h) hj
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have h1 : s ≤ 2 ^ 13 * (a ^ 5 * j) := by
    linarith [mul_le_mul_of_nonneg_left hk ha0, mul_le_mul_of_nonneg_left hg ha0,
      hm (show 0 ≤ 5 by simp), hm (show 4 ≤ 5 by simp)]
  have h2 : a ^ 2 * (p * s) ≤ 2 ^ 9 * j := by
    calc a ^ 2 * (p * s) ≤ a ^ 2 * (2 * j * (2 ^ 13 * (a ^ 5 * j))) := by gcongr
      _ = 2 ^ 9 * (32 * a ^ 7 * j) * j := by ring
      _ ≤ 2 ^ 9 * 1 * j := by gcongr
      _ = _ := by ring
  have h3 : n ≤ 2 ^ 15 * (a ^ 6 * j) := by
    linarith [mul_le_mul_of_nonneg_left h1 ha0, hm (show 0 ≤ 6 by simp)]
  have h4 : a ^ 2 * (g * n) ≤ 4 * n := by
    calc a ^ 2 * (g * n) ≤ a ^ 2 * (2 ^ 7 * a ^ 4 * j * n) := by gcongr
      _ = 2 ^ 7 * (a ^ 6 * j) * n := by ring
      _ ≤ 2 ^ 7 * (a ^ 7 * j) * n := by gcongr 2 ^ 7 * ?_ * n; exact hm (by simp)
      _ = 4 * (32 * a ^ 7 * j) * n := by ring
      _ ≤ 4 * 1 * n := by gcongr
      _ = _ := by ring
  linarith [mul_le_mul_of_nonneg_left hl ha0, hm (show 0 ≤ 6 by simp), hm (show 3 ≤ 6 by simp),
    hm (show 5 ≤ 6 by simp)]

/-- **Gauge fixing near an irreducible pair** for pairs of class `L²_2`. -/
theorem exists_isGaugeBetween_second (hE : finrank ℝ E = 4) (hτ : IsSecondExhaustion T τ)
    (hN : (MetricBundle.trivial T ℝ).forms.IsCurvatureBound C)
    (hN' : (MetricBundle.trivial T ℝ).forms.forms.IsCurvatureBound C) (hu : S.pairs.IsSmooth u)
    (hb : ∀ x, ‖S.plus.gradient (fun y => (u y).snd) x‖ ≤ C)
    (hb' : ∀ x, ‖S.plus.forms.gradient (S.plus.gradient fun y => (u y).snd) x‖ ≤ C)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) (hS : PropertyP.IsSobolevPiece I T.frame univ C)
    {J : S.pairs.secondJets} (hJ : S.pairs.IsSecondJet J.1 v)
    (hδ : 32 * (1 + C) ^ 7 * ‖J‖ ≤ 1) : ∃ g w,
      IsGaugeBetween T u v w g ∧ SpincBundle.fixing T u w = 0 ∧
        MemLp (fun x => g x - 1) 2 T.volume ∧
        ∃ J' : S.pairs.secondJets, S.pairs.IsSecondJet J'.1 w ∧
          ‖J'‖ ≤ 2 ^ 19 * (1 + C) ^ 6 * ‖J‖ := by
  have h1 : (C : ℝ) ≤ (1 + C : ℝ≥0) := mod_cast le_add_self
  have hu2 := (MetricBundle.isSmooth_prod.1 hu).2
  have hφC (x : M) : ‖(u x).snd‖ ≤ (1 + C : ℝ≥0) ∧
      ‖S.plus.gradient (fun y => (u y).snd) x‖ ≤ (1 + C : ℝ≥0) := ⟨hC.norm_le x, (hb x).trans h1⟩
  have hφC' (x : M) : ‖S.plus.gradient (fun y => (u y).snd) x‖ ≤ (1 + C : ℝ≥0) ∧
      ‖S.plus.forms.gradient (S.plus.gradient fun y => (u y).snd) x‖ ≤ (1 + C : ℝ≥0) :=
    ⟨(hb x).trans h1, (hb' x).trans h1⟩
  have h2 : ‖S.pairs.toJet J‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  choose g w hg hw L G K hL hG hK hLJ hGJ hKJ using exists_isGaugeBetween_parts hE hτ.toIsExhaustion
    hN hu hb hC (add_comm C 1 ▸ S.pairs.isEmbedded hS) (J := S.pairs.toJet J) hJ.fst
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans hδ)
  choose b hbv hbJ using (hJ.exists_parts hτ).1
  choose ψ hψ hψJ using (hJ.exists_parts hτ).2
  choose G₂ hG₂ hGJ₂ using exists_isSecondJet_gaugeForm hτ hN hN' ⟨hu2, _, hφC⟩ hφC hg
    hJ.fst.isSmooth hw hbv hG hK
  choose N hN₂ hNJ using exists_isJet_turned hS ⟨hu2, _, hφC⟩ hφC hψ hG₂
  choose Q hQ hQJ using exists_isSecondJet_snd hτ hS hu hJ.fst.isSmooth
    ⟨MetricBundle.isSmooth_gradient hu2, _, hφC'⟩ hφC' hg hL hG hK hN₂
  have h3 := hbv.add (hG₂.smul (-1))
  simp only [neg_one_smul, ← sub_eq_add_neg, ← hg.fst_eq] at h3
  choose J' hJ' hJJ' using MetricBundle.IsSecondJet.exists_prod hτ (J := b - G₂) h3 hQ
  refine ⟨g, w, hg, hw, (Lp.memLp _).ae_eq hL.fst_ae_eq, J', hJ', hJJ'.trans (le_trans ?_
    (second_le (le_add_of_nonneg_right C.2) (norm_nonneg J) hδ
      (hLJ.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (hGJ.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (hKJ.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hψJ (norm_nonneg G₂)
      (hGJ₂.trans (add_le_add_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hbJ zero_le_four) _) _)) (norm_nonneg N) hNJ))⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((norm_sub_le _ _).trans (add_le_add_left hbJ _)) hQJ) zero_le_two

end FurtherProofs.MonopoleKnot
