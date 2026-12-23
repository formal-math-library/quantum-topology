/-
Charts of the moduli spaces of flow lines of monopoles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.MeanFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineFredholm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.NearZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.BrokenLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.FlowFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.FlowVariations
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Charts of the moduli spaces of flow lines

The trajectories near a regular one are, up to gauge, a smooth family with finitely many parameters.
Their pairs at time zero are a smooth family, and its variations extend to solutions of the
linearised equation which decay modulo gauge.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSecondJet_fderiv`: derivatives of families of class
  `L²_2`.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isFlowFamilyAt`: the charts.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_centredChart`: the chart with a given centre.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology NNReal ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs

/-- The zeros of a smooth map with a linear gauge fixing near a regular zero. -/
private theorem exists_contDiff_zeros_add {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {F : X → Y}
    (hF : ContDiff ℝ ∞ F) {B : X →L[ℝ] Y} {J : X} (h0 : F J = 0)
    (hs : Function.Surjective (fderiv ℝ F J + B)) (hk : FiniteDimensional ℝ (fderiv ℝ F J + B).ker)
    {r : ℝ} (hr : 0 < r) : ∃ (k : ℕ) (γ : (Fin k → ℝ) → X), finrank ℝ (fderiv ℝ F J + B).ker = k ∧
      ContDiff ℝ ∞ γ ∧ (∀ s, F (J + γ s) + B (γ s) = 0 ∧ ‖γ s‖ ≤ r) ∧ γ 0 = 0 ∧
        Function.Injective (fderiv ℝ γ 0) ∧
          ∀ U ∈ 𝓝 0, ∀ᶠ K in 𝓝 0, F (J + K) + B K = 0 → K ∈ γ '' U := by
  have h1 : HasFDerivAt (fun K => F (J + K)) (fderiv ℝ F J) 0 := by
    have h2 := (hF.differentiable (by simp) (J + 0)).hasFDerivAt.comp (0 : X)
      ((hasFDerivAt_id 0).const_add J)
    rwa [add_zero, ContinuousLinearMap.comp_id] at h2
  have h2 : fderiv ℝ (fun K => F (J + K) + B K) 0 = fderiv ℝ F J + B :=
    (h1.add B.hasFDerivAt).fderiv
  have h3 := InstantonKnot.exists_contDiff_zeros (G := fun K => F (J + K) + B K)
    ((hF.comp (contDiff_const.add contDiff_id)).add B.contDiff) (by simp [h0]) (by rwa [h2])
    (by rwa [h2]) hr
  rwa [h2] at h3

/-- The derivative of a family of zeros is a zero of the derivative. -/
private theorem apply_fderiv_eq_zero {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y}
    (hF : ContDiff ℝ ∞ F) {J : X} {γ : P → X} (hγ : ContDiff ℝ ∞ γ) (h : ∀ s, F (J + γ s) = 0)
    (s v : P) : fderiv ℝ F (J + γ s) (fderiv ℝ γ s v) = 0 := by
  have h1 := (hF.differentiable (by simp) (J + γ s)).hasFDerivAt.comp s
    ((hγ.differentiable (by simp) s).hasFDerivAt.const_add J)
  have h2 : F ∘ (fun s => J + γ s) = fun _ => 0 := funext h
  rw [h2] at h1
  exact congrArg (fun L : P →L[ℝ] Y => L v) (h1.unique (hasFDerivAt_const 0 s))

/-- The derivative at the centre of a family of zeros with a linear gauge fixing. -/
private theorem apply_fderiv_zero_eq_zero {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y}
    (hF : ContDiff ℝ ∞ F) {B : X →L[ℝ] Y} {J : X} {γ : P → X} (hγ : ContDiff ℝ ∞ γ) (h0 : γ 0 = 0)
    (h : ∀ s, F (J + γ s) = 0) (hB : ∀ s, B (γ s) = 0) (v : P) :
    fderiv ℝ F J (fderiv ℝ γ 0 v) = 0 ∧ B (fderiv ℝ γ 0 v) = 0 := by
  refine ⟨?_, ?_⟩
  · simpa only [h0, add_zero] using apply_fderiv_eq_zero hF hγ h 0 v
  · simpa using apply_fderiv_eq_zero (J := 0) B.contDiff hγ (fun s => by rw [zero_add, hB]) 0 v

/-- **The derivative of a family of class `L²_2`** in the parameter is of class `L²_2`. -/
theorem InstantonKnot.MetricBundle.isSecondJet_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {n : ℕ} {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {j : P → F.secondJets} {w : P → M → V} (hj : Differentiable ℝ j)
    (hw : F.IsSmoothFamily univ w) (h : ∀ s, F.IsSecondJet (j s).1 (w s)) (s v : P) :
    F.IsSecondJet (fderiv ℝ j s v).1 fun x => fderiv ℝ (fun s => w s x) s v := by
  refine IsSmooth.isSecondJet ((hw.fderiv isOpen_univ v).isSmooth (mem_univ s)) ?_
  have h1 : HasDerivAt (fun c : ℝ => F.jetValue (F.toJet (j (s + c • v))))
      (F.jetValue (F.toJet (fderiv ℝ j s v))) 0 :=
    (F.jetValue ∘L F.toJet).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hj s).hasFDerivAt.hasLineDerivAt v)
  refine ae_eq_of_hasDerivAt h1 (ContinuousLinearMap.id ℝ V)
    (fun c => (h (s + c • v)).fst.fst_ae_eq) (ae_of_all _ fun x => ?_)
  have h2 := (contDiffOn_univ.1 (hw.contDiffOn x)).differentiable (by simp) s
  exact h2.hasFDerivAt.hasLineDerivAt v

namespace MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {C : Set (MonopoleFloer.Field D.Slice)} {b z : ℝ → MonopoleFloer.Field D.Slice}
  {x y : MonopoleFloer.Field D.Slice} {u v w : ℝ × D.Slice → PairSpace}
  {J K : D.spinc.pairs.secondJets} {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}
  {B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets}

/-- The gauge fixing at a sum of pairs. -/
private theorem norm_fixing_add_le (q : ℝ × D.Slice) :
    ‖SpincBundle.fixing D.metric.cylinder (u + v) w q‖ ≤
      ‖SpincBundle.fixing D.metric.cylinder u w q‖ + ‖v q‖ * ‖w q‖ := by
  let L (r : ℝ) : PairSpace := WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons r 0), 0)
  have hL (r s : ℝ) : L (r + s) = L r + L s :=
    WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => Fin.cases rfl
      (fun i => (add_zero (0 : ℝ)).symm) i) (add_zero 0).symm)
  have hL' (r : ℝ) : ‖L r‖ = |r| := by
    rw [WithLp.prod_norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
    simp [L, Real.sqrt_sq_eq_abs]
  have h1 : SpincBundle.fixing D.metric.cylinder (u + v) w q =
      SpincBundle.fixing D.metric.cylinder u w q + L ⟪phase Complex.I (v q).snd, (w q).snd⟫ := by
    refine Eq.trans (congrArg L ?_) (hL _ _)
    rw [add_assoc, ← inner_add_left, ← map_add]
    rfl
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [hL']
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ (WithLp.norm_snd_le _ _) (norm_nonneg _)
    (norm_nonneg _))
  rw [norm_phase, Complex.norm_I, mul_one]
  exact WithLp.norm_snd_le _ _

/-- The gauge fixing at the sum of a pair and a section of class `L²_2`. -/
private theorem memLp_fixing_add (hu : D.spinc.pairs.IsSmooth u)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hK : D.spinc.pairs.IsSecondJet K.1 w)
    (h : MemLp (SpincBundle.fixing D.metric.cylinder u w) 2 D.metric.cylinder.volume) :
    MemLp (SpincBundle.fixing D.metric.cylinder (u + v) w) 2 D.metric.cylinder.volume := by
  obtain ⟨A, hA⟩ := D.metric.exists_isSobolevPiece_cylinder
  have h4 {J : D.spinc.pairs.secondJets} {v} (hJ : D.spinc.pairs.IsSecondJet J.1 v) :
      MemLp v 4 D.metric.cylinder.volume :=
    ⟨hJ.fst.isSmooth.stronglyMeasurable.aestronglyMeasurable,
      ((D.spinc.pairs.isEmbedded hA).eLpNorm_le (J := D.spinc.pairs.toJet J) hJ.fst).trans_lt
        ENNReal.coe_lt_top⟩
  have := SeibergWitten.holderTriple_four
  refine (h.norm.add ((h4 hK).norm.mul (h4 hJ).norm)).of_le
    (SpincBundle.isSmooth_fixing (hu.add hJ.fst.isSmooth)
      hK.fst.isSmooth).stronglyMeasurable.aestronglyMeasurable (.of_forall fun q => ?_)
  exact (norm_fixing_add_le q).trans (le_abs_self _)

/-- The jet of a section which vanishes. -/
private theorem eq_zero_of_isSecondJet (hK : D.spinc.pairs.IsSecondJet K.1 w) (h : w = 0) :
    K = 0 := by
  subst h
  exact hK.eq .zero

/-- Zeros of the gauge fixing are in the slice. -/
private theorem IsFixingMap.fixing_eq_zero (hB : D.IsFixingMap u B) (hu : D.spinc.pairs.IsSmooth u)
    (hK : D.spinc.pairs.IsSecondJet K.1 w) (h : B K = 0) :
    SpincBundle.fixing D.metric.cylinder u w = 0 := by
  have h1 := hB K w hK
  rw [h, map_zero] at h1
  have h2 := SpincBundle.isSmooth_fixing hu hK.fst.isSmooth
  exact funext fun x => (MetricBundle.eqOn_of_ae_eq isOpen_univ
    (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) (fun x _ => h2.isSmoothAt x)
    (((Lp.coeFn_zero _ _ _).symm.trans h1).mono fun x hx _ => hx) (mem_univ x)).symm

/-- Solutions near the path are zeros of the equations. -/
private theorem IsEquationMap.eq_zero (hF' : D.IsEquationMap b p F)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hK : D.spinc.pairs.IsSecondJet K.1 w)
    (h : D.equation p (D.pathEquiv (0, b) + v + w) = 0) : F (J + K) = 0 :=
  MetricBundle.eq_zero_of_jetValue_ae_eq (hF' (J + K) (v + w) (hJ.add hK))
    ((congrArg (D.equation p) (add_assoc _ _ _).symm).trans h)

/-- **Smooth families of zeros** are smooth in the parameter and the point. -/
private theorem isSmoothFamily_of_zeros (hp : IsTame D.isLocalFrameOn D.field p)
    (hb : IsBasePath C b) (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hF' : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B) {k : ℕ}
    {γ : (Fin k → ℝ) → D.spinc.pairs.secondJets} (hγ : ContDiff ℝ ∞ γ)
    (h0 : ∀ s, F (J + γ s) + B (γ s) = 0) {w : (Fin k → ℝ) → ℝ × D.Slice → PairSpace}
    (hw : ∀ s, D.spinc.pairs.IsSecondJet (γ s).1 (w s)) : D.spinc.pairs.IsSmoothFamily univ w := by
  refine D.spinc.pairs.isSmoothFamily_of_contDiffOn_Lp isOpen_univ
    (fun s _ => (hw s).fst.isSmooth) (fun s _ L hL m => ?_)
    ((D.spinc.pairs.jetValue ∘L D.spinc.pairs.toJet).contDiff.comp hγ).contDiffOn
    fun s _ => (hw s).fst.fst_ae_eq
  obtain ⟨A, hA⟩ := exists_eventually_orderSize_le (K := γ s) hp hb hJ hF' hB hL m
  exact ⟨A, ((hγ.continuous.tendsto s).eventually hA).mono fun s' h => h (h0 s') _ (hw s')⟩

/-- **The zeros near a regular zero** are a smooth family of solutions. -/
private theorem exists_zeros (hp : IsTame D.isLocalFrameOn D.field p) (hb : IsBasePath C b)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B) (h0 : F J = 0)
    (hs : Function.Surjective (fderiv ℝ F J + B)) (hk : FiniteDimensional ℝ (fderiv ℝ F J + B).ker)
    {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (γ : (Fin k → ℝ) → D.spinc.pairs.secondJets)
      (w : (Fin k → ℝ) → ℝ × D.Slice → PairSpace), finrank ℝ (fderiv ℝ F J + B).ker = k ∧
        ContDiff ℝ ∞ γ ∧ D.spinc.pairs.IsSmoothFamily univ w ∧
          (∀ s, F (J + γ s) = 0 ∧ B (γ s) = 0 ∧ ‖γ s‖ ≤ r ∧
            D.spinc.pairs.IsSecondJet (γ s).1 (w s)) ∧
              γ 0 = 0 ∧ Function.Injective (fderiv ℝ γ 0) ∧
                ∀ U ∈ 𝓝 0, ∀ᶠ K in 𝓝 0, F (J + K) = 0 → B K = 0 → K ∈ γ '' U := by
  have h1 := exists_contDiff_zeros_add (B := B) hF h0 hs hk hr
  by_contra hG
  obtain ⟨k, γ, hk, hγ, h1, hγ0, hγi, h2⟩ := h1
  choose w hw hw0 using fun s => exists_equation_eq_zero hp hb hJ hF hF' hB (h1 s).1
  have h3 (s) : F (J + γ s) = 0 := hF'.eq_zero hJ (hw s) (hw0 s)
  exact hG ⟨k, γ, w, hk, hγ, isSmoothFamily_of_zeros hp hb hJ hF' hB hγ (fun s => (h1 s).1) hw,
    fun s => ⟨h3 s, (zero_add _).symm.trans ((congrArg (· + B (γ s)) (h3 s).symm).trans (h1 s).1),
      (h1 s).2, hw s⟩, hγ0, hγi, fun U hU => (h2 U hU).mono fun K hK hFK hBK => hK
        ((congrArg₂ (· + ·) hFK hBK).trans (add_zero 0))⟩

/-- The derivative of the slices at time zero of a smooth family. -/
private theorem timeDeriv_symm_zero {k : ℕ} {w : (Fin k → ℝ) → ℝ × D.Slice → PairSpace}
    (hw : D.spinc.pairs.IsSmoothFamily univ w) (s v : Fin k → ℝ) :
    timeDeriv 1 (fun r : ℝ => (D.pathEquiv.symm (u + w (s + r • v))).2 0) 0 =
      (D.pathEquiv.symm fun x => fderiv ℝ (fun s => w s x) s v).2 0 := by
  have h1 (y : D.Slice) : HasDerivAt (fun r : ℝ =>
      (((D.pathEquiv.symm (u + w (s + r • v))).2 0).1 y,
        ((D.pathEquiv.symm (u + w (s + r • v))).2 0).2 y))
      (((D.pathEquiv.symm fun x => fderiv ℝ (fun s => w s x) s v).2 0).1 y,
        ((D.pathEquiv.symm fun x => fderiv ℝ (fun s => w s x) s v).2 0).2 y) 0 := by
    obtain ⟨L, hL⟩ := exists_symm_eq (D := D) (0, y)
    have h2 := ((contDiffOn_univ.1 (hw.contDiffOn (0, y))).differentiable (by simp)
      s).hasFDerivAt.hasLineDerivAt v
    have h3 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.const_add (u (0, y)))
    simp only [← hL]
    exact h3
  rw [timeDeriv_one]
  exact Prod.ext
    (funext fun y => ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (h1 y)).deriv)
    (funext fun y => ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (h1 y)).deriv)

/-- **The variations of a family of zeros** extend to solutions which decay modulo gauge. -/
private theorem exists_decaysBetween_zeros (hp : IsTame D.isLocalFrameOn D.field p)
    (hx : IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hy : IsMonopole D.isLocalFrameOn D.field p y ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame y))
    (hz : IsFlowLine D.isLocalFrameOn D.field p x y z) (hb : IsBasePath C b)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B) {k : ℕ}
    {γ : (Fin k → ℝ) → D.spinc.pairs.secondJets} (hγ : ContDiff ℝ ∞ γ)
    {w : (Fin k → ℝ) → ℝ × D.Slice → PairSpace} (hw : D.spinc.pairs.IsSmoothFamily univ w)
    (h0 : ∀ s, F (J + γ s) = 0) (hγw : ∀ s, D.spinc.pairs.IsSecondJet (γ s).1 (w s))
    {g : ℝ × D.Slice → ℂ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (hg0 : ∀ y, g (0, y) = 1) {s : Fin k → ℝ}
    (hu : gauge D.metric.cylinder g (D.pathEquiv (0, z)) = D.pathEquiv (0, b) + v + w s)
    (a : Fin k → ℝ) : ∃ h, DecaysBetween D.isLocalFrameOn D.field x y h ∧
      pairFlow D.isLocalFrameOn D.field p z h = 0 ∧ h 0 = timeDeriv 1 (fun r : ℝ =>
        (D.pathEquiv.symm (D.pathEquiv (0, b) + v + w (s + r • a))).2 0) 0 := by
  rw [timeDeriv_symm_zero hw]
  have hK := MetricBundle.isSecondJet_fderiv (hγ.differentiable (by simp)) hw hγw s a
  have h2 := memLp_fixing_add (isSmooth_pathEquiv_add hb hJ) (hγw s) hK
    ((Lp.memLp _).ae_eq (hB _ _ hK))
  rw [add_assoc] at hu h2
  exact exists_decaysBetween_of_fderiv_eq_zero hp hx hy hz hF hF' hg h1 hg0 hu (J := J + γ s)
    (hJ.add (hγw s)) hK (apply_fderiv_eq_zero hF hγ h0 s a) h2

/-- **Gauge transformations of paths** are the identity at time zero after one which does not depend
on the time. -/
private theorem exists_gauge_eq (h : IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, z)) u) :
    ∃ g₀ ∈ gaugeGroup D.Slice,
      gaugeField D.isLocalFrameOn D.field g₀ (z 0) = (D.pathEquiv.symm u).2 0 ∧
        ∃ g : ℝ × D.Slice → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ x, ‖g x‖ = 1) ∧
          (∀ y, g (0, y) = 1) ∧ gauge D.metric.cylinder g (D.pathEquiv (0, fun t =>
            gaugeField D.isLocalFrameOn D.field g₀ (z t))) = u := by
  obtain ⟨g, hg, h1, rfl⟩ := h
  have h0 (q) : g q ≠ 0 := norm_ne_zero_iff.1 ((h1 q).trans_ne one_ne_zero)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × D.Slice => g (0, q.2) :=
    hg.comp (contMDiff_const.prodMk contMDiff_snd)
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × D.Slice => (g (0, q.2))⁻¹ :=
    fun q => ((contDiffAt_inv ℝ (h0 (0, q.2))).contMDiffAt).comp q (hc q)
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × D.Slice =>
      g q * (g (0, q.2))⁻¹ := contDiff_mul.comp_contMDiff (hg.prodMk_space hi)
  have h2 : gauge D.metric.cylinder (fun q => g (0, q.2)) (D.pathEquiv (0, z)) = D.pathEquiv
      (0, fun t => gaugeField D.isLocalFrameOn D.field (fun y => g (0, y)) (z t)) := by
    refine (D.gauge_pathEquiv hc 0 z).trans (congrArg (fun c => D.pathEquiv (c, _)) ?_)
    funext t y
    simp
  refine ⟨fun y => g (0, y), ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), fun y => h1 _⟩, ?_, _,
    hm, fun q => by simp [h1], fun y => mul_inv_cancel₀ (h0 _), ?_⟩
  · rw [D.gauge_pathEquiv hg, D.pathEquiv.symm_apply_apply]
  · rw [← h2, gauge_gauge (hm.mdifferentiable (by simp)) (hc.mdifferentiable (by simp))
      (fun q => mul_ne_zero (h0 _) (inv_ne_zero (h0 _))) fun q => h0 _]
    simp only [inv_mul_cancel_right₀ (h0 _)]

/-- The zeros near a regular trajectory. -/
private theorem exists_zeros_of_isFlowLine (hp : IsTame D.isLocalFrameOn D.field p)
    (hC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hb : IsBasePath C b) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F) (hx : x ∈ C)
    (hy : y ∈ C) (hz : IsFlowLine D.isLocalFrameOn D.field p x y z) (h : D.IsGaugedPath b z J v)
    (hv : D.IsBoundedSection v) (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B)
    (h0 : ∀ k, IsObstruction D.isLocalFrameOn D.field p z k → k = 0) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (γ : (Fin k → ℝ) → D.spinc.pairs.secondJets)
      (w : (Fin k → ℝ) → ℝ × D.Slice → PairSpace), finrank ℝ (fderiv ℝ F J + B).ker = k ∧
        ContDiff ℝ ∞ γ ∧ D.spinc.pairs.IsSmoothFamily univ w ∧
          (∀ s, F (J + γ s) = 0 ∧ B (γ s) = 0 ∧ ‖γ s‖ ≤ r ∧
            D.spinc.pairs.IsSecondJet (γ s).1 (w s)) ∧
              γ 0 = 0 ∧ Function.Injective (fderiv ℝ γ 0) ∧
                ∀ U ∈ 𝓝 0, ∀ᶠ K in 𝓝 0, F (J + K) = 0 → B K = 0 → K ∈ γ '' U := by
  have h1 := exists_isRegularRestriction hp hC hb h.isSecondJet hv hF hF' hB
  obtain ⟨L, hL, hL'⟩ := h1
  exact exists_zeros hp hb h.isSecondJet hF hF' hB (hF'.apply_eq_zero hp hz h)
    (surjective_fderiv_add hp (hC x hx) (hC y hy) hz h hF hF' hB hL hL' h0)
    (hL'.isFredholm hL).finite_ker hr

/-- **Trajectories in a family of zeros** belong to the family of their pairs at time zero. -/
private theorem exists_isFlowFamilyAt_of_isGaugeEquivalent (hp : IsTame D.isLocalFrameOn D.field p)
    (hx : IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hy : IsMonopole D.isLocalFrameOn D.field p y ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame y))
    (hxg : ∀ g ∈ gaugeGroup D.Slice, IsMonopole D.isLocalFrameOn D.field p
      (gaugeField D.isLocalFrameOn D.field g x) ∧ MonopoleFloer.IsNondegenerate D.isLocalFrameOn
        D.field p (blowUp D.frame (gaugeField D.isLocalFrameOn D.field g x)))
    (hyg : ∀ g ∈ gaugeGroup D.Slice, IsMonopole D.isLocalFrameOn D.field p
      (gaugeField D.isLocalFrameOn D.field g y) ∧ MonopoleFloer.IsNondegenerate D.isLocalFrameOn
        D.field p (blowUp D.frame (gaugeField D.isLocalFrameOn D.field g y)))
    (hz : IsFlowLine D.isLocalFrameOn D.field p x y z) (hb : IsBasePath C b)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B) {k : ℕ}
    {γ : (Fin k → ℝ) → D.spinc.pairs.secondJets} (hγ : ContDiff ℝ ∞ γ)
    {w : (Fin k → ℝ) → ℝ × D.Slice → PairSpace} (hw : D.spinc.pairs.IsSmoothFamily univ w)
    (h0 : ∀ s, F (J + γ s) = 0) (hγw : ∀ s, D.spinc.pairs.IsSecondJet (γ s).1 (w s)) {s : Fin k → ℝ}
    (h : IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, z)) (D.pathEquiv (0, b) + v + w s)) :
    ∃ g ∈ gaugeGroup D.Slice, IsFlowFamilyAt D.isLocalFrameOn D.field p
      (gaugeField D.isLocalFrameOn D.field g x) (gaugeField D.isLocalFrameOn D.field g y)
        (fun s => (D.pathEquiv.symm (D.pathEquiv (0, b) + v + w s)).2 0) s
          fun t => gaugeField D.isLocalFrameOn D.field g (z t) := by
  obtain ⟨g₀, hg₀, h1, g, hg, h2, h3, h4⟩ := exists_gauge_eq h
  exact ⟨g₀, hg₀, h1, exists_decaysBetween_zeros hp (hxg g₀ hg₀) (hyg g₀ hg₀)
    (hz.gaugeField D.contMDiff_field D.field_ne_zero hp hx.1.smooth hy.1.smooth hg₀) hb hJ hF hF' hB
      hγ hw h0 hγw hg h2 h3 h4⟩

/-- The spinors at time zero of pairs which are gauge equivalent to a trajectory are not zero. -/
private theorem spinor_ne_zero_of_isFlowLine (hp : IsTame D.isLocalFrameOn D.field p)
    (hC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field p x)
    (hCg : ∀ x ∈ C, ∀ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x ∈ C)
    (hx : x ∈ C) (hy : y ∈ C) (hz : IsFlowLine D.isLocalFrameOn D.field p x y z)
    (h : IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, z)) u) :
    ((D.pathEquiv.symm u).2 0).2 ≠ 0 := by
  obtain ⟨g, hg, h1, -⟩ := exists_gauge_eq h
  rw [← h1]
  exact (hz.gaugeField D.contMDiff_field D.field_ne_zero hp (hC x hx).smooth (hC y hy).smooth
    hg).spinor_ne_zero D.contMDiff_field D.field_ne_zero hp (hC _ (hCg x hx g hg)).spinor_ne_zero 0

/-- A bound by a part of a number. -/
private theorem le_of_le_mul {A ε s t : ℝ} (ht : 0 ≤ t) (h : s ≤ A * t) (h' : t ≤ ε / (|A| + 1)) :
    s ≤ ε := by
  rw [le_div_iff₀ (by positivity)] at h'
  nlinarith [le_abs_self A]

/-- **Trajectories near a regular one** belong to the family of zeros, up to gauge. -/
private theorem exists_isGaugeEquivalent_zeros (hp : IsTame D.isLocalFrameOn D.field p)
    (hC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field p x) (hb : IsBasePath C b)
    (hF' : D.IsEquationMap b p F) (h : D.IsGaugedPath b z J v) (hv : D.IsBoundedSection v)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B) {k : ℕ}
    {γ : (Fin k → ℝ) → D.spinc.pairs.secondJets} {w : (Fin k → ℝ) → ℝ × D.Slice → PairSpace}
    (hw : ∀ s, D.spinc.pairs.IsSecondJet (γ s).1 (w s)) {U : Set (Fin k → ℝ)}
    (hU : ∀ᶠ K in 𝓝 0, F (J + K) = 0 → B K = 0 → K ∈ γ '' U) :
    ∃ ε > 0, ∀ x y z J' v', IsFlowLine D.isLocalFrameOn D.field p x y z →
      D.IsGaugedPath b z J' v' → ‖J' - J‖ ≤ ε → ∃ s ∈ U, IsGaugeEquivalent D.metric.cylinder
        (D.pathEquiv (0, z)) (D.pathEquiv (0, b) + v + w s) := by
  have h2 := exists_slice (fun x hx => (hC x hx).spinor_ne_zero) hb h.isSecondJet hv
  obtain ⟨A, δ, hδ, h2⟩ := h2
  have h5 := Metric.nhds_basis_closedBall.eventually_iff.1 hU
  obtain ⟨ε, hε, h5⟩ := h5
  refine ⟨min δ (ε / (|A| + 1)), by positivity, fun x y z J' v' hz h' hle => ?_⟩
  have h6 := h2 _ _ (h'.isSecondJet.sub h.isSecondJet) (hle.trans (min_le_left _ _))
  obtain ⟨J'', w', hJ', hle', hfix, heq⟩ := h6
  have h7 := h'.add h hJ' heq
  have h8 := h5 (mem_closedBall_zero_iff.2
    (le_of_le_mul (norm_nonneg _) hle' (hle.trans (min_le_right _ _))))
      (hF'.apply_eq_zero hp hz h7) (hB.apply_eq_zero hJ' hfix)
  have h8 := (mem_image _ _ _).1 h8
  obtain ⟨s, hs, rfl⟩ := h8
  obtain rfl := (hw s).fst.section_eq hJ'.fst
  have h8 := h7.isGaugeEquivalent
  rw [← add_assoc] at h8
  exact ⟨s, hs, h8⟩

/-- **Charts of the moduli spaces** near a regular trajectory. -/
theorem exists_isFlowFamilyAt (hp : IsTame D.isLocalFrameOn D.field p)
    (hC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hCg : ∀ x ∈ C, ∀ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x ∈ C)
    (hb : IsBasePath C b) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F) (hx : x ∈ C)
    (hy : y ∈ C) (hz : IsFlowLine D.isLocalFrameOn D.field p x y z) (h : D.IsGaugedPath b z J v)
    (hv : D.IsBoundedSection v)
    (h0 : ∀ k, IsObstruction D.isLocalFrameOn D.field p z k → k = 0) :
    ∃ (k : ℕ) (Z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice), IsSmoothFamily Z ∧
      (∀ s, (Z s).2 ≠ 0) ∧ ∃ ε > 0, ∀ x ∈ C, ∀ y ∈ C, ∀ z J' v',
        IsFlowLine D.isLocalFrameOn D.field p x y z → D.IsGaugedPath b z J' v' → ‖J' - J‖ ≤ ε →
          ∃ g ∈ gaugeGroup D.Slice, ∃ s, IsFlowFamilyAt D.isLocalFrameOn D.field p
            (gaugeField D.isLocalFrameOn D.field g x) (gaugeField D.isLocalFrameOn D.field g y) Z s
              fun t => gaugeField D.isLocalFrameOn D.field g (z t) := by
  have h1 := exists_isFixingMap hb hv
  obtain ⟨B, hB⟩ := h1
  have h3 := exists_forall_spinor_ne_zero (isSmooth_pathEquiv_add hb h.isSecondJet)
    (spinor_ne_zero_of_isFlowLine hp (fun x hx => (hC x hx).1) hCg hx hy hz h.isGaugeEquivalent)
  obtain ⟨r, hr, h3⟩ := h3
  have h4 := exists_zeros_of_isFlowLine hp hC hb hF hF' hx hy hz h hv hB h0 hr
  obtain ⟨k, γ, w, -, hγ, hw, h4, -, -, h5⟩ := h4
  have h6 := exists_isGaugeEquivalent_zeros hp (fun x hx => (hC x hx).1) hb hF' h hv hB
    (fun s => (h4 s).2.2.2) (h5 univ univ_mem)
  obtain ⟨ε, hε, h6⟩ := h6
  refine ⟨k, fun s => (D.pathEquiv.symm (D.pathEquiv (0, b) + v + w s)).2 0,
    isSmoothFamily_symm_zero (isSmooth_pathEquiv_add hb h.isSecondJet) hw,
    fun s => h3 _ _ (h4 s).2.2.2 (h4 s).2.2.1, ε, hε, fun x hx y hy z J' v' hz h' hle => ?_⟩
  obtain ⟨s, -, h8⟩ := h6 x y z J' v' hz h' hle
  have h9 := exists_isFlowFamilyAt_of_isGaugeEquivalent hp (hC x hx) (hC y hy)
    (fun g hg => hC _ (hCg x hx g hg)) (fun g hg => hC _ (hCg y hy g hg)) hz hb h.isSecondJet hF
    hF' hB hγ hw (fun s => (h4 s).1) (fun s => (h4 s).2.2.2) h8
  obtain ⟨g, hg, h9⟩ := h9
  exact ⟨g, hg, s, h9⟩

/-- **The chart with a given centre**: near a regular trajectory the pairs at time zero are, up to
gauge, a smooth family, and its variations at the centre are not gauge directions. -/
theorem exists_centredChart (hp : IsTame D.isLocalFrameOn D.field p)
    (hC : ∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hb : IsBasePath C b) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F) (hx : x ∈ C)
    (hy : y ∈ C) (hz : IsFlowLine D.isLocalFrameOn D.field p x y z)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hv : D.IsBoundedSection v)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B)
    (hbz : D.pathEquiv (0, b) + v = D.pathEquiv (0, z))
    (h0 : ∀ k, IsObstruction D.isLocalFrameOn D.field p z k → k = 0) :
    ∃ (k : ℕ) (Z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice),
      finrank ℝ (fderiv ℝ F J + B).ker = k ∧ IsSmoothFamily Z ∧ (∀ s, (Z s).2 ≠ 0) ∧ Z 0 = z 0 ∧
      (∀ a ≠ 0, ∃ h, DecaysBetween D.isLocalFrameOn D.field x y h ∧
        pairFlow D.isLocalFrameOn D.field p z h = 0 ∧
          h 0 = timeDeriv 1 (fun r : ℝ => Z (r • a)) 0 ∧ ∀ f, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
            ∃ t, h t ≠ orbitDirection D.isLocalFrameOn D.field (z t) f) ∧
      ∀ U ∈ 𝓝 0, ∃ ε > 0, ∀ x y z J' v', IsFlowLine D.isLocalFrameOn D.field p x y z →
        D.IsGaugedPath b z J' v' → ‖J' - J‖ ≤ ε → ∃ s ∈ U, ∃ g ∈ gaugeGroup D.Slice,
          gaugeField D.isLocalFrameOn D.field g (z 0) = Z s := by
  have h : D.IsGaugedPath b z J v :=
    ⟨hJ, fun _ => 1, contMDiff_const, fun _ => norm_one, (gauge_one _).trans hbz.symm⟩
  have h1 : ((D.pathEquiv.symm (D.pathEquiv (0, b) + v)).2 0).2 ≠ 0 := by
    rw [hbz, D.pathEquiv.symm_apply_apply]
    exact hz.spinor_ne_zero D.contMDiff_field D.field_ne_zero hp (hC x hx).1.spinor_ne_zero 0
  have h1 := exists_forall_spinor_ne_zero (isSmooth_pathEquiv_add hb hJ) h1
  by_contra hG
  obtain ⟨r, hr, h1⟩ := h1
  have h2 := exists_zeros_of_isFlowLine hp hC hb hF hF' hx hy hz h hv hB h0 hr
  obtain ⟨k, γ, w, hk, hγ, hw, h2, hγ0, hγi, h3⟩ := h2
  have hw0 : w 0 = 0 := by
    have h4 := (h2 0).2.2.2
    rw [hγ0] at h4
    exact h4.fst.section_eq MetricBundle.IsSecondJet.zero.fst
  refine hG ⟨k, fun s => (D.pathEquiv.symm (D.pathEquiv (0, b) + v + w s)).2 0, hk,
    isSmoothFamily_symm_zero (isSmooth_pathEquiv_add hb hJ) hw,
    fun s => h1 _ _ (h2 s).2.2.2 (h2 s).2.2.1, ?_, fun a ha => ?_, fun U hU => ?_⟩
  · simp only [hw0, add_zero, hbz, D.pathEquiv.symm_apply_apply]
  · have hK := MetricBundle.isSecondJet_fderiv (hγ.differentiable (by simp)) hw
      (fun s => (h2 s).2.2.2) 0 a
    have h4 := apply_fderiv_zero_eq_zero hF hγ hγ0 (fun s => (h2 s).1) (fun s => (h2 s).2.1) a
    have h5 := exists_decaysBetween_of_fixing_eq_zero hp (hC x hx) (hC y hy) hz hF hF' hbz hJ hK
      h4.1 (hB.fixing_eq_zero (isSmooth_pathEquiv_add hb hJ) hK h4.2)
    obtain ⟨h, hh, hh0, hh1, hh2⟩ := h5
    refine ⟨h, hh, hh0, hh1.trans ?_, fun f hf => by_contra fun hne => ?_⟩
    · have h6 := timeDeriv_symm_zero (u := D.pathEquiv (0, b) + v) hw 0 a
      simpa only [zero_add] using h6.symm
    · push Not at hne
      exact ha (hγi ((eq_zero_of_isSecondJet hK (hh2 f hf hne)).trans (map_zero _).symm))
  · have h4 := exists_isGaugeEquivalent_zeros hp (fun x hx => (hC x hx).1) hb hF' h hv hB
      (fun s => (h2 s).2.2.2) (h3 U hU)
    obtain ⟨ε, hε, h4⟩ := h4
    refine ⟨ε, hε, fun x y z J' v' hz h' hle => ?_⟩
    obtain ⟨s, hs, h5⟩ := h4 x y z J' v' hz h' hle
    obtain ⟨g, hg, h6, -⟩ := exists_gauge_eq h5
    exact ⟨s, hs, g, hg, h6⟩

end MonopoleKnot.SliceDatum

end FurtherProofs
