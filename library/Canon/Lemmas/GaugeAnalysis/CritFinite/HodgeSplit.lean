/-
The Hodge splitting of the adjoint 1-forms along a connection without parallel sections.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.VolumePositive
import Canon.Lemmas.GaugeAnalysis.WebGradientUnique
import Canon.Lemmas.GaugeAnalysis.WebElliptic.GlobalGreen
import Canon.Lemmas.GaugeAnalysis.WebElliptic.SmoothRange
import Canon.Lemmas.GaugeAnalysis.CritFinite.HodgeBundle
import Canon.Lemmas.GaugeAnalysis.CritFinite.HodgeMetric

/-!
# The Hodge splitting of 1-forms

On a closed oriented bifold without singular set let `B` be a connection without covariant
constant sections.  The Laplacian `d_B^* d_B` of sections of the adjoint bundle is then elliptic
of order two, symmetric for the `L²` product of the bifold metric and injective, hence onto; so
every 1-form differs from the covariant derivative of a section by a coclosed 1-form.

## Main definitions

* `GaugeAnalysis.zeroLaplacian`: the Laplacian on sections of the adjoint bundle.

## Main results

* `GaugeAnalysis.isEllipticOperator_zeroLaplacian`, `GaugeAnalysis.isFormalAdjoint_zeroLaplacian`.
* `GaugeAnalysis.exists_covAdjoint_sub_covDeriv_eq_zero`: the splitting.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {B : FrameOneForm A}
  {g : BifoldMetric A}

/-- The Laplacian `d_B^* d_B` on sections of the adjoint bundle: the square of the unperturbed
Hessian, on the section components. -/
def zeroLaplacian (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B) :
    ZeroSections P →ₗ[ℝ] ZeroSections P :=
  zeroPart P ∘ₗ freeOperator g hA hB ∘ₗ freeOperator g hA hB ∘ₗ zeroLift P

/-- A step of the commutation of a linear map with a scalar. -/
theorem smul_smul_add_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : V →ₗ[ℝ] V) (a : ℝ)
    (x y : V) : a • (a • x + σ y) + σ (a • y) = a • (a • x + (2 : ℝ) • σ y) := by
  rw [map_smul]
  module

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- The square of the Hessian on the product with the square of a function vanishing at a
point. -/
theorem freeOperator_freeOperator_smulFun_sq (hA : A.IsOriented) (hB : P.IsConnection B)
    (f : C^∞⟮𝓡 3, M; 𝓘(ℝ, ℝ), ℝ⟯) (u : PairSections P) {p : M} (hf : f p = 0) :
    (freeOperator g hA hB (freeOperator g hA hB (contMDiffSections.smulFun (f ^ 2) u))).1 p =
      (2 : ℝ) • operatorSymbol P g p (mvfderiv (𝓡 3) f p)
        (operatorSymbol P g p (mvfderiv (𝓡 3) f p) (u.1 p)) := by
  let K := freeOperator g hA hB (P := P)
  let φ : PairSections P →ₗ[ℝ] PairSections P := contMDiffSections.smulFun f
  let w : PairSections P := K (φ u) - φ (K u)
  have hK : ∀ (v : PairSections P) (q : M), (K (φ v)).1 q =
      f q • (K v).1 q + operatorSymbol P g q (mvfderiv (𝓡 3) f q) (v.1 q) := fun v q =>
    freeOperator_smulFun g hA hB f v q
  have hw : ∀ q, w.1 q = operatorSymbol P g q (mvfderiv (𝓡 3) f q) (u.1 q) := fun q =>
    sub_eq_iff_eq_add'.2 (hK u q)
  have hsq : contMDiffSections.smulFun (f ^ 2) u = φ (φ u) := Subtype.ext (funext fun y =>
    (congrArg (fun c : ℝ => c • u.1 y) (sq (f y))).trans (mul_smul (f y) (f y) (u.1 y)))
  have e : K (φ (φ u)) = φ (φ (K u) + (2 : ℝ) • w) := Subtype.ext (funext fun q =>
    (hK (φ u) q).trans <| ((congrArg (fun z => f q • z + operatorSymbol P g q
      (mvfderiv (𝓡 3) f q) (f q • u.1 q)) (hK u q)).trans
        (smul_smul_add_apply _ (f q) ((K u).1 q) (u.1 q))).trans
          (congrArg (fun z => f q • (f q • (K u).1 q + (2 : ℝ) • z)) (hw q).symm))
  show (K (K (contMDiffSections.smulFun (f ^ 2) u))).1 p = _
  rw [hsq, e]
  refine (hK _ p).trans ?_
  rw [hf, zero_smul, zero_add]
  show operatorSymbol P g p (mvfderiv (𝓡 3) f p) (f p • (K u).1 p + (2 : ℝ) • w.1 p) = _
  rw [hf, zero_smul, zero_add, hw, map_smul]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- The Laplacian is elliptic of order two. -/
theorem isEllipticOperator_zeroLaplacian (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) : IsEllipticOperator 2 (zeroLaplacian g hA hB) := by
  have hK := (isEllipticOperator_freeOperator g hA hB).1
  refine ⟨(isDifferentialOperator_zeroPart P).comp
      (hK.comp (hK.comp (isDifferentialOperator_zeroLift P))),
    fun p ξ => axisPart.toLinearMap ∘ₗ operatorSymbol P g p ξ ∘ₗ operatorSymbol P g p ξ ∘ₗ
      axisInl.toLinearMap, fun p f hf s => ?_, fun p ξ hξ => ?_⟩
  · have hl : zeroLift P (contMDiffSections.smulFun (f ^ 2) s) =
        contMDiffSections.smulFun (f ^ 2) (zeroLift P s) :=
      Subtype.ext (funext fun q => axisInl.map_smul _ (s.1 q))
    show axisPart ((freeOperator g hA hB (freeOperator g hA hB
      (zeroLift P (contMDiffSections.smulFun (f ^ 2) s)))).1 p) = _
    rw [hl, freeOperator_freeOperator_smulFun_sq hA hB f _ hf]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    exact axisPart.map_smul (2 : ℝ) _
  · set σ := (pairCore P).indexAt p
    have hp : p ∈ σ.baseSet := (pairCore P).mem_baseSet_at p
    set G := g.gram σ.index (σ.toFun p) with hG
    set ζ : Fin 3 → ℝ := fun μ => (ξ : Coord 3 →L[ℝ] ℝ)
      (mfderiv (𝓡 3) (𝓡 3) (A.chart σ.index) (σ.toFun p) (EuclideanSpace.single μ 1))
    set q : ℝ := ∑ μ, ∑ ν, ζ μ * G⁻¹ μ ν * ζ ν
    have hval : ∀ v, axisPart (pairSymbol G ζ (pairSymbol G ζ (axisInl v))) = -q • v := fun v =>
      (congrArg axisEquiv (symbolFst_symbolSnd_zero G ζ (axisEquiv.symm v))).trans
        ((map_smul axisEquiv _ _).trans (congrArg _ (axisEquiv.apply_symm_apply v)))
    have hq : q ≠ 0 := by
      have hζ : ζ ≠ 0 := fun h0 => hξ <| by
        refine ContinuousLinearMap.ext fun (v : Coord 3) => ?_
        obtain ⟨u, rfl⟩ := surjective_chartDeriv (σ.mapsTo hp) v
        have hz : ((ξ : Coord 3 →L[ℝ] ℝ).comp (chartDeriv σ.index (σ.toFun p))) = 0 :=
          ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
            fun μ => by
              simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
              exact congrFun h0 μ)
        exact congrArg (fun T : Coord 3 →L[ℝ] ℝ => T u) hz
      have h := (g.posDef_gram _ _ (σ.mapsTo hp)).inv.dotProduct_mulVec_pos hζ
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h
      refine (lt_of_lt_of_eq h ?_).ne'
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    refine ⟨fun (v w : EuclideanSpace ℝ (Fin 3)) h => ?_,
      fun (v : EuclideanSpace ℝ (Fin 3)) => ⟨(-q)⁻¹ • v, ?_⟩⟩
    · exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) (neg_ne_zero.2 hq)
        ((hval v).symm.trans (h.trans (hval w)))
    · exact (hval _).trans (smul_inv_smul₀ (neg_ne_zero.2 hq) v)

/-- The forms of a section of the bundle of pairs. -/
theorem coe_pairSectionsEquiv_freeOperator (hA : A.IsOriented) (hB : P.IsConnection B)
    (u : PairSections P) :
    (pairSectionsEquiv P (freeOperator g hA hB u)).1 =
      freePart g B (pairSectionsEquiv P u).1 :=
  congrArg Subtype.val ((pairSectionsEquiv P).apply_symm_apply
    (freeHessian g hA hB (pairSectionsEquiv P u)))

/-- The first component of a pair of forms at the point of its chosen section. -/
theorem fst_pairValue_indexAt (u : PairSections P) (p : M) :
    (u.1 p : PairFibre 3) = pairValue (pairSectionsEquiv P u).1 ((pairCore P).indexAt p).index
      (((pairCore P).indexAt p).toFun p) := by
  rw [pairSectionsEquiv_apply, sectionValue_toFun P u ((pairCore P).mem_baseSet_at p)]
  exact ((pairCore P).coordChange_self _ p ((pairCore P).mem_baseSet_at p) _).symm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The product of a pair with a lift is the product of their section components. -/
theorem inner_eq_pairProduct (g : BifoldMetric A) (u : PairSections P) (s : ZeroSections P)
    (p : M) : ⟪(zeroPart P u).1 p, s.1 p⟫ =
      pairProduct (bifoldRiemannMetric g) g P (pairSectionsEquiv P u).1
        (pairSectionsEquiv P (zeroLift P s)).1 p := by
  have hd := ((pairCore P).indexAt p).mapsTo ((pairCore P).mem_baseSet_at p)
  have hsnd := innerDensity_eq_zero_right g (a := (pairSectionsEquiv P u).1.2)
    (b := (pairSectionsEquiv P (zeroLift P s)).1.2) (i := ((pairCore P).indexAt p).index)
    (x := ((pairCore P).indexAt p).toFun p) (by rw [snd_zeroLift]; rfl)
  obtain ⟨hu, -⟩ := components_eq (pairSectionsEquiv P u).2 ((pairCore P).indexAt p).index
    (((pairCore P).indexAt p).toFun p)
  obtain ⟨hs, -⟩ := components_eq (pairSectionsEquiv P (zeroLift P s)).2
    ((pairCore P).indexAt p).index (((pairCore P).indexAt p).toFun p)
  rw [pairProduct, pairDensity, hsnd, add_zero, pullbackDensity_bifoldRiemannMetric g hd,
    mul_div_cancel_left₀ _ (sqrt_det_pos g hd).ne', hu, hs]
  refine Eq.trans ?_ (congrArg₂ (fun a b : PairFibre 3 => innerEnd (a.1 : End3) (b.1 : End3))
    (fst_pairValue_indexAt u p) (fst_pairValue_indexAt (zeroLift P s) p))
  refine Eq.trans ?_ (inner_axisEquiv _ _)
  exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => ⟪a, b⟫) rfl
    (axisPart_axisInl (s.1 p)).symm

/-- Where the Hessian of a pair has no section component, the pair has a coclosed 1-form. -/
theorem fst_freePart_eq_zero (hA : A.IsOriented) (hB : P.IsConnection B) {z : PairSections P}
    (hz : zeroPart P (freeOperator g hA hB z) = 0) :
    (freePart g B (pairSectionsEquiv P z).1).1 = 0 := by
  funext j y
  by_cases hy : y ∈ A.domain j
  · obtain ⟨σ, rfl, hp, hσy, -⟩ := exists_injOn_chartSection j hy
    obtain ⟨h, -⟩ := components_eq (pairSectionsEquiv P (freeOperator g hA hB z)).2 σ.index y
    rw [← coe_pairSectionsEquiv_freeOperator hA hB, h, pairSectionsEquiv_apply, ← hσy,
      sectionValue_toFun P _ hp]
    have h0 : axisPart ((freeOperator g hA hB z).1 (A.chart σ.index y)) = 0 :=
      congrArg (fun v : ZeroSections P => v.1 (A.chart σ.index y)) hz
    have h1 : axisPart (pairChange P ((pairCore P).indexAt (A.chart σ.index y)) σ
        (A.chart σ.index y) ((freeOperator g hA hB z).1 (A.chart σ.index y))) = 0 :=
      (axisPart_pairChange P _ _ _ _).trans ((congrArg _ h0).trans (map_zero _))
    exact congrArg Subtype.val (axisEquiv.map_eq_zero_iff.1 h1)
  · simp [freePart, hy]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The Laplacian pairs with a section as the two derivatives pair. -/
theorem sectionInner_zeroLaplacian (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) (s t : ZeroSections P) :
    sectionInner (bifoldRiemannMetric g) (zeroLaplacian g hA hB s) t =
      ∫ p, pairProduct (bifoldRiemannMetric g) g P
        (freePart g B (pairSectionsEquiv P (zeroLift P s)).1)
        (freePart g B (pairSectionsEquiv P (zeroLift P t)).1) p
          ∂Riemannian.volumeMeasure (bifoldRiemannMetric g) := by
  have h : ∀ p, ⟪(zeroLaplacian g hA hB s).1 p, t.1 p⟫ = pairProduct (bifoldRiemannMetric g) g P
      (freePart g B (freePart g B (pairSectionsEquiv P (zeroLift P s)).1))
      (pairSectionsEquiv P (zeroLift P t)).1 p := fun p => by
    rw [← coe_pairSectionsEquiv_freeOperator hA hB, ← coe_pairSectionsEquiv_freeOperator hA hB]
    exact inner_eq_pairProduct g _ t p
  simp only [sectionInner, h]
  exact integral_pairProduct_freePart_symm _ g hA hB
    (freePart_mem g hA hB (pairSectionsEquiv P (zeroLift P s)).2)
    (pairSectionsEquiv P (zeroLift P t)).2

/-- The Laplacian is symmetric. -/
theorem isFormalAdjoint_zeroLaplacian (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) :
    IsFormalAdjoint (bifoldRiemannMetric g) (zeroLaplacian g hA hB) (zeroLaplacian g hA hB) :=
  fun s t => by
    have hs : sectionInner (bifoldRiemannMetric g) s (zeroLaplacian g hA hB t) =
        sectionInner (bifoldRiemannMetric g) (zeroLaplacian g hA hB t) s :=
      integral_congr_ae (Eventually.of_forall fun p => real_inner_comm _ _)
    rw [hs, sectionInner_zeroLaplacian, sectionInner_zeroLaplacian]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [pairProduct]
    rw [pairDensity_comm g (ChartSection.mapsTo _ ((pairCore P).mem_baseSet_at p))]

/-- A pair of forms with no square integral vanishes. -/
theorem eq_zero_of_integral_pairProduct_self (g : BifoldMetric A) {w : FramePair A}
    (hw : w ∈ pairForms P)
    (h0 : ∫ p, pairProduct (bifoldRiemannMetric g) g P w w p
      ∂Riemannian.volumeMeasure (bifoldRiemannMetric g) = 0) : w = 0 := by
  have hμ : (Riemannian.volumeMeasure (bifoldRiemannMetric g)).IsOpenPosMeasure :=
    Riemannian.volumeMeasure_isOpenPosMeasure _
  have hn : 0 ≤ pairProduct (bifoldRiemannMetric g) g P w w := fun p => by
    have hd := ChartSection.mapsTo _ ((pairCore P).mem_baseSet_at p)
    exact div_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (innerEnd_self_nonneg _))
      (innerDensity_self_nonneg g _ hd)) (Real.sqrt_nonneg _)
  have hz : pairProduct (bifoldRiemannMetric g) g P w w = 0 :=
    (continuous_pairProduct (bifoldRiemannMetric g) g hw hw).ae_eq_iff_eq
      (μ := Riemannian.volumeMeasure (bifoldRiemannMetric g)) continuous_const |>.1
        ((integral_eq_zero_iff_of_nonneg hn (integrable_pairProduct _ g hw hw)).1 h0)
  have key : ∀ i, ∀ x ∈ A.domain i, w.1 i x = 0 ∧ w.2 i x = 0 := fun i x hx => by
    have h2 := congrFun hz (A.chart i x)
    rw [pairProduct_chart _ g hw hw hx, Pi.zero_apply, div_eq_zero_iff, or_iff_left
      ((contDiffOn_pullbackDensity _ i).2 x hx).ne', pairDensity] at h2
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (innerEnd_self_nonneg _)) (innerDensity_self_nonneg g _ hx)).1 h2
    exact ⟨innerEnd_self_eq_zero ((mul_eq_zero.1 h3).resolve_left (sqrt_det_pos g hx).ne'),
      of_not_not fun h => (innerDensity_self_pos g hx h).ne' h4⟩
  refine Prod.ext (funext fun i => funext fun x => ?_) (funext fun i => funext fun x => ?_)
  · by_cases hx : x ∈ A.domain i
    · exact (key i x hx).1
    · exact hw.1.2.1 i x hx
  · by_cases hx : x ∈ A.domain i
    · exact (key i x hx).2
    · exact hw.2.2.1 i x hx

/-- A section killed by the Laplacian is covariant constant. -/
theorem covDeriv_eq_zero_of_zeroLaplacian (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) {s : ZeroSections P} (hs : zeroLaplacian g hA hB s = 0) (i : A.Index)
    {x : Coord 3} (hx : x ∈ A.domain i) :
    covDeriv B (pairSectionsEquiv P (zeroLift P s)).1.1 i x = 0 := by
  have hw := freePart_mem g hA hB (pairSectionsEquiv P (zeroLift P s)).2
  have h0 := sectionInner_zeroLaplacian g hA hB s s
  rw [hs] at h0
  have hz := eq_zero_of_integral_pairProduct_self g hw (h0.symm.trans (by simp [sectionInner]))
  have hsnd : (pairSectionsEquiv P (zeroLift P s)).1.2 = 0 := snd_zeroLift P s
  funext μ
  simpa [freePart, hx, hsnd, starTwo, covCurl, pderiv] using
    congrFun (congrFun (congrFun (congrArg Prod.snd hz) i) x) μ

/-- Without covariant constant sections the Laplacian is injective. -/
theorem eq_zero_of_zeroLaplacian (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B)
    (hpar : ∀ γ, P.IsZeroForm γ → (∀ i, ∀ x ∈ A.domain i, covDeriv B γ i x = 0) → γ = 0)
    {t : ZeroSections P} (ht : zeroLaplacian g hA hB t = 0) : t = 0 := by
  have h1 : (pairSectionsEquiv P (zeroLift P t)).1.1 = 0 :=
    hpar _ (pairSectionsEquiv P (zeroLift P t)).2.1 fun i x hx =>
      covDeriv_eq_zero_of_zeroLaplacian g hA hB ht i hx
  have h2 : pairSectionsEquiv P (zeroLift P t) = 0 :=
    Subtype.ext (Prod.ext h1 (snd_zeroLift P t))
  have h3 : zeroLift P t = 0 := (pairSectionsEquiv P).map_eq_zero_iff.1 h2
  refine Subtype.ext (funext fun p => ?_)
  have h4 := congrArg (fun z : PairSections P => axisPart (z.1 p)) h3
  exact (axisPart_axisInl (t.1 p)).symm.trans (h4.trans (map_zero axisPart))

omit [MeasurableSpace M] [BorelSpace M] in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- **The Hodge splitting.**  Without covariant constant sections every 1-form differs from the
covariant derivative of a section by a coclosed 1-form. -/
theorem exists_covAdjoint_sub_covDeriv_eq_zero (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B)
    (hpar : ∀ γ, P.IsZeroForm γ → (∀ i, ∀ x ∈ A.domain i, covDeriv B γ i x = 0) → γ = 0)
    {b : FrameOneForm A} (hb : P.IsOneForm b) :
    ∃ γ, P.IsZeroForm γ ∧ ∀ i, ∀ x ∈ A.domain i,
      covAdjoint g B (fun i x μ => b i x μ - covDeriv B γ i x μ) i x = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let u : PairSections P := (pairSectionsEquiv P).symm ⟨((0 : FrameZeroForm A), b),
    (pairForms P).zero_mem.1, hb⟩
  obtain ⟨s, hs⟩ := exists_apply_eq_of_isEllipticOperator (one_le_two)
    (isEllipticOperator_zeroLaplacian g hA hB) (isFormalAdjoint_zeroLaplacian g hA hB)
    (-zeroPart P (freeOperator g hA hB u)) fun t ht => by
      rw [eq_zero_of_zeroLaplacian g hA hB hpar (LinearMap.mem_ker.1 ht)]
      simp [sectionInner]
  set w := (pairSectionsEquiv P (zeroLift P s)).1 with hwdef
  refine ⟨w.1, (pairSectionsEquiv P (zeroLift P s)).2.1, fun i x hx => ?_⟩
  set z := u + freeOperator g hA hB (zeroLift P s)
  have hz0 : zeroPart P (freeOperator g hA hB z) = 0 := by
    simp only [z, map_add]
    rw [show zeroPart P (freeOperator g hA hB (freeOperator g hA hB (zeroLift P s))) =
      zeroLaplacian g hA hB s from rfl, hs, add_neg_cancel]
  have hzf := fst_freePart_eq_zero hA hB hz0
  have hzsnd : ∀ y ∈ A.domain i, ∀ μ,
      (pairSectionsEquiv P z).1.2 i y μ = b i y μ - covDeriv B w.1 i y μ := fun y hy μ => by
    simp only [z, u, map_add, LinearEquiv.apply_symm_apply, Submodule.coe_add, Prod.snd_add,
      Pi.add_apply, coe_pairSectionsEquiv_freeOperator]
    simp [freePart, hy, hwdef, snd_zeroLift, starTwo, covCurl, pderiv, sub_eq_add_neg]
  have h := congrFun (congrFun hzf i) x
  simp only [freePart, indicator_of_mem hx, Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at h
  refine Eq.trans ?_ h
  have hev : ∀ μ, raised g (fun i x μ => b i x μ - covDeriv B w.1 i x μ) i μ =ᶠ[𝓝 x]
      raised g (pairSectionsEquiv P z).1.2 i μ := fun μ =>
    eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun y hy => by
      simp only [raised, hzsnd y hy]
  simp only [covAdjoint, pderiv, fun μ => (hev μ).fderiv_eq (𝕜 := ℝ),
    fun μ => (hev μ).eq_of_nhds]

end GaugeAnalysis

end
