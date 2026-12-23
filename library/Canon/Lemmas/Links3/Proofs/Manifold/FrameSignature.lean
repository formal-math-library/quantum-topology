/-
The signature operator of a frame on `L²_1` extends the odd signature operator of the trivial
connection.
-/
import Canon.Gauge.OddSignatureOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.CovariantForms
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.SmoothStar
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.Manifold.HodgeStarInverse

/-!
# The signature operator of a frame and the odd signature operator

On a closed three-manifold with an oriented frame `e`, `Manifold.FrameHodge.signatureLp` is the
operator `(f, b) ↦ (d* b, df + ⋆db)` from `L²_1` to `L²`, on pairs of a function and a one-form
written as quaternion valued functions.  The official `Gauge.oddSignatureOperator` is the operator
`(a, β) ↦ (⋆d_A a - d_A ⋆β, d_A ⋆a)` on pairs of a smooth one-form and a smooth three-form, for a
connection `A`.  With `a = b` and `β = -⋆f` the first is the continuous extension to `L²_1` of the
second, for the trivial connection with values in `ℝ` and a metric in which the frame is
orthonormal.

## Main definitions

* `Published3.Links.FrameSignature.forms`: the one-form and the three-form of a quaternion valued
  function.

## Main results

* `Published3.Links.FrameSignature.oddSignatureOperator_forms`: the agreement on smooth functions.
* `Published3.Links.FrameSignature.eq_signatureLp_iff`: `Manifold.FrameHodge.signatureLp` is the
  only continuous linear map on `L²_1` which extends the odd signature operator.
-/

open Module Set MeasureTheory InstantonFloer.Closed Manifold.FrameHodge
open scoped Manifold ContDiff Bundle Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.FrameSignature

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (e : OrientedFrame o)

/-- The forms of the quaternion valued function `q = f + b 0 i + b 1 j + b 2 k`: the one-form with
the components `b` in the frame, and the three-form `-⋆f`. -/
def forms (q : M → ℍ[ℝ]) : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) ×
    ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) :=
  (Manifold.ofFrame e.isFrame fun i y => imCoord i (q y),
    Manifold.hodgeStar g o 3 fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 3) y) (Fin 0) (-reCoord (q y)))

/-- The forms determine the function. -/
theorem forms_injective : Function.Injective (forms g e) := fun q r h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  funext x
  rw [← mk_coord (q x), ← mk_coord (r x)]
  refine congrArg₂ mk ?_ (funext fun i => ?_)
  · have h3 := congrArg (fun β => Manifold.hodgeStar g o 0 β x ![]) h2
    simpa [forms, Manifold.hodgeStar_hodgeStar_function g o finrank_euclideanSpace_fin] using h3
  · simpa [forms] using congrArg (fun η => η x ![e.toFun i x]) h1

variable [T2Space M] [CompactSpace M]

/-- The forms of a smooth function are in the domain of the odd signature operator. -/
theorem forms_mem_domain {q : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    forms g e q ∈ (Gauge.oddSignatureOperator
      (Gauge.Connection.trivial (𝓡 3) M (⊤ : Submonoid ℝ)) g o).domain := by
  have h0 : Manifold.IsSmoothForm (𝓡 3) fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 3) y) (Fin 0) (-reCoord (q y)) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 (reCoord.contMDiff.comp hq).neg
  have h1 : Manifold.IsSmoothForm (𝓡 3) (Manifold.ofFrame e.isFrame fun i y => imCoord i (q y)) :=
    Manifold.isSmoothForm_ofFrame e.isFrame fun i => (imCoord i).contMDiff.comp hq
  have hmem : ∀ {k : ℕ} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ},
      Manifold.IsSmoothForm (𝓡 3) η → η ∈ Gauge.lieAlgebraForms (𝓡 3) M (⊤ : Submonoid ℝ) k :=
    fun h => ⟨h, fun _ _ => Submodule.subset_span fun _ => Submonoid.mem_top _⟩
  have hs := Gauge.hasSmoothStar g o ℝ
  refine ⟨⟨hmem h1, hmem (hs 0 3 _ h0)⟩, hmem (hs 1 2 _ h1), ?_⟩
  show Manifold.hodgeStar g o 0 (Manifold.hodgeStar g o 3 _) ∈ _
  rw [Manifold.hodgeStar_hodgeStar_function g o finrank_euclideanSpace_fin]
  exact hmem h0

omit [T2Space M] [CompactSpace M] in
/-- The covariant exterior derivative of the trivial connection is the exterior derivative. -/
theorem covariantExtDeriv_trivial {k : ℕ} (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) :
    (Gauge.Connection.trivial (𝓡 3) M (⊤ : Submonoid ℝ)).covariantExtDeriv η =
      Manifold.extDeriv (𝓡 3) η := by
  change Manifold.extDeriv (𝓡 3) η + Manifold.wedgeOne (𝓡 3) (Gauge.commutator ℝ)
    (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) η = _
  rw [Manifold.wedgeOne_zero_left, add_zero]

/-- **Agreement on smooth functions.** -/
theorem oddSignatureOperator_forms
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    {q : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    Gauge.oddSignatureOperator (Gauge.Connection.trivial (𝓡 3) M (⊤ : Submonoid ℝ)) g o
      ⟨forms g e q, forms_mem_domain g e hq⟩ = forms g e (signature e.isFrame q) := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hB : ∀ x i j, g.inner x (e.isFrame.toBasisAt (mem_univ x) i)
      (e.isFrame.toBasisAt (mem_univ x) j) = if i = j then 1 else 0 := fun x i j => by
    rw [e.isFrame.toBasisAt_coe, e.isFrame.toBasisAt_coe]
    exact hg x i j
  have hb : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => imCoord i (q y) := fun i =>
    (imCoord i).contMDiff.comp hq
  have hd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) q x := fun x =>
    (hq x).mdifferentiableAt (by simp)
  set a := Manifold.ofFrame e.isFrame fun i y => imCoord i (q y)
  set f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℝ := fun y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0) (-reCoord (q y))
  set A := Gauge.Connection.trivial (𝓡 3) M (⊤ : Submonoid ℝ)
  change (Manifold.hodgeStar g o 1 (A.covariantExtDeriv a) -
      A.covariantExtDeriv (Manifold.hodgeStar g o 0 (Manifold.hodgeStar g o 3 f)),
    A.covariantExtDeriv (Manifold.hodgeStar g o 2 a)) = _
  rw [Manifold.hodgeStar_hodgeStar_function g o h3, covariantExtDeriv_trivial,
    covariantExtDeriv_trivial, covariantExtDeriv_trivial]
  refine Prod.ext (funext fun x => FarTopology.InstantonClosed.oneForm_eq_of_frame (e := e) _ _
    fun k => ?_) ?_
  · -- the one-form `df + ⋆db`
    have h1 := Manifold.hodgeStar_two_form_apply_orthonormal_basis g o h3
      (e.isFrame.toBasisAt (mem_univ x)) (hB x) (e.positive x) (Manifold.extDeriv (𝓡 3) a) k
    simp only [e.isFrame.toBasisAt_coe] at h1
    have h2 : Manifold.extDeriv (𝓡 3) f x ![e.toFun k x] =
        -Manifold.frameDeriv e.toFun k (fun y => reCoord (q y)) x := by
      have h := (reCoord.hasMFDerivAt.comp x (hd x).hasMFDerivAt).neg
      refine (Manifold.extDeriv_constOfIsEmpty_apply _ x h.mdifferentiableAt _).trans ?_
      rw [Manifold.frameDeriv_clm_apply e.toFun k reCoord (hd x)]
      exact congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L (e.toFun k x)) h.mfderiv
    change Manifold.hodgeStar g o 1 (Manifold.extDeriv (𝓡 3) a) x ![e.toFun k x] -
      Manifold.extDeriv (𝓡 3) f x ![e.toFun k x] = _
    rw [h1, h2, Manifold.extDeriv_ofFrame_apply e.isFrame hb, sub_neg_eq_add]
    refine Eq.trans ?_ (Manifold.ofFrame_apply_frame e.isFrame _ k x).symm
    rw [imCoord_signature e.isFrame (hd x), add_comm]
    rfl
  · -- the three-form `-⋆(d* b)`
    have hs : Manifold.IsSmoothForm (𝓡 3) (Manifold.hodgeStar g o 2 a) :=
      Gauge.hasSmoothStar g o ℝ 1 2 _ (Manifold.isSmoothForm_ofFrame e.isFrame hb)
    have hv : ∀ i y, Manifold.hodgeStar g o 2 a y ![e.toFun (i + 1) y, e.toFun (i + 2) y] =
        imCoord i (q y) := fun i y =>
      (Manifold.hodgeStar_one_form_apply_frame g o h3 e.isFrame hg e.positive a y i).trans
        (Manifold.ofFrame_apply_frame e.isFrame _ i y)
    refine (Manifold.hodgeStar_hodgeStar_volume g o h3 _).symm.trans
      (congrArg (Manifold.hodgeStar g o 3)
        (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
    have h1 := Manifold.hodgeStar_three_form_apply_orthonormal_basis g o h3
      (e.isFrame.toBasisAt (mem_univ x)) (hB x) (e.positive x)
      (Manifold.extDeriv (𝓡 3) (Manifold.hodgeStar g o 2 a))
    simp only [e.isFrame.toBasisAt_coe] at h1
    rw [Subsingleton.elim v ![]]
    refine h1.trans ((FarTopology.InstantonClosed.extDeriv_twoForm_frame e hs x).trans ?_)
    rw [ContinuousAlternatingMap.constOfIsEmpty_apply, reCoord_signature e.isFrame (hd x),
      codifferential, neg_neg]
    simp only [hv, smul_eq_mul]

variable [MeasurableSpace M] [BorelSpace M]

/-- **Agreement.**  The signature operator of the frame is the only continuous linear map from
`L²_1` to `L²` which extends the odd signature operator of the trivial connection. -/
theorem eq_signatureLp_iff
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (T : ↥(Manifold.frameSobolevJets ℍ[ℝ] e.isFrame) →L[ℝ]
      Lp ℍ[ℝ] 2 (Manifold.frameVolume e.toFun)) :
    T = signatureLp e.isFrame ↔
      ∀ (q r : M → ℍ[ℝ]) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q),
        (forms g e q, forms g e r) ∈ (Gauge.oddSignatureOperator
          (Gauge.Connection.trivial (𝓡 3) M (⊤ : Submonoid ℝ)) g o).graph →
        T (smoothJet e.isFrame hq) =ᵐ[Manifold.frameVolume e.toFun] r := by
  constructor
  · rintro rfl q r hq h
    obtain ⟨y, hy, hr⟩ := (LinearPMap.mem_graph_iff _).1 h
    obtain rfl : y = ⟨forms g e q, forms_mem_domain g e hq⟩ := Subtype.ext hy
    rw [oddSignatureOperator_forms g e hg hq] at hr
    rw [← forms_injective g e hr]
    exact signatureLp_smoothJet e.isFrame hq
  · intro h
    ext1 J
    obtain ⟨q, hq, hJ⟩ := exists_seq_smoothJet_tendsto e.isFrame J
    refine tendsto_nhds_unique ((T.continuous.tendsto J).comp hJ)
      ((((signatureLp e.isFrame).continuous.tendsto J).comp hJ).congr fun n => ?_)
    refine Lp.ext ((signatureLp_smoothJet e.isFrame (hq n)).trans (h _ _ (hq n) ?_).symm)
    exact (LinearPMap.mem_graph_iff _).2 ⟨⟨_, forms_mem_domain g e (hq n)⟩, rfl,
      oddSignatureOperator_forms g e hg (hq n)⟩

end Published3.Links.FrameSignature

end
