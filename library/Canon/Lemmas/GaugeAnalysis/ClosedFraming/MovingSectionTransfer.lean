/-
From the weak moving equation to operators on the sections over the cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameContinuity
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PointwisePath
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingRegularity

/-!
# Sections of a moving equation

Along a path of frames that rests early and late, a path of pairs is read through the root of the
ratio of the volumes as a path of fields of the first frame, bounded with a weight in every order
exactly if the path is.  An operator on paths of pairs which these fields carry to
`d/dt - H(t) + K(t)`, `H` the moving Hessian and `K` a path of order zero, keeps weighted paths,
and a weighted weak solution with a weighted right hand side is a weighted path of pairs solving
it.  So the operator is onto, or has kernel and cokernel of finite dimension, on the sections of
the orientations when the weak equation is so on their weights.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.pathPairFields e F`: the fields of a path of pairs.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator e F K D`: the fields carry `D` to the
  moving equation.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isBddPairPath_iff_pathPairFields`: the two bounds.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_weightedSolution`: weighted weak
  solutions are weighted paths.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_orientation_eq`: those with the
  weights of the orientations are sections of the orientations.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_sections_eq`: bounded ones are
  decaying sections.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The fields of the first frame of a path of pairs read in the frames of a path. -/
def pathPairFields (e : OrientedFrame o) (F : ℝ → OrientedFrame o) :
    smoothPaths M →ₗ[ℝ] ℝ → PairFields e where
  toFun u t := frameFields e (F t) (smoothField (F t) u t)
  map_add' u v := funext fun t => by simp
  map_smul' c u := funext fun t => by simp

variable [T2Space M] {e : OrientedFrame o} {F : ℝ → OrientedFrame o}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)

omit [T2Space M] in
/-- The fields are the fields in the first frame times the root. -/
theorem pathPairFields_apply (u : smoothPaths M) (t : ℝ) (x : M) :
    pathPairFields e F u t x = rootDensity e (F t) x • smoothField e u t x := by
  show rootDensity e (F t) x • smoothField (F t) u t x = _
  congr 1

omit [T2Space M] in
/-- The fields determine the path. -/
theorem injective_pathPairFields : Function.Injective (pathPairFields e F) := fun u v h =>
  Subtype.ext (funext fun t => by
    have h' := congrArg toPair ((frameFields e (F t)).injective (congrFun h t))
    simpa using h')

variable {a : ℝ} (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)

include hF hFl hFr in
/-- The root and its inverse are paths of order zero. -/
theorem exists_isZeroOrderPath_rootDensity [ConnectedSpace M] :
    ∃ (hr : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
        fun x => rootDensity e (F t) x • ContinuousLinearMap.id ℝ imaginaryValues)
      (hr' : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
        fun x => (rootDensity e (F t) x)⁻¹ • ContinuousLinearMap.id ℝ imaginaryValues)
      (B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
      IsZeroOrderPath (e := e) isConnection_trivial (fun t => mulField _ (hr t)) B ∧
        IsZeroOrderPath (e := e) isConnection_trivial (fun t => mulField _ (hr' t)) B' := by
  have h := isSmoothFamily_rootDensity (e := e) F hF
  have hZ : IsSmoothFamily fun t x =>
      rootDensity e (F t) x • ContinuousLinearMap.id ℝ imaginaryValues := h.smul contMDiff_const
  have hZ' : IsSmoothFamily fun t x =>
      (rootDensity e (F t) x)⁻¹ • ContinuousLinearMap.id ℝ imaginaryValues :=
    (h.inv₀ fun p => (rootDensity_pos e (F p.1) p.2).ne').smul contMDiff_const
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hZ (R := a)
    (fun t ht => by rw [hFl t ht]) fun t ht => by rw [hFr t ht]
  obtain ⟨B', hB'⟩ := exists_isZeroOrderPath_mulField (e := e) isConnection_trivial hZ' (R := a)
    (fun t ht => by rw [hFl t ht]) fun t ht => by rw [hFr t ht]
  exact ⟨_, _, B, B', hB, hB'⟩

include hF hFl hFr in
/-- **Weighted paths of pairs and of fields.**  A path is bounded with a weight exactly if its
fields are, in every order. -/
theorem isBddPairPath_iff_pathPairFields [ConnectedSpace M] (φ : ℝ → ℝ) (u : smoothPaths M) :
    IsBddPairPath e (fun t => Real.exp (φ t) • (u : PairPath M) t) ↔
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
        fun t => Real.exp (φ t) • pathPairFields e F u t := by
  obtain ⟨hr, hr', B, B', hB, hB'⟩ := exists_isZeroOrderPath_rootDensity hF hFl hFr
  constructor <;> intro h
  · have h' := hB.isBddFieldPath isConnection_trivial
      (h.isBddFieldPath_fieldPath isConnection_trivial)
    refine (congrArg (IsBddFieldPath _) (funext fun t => FrameFields.ext' (funext fun x => ?_))).mp h'
    have hv : h.fieldPath t = Real.exp (φ t) • smoothField e u t :=
      toPair_injective (by rw [IsBddPairPath.toPair_fieldPath, map_smul, toPair_smoothField])
    simp [hv, pathPairFields_apply]
  · have h' := isBddPairPath_toPair isConnection_trivial
      (hB'.isBddFieldPath isConnection_trivial h)
    refine (congrArg (IsBddPairPath e) (funext fun t => ?_)).mp h'
    have hv : mulField _ (hr' t) (Real.exp (φ t) • pathPairFields e F u t) =
        Real.exp (φ t) • smoothField e u t := FrameFields.ext' (funext fun x => by
      simp [pathPairFields_apply, smul_smul, mul_inv_cancel₀ (rootDensity_pos e (F t) x).ne'])
    rw [hv, map_smul, toPair_smoothField]

include hF hFl hFr in
/-- A weighted path of fields is that of a weighted path of pairs. -/
theorem exists_pathPairFields_eq [ConnectedSpace M] {c d : ℝ} {p : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => Real.exp (weightExponent c d t) • p t) :
    ∃ u : smoothPaths M, pathPairFields e F u = p ∧
      IsBddPairPath e fun t => Real.exp (weightExponent c d t) • (u : PairPath M) t := by
  obtain ⟨hr, hr', B, B', hB, hB'⟩ := exists_isZeroOrderPath_rootDensity hF hFl hFr
  have h : IsBddPairPath e fun t => Real.exp (weightExponent c d t) •
      toPair (mulField _ (hr' t) (p t)) := by
    simpa only [map_smul] using isBddPairPath_toPair isConnection_trivial
      (hB'.isBddFieldPath isConnection_trivial hp)
  set u : smoothPaths M := ⟨fun t => toPair (mulField _ (hr' t) (p t)),
    mem_smoothPaths_of_exp_smul h⟩
  refine ⟨u, funext fun t => FrameFields.ext' (funext fun x => ?_), h⟩
  have hu : smoothField e u t = mulField _ (hr' t) (p t) :=
    toPair_injective (toPair_smoothField u t)
  simp [pathPairFields_apply, hu, smul_smul, mul_inv_cancel₀ (rootDensity_pos e (F t) x).ne']

include hF hFl hFr in
/-- The fields of a weighted path are weighted in the completion. -/
theorem coe_pathPairFields_mem_weightedBounded [ConnectedSpace M] {c d : ℝ} {u : smoothPaths M}
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent c d t) • (u : PairPath M) t) :
    (fun t => (pathPairFields e F u t : Completion (PairFields e))) ∈
      weightedBounded (weightExponent c d) := by
  have hb := (isBddPairPath_iff_pathPairFields hF hFl hFr _ u).1 hu 0 0
  obtain ⟨C, hC⟩ := hb.exists_bound
  simp only [SolvableOperator.embed_zero, Completion.coe_smul] at hb hC
  refine ⟨?_, C, hC⟩
  refine ((contDiff_weightExponent c d).continuous.neg.rexp.smul hb.continuous).congr fun t => ?_
  simp [smul_smul, ← Real.exp_add]

variable {As : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hAs : ∀ k t u, As k t ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).embed (k + 1) u) =
    (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed k
      (-frameHessian e (F t) u))
  (hAj : ∀ k j, IsBddSmooth j (As k)) {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))} {c d : ℝ}

include hAs hAj in
omit hF in
/-- **The value of the moving equation** on a weighted path of fields: a weighted path of fields,
and the equation holds weakly. -/
theorem exists_movingValue [ConnectedSpace M]
    (hK : IsZeroOrderPath isConnection_trivial K B) {p : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => Real.exp (weightExponent c d t) • p t) :
    ∃ q : ℝ → PairFields e,
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
        (fun t => Real.exp (weightExponent c d t) • q t) ∧
      (∀ φ t, HasDerivAt (fun s => ⟪p s, φ⟫)
        ⟪q t + (frameHessian e (F t) (p t) - K t (p t)), φ⟫ t) ∧
      IsWeakPath toCompletion (movingHessian e F) B
        (fun t => (q t : Completion (PairFields e)))
        fun t => (p t : Completion (PairFields e)) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set φw := weightExponent c d
  set P := fun t => Real.exp (φw t) • p t with hP
  have hd : ∀ t, HasDerivAt φw (deriv φw t) t := fun t =>
    ((contDiff_weightExponent c d).differentiable (by simp) t).hasDerivAt
  obtain ⟨P', hP', hPd, -⟩ := hp.exists_deriv hT (exists_jetNorm_le_extendedHessian _)
  have hH : IsBddFieldPath hT fun t => frameHessian e (F t) (P t) := fun n j => by
    have h := ((hAj n j).clmApply (hp (n + 1) j)).map
      (-ContinuousLinearMap.id ℝ (Completion (PairFields e)))
    simpa [hAs, hT, P] using h
  set r := fun t => P' t - deriv φw t • P t - frameHessian e (F t) (P t) + K t (P t) with hr
  have hrb : IsBddFieldPath hT r := fun n j => by
    simp only [r, map_add, map_sub, map_smul]
    exact (((hP' n j).sub ((isBddSmooth_deriv_weightExponent c d j).bilinear (hp n j)
      (ContinuousLinearMap.lsmul ℝ ℝ))).sub (hH n j)).add
      (hK.isBddFieldPath isConnection_trivial hp n j)
  set q := fun t => Real.exp (-φw t) • r t with hq
  have hexp : ∀ t, Real.exp (φw t) • q t = r t := fun t => by
    simp [q, smul_smul, ← Real.exp_add]
  have hweak : IsWeakPath toCompletion (movingHessian e F) B
      (fun t => (q t : Completion (PairFields e))) fun t => (p t : Completion (PairFields e)) := by
    refine IsWeakPath.of_expSmul hd fun ψ t => ?_
    simp only [← Completion.coe_smul, hexp]
    refine ((show HasDerivAt (fun s => (P s : Completion (PairFields e)))
      (P' t : Completion (PairFields e)) t from hPd 0 t).inner ℝ
        (hasDerivAt_const t _)).congr_deriv ?_
    simp only [inner_zero_right, zero_add, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
      inner_neg_right, map_smul, hK.apply_coe, r, Completion.coe_add, Completion.coe_sub,
      Completion.coe_smul, inner_add_left, inner_sub_left, real_inner_smul_left,
      Completion.inner_coe, inner_frameHessian, P]
    ring
  refine ⟨q, by rwa [funext hexp], fun ψ t => ?_, hweak⟩
  have h := hweak ψ t
  simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
    inner_neg_right, hK.apply_coe, Completion.inner_coe] at h
  refine h.congr_deriv ?_
  rw [inner_add_left, inner_sub_left, inner_frameHessian]
  ring

variable (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ (Completion (PairFields e)))
    (ev : κ → PairFields e) (lam ρ : κ → ℝ)
    (R : Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C : ℝ),
  (∀ k, toCompletion (ev k) = b k) ∧ (∀ k, movingHessian e F s (ev k) = lam k • b k) ∧
    (∀ N, ∃ G : Finset κ, ∀ k ∉ G, N ≤ |lam k|) ∧ (∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) ∧
    (∀ k, ρ k ≠ 0) ∧ (∀ k, |ρ k|⁻¹ ≤ C * (1 + |lam k|)) ∧
    ∀ n, ∃ L L' : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ x, (R ^ n) (L x) =
        ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x) ∧
      ∀ x, ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
        (L' x) = (R ^ n) x)

include hFl hFr hAs hAj heig in
/-- **Bounded weak solutions are bounded paths of fields**, when the right hand side is one and
the term has lifts. -/
theorem exists_fieldPath_of_isWeakPath [ConnectedSpace M]
    {Bd : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hBd : ∃ Bs : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ n, 2 ≤ n → ∀ j, IsBddSmooth j (Bs n)) ∧ ∀ n, 2 ≤ n → ∀ t x,
        ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
            (Bs n t x) = Bd t
          (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))
    {p : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) p)
    {f v : ℝ →ᵇ Completion (PairFields e)} (hf : ∀ t, f t = (p t : Completion (PairFields e)))
    (hv : IsWeakPath toCompletion (movingHessian e F) Bd f v) :
    ∃ P : ℝ → PairFields e,
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) P ∧
        ∀ t, (P t : Completion (PairFields e)) = v t := by
  obtain ⟨Bs, hBs, hB⟩ := hBd
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hR : ∀ n u, (hT.inclusion ^ n) (hT.embed n u) = (u : Completion (PairFields e)) :=
    inclusion_pow_embed_self hT
  have hAw : ∀ n t x ψ, ⟪(hT.inclusion ^ n) (As n t x), toCompletion ψ⟫ =
      ⟪(hT.inclusion ^ (n + 1)) x, movingHessian e F t ψ⟫ := fun n t x ψ => by
    refine (hT.denseRange_embed (n + 1)).induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
      fun u => ?_
    rw [hAs, hR, hR]
    simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
      Completion.coe_neg, inner_neg_left, inner_neg_right, Completion.inner_coe,
      inner_frameHessian]
  have hlift := exists_smooth_lift_moving (i := toCompletion (S := PairFields e))
    (A := movingHessian e F) (A₁ := As 0) (R₀ := hT.inclusion) (a := a)
    (Ap := movingHessian e F a) (Am := movingHessian e F (-a)) Completion.denseRange_coe
    (inner_movingHessian F) (by simpa using hT.injective_inclusion_pow 1) (hAj 0 0).continuous
    (fun t x ψ => by simpa using hAw 0 t x ψ)
    (fun t ht => by rw [movingHessian, movingHessian, hFr t ht])
    (fun t ht => by rw [movingHessian, movingHessian, hFl t ht]) heig (k₀ := 2) (As := As)
    (fun n _ => hAj n) (fun n _ => hAw n) (B := Bd) (Bs := Bs) hBs hB
    (fs := fun n t => hT.embed n (p t)) hp (fun n t => (hR n (p t)).trans (hf t).symm) hv
  choose w hw' hwb using hlift
  choose P hP using fun t => exists_coe_eq hT (exists_jetNorm_le_extendedHessian _) (x := v t)
    fun n => ⟨_, hw' n t⟩
  refine ⟨P, fun n => ?_, hP⟩
  have : w n = fun t => hT.embed n (P t) := funext fun t =>
    hT.injective_inclusion_pow n (((hw' n t).trans (hP t).symm).trans (hR n (P t)).symm)
  exact this ▸ hwb n

include hFl hFr hAs hAj heig in
/-- **Weighted weak solutions are weighted paths of fields.** -/
theorem exists_weightedFieldPath_of_isWeakPath [ConnectedSpace M]
    (hK : IsZeroOrderPath isConnection_trivial K B) {q : ℝ → PairFields e}
    (hq : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => Real.exp (weightExponent c d t) • q t)
    {x : ℝ → Completion (PairFields e)} (hx : x ∈ weightedBounded (weightExponent c d))
    (hw : IsWeakPath toCompletion (movingHessian e F) B
      (fun t => (q t : Completion (PairFields e))) x) :
    ∃ p : ℝ → PairFields e,
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
        (fun t => Real.exp (weightExponent c d t) • p t) ∧
        ∀ t, (p t : Completion (PairFields e)) = x t := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set φw := weightExponent c d
  have hd : ∀ t, HasDerivAt φw (deriv φw t) t := fun t =>
    ((contDiff_weightExponent c d).differentiable (by simp) t).hasDerivAt
  have hdj := isBddSmooth_deriv_weightExponent c d
  have hφc : Continuous φw := (contDiff_weightExponent c d).continuous
  obtain ⟨Cx, hCx⟩ := hx.2
  obtain ⟨Cd, hCd⟩ := (hdj 0).exists_bound
  set J := ContinuousLinearMap.id ℝ (Completion (PairFields e))
  set v : ℝ →ᵇ Completion (PairFields e) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Real.exp (φw t) • x t) (hφc.rexp.smul hx.1) Cx hCx with hv
  obtain ⟨Cp, hCp⟩ := (hq 0 0).exists_bound
  obtain ⟨Bs, hBs, hB⟩ := hK.exists_lifts
  obtain ⟨P, hPf, hP⟩ := exists_fieldPath_of_isWeakPath hFl hFr hAs hAj heig
    (Bd := B - scalePath (deriv φw) (hdj 0).continuous (fun t => by
      simpa [Real.norm_eq_abs] using hCd t) (BoundedContinuousFunction.const ℝ J))
    ⟨fun n t => Bs n t - deriv φw t • J,
      fun n hn j => (hBs n hn j).sub ((hdj j).map ((1 : ℝ →L[ℝ] ℝ).smulRight J)),
      fun n hn t y => by simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply,
        scalePath_apply, sub_apply, smul_apply, BoundedContinuousFunction.const_apply, map_sub,
        map_smul, hB n hn t y, J, ContinuousLinearMap.id_apply]⟩ hq
    (f := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => ((Real.exp (φw t) • q t : PairFields e) :
        Completion (PairFields e))) (hq 0 0).continuous Cp hCp)
    (fun t => rfl) (v := v) (by
      have h := hw.expSmul hd
      simp only [← Completion.coe_smul] at h
      convert h using 1 <;> funext t <;> simp [J, hv])
  have hcancel : ∀ t, Real.exp (φw t) • Real.exp (-φw t) • P t = P t := fun t => by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  refine ⟨fun t => Real.exp (-φw t) • P t, by rwa [funext hcancel], fun t => ?_⟩
  have h2 : ((Real.exp (φw t) • (Real.exp (-φw t) • P t) : PairFields e) :
      Completion (PairFields e)) = v t := by rw [hcancel, hP]
  rw [Completion.coe_smul] at h2
  exact smul_right_injective (Completion (PairFields e)) (Real.exp_ne_zero (φw t)) h2

/-- The fields carry `D` to the moving equation: at each time its value is a pair of fields which
with the moving Hessian and the term gives the derivative in time. -/
def IsMovingOperator (e : OrientedFrame o) (F : ℝ → OrientedFrame o)
    (K : ℝ → End ℝ (PairFields e)) (D : PairPath M → PairPath M) : Prop :=
  ∀ (u : smoothPaths M) t, ∃ z : PairFields (F t), D u t = toPair z ∧
    ∀ φ, HasDerivAt (fun s => ⟪pathPairFields e F u s, φ⟫)
      ⟪frameFields e (F t) z + (frameHessian e (F t) (pathPairFields e F u t) -
        K t (pathPairFields e F u t)), φ⟫ t

variable {D : PairPath M → PairPath M} (hD : IsMovingOperator e F K D)
  (hK : IsZeroOrderPath isConnection_trivial K B)

include hD hK hF hFl hFr hAs hAj

/-- **The operator keeps a weighted space**, and its fields solve the weak equation. -/
theorem IsMovingOperator.exists_value [ConnectedSpace M] {u : smoothPaths M}
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent c d t) • (u : PairPath M) t) :
    ∃ w : smoothPaths M, D u = w ∧
      IsBddPairPath e (fun t => Real.exp (weightExponent c d t) • (w : PairPath M) t) ∧
      IsWeakPath toCompletion (movingHessian e F) B
        (fun t => (pathPairFields e F w t : Completion (PairFields e)))
        fun t => (pathPairFields e F u t : Completion (PairFields e)) := by
  obtain ⟨q, hq, hqd, hweak⟩ := exists_movingValue hAs hAj hK
    ((isBddPairPath_iff_pathPairFields hF hFl hFr _ u).1 hu)
  obtain ⟨w, rfl, hw⟩ := exists_pathPairFields_eq hF hFl hFr hq
  refine ⟨w, funext fun t => ?_, hw, hweak⟩
  obtain ⟨z, hz, hzd⟩ := hD u t
  have h : frameFields e (F t) z = pathPairFields e F w t := ext_inner_right ℝ fun φ => by
    have h' := (hzd φ).unique (hqd φ t)
    simp only [inner_add_left] at h'
    linarith
  have hz' : z = smoothField (F t) w t := (frameFields e (F t)).injective h
  rw [hz, hz', toPair_smoothField]

/-- The operator keeps the sections of the orientations. -/
theorem IsMovingOperator.maps_orientation [ConnectedSpace M] :
    ∀ u ∈ orientationSubmodule e, D u ∈ orientationSubmodule e := fun u hu => by
  rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff] at hu ⊢
  obtain ⟨ρ, hρ, hb⟩ := hu
  refine ⟨ρ, hρ, fun η hη => ?_⟩
  obtain ⟨w, hw, hwb, -⟩ := hD.exists_value hF hFl hFr hAs hAj hK
    (u := ⟨u, mem_smoothPaths_of_exp_smul (hb η hη)⟩) (hb η hη)
  simp only at hw
  rwa [hw]

include heig

/-- **Weighted solutions are weighted paths.** -/
theorem IsMovingOperator.exists_weightedSolution [ConnectedSpace M] {g : smoothPaths M}
    (hg : IsBddPairPath e fun t => Real.exp (weightExponent c d t) • (g : PairPath M) t)
    {x : ℝ → Completion (PairFields e)} (hx : x ∈ weightedBounded (weightExponent c d))
    (hw : IsWeakPath toCompletion (movingHessian e F) B
      (fun t => (pathPairFields e F g t : Completion (PairFields e))) x) :
    ∃ u : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent c d t) • (u : PairPath M) t) ∧
        D u = g ∧ ∀ t, (pathPairFields e F u t : Completion (PairFields e)) = x t := by
  obtain ⟨p, hp, hpx⟩ := exists_weightedFieldPath_of_isWeakPath hFl hFr hAs hAj heig hK
    ((isBddPairPath_iff_pathPairFields hF hFl hFr _ g).1 hg) hx hw
  obtain ⟨u, rfl, hub⟩ := exists_pathPairFields_eq hF hFl hFr hp
  have hux : ∀ t, (pathPairFields e F u t : Completion (PairFields e)) = x t := hpx
  obtain ⟨y, hy, -, hweak⟩ := hD.exists_value hF hFl hFr hAs hAj hK hub
  simp only [hux] at hweak
  refine ⟨u, hub, hy.trans (congrArg Subtype.val (injective_pathPairFields (e := e) (F := F)
    (funext fun t => Completion.coe_injective _ (ext_inner_right ℝ fun z => ?_)))), hux⟩
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih ψ =>
    have h := (hweak ψ t).unique (hw ψ t)
    simp only [toCompletion_apply] at h
    linarith

/-- **Solutions with the weights of the orientations are sections of the orientations.** -/
theorem IsMovingOperator.exists_orientation_eq [ConnectedSpace M] (g : orientationSubmodule e)
    {x : ℝ → Completion (PairFields e)} {r : ℝ} (hr : 0 < r)
    (hx : ∀ η, 0 < η → x ∈ weightedBounded (weightExponent η r))
    (hw : IsWeakPath toCompletion (movingHessian e F) B (fun t => (pathPairFields e F
      ⟨g, orientationSubmodule_le_smoothPaths g.2⟩ t : Completion (PairFields e))) x) :
    ∃ u : orientationSubmodule e, D u = g ∧ ∀ t, (pathPairFields e F
      ⟨u, orientationSubmodule_le_smoothPaths u.2⟩ t : Completion (PairFields e)) = x t := by
  obtain ⟨ρ, hρ, hb⟩ : ∃ ρ > 0, ∀ η > 0, IsBddPairPath e fun t =>
      Real.exp (weightExponent η ρ t) • (g : PairPath M) t := by
    rw [← mem_orientationSections_iff, ← coe_orientationSubmodule]
    exact g.2
  have hsol : ∀ η, 0 < η → ∃ u : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent η (min r ρ) t) • (u : PairPath M) t) ∧
        D u = (g : PairPath M) ∧
        ∀ t, (pathPairFields e F u t : Completion (PairFields e)) = x t := fun η hη =>
    hD.exists_weightedSolution hF hFl hFr hAs hAj heig hK
      (g := ⟨g, orientationSubmodule_le_smoothPaths g.2⟩)
      (isBddPairPath_exp_smul_of_le le_rfl (min_le_right _ _) (hb η hη))
      (weightedBounded_weightExponent_mono le_rfl (min_le_left _ _) (hx η hη)) hw
  obtain ⟨u, -, hDu, hux⟩ := hsol 1 one_pos
  have hu : (u : PairPath M) ∈ orientationSubmodule e := by
    rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff]
    refine ⟨_, lt_min hr hρ, fun η hη => ?_⟩
    obtain ⟨u', hu', -, hux'⟩ := hsol η hη
    have : u' = u := injective_pathPairFields (e := e) (F := F)
      (funext fun t => Completion.coe_injective _ ((hux' t).trans (hux t).symm))
    rwa [this] at hu'
  exact ⟨⟨u, hu⟩, hDu, hux⟩

/-- **Bounded solutions are decaying sections.**  With gaps around zero at the ends, a bounded
weak solution of the fields of a section is that of a section solving the equation. -/
theorem IsMovingOperator.exists_sections_eq [ConnectedSpace M]
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ}
    (hκ : 0 < κ) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
    (hm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm) {g : smoothPaths M}
    (hg : (g : PairPath M) ∈ sections e) (x : ℝ →ᵇ Completion (PairFields e))
    (hw : IsWeakPath toCompletion (movingHessian e F) B
      (fun t => (pathPairFields e F g t : Completion (PairFields e))) x) :
    ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧ D u = g ∧
      ∀ t, (pathPairFields e F u t : Completion (PairFields e)) = x t := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hg
  obtain ⟨r, hr, hrδ, hxr⟩ := exists_decay_path
    (fun t ht => by rw [movingHessian, movingHessian, hFr t ht])
    (fun t ht => by rw [movingHessian, movingHessian, hFl t ht]) B.continuous hKp hKm hκ hp hm hw
    x.continuous x.norm_coe_le_norm hδ (coe_pathPairFields_mem_weightedBounded hF hFl hFr hb)
  obtain ⟨u, hu, hDu, hux⟩ := hD.exists_weightedSolution hF hFl hFr hAs hAj heig hK
    (isBddPairPath_exp_smul_of_le (neg_le_neg hrδ) hrδ hb) hxr hw
  exact ⟨u, mem_sections_iff.2 ⟨r, hr, hu⟩, hDu, hux⟩

end FarTopology.InstantonClosed.Cylinder

end
