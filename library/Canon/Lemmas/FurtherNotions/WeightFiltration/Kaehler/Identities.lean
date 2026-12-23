/-
The Kähler identity.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Coefficients
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Parallel

/-!
# The Kähler identity

The contraction of forms with the two-form of a Kähler metric is a smooth operator `Λ`, and its
commutator with the exterior derivative is the codifferential conjugated by the complex structure.

## Main definitions

* `FurtherNotions.WeightFiltration.totalRotate J s`: the complex structure on forms of all degrees.
* `FurtherNotions.WeightFiltration.contractKahler J g o s`: the operator `Λ` on forms of all degrees.

## Main results

* `FurtherNotions.WeightFiltration.IsKahler.totalCodiff_totalRotate`: the Kähler identity.
-/

open Bundle Manifold Module Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

variable (J) in
/-- The complex structure of a tangent space in a frame. -/
def frameConj {x : M} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  L.inverse.comp (ContinuousLinearMap.comp
    (show TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x from J) L)

/-- The frame carries the complex structure in it to that of the tangent space. -/
theorem apply_frameConj {x : M} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x}
    (hL : L.IsInvertible) (v : EuclideanSpace ℝ (Fin n)) :
    L (frameConj J L v) = J (show EuclideanSpace ℝ (Fin n) from L v) :=
  hL.self_apply_inverse _

variable (J) in
/-- The complex structure on forms of all degrees. -/
def totalRotate (s : ∀ x : M, FormsAt n x) (x : M) : FormsAt n x :=
  fun q => rotate J (fun y => s y q) x

/-- The rotated forms in a frame. -/
theorem pointCoeff_totalRotate {x : M}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x} (hL : L.IsInvertible)
    (s : ∀ x : M, FormsAt n x) :
    pointCoeff L (totalRotate J s x) = FormCoeff.pull (frameConj J L) (pointCoeff L (s x)) := by
  rw [← pointCoeff_comp, pointCoeff_apply, pointCoeff_apply]
  refine congrArg FormCoeff.formCoeff (funext fun q => ContinuousAlternatingMap.ext fun v => ?_)
  exact congrArg (fun w : Fin q → TangentSpace (𝓡 n) x => s x q w)
    (funext fun i => (apply_frameConj hL (v i)).symm)

variable [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}

/-- The complex structure in a frame given in the coordinates of a chart. -/
theorem frameConj_chartFrameMap (hM : CommutesWithCharts J M) (c : M)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) c).target)
    (hF : (F z).IsInvertible) (hL : (chartFrameMap c F z).IsInvertible) :
    frameConj J (chartFrameMap c F z) = (F z).inverse.comp (J.comp (F z)) := by
  refine ContinuousLinearMap.ext fun v => hL.inverse_apply_eq.2 ?_
  have hq := (extChartAt (𝓡 n) c).map_target hz
  have h1 := hM c _ _ hq (mem_extChartAt_source ((extChartAt (𝓡 n) c).symm z)) (F z v)
  refine h1.symm.trans ?_
  show _ = tangentCoordChange (𝓡 n) c _ _ (F z ((F z).inverse (J (F z v))))
  rw [hF.self_apply_inverse]

section Metric

/-- The complex structure in a positive frame is orthogonal. -/
theorem IsKahler.inner_frameConj (h : IsKahler J g) {x : M}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x} (hL : IsPosOrthoFrame g o x L)
    (u v : EuclideanSpace ℝ (Fin n)) : ⟪frameConj J L u, frameConj J L v⟫ = ⟪u, v⟫ := by
  rw [← hL.inner_apply, ← hL.inner_apply, apply_frameConj hL.isInvertible,
    apply_frameConj hL.isInvertible]
  exact h.inner_apply x (L u) (L v)

/-- The complex structure in a positive frame squares to minus one. -/
theorem IsKahler.frameConj_frameConj (h : IsKahler J g) {x : M}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x} (hL : IsPosOrthoFrame g o x L)
    (v : EuclideanSpace ℝ (Fin n)) : frameConj J L (frameConj J L v) = -v := by
  have hi := hL.isInvertible
  rw [← hi.inverse_apply_self (frameConj J L (frameConj J L v)), apply_frameConj hi,
    apply_frameConj hi]
  refine (congrArg L.inverse (h.apply_apply (L v))).trans ?_
  exact (map_neg L.inverse (L v)).trans (congrArg (- ·) (hi.inverse_apply_self v))

/-- The complex structure in a positive frame is skew. -/
theorem IsKahler.frameConj_skew (h : IsKahler J g) {x : M}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x} (hL : IsPosOrthoFrame g o x L)
    (i j : Fin n) : frameConj J L (FormCoeff.stdBasis n i) j =
      -frameConj J L (FormCoeff.stdBasis n j) i := by
  have hs : ∀ u v, ⟪frameConj J L u, v⟫ = -⟪u, frameConj J L v⟫ := fun u v => by
    rw [← h.inner_frameConj hL u, h.frameConj_frameConj hL, inner_neg_right, neg_neg]
  have h1 := hs (FormCoeff.stdBasis n i) (FormCoeff.stdBasis n j)
  simpa [real_inner_comm, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    using h1

variable [NeZero n]

variable (J g o) in
/-- The contraction of forms of all degrees with the two-form of the metric. -/
def contractKahler (s : ∀ x : M, FormsAt n x) (x : M) : FormsAt n x :=
  formVector g o x x (dualLefschetz (frameConj J (positiveFrameMap g o x x))
    (pointCoeff (positiveFrameMap g o x x) (s x)))

/-- **The contraction in a positive frame.** -/
theorem pointCoeff_contractKahler {x : M}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x} (hL : IsPosOrthoFrame g o x L)
    (s : ∀ x : M, FormsAt n x) :
    pointCoeff L (contractKahler J g o s x) =
      dualLefschetz (frameConj J L) (pointCoeff L (s x)) := by
  have hx := mem_extChartAt_source (I := 𝓡 n) x
  set L₀ := positiveFrameMap g o x x
  have hL₀ : IsPosOrthoFrame g o x L₀ := isPosOrthoFrame_positiveFrameMap hx
  have hi := hL₀.isInvertible
  set N := L₀.inverse.comp L
  have hN : ∀ v, L₀ (N v) = L v := fun v => hi.self_apply_inverse _
  have hLN : L = L₀.comp N := ContinuousLinearMap.ext fun v => (hN v).symm
  have hw : ∀ w, pointCoeff L w = FormCoeff.pull N (pointCoeff L₀ w) := fun w => by
    rw [hLN, pointCoeff_comp]
  have h0 : pointCoeff L₀ (contractKahler J g o s x) =
      dualLefschetz (frameConj J L₀) (pointCoeff L₀ (s x)) :=
    (formCharts g o).coord_vector x x hx _
  rw [hw, hw, h0]
  refine (dualLefschetz_pull (fun u v => ?_) (fun v => ?_) _).symm
  · rw [← hL₀.inner_apply, hN, hN, hL.inner_apply]
  · rw [← hi.inverse_apply_self (N (frameConj J L v)), hN, apply_frameConj hL.isInvertible,
      ← hN, ← apply_frameConj hi, hi.inverse_apply_self]

/-- The complex structure in the frame of a chart is smooth. -/
theorem contDiffOn_frameConj (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (c : M) :
    ContDiffOn ℝ ∞ (fun z => (positiveFrameInChart g o c z).inverse.comp
      (J.comp (positiveFrameInChart g o c z))) (extChartAt (𝓡 n) c).target :=
  ContDiffOn.clm_comp (fun z hz =>
    (isInvertible_positiveFrameInChart hz).contDiffAt_map_inverse.comp_contDiffWithinAt z
      (contDiffOn_positiveFrameInChart c z hz))
    (contDiffOn_const.clm_comp (contDiffOn_positiveFrameInChart c))

omit [NeZero n] in
/-- The dual Lefschetz operator depends linearly on the endomorphism. -/
theorem contDiff_dualLefschetz : ContDiff ℝ ∞ (dualLefschetz :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → _) := by
  have h : ∀ a b, ContDiff ℝ ∞ fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      A (FormCoeff.stdBasis n b) a := fun a b => ((EuclideanSpace.proj (𝕜 := ℝ) a).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (FormCoeff.stdBasis n b))).contDiff
  unfold dualLefschetz
  have h2 : ContDiff ℝ ∞ fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      ∑ a, ∑ b, A (FormCoeff.stdBasis n b) a •
        (FormCoeff.contraction b).comp (FormCoeff.contraction a) :=
    ContDiff.sum fun a _ => ContDiff.sum fun b _ => (h a b).smul contDiff_const
  exact h2.const_smul (1 / 2 : ℝ)

/-- The complex structure in the frame of a chart, in the coordinates. -/
theorem frameConj_positiveFrameMap (hM : CommutesWithCharts J M) (c : M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    frameConj J (positiveFrameMap g o c ((extChartAt (𝓡 n) c).symm z)) =
      (positiveFrameInChart g o c z).inverse.comp (J.comp (positiveFrameInChart g o c z)) := by
  have hq := (extChartAt (𝓡 n) c).map_target hz
  have h : positiveFrameMap g o c ((extChartAt (𝓡 n) c).symm z) =
      chartFrameMap c (positiveFrameInChart g o c) z := by
    rw [positiveFrameMap_eq hq, (extChartAt (𝓡 n) c).right_inv hz]
    rfl
  rw [h]
  exact frameConj_chartFrameMap hM c hz (isInvertible_positiveFrameInChart hz)
    (h ▸ (isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hq).isInvertible)

/-- **The contraction of smooth forms is smooth.** -/
theorem isSmoothForm_contractKahler (hM : CommutesWithCharts J M) {s : ∀ x : M, FormsAt n x}
    (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q) :
    ∀ q, IsSmoothForm (𝓡 n) fun x => contractKahler J g o s x q := by
  refine (mem_sections_formCharts_iff g o _).1 ⟨fun _ => Submodule.mem_top, fun c => ?_⟩
  have hr := ((mem_sections_formCharts_iff g o s).2 hs).2 c
  refine ((contDiff_dualLefschetz.comp_contDiffOn (contDiffOn_frameConj (g := g) (o := o) J
    c)).clm_apply hr).congr fun z hz => ?_
  have hq := (extChartAt (𝓡 n) c).map_target hz
  refine (pointCoeff_contractKahler (isPosOrthoFrame_positiveFrameMap hq) s).trans ?_
  rw [frameConj_positiveFrameMap hM c hz]
  rfl

omit [IsManifold (𝓡 n) ∞ M] [NeZero n] in
/-- Forms at a point with the same coefficients in a frame are equal. -/
theorem pointCoeff_injective {x : M} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x}
    (hL : L.IsInvertible) : Function.Injective (pointCoeff (n := n) L) := fun w w' hw => by
  have h1 : (fun q => (w q).compContinuousLinearMap L) =
      fun q => (w' q).compContinuousLinearMap L := by
    rw [← FormCoeff.forms_ofCoeff fun q => (w q).compContinuousLinearMap L,
      ← FormCoeff.forms_ofCoeff fun q => (w' q).compContinuousLinearMap L]
    exact congrArg (fun u => FormCoeff.forms (FormCoeff.ofCoeff u)) hw
  refine funext fun q => ContinuousAlternatingMap.ext fun v => ?_
  have h2 := DFunLike.congr_fun (congrFun h1 q) (fun i => L.inverse (v i))
  have h3 : (fun i => L (L.inverse (v i))) = v := funext fun i => hL.self_apply_inverse (v i)
  exact (congrArg (w q) h3).symm.trans (h2.trans (congrArg (w' q) h3))

omit [NeZero n] in
/-- The derivative of a product with an operator that is constant to first order. -/
theorem fderiv_apply_of_hasFDerivAt_zero
    {Φ : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n →L[ℝ] FormCoeff.Coeff n}
    {u : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n} {z : EuclideanSpace ℝ (Fin n)}
    (hΦ : HasFDerivAt Φ
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] FormCoeff.Coeff n →L[ℝ] FormCoeff.Coeff n) z)
    (hu : DifferentiableAt ℝ u z) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => Φ y (u y)) z v = Φ z (fderiv ℝ u z v) := by
  rw [(hΦ.clm_apply hu.hasFDerivAt).fderiv]
  simp

/-- **The Kähler identity**: the codifferential conjugated by the complex structure is the
commutator of the contraction with the two-form and the exterior derivative. -/
theorem IsKahler.totalCodiff_totalRotate (h : IsKahler J g) {s : ∀ x : M, FormsAt n x}
    (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q) :
    totalCodiff g o (totalRotate J s) = totalRotate J
      (contractKahler J g o (totalD s) - totalD (contractKahler J g o s)) := by
  funext c
  obtain ⟨F, O, hO, hz, hOT, hF, hpos, hder⟩ := exists_parallelFrame g o c
  set z := extChartAt (𝓡 n) c c
  have hL : IsPosOrthoFrame g o c (F z) := by
    have h1 := hpos z hz
    rwa [chartFrameMap_center c F fun q L => IsPosOrthoFrame g o q L] at h1
  have hFd : DifferentiableAt ℝ F z :=
    (hF.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have hinv : (F z).IsInvertible := hL.isInvertible
  have hev : ∀ᶠ y in 𝓝 z, (F y).IsInvertible :=
    hFd.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hinv)
  set K := fun y => (F y).inverse.comp (J.comp (F y))
  have hK : HasFDerivAt K 0 z := h.hasFDerivAt_frameConj c hFd hinv hder
  set u := frameReading c F s
  have hu : DifferentiableAt ℝ u z := differentiableAt_frameReading hs hO hOT hF hz
  have hfc : ∀ᶠ y in 𝓝 z, frameConj J (chartFrameMap c F y) = K y :=
    ((hO.eventually_mem hz).and hev).mono fun y hy =>
      frameConj_chartFrameMap h.commutes c (hOT hy.1) hy.2 (hpos y hy.1).isInvertible
  have hr : frameReading c F (totalRotate J s) =ᶠ[𝓝 z] fun y => FormCoeff.pull (K y) (u y) :=
    ((hO.eventually_mem hz).and hfc).mono fun y hy =>
      (pointCoeff_totalRotate (hpos y hy.1).isInvertible s).trans (by rw [hy.2]; rfl)
  have hc : frameReading c F (contractKahler J g o s) =ᶠ[𝓝 z]
      fun y => dualLefschetz (K y) (u y) :=
    ((hO.eventually_mem hz).and hfc).mono fun y hy =>
      (pointCoeff_contractKahler (hpos y hy.1) s).trans (by rw [hy.2]; rfl)
  have hr' : ∀ v, fderiv ℝ (frameReading c F (totalRotate J s)) z v =
      FormCoeff.pull (K z) (fderiv ℝ u z v) := fun v => by
    rw [hr.fderiv_eq]
    exact fderiv_apply_of_hasFDerivAt_zero (((((FormCoeff.contDiff_pull (n := n)).differentiable
      (by simp)).differentiableAt.hasFDerivAt (x := K z)).comp z hK).congr_fderiv
        (ContinuousLinearMap.comp_zero _)) hu v
  have hc' : ∀ v, fderiv ℝ (frameReading c F (contractKahler J g o s)) z v =
      dualLefschetz (K z) (fderiv ℝ u z v) := fun v => by
    rw [hc.fderiv_eq]
    exact fderiv_apply_of_hasFDerivAt_zero (((((contDiff_dualLefschetz (n := n)).differentiable
      (by simp)).differentiableAt.hasFDerivAt (x := K z)).comp z hK).congr_fderiv
        (ContinuousLinearMap.comp_zero _)) hu v
  have hsr : ∀ q, IsSmoothForm (𝓡 n) fun x => totalRotate J s x q := fun q =>
    isSmoothForm_rotate h.commutes (hs q)
  have hsc := isSmoothForm_contractKahler (g := g) (o := o) h.commutes hs
  have hcod : pointCoeff (x := c) (F z) (totalCodiff g o (totalRotate J s) c) =
      -∑ k, FormCoeff.contraction k (FormCoeff.pull (K z)
        (fderiv ℝ u z (F z (FormCoeff.stdBasis n k)))) := by
    have h1 := pointCoeff_totalOperator_parallel hsr hO hz hOT hF hpos hder
    have h2 := pointCoeff_totalD_parallel hsr hO hz hOT hF hpos hder
    rw [map_add, h2, ← eq_sub_iff_add_eq'] at h1
    rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hr', FormCoeff.clifford, sub_apply, sub_sub_cancel_left]
  refine pointCoeff_injective (L := F z) hinv ?_
  rw [hcod]
  refine Eq.trans ?_ (pointCoeff_totalRotate (L := F z) hinv _).symm
  rw [Pi.sub_apply, map_sub, pointCoeff_contractKahler hL,
    pointCoeff_totalD_parallel hs hO hz hOT hF hpos hder,
    pointCoeff_totalD_parallel hsc hO hz hOT hF hpos hder, map_sum, ← Finset.sum_sub_distrib,
    map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc']
  exact (pull_dualLefschetz_wedge_sub (h.frameConj_skew hL) k _).symm

end Metric

end FurtherNotions.WeightFiltration

end
