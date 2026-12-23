/-
Propagator kernels and graph integrals under isomorphisms of flat bundles.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Transport.ConnectionMap
import Canon.Lemmas.Gauge.AxelrodSinger.Transport.GraphTopForm
import Canon.Lemmas.Gauge.AxelrodSinger.Transport.Pairing
import Canon.Lemmas.Manifold3.KKT.Transport.Integral

/-!
# Naturality of the propagator and of the graph integrals

For an isomorphism of flat bundles over an orientation-preserving diffeomorphism `φ` and a metric
`g` of the target, the pull-back of the propagator kernel of `g` is that of the pulled back
metric, and the integrals of the graphs are equal.

## Main definitions

* `Gauge.AxelrodSinger.pullKernel`: the pull-back of a kernel.

## Main results

* `Gauge.AxelrodSinger.IsConnectionIso.isPropagatorKernel_pullKernel`;
* `Gauge.AxelrodSinger.IsConnectionIso.isGraphIntegral_pullKernel`.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- A metric is that pulled back by the diffeomorphism and by its inverse. -/
theorem pullbackMetric_symm_pullbackMetric {H'' : Type*} [TopologicalSpace H'']
    {J : ModelWithCorners ℝ E H''} {X : Type*} [TopologicalSpace X] [ChartedSpace H'' X]
    [IsManifold J ∞ X] [FiniteDimensional ℝ E] (Φ : M ≃ₘ^∞⟮I, J⟯ X)
    (g : Bundle.ContMDiffRiemannianMetric J ∞ E (fun x : X => TangentSpace J x)) :
    pullbackMetric Φ.symm (pullbackMetric Φ g) = g := by
  have h : (pullbackMetric Φ.symm (pullbackMetric Φ g)).inner = g.inner := by
    funext y
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    rw [pullbackMetric_inner, pullbackMetric_inner]
    have hc := mfderiv_comp (I' := I) y (Φ.mdifferentiable (by simp) (Φ.symm y))
      (Φ.symm.mdifferentiable (by simp) y)
    rw [show Φ ∘ Φ.symm = _root_.id from funext Φ.apply_symm_apply, mfderiv_id] at hc
    have e : ∀ u : TangentSpace J y,
        (mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y u) : E) = (u : E) := fun u =>
      (DFunLike.congr_fun hc u).symm
    have key : ∀ (z : X), z = y → ∀ a b : E, g.inner z a b = g.inner y a b := fun z hz a b => by
      subst hz; rfl
    exact (key _ (Φ.apply_symm_apply y) _ _).trans
      (congrArg₂ (fun a b : E => g.inner y a b) (e v) (e w))
  cases g
  simp only [pullbackMetric] at h ⊢
  congr

end Manifold

namespace Gauge.AxelrodSinger

open Jacobi.Diagram (IsIntegralOverConfigurations IsLinearTopForm slotVector transferDeriv)

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {Q : PrincipalBundle G N} [ChartedSpace H'' Q.E]
  [IsManifold I'' ∞ Q.E] {hQ : Q.IsSmooth (𝓡 3) I I''}
  {Θ : P.flatConnections I I' hP} {Θ' : Q.flatConnections I I'' hQ}
  {φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N} {Φ : P.E ≃ₘ^∞⟮I', I''⟯ Q.E}

/-- The pull-back of a kernel. -/
def pullKernel (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (Φ : P.E ≃ₘ^∞⟮I', I''⟯ Q.E)
    (L : Q.E → Q.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) (p q : P.E) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
  (L (Φ p) (Φ q)).compContinuousLinearMap
    ((show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj p)).prodMap
      (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj q)))

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Slot vectors commute with linear maps of the factors. -/
theorem slotVector_linearMap {m : ℕ} (L : Fin m → E₃ →L[ℝ] E₃) (u : Fin m × Fin 3 → E₃) (t : Fin m)
    (a : Fin m × Fin 3) :
    slotVector t (fun b => L b.1 (u b)) a = L t (slotVector t u a) := by
  unfold Jacobi.Diagram.slotVector
  by_cases h : a.1 = t
  · subst h; simp
  · simp [h]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Wedge products of forms on the edges commute with linear maps of the factors. -/
theorem edgeWedge_linearMap {m : ℕ} (D : Jacobi.Diagram (Fin m) Empty)
    (η : Fin m × Fin 3 → (p : N × N) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (η' : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (y : Fin m → N) (x : Fin m → M) (A : Fin m → E₃ →L[ℝ] E₃)
    (hη : ∀ t (v : Fin 2 → E₃ × E₃), η t (y t.1, y (D.slotPair t).1)
      (fun i => (A t.1 (v i).1, A (D.slotPair t).1 (v i).2)) =
        η' t (x t.1, x (D.slotPair t).1) v) (u : Fin m × Fin 3 → E₃) :
    D.edgeWedge η y (fun a t => slotVector t (fun b => A b.1 (u b)) a) =
      D.edgeWedge η' x fun a t => slotVector t u a := by
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (Finset.prod_congr rfl fun t _ => ?_))
  refine Eq.trans ?_ (hη t _)
  refine congrArg (η t (y t.1, y (D.slotPair t).1)) (funext fun i => ?_)
  fin_cases i <;>
    exact Prod.ext (slotVector_linearMap A u _ _) (slotVector_linearMap A u _ _)

namespace IsConnectionIso

variable (h : IsConnectionIso Θ Θ' φ Φ)
  {L : Q.E → Q.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
include h

/-- Pulling back a kernel by the isomorphism undoes pulling back by the inverse. -/
theorem pullKernel_pullKernel_symm
    (L₀ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) :
    pullKernel φ Φ (pullKernel φ.symm Φ.symm L₀) = L₀ := by
  funext p q
  show ((L₀ (Φ.symm (Φ p)) (Φ.symm (Φ q))).compContinuousLinearMap
    ((show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ.symm (Q.proj (Φ p))).prodMap
      (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ.symm (Q.proj (Φ q))))).compContinuousLinearMap
    ((show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj p)).prodMap
      (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj q))) = L₀ p q
  rw [Φ.symm_apply_apply, Φ.symm_apply_apply, h.proj, h.proj]
  ext v : 1
  refine congrArg (L₀ p q) (funext fun i => Prod.ext ?_ ?_)
  · exact Manifold.mfderiv_symm_mfderiv φ (by simp) (P.proj p) _ rfl (v i).1
  · exact Manifold.mfderiv_symm_mfderiv φ (by simp) (P.proj q) _ rfl (v i).2

omit h [IsManifold (𝓡 3) ∞ N] [IsManifold I'' ∞ Q.E] in
/-- The kernel component of a pull-back is that of the kernel on the images of the vectors. -/
theorem kernelSectionForm_pullKernel {U W : Set M} {s t : M → P.E}
    (hs : IsParallelSection Θ U s) (ht : IsParallelSection Θ W t) {z : M × M} (hz : z.1 ∈ U)
    (hz' : z.2 ∈ W) :
    kernelSectionForm (pullKernel φ Φ L) s t z =
      Manifold.pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.map φ φ)
        (kernelSectionForm L (fun y => Φ (s (φ.symm y))) fun y => Φ (t (φ.symm y))) z := by
  show (L (Φ (s z.1)) (Φ (t z.2))).compContinuousLinearMap _ =
    (L (Φ (s (φ.symm (φ z.1)))) (Φ (t (φ.symm (φ z.2))))).compContinuousLinearMap _
  rw [φ.symm_apply_apply, φ.symm_apply_apply, (hs.2.2 _ hz).1, (ht.2.2 _ hz').1,
    mfderiv_prodMap (φ.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _)]
  rfl

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun y : N => TangentSpace (𝓡 3) y)}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {B : LinearMap.BilinForm ℝ E}

/-- **The pull-back of the propagator kernel is the propagator kernel of the pulled back
metric.** -/
theorem isPropagatorKernel_pullKernel (ho : o.Preserves o' φ)
    (hL : IsPropagatorKernel Θ' g o' B L) :
    IsPropagatorKernel Θ (Manifold.pullbackMetric φ g) o B (pullKernel φ Φ L) := by
  obtain ⟨hB, heq, hsm, hint⟩ := hL
  refine ⟨hB, fun a b p q v ξ ζ => ?_, fun U W s t hs ht p₀ => ?_, ?_⟩
  · show L (Φ (op a • p)) (Φ (op b • q)) _ ξ ζ = _
    rw [h.smul, h.smul, P.proj_smul, P.proj_smul]
    exact heq a b (Φ p) (Φ q) _ ξ ζ
  · refine Manifold.contDiffOn_formInChart_of_forall (fun z hz => ?_) p₀
    obtain ⟨hzU, hzW, hne⟩ := hz
    have hs' := h.isParallelSection_map hs
    have ht' := h.isParallelSection_map ht
    have hopen : IsOpen {z : N × N | z.1 ∈ φ.symm ⁻¹' U ∧ z.2 ∈ φ.symm ⁻¹' W ∧ z.1 ≠ z.2} :=
      (hs'.1.preimage continuous_fst).inter ((ht'.1.preimage continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))
    have h1 := Manifold.contDiffWithinAt_formInChart_pullback (f := Prod.map φ φ) (x := z)
      (Eventually.of_forall fun x' => (φ.contMDiff.prodMap φ.contMDiff) x')
      (Manifold.contDiffWithinAt_formInChart_of_contDiffOn hopen (hsm _ _ _ _ hs' ht')
        (x := Prod.map φ φ z) ⟨show φ.symm (φ z.1) ∈ U by rwa [φ.symm_apply_apply],
          show φ.symm (φ z.2) ∈ W by rwa [φ.symm_apply_apply], fun e => hne (φ.injective e)⟩)
    have heq' := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := (𝓡 3).prod (𝓡 3)) z
      (mem_extChartAt_target z) (η := kernelSectionForm (pullKernel φ Φ L) s t)
      (η' := Manifold.pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.map φ φ)
        (kernelSectionForm L (fun y => Φ (s (φ.symm y))) fun y => Φ (t (φ.symm y)))) (by
        rw [extChartAt_to_inv]
        exact eventually_of_mem ((hs.1.prod ht.1).mem_nhds ⟨hzU, hzW⟩) fun y hy =>
          kernelSectionForm_pullKernel hs ht hy.1 hy.2)
    exact h1.congr_of_eventuallyEq heq' (heq'.self_of_nhdsWithin (mem_range_self _))
  · intro k φ₁ ψ η hφ hψ hΔ hη p ξ v q hq
    have hs' := h.symm
    have ho' := ho.diffeomorph_symm
    have hΔ' := hs'.isTwistedLaplacian_pullForm ho' hΔ
    have hη' := hs'.isTwistedCodiff_pullForm ho' hη
    rw [Manifold.pullbackMetric_symm_pullbackMetric] at hΔ' hη'
    set A : E₃ →L[ℝ] E₃ := mfderiv (𝓡 3) (𝓡 3) φ (P.proj p)
    have hI := hint k _ _ _ (hs'.isAdjointForm_pullForm hφ) (hs'.isAdjointForm_pullForm hψ) hΔ' hη'
      (Φ p) ξ (fun j => A (v j)) (fun y => Φ (q (φ.symm y)))
      fun y => by rw [h.proj, hq, φ.apply_symm_apply]
    have hval : pullForm φ.symm Φ.symm η (Φ p) (fun j => A (v j)) = η p v :=
      congrArg (fun f => f p v) (h.pullForm_pullForm_symm η)
    rw [hval] at hI
    refine Manifold.isIntegralOverConfigurations_map φ.symm ho' ?_ ?_ hI
    · intro x u T
      rw [Fin.prod_univ_one]
      exact kernelPairing_map_frame _ _ _ _ ξ _ (fun i => u (0, i)) (T 0)
    · intro x u
      show kernelPairing L (pullForm φ.symm Φ.symm ψ) (Φ p) (Φ (q (φ.symm (φ (x 0))))) ξ
          (fun j => A (v j)) (fun i => mfderiv (𝓡 3) (𝓡 3) φ (x 0) (u (0, i))) =
        kernelPairing (pullKernel φ Φ L) ψ p (q (x 0)) ξ v fun i => u (0, i)
      rw [φ.symm_apply_apply]
      refine kernelPairing_map _ _ _ _ ξ L _ _ _ A
        (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ (x 0)) (fun a => ?_) (fun a => ?_) v _
      · show L (Φ p) (Φ (q (x 0))) _ = _
        rw [hq]
        rfl
      · have e := congrArg (fun f => f (q (x 0)) a) (h.pullForm_pullForm_symm ψ)
        refine e.symm.trans ?_
        show pullForm φ.symm Φ.symm ψ (Φ (q (x 0))) _ = _
        rw [hq]
        rfl

/-- The propagator exists for the pulled back metric exactly if it does for the metric, and the
propagators correspond. -/
theorem isPropagatorKernel_pushKernel (ho : o.Preserves o' φ)
    {L₀ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hL : IsPropagatorKernel Θ (Manifold.pullbackMetric φ g) o B L₀) :
    IsPropagatorKernel Θ' g o' B (pullKernel φ.symm Φ.symm L₀) := by
  have := h.symm.isPropagatorKernel_pullKernel ho.diffeomorph_symm hL
  rwa [Manifold.pullbackMetric_symm_pullbackMetric] at this

/-- **The integrals of the graphs are unchanged.** -/
theorem isGraphIntegral_pullKernel [FiniteDimensional ℝ E] (ho : o.Preserves o' φ) {m : ℕ}
    (D : Jacobi.Diagram (Fin m) Empty) {r : ℝ} (hr : IsGraphIntegral I o' D B L r) :
    IsGraphIntegral I o D B (pullKernel φ Φ L) r := by
  refine ⟨hr.1, fun b hb q hq => ?_⟩
  have hI := hr.2 b hb (fun y => Φ (q (φ.symm y)))
    fun y => by rw [h.proj, hq, φ.apply_symm_apply]
  refine Manifold.isIntegralOverConfigurations_map φ.symm ho.diffeomorph_symm
    (isLinearTopForm_graphForm I D B b L _) (fun x u => ?_) hI
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  refine edgeWedge_linearMap D _ _ _ x
    (fun v => (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ (x v))) (fun t v => ?_) u
  show L (Φ (q (φ.symm (φ (x t.1))))) (Φ (q (φ.symm (φ (x (D.slotPair t).1))))) _ _ _ =
    L (Φ (q (x t.1))) (Φ (q (x (D.slotPair t).1))) _ _ _
  rw [φ.symm_apply_apply, φ.symm_apply_apply, hq, hq]
  rfl

end IsConnectionIso

end Gauge.AxelrodSinger

end
