/-
Spectral flows over a framed covering.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceShift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.CoverPairs

/-!
# Spectral flows over a framed covering

The extended Hessian of a quotient of a trivial bundle is the operator on the slices of the
covering, on the forms which the group carries along.  So the spectral flows agree.

## Main results

* `FurtherProofs.InstantonKnot.IsSliceFlow.boundedFlow_eq`: an isometry of the smooth sections
  which carries operators along carries their flows along.
* `FurtherProofs.InstantonKnot.TwistedCover.Carries.boundedFlow_eq`: the flow on the covering.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module FarTopology.InstantonClosed
open SpectralFlow (CompactResolvent)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {D D' : End ℝ (SmoothSection F)} {m : ℤ}
  {X 𝓗 W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] [CompleteSpace X] [CompleteSpace 𝓗] [AddCommGroup W] [Module ℝ W]
  {j L : X →L[ℝ] 𝓗} {c : W →ₗ[ℝ] X} {K K' : 𝓗 →L[ℝ] 𝓗}

/-- **An isometry of the smooth sections with a core** which carries two operators along carries
their flow along. -/
theorem IsSliceFlow.boundedFlow_eq (hm : IsSliceFlow β D D' m) (hβ : IsParallelSymbol F F β)
    (hβ' : PropertyP.IsDiracSymbol β) (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hD' : D'.IsSymmetric) (hL : CompactResolvent j L) (hc : HasCore j L c)
    (hd : DenseRange (j.toLinearMap ∘ₗ c)) (e : SmoothSection F ≃ₗ[ℝ] W)
    (he : ∀ u, ‖j (c (e u))‖ = ‖u‖) (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗)
    (h : ∀ u, j (c (e (D u))) = perturbed j L K (c (e u)))
    (h' : ∀ u, j (c (e (D' u))) = perturbed j L K' (c (e u))) : boundedFlow j L K K' = m := by
  obtain ⟨Z, Z', hZ, hZ', rfl⟩ := hm
  have hT := hβ.compactResolvent_zero hβ' hβs
  let U : Lp V 2 T.volume ≃ₗᵢ[ℝ] 𝓗 := e.extendOfIsometry (SmoothSection.toLp F).toLinearMap
    (j.toLinearMap ∘ₗ c) SmoothSection.denseRange_toLp hd fun u =>
      (he u).trans ((SmoothSection.toLp F).norm_map u).symm
  have hU (u : SmoothSection F) : U (SmoothSection.toLp F u) = j (c (e u)) :=
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ u
  exact (boundedFlow_eq_of_hasCore hT hL (hasCore_jet hT) (hasCore_comp hc e.surjective) U
    (fun u => by rw [SmoothSection.jetValue_jet, hU]) (hZ'.mem_symmOps hT hD') hK hK'
      (fun u => by rw [hZ.perturbed_jet, hU, h]) fun u => by rw [hZ'.perturbed_jet, hU, h']).symm

end Core

namespace TwistedCover

open FurtherProofs.PropertyP (twistForm imaginaryForms smoothTwisted twistedValue smoothJet
  sliceOperator connectionTerm)
open FurtherProofs.PropertyP.SliceTerm (smoothForm coeFn_smoothForm denseRange_smoothForm)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {T : MetricFrame I M 3} {G : Type*} [Group G] [MulAction G N] [Fintype G]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {F : QuaternionBundle T} {q : G → ℍ[ℝ]}
  (C : TwistedCover F f.isFrame q)

/-- The smooth pairs are the smooth twisted forms, with the norms of `L²`. -/
def pairEquiv : SmoothSection F.imaginaryPairs ≃ₗ[ℝ]
    ↥(smoothTwisted (twistForm q) imaginaryForms f.isFrame) :=
  (LinearEquiv.ofBijective C.pairMap C.bijective_pairMap).trans
    (LinearEquiv.smulOfNeZero ℝ _ (√(Nat.card G))⁻¹ (by simp))

theorem pairEquiv_apply (u : SmoothSection F.imaginaryPairs) :
    C.pairEquiv u = (√(Nat.card G))⁻¹ • C.pairMap u := rfl

variable [MeasurableSpace M] [BorelSpace M] {S : SliceTerm F} {P : PropertyP.SliceTerm f.isFrame q}
  {A B : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The norms agree. -/
theorem norm_smoothForm_pairEquiv (u : SmoothSection F.imaginaryPairs) :
    ‖smoothForm f.isFrame q (C.pairEquiv u)‖ = ‖u‖ := by
  have h0 : √(Nat.card G) ≠ 0 := by simp
  have h : ‖smoothForm f.isFrame q (C.pairMap u)‖ = √(Nat.card G) * ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
      ← smul_eq_mul, ← C.integral_comp
        (u.isSmooth.contMDiff_inner u.isSmooth).continuous.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_smoothForm (C.pairMap u)] with x hx
    exact (congrArg₂ (inner ℝ) hx hx).trans
      (C.inner_pullPair (fun y => (u y).1) (fun y => (u y).1) x)
  rw [pairEquiv_apply, map_smul, norm_smul, h, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel_left₀ h0]

/-- The smooth twisted forms are a core. -/
private theorem hasCore_smoothJet (ht : PropertyP.IsTwist f.toFun q) :
    HasCore (twistedValue (twistForm q) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame)
      (smoothJet (twistForm q) imaginaryForms f.isFrame) := fun g k h =>
  (PropertyP.compactResolvent_sliceOperator ht f.isFrame).exists_eq_of_forall_inner fun J =>
    (PropertyP.SliceTerm.denseRange_smoothJet_twistForm ht).induction_on J
      (isClosed_eq (by fun_prop) (by fun_prop)) h

variable {C}

/-- The extended Hessian on square integrable forms. -/
private theorem Carries.smoothForm_hessian (h : C.Carries S P) (hA : F.IsConnection A)
    (hA' : PropertyP.IsConnection (𝓡 3) q (C.pullForm A)) (u : SmoothSection F.imaginaryPairs) :
    smoothForm f.isFrame q (C.pairEquiv (S.hessian hA u)) =
      perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator C.isTwist f.isFrame)
          (connectionTerm C.isTwist f.isFrame hA' + P.operator hA')
            (smoothJet (twistForm q) imaginaryForms f.isFrame (C.pairEquiv u)) := by
  rw [pairEquiv_apply, pairEquiv_apply, map_smul, map_smul, map_smul]
  refine congrArg _ (Subtype.ext (Lp.ext ?_))
  filter_upwards [coeFn_smoothForm (C.pairMap (S.hessian hA u)),
    PropertyP.SliceTerm.coeFn_perturbed_smoothJet (S := P) C.isTwist hA' (C.pairMap u)] with x h1 h2
  exact h1.trans ((h.pullPair_hessian hA u x).trans h2.symm)

/-- **The spectral flow on the covering.** -/
theorem Carries.boundedFlow_eq (h : C.Carries S P) (hA : F.IsConnection A) (hB : F.IsConnection B)
    {m : ℤ} (hm : IsSliceFlow pairSymbol (S.hessian hA) (S.hessian hB) m)
    (hA' : PropertyP.IsConnection (𝓡 3) q (C.pullForm A))
    (hB' : PropertyP.IsConnection (𝓡 3) q (C.pullForm B)) :
    boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator C.isTwist f.isFrame)
        (connectionTerm C.isTwist f.isFrame hA' + P.operator hA')
          (connectionTerm C.isTwist f.isFrame hB' + P.operator hB') = m := by
  have h2 {X : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (hX' : PropertyP.IsConnection (𝓡 3) q (C.pullForm X)) :
      connectionTerm C.isTwist f.isFrame hX' + P.operator hX' ∈ symmOps _ :=
    add_mem_symmOps (PropertyP.connectionTerm_mem_symmOps C.isTwist f.isFrame hX')
      (PropertyP.SliceTerm.operator_mem_symmOps C.isTwist hX')
  exact hm.boundedFlow_eq F.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol
    inner_pairSymbol (SliceTerm.isSymmetric_hessian hB)
      (PropertyP.compactResolvent_sliceOperator C.isTwist f.isFrame) (hasCore_smoothJet C.isTwist)
        (denseRange_smoothForm C.isTwist) C.pairEquiv C.norm_smoothForm_pairEquiv (h2 hA') (h2 hB')
          (h.smoothForm_hessian hA hA') (h.smoothForm_hessian hB hB')

end TwistedCover

end FurtherProofs.InstantonKnot
