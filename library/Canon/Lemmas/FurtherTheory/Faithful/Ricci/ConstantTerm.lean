/-
The constant term of the Cauchy kernel of a unitary representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular

/-!
# The constant term of the Cauchy kernel

The Cauchy kernel of a unitary representation is unique, so its constant term on the diagonal is a
function on the half-plane that depends only on the group and the representation.

## Main results

* `FurtherTheory.Faithful.trace_diag_moebius`: traces of the constant term with operators that do
  not see the pole are one-forms.
* `FurtherTheory.Faithful.IsCauchyKernel.eq_of_offOrbit`: the kernel is unique.
* `FurtherTheory.Faithful.IsCauchyKernel.apply_self_eq`: the constant term is unique.
* `FurtherTheory.Faithful.IsCauchyKernel.map`: the kernel of an equivalent representation.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Conjugation does not change the trace of a product. -/
theorem traceCLM_comp_conj [FiniteDimensional ℂ V] {r r' : V →L[ℂ] V}
    (hr : r' ∘L r = ContinuousLinearMap.id ℂ V) (A B : V →L[ℂ] V) :
    traceCLM V ((r ∘L A ∘L r') ∘L r ∘L B ∘L r') = traceCLM V (A ∘L B) := by
  rw [ContinuousLinearMap.comp_assoc, traceCLM_comp_comm r]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [hr, ContinuousLinearMap.comp_id, ← ContinuousLinearMap.comp_assoc r' r, hr,
    ContinuousLinearMap.id_comp]

/-- Traces with operators that do not see the pole are continuous on the diagonal. -/
theorem tendsto_trace_diag [FiniteDimensional ℂ V] {N : ℂ → ℂ → V →L[ℂ] V} {p X : V →L[ℂ] V} {z : ℂ}
    (hN : ContinuousAt (fun w => N z w - (Real.pi * (z - w) : ℂ)⁻¹ • p) z)
    (hX : traceCLM V (p ∘L X) = 0) :
    Tendsto (fun w => traceCLM V (N z w ∘L X)) (𝓝[≠] z) (𝓝 (traceCLM V (N z z ∘L X))) := by
  have h := ((traceCLM V ∘L (ContinuousLinearMap.compL ℂ V V V).flip X).continuous.tendsto _).comp
    hN.tendsto
  have e : ∀ w, traceCLM V ((N z w - (Real.pi * (z - w) : ℂ)⁻¹ • p) ∘L X) =
      traceCLM V (N z w ∘L X) := fun w => by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, map_sub, map_smul, hX,
      smul_zero, sub_zero]
  exact ((h.mono_left nhdsWithin_le_nhds).congr' (Eventually.of_forall e)).trans
    (congrArg 𝓝 (e z)).le

/-- **The constant term of a kernel changes under a Moebius map** like an endomorphism with values
in one-forms, as far as traces without pole are concerned. -/
theorem trace_diag_moebius [FiniteDimensional ℂ V] {N : ℂ → ℂ → V →L[ℂ] V} {p r r' X Y : V →L[ℂ] V}
    {a : SL(2, ℝ)} {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hN : ∀ z ∈ upperHalfPlaneSet,
      ContinuousAt (fun w => N z w - (Real.pi * (z - w) : ℂ)⁻¹ • p) z)
    (ha : ∀ᶠ w in 𝓝[≠] z,
      deriv (moebius a) w • N (moebius a z) (moebius a w) = r ∘L N z w ∘L r')
    (hr : r' ∘L r = ContinuousLinearMap.id ℂ V) (hp : r' ∘L p = p ∘L r')
    (hXY : X = r ∘L Y ∘L r') (hX : traceCLM V (p ∘L X) = 0) :
    deriv (moebius a) z * traceCLM V (N (moebius a z) (moebius a z) ∘L X) =
      traceCLM V (N z z ∘L Y) := by
  have hY : traceCLM V (p ∘L Y) = 0 := by
    have e := traceCLM_comp_comm (p ∘L r ∘L Y) r'
    simp only [ContinuousLinearMap.comp_assoc] at e
    rw [← hXY, hX, ← ContinuousLinearMap.comp_assoc r' p, hp, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc r' r, hr, ContinuousLinearMap.id_comp] at e
    exact e.symm
  have hder : Tendsto (deriv (moebius a)) (𝓝[≠] z) (𝓝 (deriv (moebius a) z)) :=
    (((differentiableOn_halfPlane_moebius a).analyticOnNhd isOpen_upperHalfPlaneSet).deriv z
      hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hder.mul ((tendsto_trace_diag (hN _ (moebius_mem a hz)) hX).comp
    (tendsto_moebius_nhdsNE a hz))) ((tendsto_trace_diag (hN z hz) hY).congr' ?_)
  filter_upwards [ha] with w hw
  rw [Function.comp_apply, ← smul_eq_mul, ← map_smul, ← ContinuousLinearMap.smul_comp, hw, hXY,
    traceCLM_comp_conj hr]

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {R R' : Γ →* (V ≃ₗᵢ[ℂ] V)} {p : V →L[ℂ] V}
  {K K' : ℂ → ℂ → V →L[ℂ] V} {z w : ℂ}

namespace IsCauchyKernel

/-- **The kernel is unique.** -/
theorem eq_of_offOrbit [FiniteDimensional ℂ V] (hK : IsCauchyKernel ι R p K)
    (hK' : IsCauchyKernel ι R p K') (h : IsProperCocompact ι)
    (hp : ∀ v, (∀ γ, R γ v = v) → p v = 0) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hO : OffOrbit ι z w) : K z w = K' z w := by
  ext Y
  let L : (V →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V Y
  have hs : ∀ {K}, IsCauchyKernel ι R p K → ∀ {y}, y ∈ upperHalfPlaneSet → OffOrbit ι y w →
      ContDiffAt ℝ ∞ (fun y => K y w Y) y := fun {K} hK {y} hy hO =>
    (L.restrictScalars ℝ).contDiff.contDiffAt.comp y (hK.contDiffAt_left hy hw hO)
  have hpu : p (K z w Y - K' z w Y) = K z w Y - K' z w Y := by
    rw [map_sub, ← ContinuousLinearMap.comp_apply, hK.comp_left z hz w hw,
      ← ContinuousLinearMap.comp_apply, hK'.comp_left z hz w hw]
  rw [← sub_eq_zero, ← hpu]
  refine hp _ fun δ => apply_eq_of_removable (u := fun y => K y w Y - K' y w Y)
    (s := fun y => (K y w - (Real.pi * (y - w) : ℂ)⁻¹ • p) Y -
      (K' y w - (Real.pi * (y - w) : ℂ)⁻¹ • p) Y) h hw (fun γ y hy _ => ?_)
    (fun y hy hO => (hs hK hy hO).sub (hs hK' hy hO)) (fun y hy hO => ?_) ?_
    (Eventually.of_forall fun y => ?_) δ hz hO
  · rw [hK.moebius_left γ y hy w hw, hK'.moebius_left γ y hy w hw, map_sub]
    rfl
  · have e : ∀ {K}, IsCauchyKernel ι R p K → dz (dzbar fun y => K y w Y) y = 0 := fun hK =>
      (dz_dzbar_clm L (hK.contDiffAt_left hy hw hO)).trans
        (by rw [hK.harmonic y hy w hw hO, map_zero])
    rw [dz_dzbar_sub (hs hK hy hO) (hs hK' hy hO), e hK, e hK', sub_self]
  · exact ((L.restrictScalars ℝ).contDiff.contDiffAt.comp w (hK.contDiffAt_sub_left hw)).sub
      ((L.restrictScalars ℝ).contDiff.contDiffAt.comp w (hK'.contDiffAt_sub_left hw))
  · simp only [_root_.sub_apply]
    abel

/-- The kernel without its pole is continuous in the second point. -/
theorem continuousAt_sub_right (hK : IsCauchyKernel ι R p K) (hz : z ∈ upperHalfPlaneSet) :
    ContinuousAt (fun w => K z w - (Real.pi * (z - w) : ℂ)⁻¹ • p) z :=
  ((hK.contDiffAt_sub z hz).comp z (f := fun w : ℂ => (z, w)) (by fun_prop)).continuousAt

/-- **The constant term of the kernel is unique.** -/
theorem apply_self_eq [FiniteDimensional ℂ V] (hK : IsCauchyKernel ι R p K)
    (hK' : IsCauchyKernel ι R p K') (h : IsProperCocompact ι)
    (hp : ∀ v, (∀ γ, R γ v = v) → p v = 0) (hz : z ∈ upperHalfPlaneSet) : K z z = K' z z := by
  have hl := fun {K} (hK : IsCauchyKernel ι R p K) =>
    (hK.continuousAt_sub_right hz).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  have key := tendsto_nhds_unique_of_eventuallyEq (hl hK) (hl hK') <| by
    filter_upwards [eventually_offOrbit h hz hz,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw hwH
    rw [hK.eq_of_offOrbit hK' h hp hz hwH hw]
  simpa using key

/-- **The kernel of an equivalent representation.** -/
theorem map (hK : IsCauchyKernel ι R p K) (T : V ≃ₗᵢ[ℂ] V) (hT : ∀ γ v, T (R γ v) = R' γ (T v))
    (hTp : ∀ v, T (p v) = p (T v)) :
    IsCauchyKernel ι R' p fun z w => (T : V →L[ℂ] V) ∘L K z w ∘L (T.symm : V →L[ℂ] V) := by
  let L : (V →L[ℂ] V) →L[ℂ] V →L[ℂ] V := (ContinuousLinearMap.compL ℂ V V V (T : V →L[ℂ] V)) ∘L
    (ContinuousLinearMap.compL ℂ V V V).flip (T.symm : V →L[ℂ] V)
  have hL : ∀ f, (T : V →L[ℂ] V) ∘L f ∘L (T.symm : V →L[ℂ] V) = L f := fun f => rfl
  have hTp' : ∀ v, T.symm (p v) = p (T.symm v) := fun v =>
    T.injective (by rw [hTp, T.apply_symm_apply, T.apply_symm_apply])
  have hLp : L p = p := by
    ext v
    change T (p (T.symm v)) = p v
    rw [hTp, T.apply_symm_apply]
  refine ⟨fun z hz w hw => ?_, fun z hz w hw => ?_, fun γ z hz w hw => ?_, fun z hz w hw hO => ?_,
    fun z hz => ?_, fun z hz w hw hO => ?_⟩
  · ext v
    change p (T (K z w (T.symm v))) = T (K z w (T.symm v))
    rw [← hTp, ← ContinuousLinearMap.comp_apply p, hK.comp_left z hz w hw]
  · ext v
    change T (K z w (T.symm (p v))) = T (K z w (T.symm v))
    rw [hTp', ← ContinuousLinearMap.comp_apply (K z w), hK.comp_right z hz w hw]
  · ext v
    change T (K (moebius (ι γ) z) w (T.symm v)) = R' γ (T (K z w (T.symm v)))
    rw [hK.moebius_left γ z hz w hw, ← hT]
    rfl
  · exact (L.restrictScalars ℝ).contDiff.contDiffAt.comp (z, w) (hK.contDiffAt z hz w hw hO)
  · refine ((L.restrictScalars ℝ).contDiff.contDiffAt.comp (z, z)
      (hK.contDiffAt_sub z hz)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    change L (K x.1 x.2) - _ = L (K x.1 x.2 - (Real.pi * (x.1 - x.2) : ℂ)⁻¹ • p)
    rw [map_sub, map_smul, hLp]
  · exact (dz_dzbar_clm L (hK.contDiffAt_left hz hw hO)).trans
      (by rw [hK.harmonic z hz w hw hO, map_zero])

end IsCauchyKernel

end FurtherTheory.Faithful
