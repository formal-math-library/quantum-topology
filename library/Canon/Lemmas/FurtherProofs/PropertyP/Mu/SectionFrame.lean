/-
Transport from a base point and weighted sums of transports in another frame.
-/
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Section

/-!
# Transport from a base point in another frame

The transport along a path does not depend on the frame, only the components of the velocity and of
the connection do.

## Main definition

* `FurtherProofs.PropertyP.PathSystem.inFrame`: the same paths in another frame.

## Main results

* `FurtherProofs.PropertyP.transportSum_inFrame`,
  `FurtherProofs.PropertyP.transportSumDeriv_inFrame`: the sums of transports.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e e' : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {x₀ : M}

/-- The components of a vector in another frame. -/
private theorem sum_vecMul_smul (he' : IsLocalFrameOn I E ∞ e' univ) (v : ι → ℝ) (x : M) :
    ∑ k, (v ᵥ* frameMatrix he' e x) k • e' k x = ∑ i, v i • e i x := by
  simp only [← sum_frameMatrix_smul he' e, Matrix.vecMul, dotProduct, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The velocity of a path in another frame. -/
theorem HasVelocityAt.inFrame {p : ℝ → M} {v : ι → ℝ} {s : ℝ} (h : HasVelocityAt e p v s)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    HasVelocityAt e' p (v ᵥ* frameMatrix he' e (p s)) s := by
  rwa [HasVelocityAt, sum_vecMul_smul he']

/-- The same paths in another frame. -/
def PathSystem.inFrame (γ : PathSystem e G x₀) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) : PathSystem e' G x₀ where
  source := γ.source
  element := γ.element
  point := γ.point
  velocity k z := ((fun i => γ.velocity i z) ᵥ* frameMatrix he' e (γ.point z)) k
  isOpen_source := γ.isOpen_source
  contMDiffOn_point := γ.contMDiffOn_point
  contMDiffOn_velocity k := contMDiffOn_finsetSum fun i _ => (γ.contMDiffOn_velocity i).mul
    ((contMDiff_frameMatrix he' he i k).comp_contMDiffOn γ.contMDiffOn_point)
  hasVelocityAt hx s := (γ.hasVelocityAt hx s).inFrame he'
  point_zero := γ.point_zero
  point_one := γ.point_one

variable {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}

/-- Back in the first frame they are the old paths. -/
theorem PathSystem.inFrame_inFrame (γ : PathSystem e G x₀) :
    (γ.inFrame he he').inFrame he' he = γ := by
  have h : ((γ.inFrame he he').inFrame he' he).velocity = γ.velocity := by
    funext k z
    refine Eq.trans ?_ (he.coeff_sum_smul (mem_univ (γ.point z)) (fun i => γ.velocity i z) k)
    rw [← sum_vecMul_smul he', map_sum]
    simp only [inFrame, Matrix.vecMul, dotProduct, map_smul, smul_eq_mul]
    rfl
  cases γ
  exact (PathSystem.mk.injEq ..).mpr ⟨rfl, rfl, rfl, h⟩

theorem PathSystem.along_inFrame (γ : PathSystem e G x₀) (A : ι → M → ℍ[ℝ]) (x : M) :
    (γ.inFrame he he').along A x = γ.along (fun i y => ∑ k, frameMatrix he' e y i k • A k y) x := by
  funext s
  simp only [along, inFrame, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

variable {ν : Type*} {γ : ν → PathSystem e G x₀} {w : ν → M → ℝ}

theorem IsTransportWeight.inFrame (hw : IsTransportWeight γ w) :
    IsTransportWeight (fun k => (γ k).inFrame he he') w where
  contMDiff := hw.contMDiff
  tsupport_subset := hw.tsupport_subset

variable [Fintype ν] (q : G → ℍ[ℝ]) (A a : ι → M → ℍ[ℝ]) (x : M)

/-- **The sums of transports** in another frame. -/
theorem transportSum_inFrame : transportSum q (fun k => (γ k).inFrame he he') w A x =
    transportSum q γ w (fun i y => ∑ k, frameMatrix he' e y i k • A k y) x := by
  simp only [transportSum, PathSystem.holonomy, PathSystem.along_inFrame]
  rfl

/-- **The first variation** of the sums of transports in another frame. -/
theorem transportSumDeriv_inFrame : transportSumDeriv q (fun k => (γ k).inFrame he he') w A a x =
    transportSumDeriv q γ w (fun i y => ∑ k, frameMatrix he' e y i k • A k y)
      (fun i y => ∑ k, frameMatrix he' e y i k • a k y) x := by
  simp only [transportSumDeriv, PathSystem.holonomyDeriv, PathSystem.along_inFrame]
  rfl

end FurtherProofs.PropertyP
