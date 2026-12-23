/-
Gauge transformations of the switched operators that orient a critical point.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PointPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedPoints

/-!
# Switched operators and gauge transformations

The operators that orient a critical point are complex linear early and linearised equations late.
Gauge transformations of the point carry them along.

## Main result

* `FurtherProofs.MonopoleKnot.AreSwitchedTerms.carriesTerm`
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff Quaternion unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} (hu0 : ∀ x, u x ≠ 0) {g : Y → ℂ}
  (hg : g ∈ gaugeGroup Y) {γ γ' : EReal → BlownUp Y} {a a' : EReal}
  {K K' N N' : EReal → End ℝ (FrameFields he SpinorPair)}

omit [T2Space Y] in
/-- Gauge transformations carry the linearised equation to that of the transform. -/
private theorem turnFields_zero (h : HaveOperators q γ hn 0 K) (h' : HaveOperators q γ' hn 0 K')
    {b b' : I → Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hb : IsPointPath hn q (γ a) b) (hb' : IsPointPath hn q (γ' a') b')
    (hc : CarriesTerm (-freeOperator hn) (turnFields hn hu0 hg) (b 1) (b' 1))
    (v : FrameFields he SpinorPair) :
    K' a' (turnFields hn hu0 hg v) - freeOperator hn (turnFields hn hu0 hg v) =
      turnFields hn hu0 hg (K a v - freeOperator hn v) := by
  have h1 := hb.apply_one v (K a v) (by simpa [deformedHessian] using h a v)
  have h2 := hb'.apply_one (turnFields hn hu0 hg v) (K' a' (turnFields hn hu0 hg v))
    (by simpa [deformedHessian] using h' a' (turnFields hn hu0 hg v))
  have h3 := hc v
  rw [h1, h2, ← Completion.coe_add, ← Completion.coe_add, completionCongr_coe,
    LinearMap.neg_apply, LinearMap.neg_apply, ← sub_eq_add_neg, ← sub_eq_add_neg] at h3
  exact Completion.coe_injective _ h3

section Complex

variable {J : FrameFields he SpinorPair → FrameFields he SpinorPair}
  (hJ : ∀ (w : Extended Y) (v : FrameFields he SpinorPair), extendedSection w = ⇑v →
    extendedSection (extendedI he u w) = ⇑(J v))

include hJ

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
private theorem complex_apply (v : FrameFields he SpinorPair) (y : Y) :
    J v y = quarterTurn (direction he u y) (v y) := by
  have h := extendedSection.apply_symm_apply (⇑v)
  rw [← hJ _ v h, extendedSection_extendedI, h]

omit [CompactSpace Y] [T2Space Y] in
/-- The complex linear operator of a point. -/
private theorem deformed_one (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N)
    (v : FrameFields he SpinorPair) : N a v - freeOperator hn v =
      (1 / 2 : ℝ) • (K a v - freeOperator hn v) -
        (1 / 2 : ℝ) • J (K a (J v) - freeOperator hn (J v)) + J v := by
  have h (w) : deformedHessian he u q 0 (γ a) w = extendedHessian he u q (γ a) w := by
    simp [deformedHessian]
  have h2 := extendedSection.apply_symm_apply (⇑v)
  have h3 := extendedSection.symm_apply_eq.2 (hJ _ v h2).symm
  have h4 := h₀ a (J v)
  rw [h, h3] at h4
  refine FrameFields.ext' ?_
  rw [← h₁, deformedHessian, map_add, map_sub, map_smul, map_smul, map_smul, hJ _ _ h4, ← h, h₀,
    hJ _ _ h2]
  norm_num

omit [T2Space Y] in
/-- Gauge transformations carry the complex linear operators along. -/
private theorem turnFields_one (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N)
    (h₀' : HaveOperators q γ' hn 0 K') (h₁' : HaveOperators q γ' hn 1 N')
    (h : ∀ v, K' a' (turnFields hn hu0 hg v) - freeOperator hn (turnFields hn hu0 hg v) =
      turnFields hn hu0 hg (K a v - freeOperator hn v)) (v : FrameFields he SpinorPair) :
    N' a' (turnFields hn hu0 hg v) - freeOperator hn (turnFields hn hu0 hg v) =
      turnFields hn hu0 hg (N a v - freeOperator hn v) := by
  have h1 (v : FrameFields he SpinorPair) :
      J (turnFields hn hu0 hg v) = turnFields hn hu0 hg (J v) := by
    refine FrameFields.ext' (funext fun y => ?_)
    have h2 := SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
    have h3 (ψ : ℍ[ℝ]) : -(SeibergWitten.spinorSMul (direction he u y) (g y) ψ *
        SeibergWitten.imQ (direction he u y)) =
          SeibergWitten.spinorSMul (direction he u y) (g y)
            (-(ψ * SeibergWitten.imQ (direction he u y))) := by
      rw [← SeibergWitten.spinorSMul_I, ← SeibergWitten.spinorSMul_I,
        SeibergWitten.spinorSMul_spinorSMul h2, SeibergWitten.spinorSMul_spinorSMul h2, mul_comm]
    rw [complex_apply hJ, turnFields_apply, turnFields_apply, complex_apply hJ]
    exact WithLp.ofLp_injective 2 (Prod.ext rfl (h3 _))
  rw [deformed_one hJ h₀ h₁, deformed_one hJ h₀' h₁', h1, h, h, h1]
  simp only [map_add, map_sub (turnFields hn hu0 hg), map_smul]

end Complex

/-- The complex structure acts on sections. -/
private theorem exists_extendedI (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hT : SolvableOperator (freeOperator (he := he) hn)) :
    ∃ J : End ℝ (FrameFields he SpinorPair), ∀ (w : Extended Y) (v : FrameFields he SpinorPair),
      extendedSection w = ⇑v → extendedSection (extendedI he u w) = ⇑(J v) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨J, -, -, -, h⟩ := exists_extendedI_eq hu hu0 hn hT
  exact ⟨J, h⟩

/-- **Gauge transformations carry the switched operators along**, if they carry the operators of the
points along. -/
theorem AreSwitchedTerms.carriesTerm {hT : SolvableOperator (freeOperator (he := he) hn)}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    {k k' : EReal → EReal → End ℝ (FrameFields he SpinorPair)}
    {B B' : C(EReal × EReal, Completion (FrameFields he SpinorPair) →L[ℝ]
      Completion (FrameFields he SpinorPair))}
    (h : AreSwitchedTerms hT q γ K N k B) (h' : AreSwitchedTerms hT q γ' K' N' k' B')
    {b b' : I → Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hb : IsPointPath hn q (γ a) b) (hb' : IsPointPath hn q (γ' a') b')
    (hc : CarriesTerm (-freeOperator hn) (turnFields hn hu0 hg) (b 1) (b' 1)) (t : EReal) :
    CarriesTerm (-freeOperator hn) (turnFields hn hu0 hg) (B (t, a)) (B' (t, a')) := by
  intro v
  obtain ⟨J, hJ⟩ := exists_extendedI hu hu0 hT
  have h1 := turnFields_zero hu0 hg h.haveOperators_zero h'.haveOperators_zero hb hb' hc
  have h2 := turnFields_one hu0 hg hJ h.haveOperators_zero h.haveOperators_one h'.haveOperators_zero
    h'.haveOperators_one h1 v
  rw [h.isSquareTerm.apply_coe, h'.isSquareTerm.apply_coe, ← Completion.coe_add,
    ← Completion.coe_add, completionCongr_coe]
  have h3 (K N T : FrameFields he SpinorPair) (s : ℝ) : K + s • (N - K) + -T =
      (1 - s) • (K - T) + s • (N - T) := by module
  refine congrArg _ ((h3 _ _ _ _).trans (Eq.trans ?_ (congrArg _ (h3 _ _ _ _)).symm))
  rw [map_add, map_smul, map_smul, ← h1, ← h2]

end FurtherProofs.MonopoleKnot
