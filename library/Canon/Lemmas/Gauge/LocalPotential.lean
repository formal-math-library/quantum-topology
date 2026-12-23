/-
Flat connections by their potentials on the base.
-/
import Canon.Gauge.FlatConnection
import Canon.Lemmas.Gauge.AdjointForms
import Canon.Lemmas.Gauge.MaurerCartanFlat

/-!
# Flat connections and potentials

The potential of a connection in a local section of a principal bundle is the pull-back of the
connection by the section, a one-form on the base.  The connection is flat if and only if the field
strengths of its potentials vanish.

## Main results

* `Gauge.isFlatConnection_iff_forall_section`: **flatness by potentials.**
-/

open Filter MulOpposite Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Gauge

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'}

/-- **A connection is flat if and only if its potentials have no field strength**: in every smooth
local section `s` the curvature `dA + ½[A ∧ A]` of the potential `A`, the pull-back of the
connection by `s`, is zero. -/
theorem isFlatConnection_iff_forall_section (Θ : P.connections I I' hP) :
    IsFlatConnection Θ ↔ ∀ (U : Set M) (s : M → P.E), IsOpen U → ContMDiffOn IM I' ∞ s U →
      (∀ x ∈ U, P.proj (s x) = x) → ∀ x ∈ U, ∀ v w : TangentSpace IM x,
        LieGroup.curvatureForm I IM (fun y => Θ.1 (s y) ∘L mfderiv IM I' s y) x v w = 0 := by
  have hd (p : P.E) := LieGroup.differentiableWithinAt_formInChart Θ.2.contMDiff p
  have key {U : Set M} {s : M → P.E} (hU : IsOpen U) (hs : ContMDiffOn IM I' ∞ s U) {x : M}
      (hx : x ∈ U) (v w : TangentSpace IM x) :
      LieGroup.curvatureForm I IM (fun y => Θ.1 (s y) ∘L mfderiv IM I' s y) x v w =
        LieGroup.curvatureForm I I' Θ.1 (s x) (mfderiv IM I' s x v) (mfderiv IM I' s x w) :=
    LieGroup.curvatureForm_comp_mfderiv_of_eventually
      (eventually_of_mem (hU.mem_nhds hx) fun y hy => hs.contMDiffAt (hU.mem_nhds hy)) (hd _) v w
  refine ⟨fun h U s hU hs _ x hx v w => (key hU hs hx v w).trans (h _ _ _), fun h p v w => ?_⟩
  obtain ⟨U, s, hU, hpU, hs, hsp, hsU⟩ := hP.exists_section p
  obtain ⟨F, hF, -⟩ := PrincipalBundle.existsUnique_baseCurvature Θ.2
  let D : E' →L[ℝ] EM := mfderiv I' IM P.proj p
  let L : EM →L[ℝ] E' := mfderiv IM I' s (P.proj p)
  have hL (a : EM) : D (L a) = a := by
    have h1 := mfderiv_comp_apply_of_eq (g := P.proj) (f := s) (P.proj p)
      (hP.contMDiff_proj.mdifferentiableAt (by simp))
      ((hs.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)) hsp a
    rw [(eventuallyEq_of_mem (hU.mem_nhds hpU) hsU : P.proj ∘ s =ᶠ[𝓝 (P.proj p)] id).mfderiv_eq,
      mfderiv_id] at h1
    exact h1.symm
  have h0 (q : P.E) (hq : q = p) (a b : E') (h : LieGroup.curvatureForm I I' Θ.1 q a b = 0) :
      LieGroup.curvatureForm I I' Θ.1 p a b = 0 := hq ▸ h
  calc LieGroup.curvatureForm I I' Θ.1 p v w
      = (F (P.proj p) ![D v, D w]).1 ⟨p, rfl⟩ := ((hF F).2 rfl p v w).symm
    _ = (F (P.proj p) ![D (L (D v)), D (L (D w))]).1 ⟨p, rfl⟩ := by rw [hL, hL]
    _ = LieGroup.curvatureForm I I' Θ.1 p (L (D v)) (L (D w)) := (hF F).2 rfl p _ _
    _ = 0 := h0 _ hsp _ _ ((key hU hs hpU _ _).symm.trans (h U s hU hs hsU _ hpU _ _))

end Gauge
