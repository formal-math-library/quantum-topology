/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.KTheory.LoopMonodromy
import Mathlib.Topology.Order.ProjIcc

/-!
# The monodromy of a pull-back of a twisting

The pull-back of a twisting along an equivariant map over a homomorphism of the groups has along a
loop the monodromy of the twisting along the image of the loop.

## Main results

* `KTheory.CompactOperatorBundle.HasLoopMonodromy.along_pullback`: the monodromy of a pull-back.
-/

noncomputable section

open Set

namespace KTheory.CompactOperatorBundle

variable {G' G X Y H P ι : Type*} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G' Y]
  [ContinuousSMul G' Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [Fintype ι]
  {τ : CompactOperatorBundle G X H P} {φ : G' →ₜ* G} (f : EquivariantMap G' Y (Along φ X))

/-- **The monodromy of a pull-back** of a twisting along a homomorphism of the groups and an
equivariant map over it. -/
theorem HasLoopMonodromy.along_pullback {a : (ι → ℝ) → G'} {γ : ℝ → Y} {ℓ : ι → ℝ}
    (hγ : Continuous γ) (h1 : γ 1 = γ 0) (hfix : ∀ y s, a y • γ s = γ s)
    (h : τ.HasLoopMonodromy (fun y => φ (a y)) (fun s => (f.1 (γ s)).out) ℓ) :
    ((τ.along φ).pullback f).HasLoopMonodromy a γ ℓ := by
  obtain ⟨-, ⟨S⟩, hS⟩ := h
  let c (s : ℝ) : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one s
  have hc : Continuous fun s => (c s : ℝ) := continuous_subtype_val.comp continuous_projIcc
  have hcs s (hs : s ∈ Icc (0 : ℝ) 1) : (c s : ℝ) = s :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
  refine ⟨h1, ⟨{
    frame := fun s => ⟨(γ (c s), Along.mk φ (S.frame (c s))), (S.proj_frame _ (c s).2).symm⟩
    continuous_frame := (Continuous.subtype_mk ((hγ.comp hc).prodMk
      (S.continuous_frame.comp_continuous hc fun s => (c s).2)) _).continuousOn
    proj_frame := fun s hs => congrArg γ (hcs s hs)
    rep := S.rep
    continuous_rep := S.continuous_rep
    rep_add := S.rep_add
    rep_int := S.rep_int
    smul_frame := fun s hs y => Subtype.ext (Prod.ext (hfix y _)
      ((S.smul_frame _ (c s).2 y).trans
        (congrArg (fun r => τ.act (S.frame (c s)) (S.rep r y)) (hcs s hs)))) }⟩, fun S' w hw => ?_⟩
  exact hS {
    frame := fun s => (S'.frame s).1.2.out
    continuous_frame := Continuous.comp_continuousOn
      (g := fun q : (τ.along φ).PullbackFrames f => q.1.2.out)
      (continuous_snd.comp continuous_subtype_val) S'.continuous_frame
    proj_frame := fun s hs => (S'.frame s).2.symm.trans
      (congrArg (fun x => (f.1 x).out) (S'.proj_frame s hs))
    rep := S'.rep
    continuous_rep := S'.continuous_rep
    rep_add := S'.rep_add
    rep_int := S'.rep_int
    smul_frame := fun s hs y => congrArg (fun p => p.1.2.out) (S'.smul_frame s hs y) } w
      (congrArg (fun p => p.1.2.out) hw)

end KTheory.CompactOperatorBundle
