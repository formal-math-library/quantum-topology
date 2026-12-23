/-
Existence of the framed Lagrangians of a Heegaard splitting.
-/
import Canon.FurtherTheory.LagrangianFloer.FramedLagrangians
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedGenerators
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedPair

/-!
# Existence of the framed Lagrangians

Framed Lagrangians exist for every base point on the surface of a Heegaard splitting and all
standard generators of its group.

## Main definitions

* `FurtherTheory.LagrangianFloer.FramedLagrangians.ofGenerators`: framed Lagrangians with a given
  base point and given standard generators.
-/

open Set

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}

/-- Framed Lagrangians with a given base point and given standard generators. -/
def FramedLagrangians.ofGenerators (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (z : ↥(U₀ ∩ U₁))
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) z) : FramedLagrangians h :=
  have H := (exists_ball_sumGenerators h z φ).choose_spec.choose_spec.choose_spec
  have H' := exists_lagrangianPair h H.1 H.2.1 H.2.2.1
  { toLagrangianPair := H'.choose
    ball := (exists_ball_sumGenerators h z φ).choose
    isOpenEmbedding_ball := H.1
    ball_mem_iff := H.2.1
    basePoint := ⟨z, z.2, (exists_ball_sumGenerators h z φ).choose_spec.choose⟩
    generators := φ
    sumGenerators := (exists_ball_sumGenerators h z φ).choose_spec.choose_spec.choose
    sumGenerators_castSucc := H.2.2.1
    sumGenerators_relator := H.2.2.2
    classOf := H'.choose_spec.choose
    isTwistedCharacterVariety := H'.choose_spec.choose_spec.1
    mem_fst_iff := H'.choose_spec.choose_spec.2.1
    mem_snd_iff := H'.choose_spec.choose_spec.2.2 }

end FurtherTheory.LagrangianFloer

end
