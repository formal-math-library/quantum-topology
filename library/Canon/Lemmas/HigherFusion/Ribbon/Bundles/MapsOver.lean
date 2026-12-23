import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Maps

/-!
# Framed maps depend only on the manifolds over the given parameters

A framed map of the part of a family of manifolds with walls over a set of parameters depends only
on the manifolds over these parameters.

## Main results

* `HigherFusion.FramedFamily.IsFramedMap.congrOver`
-/

open Set
open scoped Matrix

noncomputable section

namespace HigherFusion.FramedFamily.IsFramedMap

variable {Q Q' : ParameterSpace} {W : FramedFamily Q} {W' : FramedFamily Q'}
  {ρ : Q.Point → Q'.Point} {C : Set Q.Point} {f : Q.Points W.dim → Fin W'.dim → ℝ}
  {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- **Framed maps over the parameters in `C`** are also framed maps of every family with the same
manifolds, walls and frames over `C`. -/
theorem congrOver (hf : W.IsFramedMap W' ρ C f F) (hW : W.wall ⊆ W.space)
    {S T : Set (Q.Points W.dim)} {A : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ}
    (hS : ∀ w, w.2 ∈ C → (w ∈ S ↔ w ∈ W.space)) (hT : ∀ w, w.2 ∈ C → (w ∈ T ↔ w ∈ W.wall))
    (hA : ∀ w ∈ S, w.2 ∈ C → A w = W.frame w) :
    IsFramedMap (W := ⟨W.dim, S, T, A⟩) (W' := W') (ρ := ρ) (C := C) f F := by
  have e : {w ∈ S | w.2 ∈ C} = {w ∈ W.space | w.2 ∈ C} :=
    Set.ext fun w => and_congr_left fun hw => hS w hw
  have e₁ : ∀ w : Q.Points W.dim, w.2 ∈ C → {y | (y, w.2) ∈ S} = {y | (y, w.2) ∈ W.space} :=
    fun w hw => Set.ext fun y => hS (y, w.2) hw
  have e₂ : ∀ w : Q.Points W.dim, w.2 ∈ C → {y | (y, w.2) ∈ T} = {y | (y, w.2) ∈ W.wall} :=
    fun w hw => Set.ext fun y => hT (y, w.2) hw
  constructor
  case eq_zero => exact fun w hw => hf.eq_zero w fun h => hw (e.ge h)
  case mapsTo => exact fun w hw hC => hf.mapsTo w ((hS w hC).1 hw) hC
  case contDiffOn => exact e ▸ hf.contDiffOn
  case continuousOn => exact e ▸ hf.continuousOn
  case hasFDerivWithinAt =>
    intro w hw hC
    obtain ⟨L, hL, h⟩ := hf.hasFDerivWithinAt w ((hS w hC).1 hw) hC
    refine ⟨L, (e₁ w hC) ▸ hL, fun v hv => ?_⟩
    dsimp only [tangent] at hv
    rw [e₁ w hC] at hv
    exact (h v hv).trans (congrArg (fun A => F w 0 *ᵥ A *ᵥ v) (hA w hw hC).symm)
  case det_pos => exact fun w hw hC => hf.det_pos w ((hS w hC).1 hw) hC
  case frame_one => exact fun w hw hC => hf.frame_one w ((hS w hC).1 hw) hC
  case singular => exact fun w hw hC => hf.singular w ((hS w hC).1 hw) hC
  case wall =>
    intro w hw hC
    obtain ⟨h₁, h₂⟩ := hf.wall w ((hT w hC).1 hw) hC
    have hw' := (hS w hC).2 (hW ((hT w hC).1 hw))
    refine ⟨h₁, Eq.trans (congrArg _ ?_) h₂⟩
    exact congrArg₂ (fun A V => (A *ᵥ ·) '' V) (hA w hw' hC)
      (congrArg (tangentConeAt ℝ · w.1) (e₂ w hC))
  case proper =>
    intro K hK hKc
    refine (congrArg IsCompact (Set.ext fun w => ?_)).mp (hf.proper K hK hKc)
    exact and_congr_left fun hw => (hS w hw.1).symm

end HigherFusion.FramedFamily.IsFramedMap

end
