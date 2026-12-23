/-
The covering of two functions in the other order.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RelabelledCover

/-!
# The exchange of the two labels

The covering by the square roots of two functions does not depend on their order, if the group acts
through the exchange of its two signs.

## Main definitions

* `FurtherProofs.PropertyP.swapSigns`: the exchange of the two signs.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.swap`: the labels are exchanged on the other side.
* `FurtherProofs.PropertyP.IsLabelling.exists_swap`: the coverings of two functions in both
  orders.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The exchange of the two signs. -/
def swapSigns : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ) :=
  MulEquiv.arrowCongr (Equiv.swap 0 1) (MulEquiv.refl ℤˣ)

theorem swapSigns_trans_self : swapSigns.trans swapSigns = MulEquiv.refl _ := by
  ext g i
  exact congrArg (fun i => (g i : ℤ)) (Equiv.swap_apply_self 0 1 i)

namespace Piece

variable {X Y : Piece (Fin 2 → ℤˣ) pairTwist} {f : X → Y} {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]}

/-- The labels are exchanged on the other side. -/
theorem IsPart.swap (h : IsPart (X := X.relabel swapSigns) (Y := Y) f) :
    IsPart (X := X) (Y := Y.relabel swapSigns) f := by
  have key : ∀ τ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ), τ = MulEquiv.refl _ →
      IsPart (X := X.relabel τ) (Y := Y.relabel swapSigns) f →
        IsPart (X := X) (Y := Y.relabel swapSigns) f := by
    rintro _ rfl h
    exact h
  exact key _ swapSigns_trans_self (h.relabel swapSigns)

theorem CarriesField.swap (h : CarriesField (X := X.relabel swapSigns) (Y := Y) f s s') :
    CarriesField (X := X) (Y := Y.relabel swapSigns) f s s' := by
  have key : ∀ τ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ), τ = MulEquiv.refl _ →
      CarriesField (X := X.relabel τ) (Y := Y.relabel swapSigns) f s s' →
        CarriesField (X := X) (Y := Y.relabel swapSigns) f s s' := by
    rintro _ rfl h
    exact h
  exact key _ swapSigns_trans_self (h.relabel swapSigns)

end Piece

namespace IsLabelling

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A B : Fin 2 → W → ℂ} {U : Opens W} (hA : IsLabelling I A U) (hB : IsLabelling I B U)
  (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)

/-- **The covering of two functions in the other order.** -/
theorem exists_swap (h : ∀ i, B i = A (Equiv.swap 0 1 i)) :
    ∃ m : hA.piece hE he → (hB.piece hE he).relabel swapSigns, Piece.IsEmbedding m ∧
      Surjective m ∧ ∀ x, hB.base hE he (m x) = hA.base hE he x := by
  let s (p : hA.rootData.Cover) : hB.rootData.Cover :=
    ⟨(p.1.1, fun i => p.1.2 (Equiv.swap 0 1 i)), fun i =>
      (p.2 (Equiv.swap 0 1 i)).trans (congrFun (h i) p.1.1).symm⟩
  have hs : Continuous s := RootData.isClosedEmbedding_val.isInducing.continuous_iff.2
    (RootData.continuous_proj.prodMk (continuous_pi fun i => RootData.continuous_root _))
  exact hA.exists_relabel hB hE he swapSigns hs (fun _ => rfl) fun _ _ => rfl

end IsLabelling

end FurtherProofs.PropertyP
