/-
Complex structures on pieces which are carried by maps.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Carried complex structures

A complex structure on a piece is given by a function to the imaginary quaternions of norm one.  The
maps between pieces carry such functions to each other.

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsField s`: the function `s` gives a complex structure.

## Main results

* `FurtherProofs.PropertyP.Piece.CarriesField.isField`
* `FurtherProofs.PropertyP.Piece.isField_of_carriesField`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q}

/-- Left multiplication by `s` in the frame is a complex structure which the group preserves. -/
structure IsField (s : X → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ s
  mul_self (x : X) : s x * s x = -1
  smul (g : G) (x : X) : s (g • x) = s x

private theorem contMDiff_conj {u v : X → ℍ[ℝ]} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (hv : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (u x) * v x * u x :=
  contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
    ((conjugation.contDiff.comp_contMDiff hu).prodMk_space hv)).prodMk_space hu)

/-- **A complex structure comes from the larger piece.** -/
theorem CarriesField.isField {f : X → Y} {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]} (h : CarriesField f s s')
    (hf : IsPart f) (hs : IsField s') : IsField s := by
  obtain ⟨T, -, hT⟩ := h
  have h1 : ∀ x, s x = star (star (T.left x)) * s' (f x) * star (T.left x) := fun x => by
    have h1 := self_mul_star_of_norm_eq_one (T.norm_left x)
    rw [hT, star_star, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
  refine ⟨?_, fun x => ?_, fun g x => ?_⟩
  · rw [funext h1]
    exact contMDiff_conj (conjugation.contDiff.comp_contMDiff T.contMDiff_left)
      (hs.contMDiff.comp hf.contMDiff)
  · rw [h1]
    exact conj_mul_self (by rw [norm_star, T.norm_left]) (hs.mul_self _)
  · rw [h1, h1 x, T.left_smul, hf.map_smul, hs.smul]

/-- **A complex structure is given by its restrictions** to parts which cover the piece. -/
theorem isField_of_carriesField {w : Y → ℍ[ℝ]} (h : ∀ y, ∃ (X : Piece G q) (f : X → Y)
    (s : X → ℍ[ℝ]), IsPart f ∧ CarriesField f s w ∧ IsField s ∧ y ∈ range f) : IsField w := by
  refine ⟨fun y => ?_, fun y => ?_, fun g y => ?_⟩ <;>
    obtain ⟨X, f, s, hf, ⟨T, -, hT⟩, hs, x, rfl⟩ := h y
  · refine (hf.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_
    rw [show w ∘ f = _ from funext hT]
    exact contMDiff_conj T.contMDiff_left hs.contMDiff x
  · rw [hT]
    exact conj_mul_self (T.norm_left x) (hs.mul_self _)
  · rw [← hf.map_smul, hT, hT, T.left_smul, hs.smul]

end FurtherProofs.PropertyP.Piece
