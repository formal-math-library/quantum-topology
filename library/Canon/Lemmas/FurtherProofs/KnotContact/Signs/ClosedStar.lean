/-
Problems on the closed disc glued from a problem with one end and an operator turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedSign
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star

/-!
# Closed stars

A problem with one end and an operator with the opposite end are glued to a problem on the closed
disc: the problem sits near the origin, and the operator is turned to infinity.  The closed sign of
what arises is the product of the sign of the problem and a number that does not depend on it.

## Main definitions

* `KnotContact.EndOperator.IsOpposite C C' R`: the end of `C'` is that of `C` turned about.
* `KnotContact.EndProblem.IsClosedStar`: the data of the glued problem.
* `KnotContact.EndProblem.closedWith`, `KnotContact.EndProblem.closedStar`: the glued problem.
* `KnotContact.EndOperator.IsNearNeck C' r R η φ`: the image of translation at the neck, up to `η`.
* `KnotContact.EndOperator.HasGluedSign C C' r R κ`: the number `κ`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- Outside the radius `R` both operators are invariant under scaling, and the end of `C'` is that
of `C` in the coordinate `-1 / z`. -/
structure EndOperator.IsOpposite (C C' : EndOperator) (R : ℝ) : Prop where
  isStatic : C.IsStatic R
  isStatic_turned : C'.IsStatic R
  frame_right : C'.frame (-R) = C.frame R
  frame_left : C'.frame R = C.frame (-R)
  potential : ∀ z ∈ upperHalf, ‖z‖ = 1 →
    C.potential (R * z) = invertForm (fun w => C'.potential (R * w)) z

namespace EndProblem

variable (Z : EndProblem) (C' : EndOperator)

/-- The boundary condition `F` and the term `B` are those of `Z`, in the coordinate `z / lam`, up to
the factor `exp Λ` beyond the radius `ρ`.  Up to this factor before it they are within `η` of those
of `C'`, in the coordinate `-1 / z`, and beyond the radius one they are these. -/
structure IsClosedStar (lam ρ Λ η : ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
    (B : ℂ → Vec →L[ℝ] Vec) : Prop where
  lam_pos : 0 < lam
  inner : Real.exp Λ * lam ≤ ρ
  outer : Real.exp Λ * ρ ≤ 1
  contDiff_frame : ContDiff ℝ ∞ F
  contDiffOn_potential : ContDiffOn ℝ ∞ B upperHalf
  frame_eq : ∀ s : ℝ, |s| ≤ Real.exp Λ * ρ → F s = Z.frame (s / lam)
  potential_eq : ∀ z ∈ upperHalf, ‖z‖ ≤ Real.exp Λ * ρ → B z = lam⁻¹ • Z.potential (z / lam)
  isClose : IsClose {0} {z | Real.exp (-Λ) * ρ < ‖z‖} η (fun s => C'.frame (-1 / s)) F
    (invertForm C'.potential) B
  frame_far : ∀ s : ℝ, 1 ≤ |s| → F s = C'.frame (-1 / s)
  potential_far : ∀ z ∈ upperHalf, 1 ≤ ‖z‖ → B z = invertForm C'.potential z

/-- The problem on the closed disc with the boundary condition `F`, the term `B` and the added
unknowns of `Z`, followed by one with the image `φ`.  It has the equations of `Z`, followed by those
of `C'`. -/
def closedWith (φ : ℂ → Vec) (lam : ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec) :
    EndProblem where
  frame := F
  potential := B
  unknowns := Z.unknowns + 1
  image := Fin.append (fun j z => lam⁻¹ • Z.image j (z / lam)) fun _ => φ
  equations := Z.equations + C'.index
  form := Fin.append (fun j ξ => Z.form j fun z => ξ (lam * z)) fun j ξ =>
    C'.forms j fun z => ξ (invert z)

/-- The last unknown is translation by `r` at the neck, cut off on the side of `C'` at the radius
`R`. -/
def closedStar (r : Vec) (R lam : ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec) :
    EndProblem :=
  Z.closedWith C' (invertForm (C'.operator (neckVariation r R))) lam F B

end EndProblem

/-- Up to `η` the map `φ` is the image of translation by `r` at the neck, cut off on the side of
`C'` at the radius `R`, and it is zero where this image vanishes. -/
def EndOperator.IsNearNeck (C' : EndOperator) (r : Vec) (R η : ℝ) (φ : ℂ → Vec) : Prop :=
  let N := invertForm (C'.operator (neckVariation r R))
  ∀ z, ‖φ z - N z‖ ≤ η ∧ (N =ᶠ[nhds z] 0 → φ z = 0)

theorem EndOperator.isNearNeck_self (C' : EndOperator) (r : Vec) (R : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    C'.IsNearNeck r R η (invertForm (C'.operator (neckVariation r R))) :=
  fun _ => ⟨by rwa [sub_self, norm_zero], fun h => h.self_of_nhds⟩

theorem EndOperator.IsNearNeck.mono {C' : EndOperator} {r : Vec} {R η η' : ℝ} {φ : ℂ → Vec}
    (h : C'.IsNearNeck r R η φ) (hη : η ≤ η') : C'.IsNearNeck r R η' φ :=
  fun z => ⟨(h z).1.trans hη, (h z).2⟩

/-- The closed problems glued from problems over `C` and the operator `C'`, with an added unknown
near the neck variation that is cut off at the radius `R`, have `κ` times the sign of the problem,
if it has an even number of added unknowns. -/
def EndOperator.HasGluedSign (C C' : EndOperator) (r : Vec) (R : ℝ) (κ : ℤˣ) : Prop :=
  ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ Λ η : ℝ, 0 < η ∧
    ∀ (φ : ℂ → Vec) (Z : EndProblem) (σ : ℤˣ) (lam ρ : ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
      (B : ℂ → Vec →L[ℝ] Vec), φ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) → C'.IsNearNeck r R η φ →
      Z.IsComparable C r → Even Z.unknowns → Z.HasSign C r σ →
      (∀ j, Z.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) → Z.IsPiece N A M δ →
      IsClose {-Complex.I} {z | Real.exp (-Λ) * ρ ≤ lam * ‖z‖} η C.frame Z.frame C.potential
        Z.potential →
      Z.IsClosedStar C' lam ρ Λ η F B → (Z.closedWith C' φ lam F B).HasClosedSign (κ * σ)

end KnotContact

end
