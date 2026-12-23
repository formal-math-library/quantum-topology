/-
The orientations of the paths between two singular connections.
-/
import Canon.InstantonFloer.CobordismSign

/-!
# Orientations of the paths between two connections

The paths of singular connections from `α` to `β` form an affine space, and the linearised
operators of these paths have a determinant line over it.  An orientation of this line is an element
of the two-element set `Λ(α, β)`.  A path from `α` to `β` can be joined to one from `β` to `γ`, so
the product of an element of `Λ(α, β)` and one of `Λ(β, γ)` is an element of `Λ(α, γ)`.

## Main definitions

* `SingularInstanton.AuxData.paths`: the paths from one connection to another.
* `SingularInstanton.AuxData.PathOrientation`: **the two-element set `Λ(α, β)`.**
* `SingularInstanton.AuxData.PathOrientation.IsProduct`: products of orientations.
* `SingularInstanton.AuxData.PathOrientation.IsTranslation`: the orientation of a trajectory by the
  translations of time.
* `SingularInstanton.AuxData.PathOrientation.HasEnds`: the orientation of paths that orientations of
  their two ends give, for an almost complex structure.
-/

open scoped Quaternion ContDiff
open Metric (sphere)

noncomputable section

namespace SingularInstanton.AuxData

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- The paths of singular connections from `α` to `β`: the smooth paths `A` in the configuration
space for which `A(t) - α` is exponentially small for `t ≤ 0` and `A(t) - β` for `t ≥ 0`. -/
def paths (a : AuxData Γ M) (α β : Form) : Set (ℝ → Form) :=
  {A | (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => A p.1 i (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ Γ.complement}) ∧
    (∀ t, A t ∈ configurationSpace Γ.complement a.metric M) ∧
    IsExpSmall Γ.complement a.metric M (Set.Iic 0) (fun t => (0, A t - α)) ∧
    IsExpSmall Γ.complement a.metric M (Set.Ici 0) (fun t => (0, A t - β))}

/-- **The two-element set `Λ(α, β)`**: an orientation of the determinant line of the linearised
operator `D_A` for every path `A` from `α` to `β`, on the Sobolev spaces of all small positive
weights, such that transport along the segment between two paths carries the one orientation to the
other. -/
structure PathOrientation (a : AuxData Γ M) (α β : Form) where
  /-- The orientation of the determinant line of the operator of a path. -/
  orientation : a.paths α β → Set (Border PairPath PairPath)
  orientation_mem (A : a.paths α β) : orientation A ∈
    (cylinderData Γ.complement a.metric).orientations
      (linearizedOperator Γ.complement a.metric a.perturbation A)
  isTransportSign (A B : a.paths α β) : ∀ b ∈ orientation A, ∀ c ∈ orientation B,
    (cylinderData Γ.complement a.metric).IsTransportSign
      (fun _ r => linearizedOperator Γ.complement a.metric a.perturbation ((1 - r) • A.1 + r • B.1))
      (fun _ => b) (fun _ => c) 1

namespace PathOrientation

variable {a : AuxData Γ M} {α β γ : Form}

/-- The orientations `κ₁` of the paths from `α` to `β`, `κ₂` of those from `β` to `γ` and `κ` of
those from `α` to `γ` satisfy `κ₂ κ₁ = σ κ`.  For a path `A` from `α` to `β` at the time `-T` and a
path `B` from `β` to `γ` at the time `T`, transport along the segment from the path that follows `A`
and then `B` to a path `C` carries a framing of `B` followed by one of `A` to one of `C`, with the
sign `σ` times that of the product. -/
def IsProduct (κ₂ : a.PathOrientation β γ) (κ₁ : a.PathOrientation α β) (κ : a.PathOrientation α γ)
    (σ : ℤ) : Prop :=
  ∀ A B C, ∀ b₁ ∈ κ₁.orientation A, ∀ b₂ ∈ κ₂.orientation B, ∀ b ∈ κ.orientation C,
    (cylinderData Γ.complement a.metric).IsTransportSign
      (fun T r => linearizedOperator Γ.complement a.metric a.perturbation fun t =>
        (1 - r) • (A.1 (t + T) + B.1 (t - T) - β) + r • C.1 t)
      (fun T => (b₂.transport (shift T) (shift (-T))).append
        (b₁.transport (shift (-T)) (shift T)))
      (fun _ => b) (b₂.productSign b₁ * σ)

/-- The path `A` of index one is oriented by the translations of time: the kernel of its linearised
operator is the line of `∂A/∂t`, with this direction. -/
def IsTranslation (κ : a.PathOrientation α β) (A : a.paths α β) : Prop :=
  ∃ b ∈ κ.orientation A, b.m = 0 ∧ b.n = 1 ∧
    ∀ i, 0 < b.Q (fun t => (0, fun k x => deriv (fun s => A.1 s k x) t)) i

/-- The orientation `κ` of the paths from `α` to `β` and the framings `p` and `q` of the operators
of `α` and `β` satisfy `κ p = σ q`, for the almost complex structure of the vector field `J`: the
operators of `α` and `β` are complex linear at `-∞`, and so is that of a path `A` after a
deformation.  Transport carries a framing of `A` at the time `T` followed by `p` at the time `-T` to
a complex framing at the time `-T` followed by `q` at the time `T`, with the sign `σ` times that of
the product. -/
def HasEnds (κ : a.PathOrientation α β) (J : TangentField Γ.link) (p q : Border PairPath PairPath)
    (σ : ℤ) : Prop :=
  let S := cylinderData Γ.complement a.metric
  let v := unitField a.metric J.toFun
  let I : PairPath → PairPath := fun u t => complexStructure a.metric v (u t)
  let D := transitionOperator Γ.complement a.metric a.perturbation v
  S.IsFraming (endOperator Γ.complement a.metric a.perturbation v α) p ∧
    S.IsFraming (endOperator Γ.complement a.metric a.perturbation v β) q ∧
    ∀ A : a.paths α β, ∃ c, S.IsComplexFraming (D A fun _ => 1) I I c ∧ ∀ k ∈ κ.orientation A,
      S.IsTransportSign (fun T r => D (fun t => A.1 (t - T + 2 * r * T)) (gluingCutoff T r))
        (fun T => (k.transport (shift T) (shift (-T))).append
          (p.transport (shift (-T)) (shift T)))
        (fun T => (c.transport (shift (-T)) (shift T)).append
          (q.transport (shift T) (shift (-T)))) (k.productSign p * σ)

end PathOrientation

end SingularInstanton.AuxData
