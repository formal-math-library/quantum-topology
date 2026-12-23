/-
The effective action of a glued manifold before reduction.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.JoiningTerm
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Pushforward

/-!
# The glued effective action

The Gaussian integral along the seam of `exp (i S₁ / ħ)` and `exp (i S₂ / ħ)` is `exp (i S / ħ)`,
where `S` is the sum of the two actions and of a joining term: the first piece makes a field on the
seam, and the second piece acts on it.

## Main definitions and results

* `FurtherNotions.GluedState.seamPartner`: the field which a piece makes on the seam.
* `FurtherNotions.GluedState.gluedAction`: the glued effective action.
* `FurtherNotions.GluedState.isSeamPairing_exp_iff`: the pairing of the two exponentials.
* `FurtherNotions.GluedState.gluedAction_residual`: the term `σ ∫_Σ b₂ a₁`.
-/

open scoped Manifold ContDiff
open Module Set
open BVBFV BVBFV.BoundaryGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)

/-- The field `J` of degree `n - q` that the entry `x` of the first piece makes on the seam: the
action of the first piece on `x` and a `𝔹`-field `β` of degree `q` on the seam is `∫_Σ β ∧ J`. -/
def seamPartner (q : Fin (n + 1)) (x : (stateFields P₁).Point) :
    formsOn P₂ (range G.seam₂) (n - (q : ℕ)) :=
  (G.exists_seamPartner G₁ q x).choose

/-- The defining property of the field on the seam. -/
theorem effectiveAction_eq_seamIntegral (q : Fin (n + 1)) (x : (stateFields P₁).Point)
    (β : formsOn P₁ (range G.seam₁) (q : ℕ)) :
    effectiveAction G₁ [seamFieldB G β, x] = seamIntegral G β (seamPartner G G₁ q x) :=
  (G.exists_seamPartner G₁ q x).choose_spec β

/-- Only one field has this property. -/
theorem eq_seamPartner {q : Fin (n + 1)} {x : (stateFields P₁).Point}
    {J : formsOn P₂ (range G.seam₂) (n - (q : ℕ))} (h : ∀ β : formsOn P₁ (range G.seam₁) (q : ℕ),
      effectiveAction G₁ [seamFieldB G β, x] = seamIntegral G β J) : J = seamPartner G G₁ q x :=
  sub_eq_zero.1 (G.eq_zero_of_forall_seamIntegral_eq_zero
    (Nat.add_sub_of_le (Nat.lt_succ_iff.1 q.2)) _ fun β => by
      rw [← G.seamPairing_apply, map_sub, G.seamPairing_apply, G.seamPairing_apply, ← h β,
        effectiveAction_eq_seamIntegral, sub_self])

/-- The joining term: the second piece acts on the fields that the first makes on the seam. -/
def joiningAction (x : (stateFields P₁).Point) (y : (stateFields P₂).Point) : ℝ :=
  ∑ q : Fin (n + 1), (-1) ^ (n + n * (q : ℕ)) *
    effectiveAction G₂ [seamFieldA G (seamPartner G G₁ q x), y]

/-- The glued effective action: the actions of the pieces on the restrictions of the fields, and the
joining term, symmetrised. -/
def gluedAction : List (gluedFields G).Point → ℝ
  | [x, y] => effectiveAction G₁ [G.leftRestriction x, G.leftRestriction y] +
      effectiveAction G₂ [G.rightRestriction x, G.rightRestriction y] +
      joiningAction G G₁ G₂ (G.leftRestriction x) (G.rightRestriction y) +
      koszulSign ℝ ((gluedFields G).degree x.1) ((gluedFields G).degree y.1) *
        joiningAction G G₁ G₂ (G.leftRestriction y) (G.rightRestriction x)
  | _ => 0

variable {G₁ G₂} {ħ : ℝ} (hħ : ħ ≠ 0)

/-- The joining term of the exponents. -/
theorem cross_eq (x : (stateFields P₁).Point) (y : (stateFields P₂).Point) :
    (G.seamData G₁ G₂ ħ hħ).cross x y = Complex.I / ħ * (joiningAction G G₁ G₂ x y : ℂ) := by
  rw [SeamData.cross, joiningAction, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [G.crossCoefficient_eq]
  show _ * (Complex.I / ħ * (effectiveAction G₂ [seamFieldA G (seamPartner G G₁ q x), y] : ℂ)) = _
  push_cast
  ring

/-- The exponent of the glued state. -/
theorem gluedExponent_eq (l : List (gluedFields G).Point) :
    G.gluedExponent G₁ G₂ hħ l = Complex.I / ħ * (gluedAction G G₁ G₂ l : ℂ) := by
  match l with
  | [x, y] =>
    rw [G.gluedExponent_pair, cross_eq, cross_eq, gluedAction]
    have hk : (koszulSign ℂ ((gluedFields G).degree x.1) ((gluedFields G).degree y.1) : ℂ) =
        ((koszulSign ℝ ((gluedFields G).degree x.1) ((gluedFields G).degree y.1) : ℝ) : ℂ) := by
      simp [koszulSign]
    rw [hk]
    push_cast
    ring
  | [] | [_] | _ :: _ :: _ :: _ =>
    rw [(G.isQuadratic_gluedExponent G₁ G₂ hħ).2.2 _ (by simp)]
    simp [gluedAction]

include hħ in
/-- **The Gaussian integral along the seam.** -/
theorem isSeamPairing_exp_iff (c₁ c₂ : ℂ) (f : List (gluedFields G).Point → ℂ) :
    IsSeamPairing G ħ (c₁ • actionExponential G₁ ħ) (c₂ • actionExponential G₂ ħ) f ↔
      f = (c₁ * c₂) • exp fun l => Complex.I / ħ * (gluedAction G G₁ G₂ l : ℂ) := by
  rw [G.isSeamPairing_iff G₁ G₂ hħ]
  exact iff_of_eq (congrArg (f = (c₁ * c₂) • exp ·) (funext (gluedExponent_eq G hħ)))

/-- On residual fields the glued action is the term `σ ∫_Σ b₂ a₁`. -/
theorem gluedAction_residual {g h : ℤ} (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    gluedAction G G₁ G₂ [leftPoint _ v, leftPoint _ w] = seamForm G G₁ G₂ g h v w := by
  have h1 := G.gluedExponent_residual G₁ G₂ one_ne_zero v w
  rw [gluedExponent_eq] at h1
  have hI : Complex.I / ((1 : ℝ) : ℂ) ≠ 0 := by simp
  exact Complex.ofReal_injective (mul_left_cancel₀ hI h1)

/-- The exponential of the effective action is a formal function. -/
theorem actionExponential_mem (ħ : ℝ) :
    actionExponential G₁ ħ ∈ formalFunctionals (stateFields P₁) ℂ :=
  actionExponential_eq G₁ ħ ▸ exp_mem (isQuadratic_complexAction G₁ (Complex.I / ħ)).1

end FurtherNotions.GluedState
