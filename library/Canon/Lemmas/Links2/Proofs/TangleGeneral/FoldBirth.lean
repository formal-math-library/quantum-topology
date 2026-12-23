import Canon.Published2.BirthDeath.Unfolding
import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldBirths

/-!
# The birth of a pair of folds

In the proofs on the general tangle hypothesis `TangleGeneral.Values.foldBirth` and
`TangleGeneral.Values.foldMirroredBirth` are maps out of a shape of boxes into the plane of the
values. Each is read off from one function of the plane over a grid of boxes. The function is a
square plus a cubic curve with two turns. It is a member of the standard family through a
birth–death singularity, `Published2.BirthDeath.unfolding`, in other affine coordinates and up to a
constant. The parameter of the member is negative, so the two critical points are born.

## Main results

* `Published2.Links.FoldBirth.exists_fold_eq_unfolding`: the function at each stage of the
  cancellation is the member of the standard family with a parameter affine in the stage.
* `Published2.Links.FoldBirth.exists_foldBirth_eq`, `exists_foldMirroredBirth_eq`: the two maps are
  read off from the standard family.
-/

namespace Published2.Links.FoldBirth

open CobordismGeneral.Values TangleGeneral TangleGeneral.Values Published2.BirthDeath
open CobordismLow.Local (pairRegion)

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} {σ : ℝ}

/-- The standard family in two variables, with a minimum and a saddle. -/
private theorem unfolding_one_zero (s u v : ℝ) :
    unfolding 1 0 s !₂[u, v] = u ^ 3 + s * u + v ^ 2 := by
  simp [unfolding]

/-- The square of a tilted coordinate plus the curve of the pair of folds is, at each stage `r` of
the cancellation, the member of the standard family with the parameter `(r - 1 / 24) / 2`, in affine
coordinates that do not depend on the stage and up to a constant. -/
theorem exists_fold_eq_unfolding (hσ : σ = 1 ∨ σ = -1) (a : ℝ) :
    ∃ T : (Fin 2 → ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ (r : ℝ) (z : Fin 2 → ℝ),
      (z 0 + a * z 1) ^ 2 + pairCurve σ r (z 1) =
        unfolding 1 0 ((r - 1 / 24) / 2) (T z) - (r / 24 + 1 / 864) := by
  have h2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h (x : ℝ) : σ * (2 * σ * x) / 2 = x := by linear_combination x * h2
  have h' (x : ℝ) : 2 * σ * (σ * x / 2) = x := by linear_combination x * h2
  let L : (Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun z := !₂[-(2 * σ * z 1), z 0 + a * z 1]
      invFun w := ![w 1 + a * (σ * w 0 / 2), -(σ * w 0 / 2)]
      map_add' z w := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c z := by ext i; fin_cases i <;> simp <;> ring
      left_inv z := by ext i; fin_cases i <;> simp [neg_div, h]
      right_inv w := by ext i; fin_cases i <;> simp [h'] }
  refine ⟨L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ !₂[-(1 / 12), 0]), fun r z => ?_⟩
  have e : L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ !₂[-(1 / 12), 0]) z =
      !₂[-(1 / 12) - 2 * σ * z 1, z 0 + a * z 1] := by
    ext i; fin_cases i <;> simp [L, sub_eq_add_neg]
  rw [e, unfolding_one_zero, pairCurve]
  linear_combination (z 1 ^ 2 + 8 * z 1 ^ 3 * σ) * h2

/-- The map `foldBirth` is read off from the member of the standard family with the parameter `-1 /
48`, in affine coordinates and up to a constant. -/
theorem exists_foldBirth_eq (hτ : τ.AllowsFolds) :
    ∃ (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (h : IsShapeModel τ (consIndex (.mk 1) 2) pairRegion
        (stripsSolid foldEdge reversedRows foldTimes)
        fun z : (Fin 2 → ℝ) × ℝ => unfolding 1 0 (-1 / 48) (T z.1) - 1 / 864),
      foldBirth hτ = h.memberMap (0 : ℝ) := by
  obtain ⟨T, hT⟩ := exists_fold_eq_unfolding (σ := -1) (Or.inr rfl) ((-1 - 1) / 2)
  have e : pairFold (-1) = fun z : (Fin 2 → ℝ) × ℝ =>
      unfolding 1 0 (-1 / 48) (T z.1) - 1 / 864 := funext fun z => by
    refine (hT 0 z.1).trans ?_
    norm_num
  exact ⟨T, e ▸ isShapeModel_foldBirth hτ,
    IsShapeModel.memberMap_congr _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) fun z => congrFun e _⟩

/-- The map `foldMirroredBirth` is read off from the member of the standard family with the
parameter `-1 / 48`, in affine coordinates and up to a constant. -/
theorem exists_foldMirroredBirth_eq (hτ : τ.AllowsFolds) :
    ∃ (T : (Fin 2 → ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (h : IsShapeModel τ (consIndex (.mk 1) 2) mirrorRegion
        (stripsSolid foldEdge foldRows foldTimes)
        fun z : (Fin 2 → ℝ) × ℝ => unfolding 1 0 (-1 / 48) (T z.1) - 1 / 864),
      foldMirroredBirth hτ = h.memberMap (0 : ℝ) := by
  obtain ⟨T, hT⟩ := exists_fold_eq_unfolding (σ := 1) (Or.inl rfl) ((1 - 1) / 2)
  have e : pairFold 1 = fun z : (Fin 2 → ℝ) × ℝ =>
      unfolding 1 0 (-1 / 48) (T z.1) - 1 / 864 := funext fun z => by
    refine (hT 0 z.1).trans ?_
    norm_num
  exact ⟨T, e ▸ isShapeModel_foldMirroredBirth hτ,
    IsShapeModel.memberMap_congr _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) fun z => congrFun e _⟩

end Published2.Links.FoldBirth
