import Canon.Bridge.Proofs.Knot.LongKnot.Isotopy
import Canon.GaussDiagram.Formula.LongKnot

/-!
# Long knots

`Canon.Tie.IsLongKnot R ℓ` says that the curve `ℓ` is an official long knot `Knot.LongKnot`, that it
follows the line outside the parameters of absolute value less than `R`, and that it runs in the
ball of radius `R` at those parameters. Every official long knot has such a radius, and the two
notions of isotopy agree.

## Main results

* `Published2.Links.LongKnot.isLongKnot_iff`
* `Published2.Links.LongKnot.exists_isLongKnot_iff`
* `Published2.Links.LongKnot.isLongIsotopic_iff`
-/

open Set Function
open scoped ContDiff

namespace Published2.Links.LongKnot

open Canon.Tie (IsLongKnot IsLongIsotopic axis)

variable {R : ℝ} {ℓ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The fixed line of the long knots is the same parametrised line in both versions. -/
theorem axis_eq_line : axis = Knot.LongKnot.line := by
  funext s
  ext i
  fin_cases i <;> simp [axis, Knot.LongKnot.line]

/-- A curve is a long knot of radius `R` in the sense of `Canon.Tie.IsLongKnot` exactly when it is
an official long knot that follows the line for `|s| ≥ R` and runs in the open ball of radius `R`
for `|s| < R`. -/
theorem isLongKnot_iff :
    IsLongKnot R ℓ ↔ 0 < R ∧ ∃ K : Knot.LongKnot, ⇑K = ℓ ∧
      (∀ s, R ≤ |s| → K s = Knot.LongKnot.line s) ∧ ∀ s, |s| < R → ‖K s‖ < R := by
  rw [← axis_eq_line]
  constructor
  · intro h
    exact ⟨h.radius_pos, ⟨ℓ, h.smooth, h.deriv_ne_zero, h.injective, R, axis_eq_line ▸ h.eq_axis⟩,
      rfl, h.eq_axis, h.norm_lt⟩
  · rintro ⟨hR, K, rfl, h₁, h₂⟩
    exact ⟨K.contDiff', K.deriv_ne_zero', K.injective', hR, h₁, h₂⟩

/-- A curve is a long knot of some radius in the sense of `Canon.Tie.IsLongKnot` exactly when it is
an official long knot. -/
theorem exists_isLongKnot_iff : (∃ R, IsLongKnot R ℓ) ↔ ∃ K : Knot.LongKnot, ⇑K = ℓ := by
  constructor
  · rintro ⟨R, h⟩
    obtain ⟨-, K, hK, -⟩ := isLongKnot_iff.1 h
    exact ⟨K, hK⟩
  · rintro ⟨K, rfl⟩
    obtain ⟨R₀, h₀⟩ := K.eq_line'
    obtain ⟨R, -, h⟩ := Canon.Tie.exists_radius (L := fun _ => K) (K.contDiff'.comp contDiff_snd)
      (fun _ => axis_eq_line ▸ h₀) (fun _ _ => K.deriv_ne_zero') fun _ _ => K.injective'
    exact ⟨R, h 0 ⟨le_rfl, zero_le_one⟩⟩

/-- Two official long knots are isotopic in the sense of `Canon.Tie.IsLongIsotopic`, through long
knots of one radius, exactly when they are isotopic in the official sense. -/
theorem isLongIsotopic_iff {K K' : Knot.LongKnot} : IsLongIsotopic K K' ↔ K.Isotopic K' := by
  constructor
  · rintro ⟨R, L, hL, h, h₀, h₁⟩
    choose F hF hline _ using fun u => (isLongKnot_iff.1 (h u)).2
    refine ⟨F, by simpa only [hF, uncurry_def] using hL, ⟨R, hline⟩, ?_, ?_⟩
    · exact Knot.LongKnot.ext fun t => by rw [hF, h₀]
    · exact Knot.LongKnot.ext fun t => by rw [hF, h₁]
  · rintro ⟨F, hF, ⟨R₀, hline⟩, rfl, rfl⟩
    obtain ⟨R, -, h⟩ := Canon.Tie.exists_radius (L := fun u => F u) hF
      (fun u => axis_eq_line ▸ hline u) (fun u _ => (F u).deriv_ne_zero') fun u _ => (F u).injective'
    refine ⟨R, fun u => F (Real.smoothTransition u), ?_, fun u => h _ ⟨?_, ?_⟩, ?_, ?_⟩
    · exact hF.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    · exact Real.smoothTransition.nonneg u
    · exact Real.smoothTransition.le_one u
    · simp
    · simp

end Published2.Links.LongKnot
