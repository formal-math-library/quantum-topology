/-
The unknot of the box shows the trivial circle.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Homfly.BoxUnknot
import Canon.Lemmas.Knot.StandardCurves

/-!
# The trivial circle in the `0`-box

The unit circle with period `1` and the standard unknot with period `2π` have the same framed
points, so in its cube the unknot of the `0`-box shows the latter.
-/

noncomputable section

namespace Homfly.BoxUnknot

open Set Real
open scoped ContDiff

/-- The framed points of the unit circle are those of the standard unknot with the vertical
parallel. -/
theorem framedPointsOn_unitCircle :
    framedPointsOn unitCircle (fun _ => vertical) univ =
      framedPointsOn (Knot.unknot 0) (fun _ => vertical) univ := by
  have hu : ∀ t, (Knot.unknot 0) t = Knot.unknotCurve t := fun t => rfl
  have hf : unitCircle = fun t => Knot.unknotCurve (2 * π * t) := by
    funext t
    ext k
    fin_cases k <;> simp [unitCircle, Knot.unknotCurve]
  have hp : (2 * π : ℝ) ≠ 0 := two_pi_pos.ne'
  have hd : ∀ t, deriv (fun t => Knot.unknotCurve (2 * π * t)) t =
      (2 * π) • deriv Knot.unknotCurve (2 * π * t) := fun t => by rw [deriv_comp_mul_left]
  rw [hf]
  ext q
  constructor
  · rintro ⟨t, -, a, e, b, ha, he, rfl⟩
    refine ⟨2 * π * t, mem_univ _, a * (2 * π), e, b * (2 * π), by positivity, he, ?_⟩
    simp [hd, funext hu, smul_smul]
  · rintro ⟨t, -, a, e, b, ha, he, rfl⟩
    refine ⟨t / (2 * π), mem_univ _, a / (2 * π), e, b / (2 * π), by positivity, he, ?_⟩
    have h1 : 2 * π * (t / (2 * π)) = t := by field_simp
    simp [hd, funext hu, smul_smul, h1, div_mul_cancel₀ _ hp]

/-- In its cube the unknot of the box shows the standard unknot and no curves show nothing, and
outside the cube the two agree. -/
theorem unknotCurves_isCircle : ShowsPicture centreChart ∅ noCurves ∧
    ShowsPicture centreChart (framedPointsOn (Knot.unknot 0) (fun _ => vertical) univ)
        unknotCurves ∧
      AgreeOff centreChart noCurves unknotCurves := by
  rw [← framedPointsOn_unitCircle]
  exact unknotCurves_isLoop

end Homfly.BoxUnknot

end
