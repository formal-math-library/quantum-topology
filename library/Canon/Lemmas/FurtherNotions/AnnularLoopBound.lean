/-
The scalar of the double loop in a Hilbert representation is at most the square of the loop value.
-/
import Canon.PlanarAlgebra.AnnularTL.Representation
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure

/-!
# The bound on the double loop

In a Hilbert representation at loop value `δ` the two turnbacks `a` and `b` that carry a unit vector
of the space at `0⁺` to the space at `[1]` have the inner products `⟪a, a⟫ = δ`, `⟪a, b⟫ = t` and
`⟪b, b⟫ = δ t`, where `t` is the scalar of the double loop.  So `t ^ 2 ≤ δ ^ 2 t`.

## Main results

* `FurtherNotions.AnnularLoop.sqrt_le_of_doubleLoop`: a positive scalar `t` of the double loop
  satisfies `√t ≤ δ`.
-/

universe u

namespace FurtherNotions.AnnularLoop

open AnnularTL

/-- The two points of the inner circle joined over the interval between them, with `e` closed
curves. -/
def cap (e : ℕ) : Diagram 0 2 where
  arc := Sum.map id fun x => (x.1, x.2.rev)
  arc_arc x := by rcases x with x | x <;> simp
  arc_ne x := by
    rcases x with x | x
    · exact x.2.elim0
    · obtain ⟨q, i⟩ := x
      fin_cases i <;> simp [Fin.rev]
  arc_translate c x := by rcases x with x | x <;> rfl
  noncrossing x y h₁ h₂ h₃ := by
    rcases x with ⟨q, i⟩ | ⟨q, i⟩
    · exact i.elim0
    rcases y with ⟨r, j⟩ | ⟨r, j⟩
    · exact j.elim0
    fin_cases i <;> fin_cases j <;>
      simp only [Sum.map_inr, Boundary.Before, Point.pos] at h₁ h₂ h₃ <;> simp at h₁ h₂ h₃ <;> omega
  loops := e
  loops_eq_zero x _ := x.2.elim0

/-- The turnback from `0⁺` to `[1]` over the interval in front of the point `1`. -/
def lowCap : ShadedDiagram (.empty false) (.marked 1) :=
  ⟨cap 0, fun a => (a.2 : Fin 0).elim0, fun _ i j _ hj => by
    suffices j % 2 = 0 by simp [ShadedObj.gapShade, cap, this]
    by_contra h
    exact hj (j / 2, (0 : Fin 2)) (j / 2, (1 : Fin 2)) rfl
      (by simp [Point.pos, ShadedObj.weight]; omega)⟩

/-- The turnback from `0⁺` to `[1]` over the other interval, with one curve around the hole. -/
def highCap : ShadedDiagram (.empty false) (.marked 1) :=
  ⟨((cap 1).adjoint.shiftInner 1).adjoint, fun a => (a.2 : Fin 0).elim0, fun _ i j _ hj => by
    suffices j % 2 = 1 by
      simp [ShadedObj.gapShade, Diagram.adjoint, Diagram.shiftInner, cap, this]
    by_contra h
    refine hj (j / 2 - 1, (1 : Fin 2)) (j / 2, (0 : Fin 2)) ?_
      (by simp [Point.pos, ShadedObj.weight]; omega)
    have h₁ : Point.shift 1 ((j / 2 - 1, 1) : Point 2) = (j / 2, 0) :=
      Point.pos_injective (by rw [Point.pos_shift]; simp [Point.pos]; omega)
    have h₂ : Point.shift (-1) ((j / 2, 1) : Point 2) = (j / 2, 0) :=
      Point.pos_injective (by rw [Point.pos_shift]; simp [Point.pos])
    exact congrArg Sum.inr ((congrArg (fun x : Point 2 => Point.shift (-1) (x.1, x.2.rev)) h₁).trans
      h₂)⟩

/-- Two diagrams from `0⁺` to `[1]` are paired by the composite of the second with the reflection
of the first, a number of concentric curves. -/
theorem inner_map_map {δ : ℝ} (V : ShadedRep.{u} δ) (D E : ShadedDiagram (.empty false) (.marked 1))
    (F : ShadedDiagram (.empty false) (.empty false))
    (h : (D.1.adjoint.comp E.1).loops = F.1.loops) (v w : V.space (.empty false)) :
    inner ℂ (V.map D v) (V.map E w) =
      (δ : ℂ) ^ D.1.adjoint.circles E.1 * inner ℂ v (V.map F w) := by
  have hF : D.1.adjoint.comp E.1 = F.1 := by
    ext1
    · funext u
      rcases u with u | u <;> exact (u.2 : Fin 0).elim0
    · exact h
  have hs : Diagram.IsShaded (.empty false) (.empty false) (D.1.adjoint.comp E.1) :=
    Eq.mpr (congrArg _ hF) F.2
  have hc := V.map_comp (⟨D.1.adjoint, D.2.adjoint⟩ : ShadedDiagram (.marked 1) (.empty false)) E hs
  have hv : V.map (⟨D.1.adjoint, D.2.adjoint⟩ : ShadedDiagram (.marked 1) (.empty false))
      (V.map E w) = (δ : ℂ) ^ D.1.adjoint.circles E.1 • V.map F w := by
    refine (DFunLike.congr_fun hc w).trans ?_
    rw [show (⟨D.1.adjoint.comp E.1, hs⟩ : ShadedDiagram (.empty false) (.empty false)) = F from
      Subtype.ext hF]
    rfl
  rw [V.inner_map D D.2.adjoint, hv, inner_smul_right]

/-- **The bound on the double loop.** If the double loop acts on a nonzero space at `0⁺` as a
positive scalar `t`, then `√t ≤ δ`. -/
theorem sqrt_le_of_doubleLoop {δ : ℝ} (V : ShadedRep.{u} δ) [Nontrivial (V.space (.empty false))]
    {t : ℝ} (ht : 0 < t)
    (h : V.map (ShadedDiagram.doubleLoop false) = (t : ℂ) • ContinuousLinearMap.id ℂ _) :
    √t ≤ δ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.empty false))
  have hn : (0 : ℝ) < ‖v‖ ^ 2 := by positivity
  let I : ShadedDiagram (.empty false) (.empty false) := ⟨Diagram.id _, Diagram.isShaded_id _⟩
  have hI : V.map I v = v := by rw [V.map_id]; rfl
  have hL : V.map (ShadedDiagram.doubleLoop false) v = (t : ℂ) • v := by rw [h]; rfl
  have haa := inner_map_map V lowCap lowCap I (by decide) v v
  have hab := inner_map_map V lowCap highCap (ShadedDiagram.doubleLoop false) (by decide) v v
  have hbb := inner_map_map V highCap highCap (ShadedDiagram.doubleLoop false) (by decide) v v
  rw [show lowCap.1.adjoint.circles lowCap.1 = 1 by decide, hI] at haa
  rw [show lowCap.1.adjoint.circles highCap.1 = 0 by decide, hL, inner_smul_right] at hab
  rw [show highCap.1.adjoint.circles highCap.1 = 1 by decide, hL, inner_smul_right] at hbb
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, pow_one] at haa hbb
  rw [inner_self_eq_norm_sq_to_K, pow_zero, one_mul] at hab
  have ha : ‖V.map lowCap v‖ ^ 2 = δ * ‖v‖ ^ 2 := Complex.ofReal_injective (by simpa using haa)
  have hb : ‖V.map highCap v‖ ^ 2 = δ * (t * ‖v‖ ^ 2) :=
    Complex.ofReal_injective (by simpa using hbb)
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left (ha ▸ sq_nonneg _) hn
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (V.map lowCap v) (V.map highCap v)
  have hab' : ‖inner ℂ (V.map lowCap v) (V.map highCap v)‖ = t * ‖v‖ ^ 2 := by
    rw [hab, norm_mul, norm_pow]
    simp [ht.le]
  rw [hab'] at hcs
  have h2 : (t * ‖v‖ ^ 2) ^ 2 ≤ δ * ‖v‖ ^ 2 * (δ * (t * ‖v‖ ^ 2)) := by
    rw [← ha, ← hb, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hcs 2
  refine Real.sqrt_le_iff.2 ⟨hδ, ?_⟩
  have hp : 0 < t * (‖v‖ ^ 2) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hp
  linarith [h2]

end FurtherNotions.AnnularLoop
