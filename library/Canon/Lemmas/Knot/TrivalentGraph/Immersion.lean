/-
Immersions of the plane.
-/
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Maps with injective differential

Composites, left inverses, linear maps and products of maps of the line give maps with injective
differential; near a point such a map shrinks no small step by more than a bounded factor.
-/

open Filter Function Asymptotics
open scoped Topology

namespace Knot

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- A smooth map and an immersion compose to an immersion. -/
theorem injective_fderiv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → E'} {h : V → E} {x : V} (hg : DifferentiableAt ℝ g (h x))
    (hh : DifferentiableAt ℝ h x) (hgi : Injective (fderiv ℝ g (h x)))
    (hhi : Injective (fderiv ℝ h x)) : Injective (fderiv ℝ (g ∘ h) x) := by
  rw [fderiv_comp x hg hh]
  exact hgi.comp hhi

/-- A differentiable map with a differentiable left inverse near a point is an immersion there. -/
theorem injective_fderiv_of_leftInverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → V} {h : V → E} {x : V} (hg : DifferentiableAt ℝ g (h x))
    (hh : DifferentiableAt ℝ h x) (he : ∀ᶠ y in 𝓝 x, g (h y) = y) :
    Injective (fderiv ℝ h x) := by
  have h1 : fderiv ℝ (g ∘ h) x = ContinuousLinearMap.id ℝ V :=
    (EventuallyEq.fderiv_eq (f := id) he).trans fderiv_id
  rw [fderiv_comp x hg hh] at h1
  refine LeftInverse.injective (g := fderiv ℝ g (h x)) fun v => ?_
  exact DFunLike.congr_fun h1 v

/-- A differentiable map with injective differential on the plane shrinks no small step by more
than a bounded factor. -/
theorem isBigO_sub_rev_of_injective_fderiv {F : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hd : DifferentiableAt ℝ F x) (hinj : Injective (fderiv ℝ F x)) :
    (fun y => y - x) =O[𝓝 x] fun y => F y - F x := by
  obtain ⟨c, -, hc⟩ := (LinearMap.injective_iff_antilipschitz _).1 hinj
  have hL : (fun y => y - x) =O[𝓝 x] fun y => fderiv ℝ F x (y - x) :=
    IsBigO.of_bound c <| .of_forall fun y => ZeroHomClass.bound_of_antilipschitz _ hc _
  refine hL.trans ?_
  simpa using (hd.hasFDerivAt.isLittleO.trans_isBigO hL).right_isBigO_add

/-- The differential of a linear injective map is injective. -/
theorem injective_fderiv_clm (L : E →L[ℝ] E') (hL : Injective L) (x : E) :
    Injective (fderiv ℝ L x) := by
  rwa [L.fderiv]

/-- A product of two maps of the line with nonzero derivatives is an immersion of the plane. -/
theorem injective_fderiv_prodMap {g h : ℝ → ℝ} {g' h' : ℝ} {p : ℝ × ℝ} (hg : HasDerivAt g g' p.1)
    (hh : HasDerivAt h h' p.2) (hg' : g' ≠ 0) (hh' : h' ≠ 0) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => (g q.1, h q.2)) p) := by
  have := (hg.hasFDerivAt.comp p hasFDerivAt_fst).prodMk (hh.hasFDerivAt.comp p hasFDerivAt_snd)
  rw [show (fun q : ℝ × ℝ => (g q.1, h q.2)) = (fun q => ((g ∘ Prod.fst) q, (h ∘ Prod.snd) q))
    from rfl, this.fderiv]
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, Prod.mk.injEq,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at e
  exact Prod.ext (mul_right_cancel₀ hg' e.1) (mul_right_cancel₀ hh' e.2)

end Knot
