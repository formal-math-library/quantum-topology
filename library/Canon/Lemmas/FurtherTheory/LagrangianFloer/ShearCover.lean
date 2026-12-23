/-
The double cover of the family of linear polarisations.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.RootCover
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Shear

/-!
# The double cover of the family of linear polarisations

For the zero section and the diagonal of `T*ℂⁿ`, with the spin structures of `dq₁ ∧ ⋯ ∧ dqₙ`, the
double cover of the family of charts with the projections `q + t p` consists of the square roots of
`(1 + t)ⁿ`.

## Main definitions

* `FurtherTheory.LagrangianFloer.Cotangent.flatFamily n`: the family of charts.
* `FurtherTheory.LagrangianFloer.Cotangent.flatCover n`: its double cover.
-/

open TopologicalSpace Set Bundle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer.Cotangent

variable {n : ℕ}

attribute [local instance] nonempty_top graphChartedSpace graph_isManifold

/-- The spin structure of `dq₁ ∧ ⋯ ∧ dqₙ` on the graph of a differential. -/
def flatRoot (f : HolomorphicOn (⊤ : Opens (Coord n))) : CanonicalRoot n (graph f) :=
  root f (w := fun _ => 1) continuous_const fun _ => one_ne_zero

variable (n) in
/-- The charts with the projections `q + t p` for the zero section and the diagonal, both with the
spin structure of `dq₁ ∧ ⋯ ∧ dqₙ`. -/
abbrev flatFamily : LZeroChartFamily (pair (diagonal n) (flatRoot _) (flatRoot _)) 1 :=
  shearFamily (flatRoot _) (flatRoot _)

/-- The volume of multiples of the coordinate vectors. -/
theorem coordVolume_eq_inv {a : ℂ} {v : Fin n → Coord n} (h : ∀ i, a • v i = Pi.single i 1) :
    coordVolume n v = (a ^ n)⁻¹ := by
  have h1 := (coordVolume n).toMultilinearMap.map_smul_univ (fun _ => a) v
  have h2 : coordVolume n (fun i => a • v i) = 1 := by
    rw [funext h]
    exact det_coordVectors n
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← h2]
  simpa using h1.symm

/-- If the polarisation of a chart multiplies the coordinates of a Lagrangian by `a`, the square of
the section `1` is `a⁻ⁿ` on the vectors over the coordinate vectors. -/
theorem flatRoot_square {f : HolomorphicOn (⊤ : Opens (Coord n))} {z : (flatFamily n).base} {a : ℂ}
    (hf : ∀ y ∈ graph f, y.1 + z.1.1 0 • y.2 = a • y.1) (x : graph f)
    {v : Fin n → TangentSpace 𝓘(ℂ, Coord n) x}
    (hv : ∀ i, ((flatFamily n).chart z.1.1).projectionDeriv
      (Λ := graphLagrangian f (flatRoot f)) x (v i) = Pi.single i 1) :
    (flatRoot f).square x (1 : ℂ) v = (a ^ n)⁻¹ := by
  have e : (fun y : graph f => (shear n (z.1.1 0) y).1) = a • projection f := funext fun y =>
    hf y y.2
  have h : ∀ i, a • mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (projection f) x (v i) =
      (Pi.single i 1 : Coord n) := fun i => by
    refine Eq.trans ?_ ((congrArg (fun g => mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) g x (v i))
      e.symm).trans (hv i))
    rw [const_smul_mfderiv ((contMDiff_projection f).mdifferentiable (by simp) x)]
    rfl
  show (1 : ℂ) ^ 2 * (1 * coordVolume n _) = _
  rw [one_pow, one_mul, one_mul]
  exact coordVolume_eq_inv h

/-- The sections `1` of the two spin structures. -/
theorem isFrame_flatFamily :
    (flatFamily n).IsFrame univ (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) where
  ne_zero₀ _ _ := one_ne_zero (α := ℂ)
  ne_zero₁ _ _ := one_ne_zero (α := ℂ)
  continuousAt₀ _ _ := ((Trivial.homeomorphProd (graph (zeroOn (⊤ : Opens (Coord n)))) ℂ
    ).symm.continuous.comp ((flatFamily n).zeroPoint.continuous.prodMk
      (continuous_const (y := (1 : ℂ))))).continuousAt
  continuousAt₁ _ _ := ((Trivial.homeomorphProd (graph (diagonal n)) ℂ
    ).symm.continuous.comp ((flatFamily n).graphPoint.continuous.prodMk
      (continuous_const (y := (1 : ℂ))))).continuousAt

/-- The function whose square roots are the points of the double cover. -/
theorem squareRatio_flatFamily (z : (flatFamily n).base) :
    (flatFamily n).squareRatio (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) z = (1 + z.1.1 0) ^ n := by
  have h₀ : _ = _ := flatRoot_square (z := z) (f := zeroOn _) (a := 1) (fun y hy => by
    rw [(mem_graph_zeroOn.1 hy).2, smul_zero, add_zero, one_smul]) ((flatFamily n).zeroPoint z)
      fun i => (flatFamily n).projectionDeriv_zeroPoint z (Pi.single i 1)
  have h₁ : _ = _ := flatRoot_square (z := z) (a := 1 + z.1.1 0) (f := diagonal n) (fun y hy => by
    rw [mem_graph_diagonal.1 hy, add_smul, one_smul]) ((flatFamily n).graphPoint z)
      fun i => (flatFamily n).projectionDeriv_graphPoint z (Pi.single i 1)
  refine (congrArg₂ (· / ·) h₀ h₁).trans ?_
  simp

variable (n) in
/-- **The double cover** of the family consists of the square roots of `(1 + t)ⁿ`. -/
def flatCover : (flatFamily n).rootCover ≃ₜ
    {q : (flatFamily n).base × ℂ // q.2 ^ 2 = (1 + q.1.1.1 0) ^ n} where
  toFun p := ⟨(p.1.1, (flatFamily n).rootCoord (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) p),
    (isFrame_flatFamily.rootCoord_sq trivial).trans (squareRatio_flatFamily _)⟩
  invFun q := isFrame_flatFamily.root (z := q.1.1) trivial
    (q.2.trans (squareRatio_flatFamily _).symm)
  left_inv p := isFrame_flatFamily.root_rootCoord trivial
  right_inv q := Subtype.ext (Prod.ext rfl (isFrame_flatFamily.rootCoord_root trivial _))
  continuous_toFun := ((by fun_prop : Continuous fun p : (flatFamily n).rootCover => p.1.1).prodMk
    (continuous_iff_continuousAt.2 fun _ =>
      isFrame_flatFamily.continuousAt_rootCoord trivial)).subtype_mk _
  continuous_invFun := isFrame_flatFamily.continuous_root
    (b := fun q : {q : (flatFamily n).base × ℂ // q.2 ^ 2 = (1 + q.1.1.1 0) ^ n} => q.1.1)
    (by fun_prop) (by fun_prop) _ _

/-- The identification lies over the base. -/
theorem flatCover_fst (p : (flatFamily n).rootCover) : (flatCover n p).1.1 = p.1.1 :=
  rfl

end FurtherTheory.LagrangianFloer.Cotangent

end
