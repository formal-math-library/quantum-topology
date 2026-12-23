import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Manifold3.KnotDiagram
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# Null-homologous loops and null-homologous knots

`Canon.IsNullHomologous` is a condition on the class of a based loop of a topological space, and
`Canon.IsNullHomologousCurve` the same condition on a closed curve. `Knot.Link.IsNullHomologous` is
a condition on a knot in a manifold. On the loop that runs once round a knot the conditions agree,
so the third is the restriction of the first two to knots. They agree more generally on every
closed curve that a free homotopy carries to a knot.

## Main results

* `Published.Links.NullHomologous.isNullHomologous_iff`: a knot is null-homologous exactly when its
  loop is.
* `Published.Links.NullHomologous.isNullHomologous_iff_of_freeHomotopy`: a based loop that is freely
  homotopic to a knot is null-homologous exactly when the knot is.
* `Published.Links.NullHomologous.isNullHomologousCurve_iff`: the same for maps of the circle.
-/

open FundamentalGroup

noncomputable section

namespace Published.Links.NullHomologous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Null-homologous knots.** A knot `K` in a manifold is null-homologous, in the sense of
`Knot.Link.IsNullHomologous`, exactly when the class of the loop that runs once round `K` is
null-homologous, in the sense of `Canon.IsNullHomologous`. -/
theorem isNullHomologous_iff (K : Knot.Link I M 1) :
    K.IsNullHomologous ↔ Canon.IsNullHomologous (fromPath (.mk K.loop)) :=
  ofMul_eq_zero.symm

/-- Carrying a loop to another base point along a path does not change whether it is
null-homologous. -/
theorem isNullHomologous_transport {X : Type*} [TopologicalSpace X] {x y : X} (δ : Path x y)
    (γ : FundamentalGroup X x) :
    Canon.IsNullHomologous (fundamentalGroupMulEquivOfPath δ γ) ↔ Canon.IsNullHomologous γ := by
  refine ofMul_eq_zero.trans (Iff.trans ?_ ofMul_eq_zero.symm)
  exact (MulEquiv.map_eq_one_iff (fundamentalGroupMulEquivOfPath δ).abelianizationCongr
    (x := Abelianization.of γ))

/-- A based loop that is freely homotopic to a knot `K`, that is, joined to it by a continuous
family `F` of closed curves, is null-homologous in the sense of `Canon.IsNullHomologous` exactly
when `K` is so in the sense of `Knot.Link.IsNullHomologous`. -/
theorem isNullHomologous_iff_of_freeHomotopy (K : Knot.Link I M 1) {x : M} (γ : Path x x)
    (F : C(unitInterval × unitInterval, M)) (hF : ∀ r, F (r, 0) = F (r, 1))
    (h₀ : ∀ s, F (0, s) = γ s) (h₁ : ∀ s, F (1, s) = K 0 (2 * Real.pi * s)) :
    Canon.IsNullHomologous (fromPath (.mk γ)) ↔ K.IsNullHomologous := by
  let δ : Path x (K 0 0) :=
    { toFun := fun r => F (r, 0)
      continuous_toFun := by fun_prop
      source' := by rw [h₀, γ.source]
      target' := by simp [h₁] }
  rw [isNullHomologous_iff, ← transport_of_freeHomotopy F hF γ K.loop δ (fun s => (h₀ s).symm)
    (fun s => (h₁ s).symm) fun _ => rfl, isNullHomologous_transport]

/-- A map of the circle that is homotopic to one that runs once round a knot `K` is null-homologous
in the sense of `Canon.IsNullHomologousCurve` exactly when `K` is so in the sense of
`Knot.Link.IsNullHomologous`. -/
theorem isNullHomologousCurve_iff (K : Knot.Link I M 1) {f g : C(Circle, M)}
    (hg : ∀ t, g (Circle.exp t) = K 0 t) (hfg : f.Homotopic g) :
    Canon.IsNullHomologousCurve f ↔ K.IsNullHomologous := by
  obtain ⟨F⟩ := hfg
  let G : C(unitInterval × unitInterval, M) :=
    ⟨fun p => F (p.1, Circle.exp (2 * Real.pi * p.2)), by fun_prop⟩
  exact isNullHomologous_iff_of_freeHomotopy K (Canon.circlePath.map f.continuous) G
    (fun r => by simp [G]) (fun s => F.apply_zero _) fun s => (F.apply_one _).trans (hg _)

end Published.Links.NullHomologous
