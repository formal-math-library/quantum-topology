/-
The fibre of a differentiable local trivialisation of an oriented manifold is orientable.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The orientation of the fibre of a trivialisation

Let `f : N → B` be a map of manifolds (boundary and corners allowed) and `e : f⁻¹(U) ≅ U × F` a
local trivialisation which is continuously differentiable in both directions, over a non-empty
base set `U`.  An orientation of `N` induces an orientation of the fibre `F`: it is carried to
the open subset `U × F` of `B × F` by the inverse of `e`, and on the slice `{b} × F` over a point
`b` of `U` every tangent space is the product of the tangent space of `B` at `b`, oriented once
and for all, with a tangent space of `F`, which thereby gets an orientation.

## Main results

* `Orientation.prod_left_cancel`, `Orientation.exists_prod_eq`: for a fixed orientation of
  the first factor, the product orientation is a bijection from the orientations of the second
  factor onto the orientations of the product.
* `Manifold.exists_orientation_slice`: an orientation of an open subset of `S × F` containing
  the slice `{b} × F`, and an orientation of the tangent space of `S` at `b`, give the
  orientation of `F` whose product with the latter is the given orientation along the slice.
-/

open scoped Manifold Topology ContDiff
open Module

namespace FurtherProofs.RationalSurgery.Orientation

open _root_.Orientation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- Two orientations of the second factor with the same product with an orientation of the
first factor are equal. -/
theorem prod_left_cancel (oE : Orientation R E (Fin (finrank R E)))
    {o o' : Orientation R F (Fin (finrank R F))}
    (h : Orientation.prod oE o = Orientation.prod oE o') : o = o' := by
  rcases Orientation.eq_or_eq_neg o o' (Fintype.card_fin _) with h1 | h1
  · exact h1
  · exfalso
    rw [h1, prod_neg_right] at h
    exact Module.Ray.ne_neg_self _ h.symm

/-- Every orientation of a product is the product of a given orientation of the first factor
with an orientation of the second factor. -/
theorem exists_prod_eq (oE : Orientation R E (Fin (finrank R E)))
    (Ω : Orientation R (E × F) (Fin (finrank R (E × F)))) :
    ∃ oF : Orientation R F (Fin (finrank R F)), Orientation.prod oE oF = Ω := by
  rcases Orientation.eq_or_eq_neg Ω (Orientation.prod oE (finBasis R F).orientation)
    (Fintype.card_fin _) with h | h
  · exact ⟨_, h.symm⟩
  · exact ⟨-(finBasis R F).orientation, by rw [prod_neg_right, h]⟩

end FurtherProofs.RationalSurgery.Orientation

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J 1 F]

/-- **The orientation of a slice.**  Let `W` be an open subset of the product `S × F` of two
manifolds that contains the slice `{b} × F`, let `o` be an orientation of `W` and `w` an
orientation of the model vector space of `S`, which is the tangent space of `S` at `b`.  There
is an orientation of `F` whose product with `w`, first factor first, is the value of `o` at
every point `(b, y)` of the slice. -/
theorem exists_orientation_slice (W : TopologicalSpace.Opens (S × F))
    (o : Manifold.Orientation (I.prod J) W) (b : S) (hb : ∀ y : F, (b, y) ∈ W)
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ oF : Manifold.Orientation J F, ∀ y : F,
      o.toFun ⟨(b, y), hb y⟩ = _root_.Orientation.prod w
        (show _root_.Orientation ℝ E' (Fin (finrank ℝ E')) from oF.toFun y) := by
  choose τ hτ using fun y : F =>
    Orientation.exists_prod_eq (F := E') w (o.toFun ⟨(b, y), hb y⟩)
  refine ⟨⟨τ, fun y₀ => ?_⟩, fun y => (hτ y).symm⟩
  have hc : Continuous fun y : F => (⟨(b, y), hb y⟩ : W) :=
    Continuous.subtype_mk (by fun_prop) _
  have h1 := hc.continuousAt.eventually (o.locally_const ⟨(b, y₀), hb y₀⟩)
  have h2 : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H' y₀).source :=
    (chartAt H' y₀).open_source.mem_nhds (mem_chart_source H' y₀)
  filter_upwards [h1, h2] with y hy hy2
  obtain ⟨A, hA, hAo⟩ := hy
  have hy2' : y ∈ (extChartAt J y₀).source := by rwa [extChartAt_source]
  have hcc : ∀ v : E × E', tangentCoordChange (I.prod J) (⟨(b, y), hb y⟩ : W) ⟨(b, y₀), hb y₀⟩
      ⟨(b, y), hb y⟩ v = (v.1, tangentCoordChange J y y₀ y v.2) := by
    intro v
    rw [tangentCoordChange_opens]
    rw [tangentCoordChange_prod (p := (b, y)) (q := (b, y₀)) (z := (b, y))
      ⟨mem_extChartAt_source b, mem_extChartAt_source b⟩ ⟨mem_extChartAt_source y, hy2'⟩]
    exact Prod.ext (tangentCoordChange_self (mem_extChartAt_source b)) rfl
  let A₂ : E' ≃ₗ[ℝ] E' := tangentCoordChangeEquiv (I := J) hy2
  have hAo' : _root_.Orientation.map (Fin (finrank ℝ (E × E')))
      (show (E × E') ≃ₗ[ℝ] (E × E') from A) (_root_.Orientation.prod w (τ y)) =
      _root_.Orientation.prod w (τ y₀) := by
    rw [hτ y, hτ y₀]
    exact hAo
  have hA' : (show (E × E') ≃ₗ[ℝ] (E × E') from A) = (LinearEquiv.refl ℝ E).prodCongr A₂ :=
    LinearEquiv.ext fun v => (hA v).trans (hcc v)
  rw [hA', _root_.Orientation.map_prodCongr_prod, Orientation.map_refl_apply] at hAo'
  exact ⟨A₂, fun v => rfl, Orientation.prod_left_cancel (F := E') w hAo'⟩

end FurtherProofs.RationalSurgery.Manifold
