import Canon.FurtherTheory.StolzTeichner.SuperPlane

/-!
# The flip of a family of surfaces

The flip, which changes the sign of odd functions, is an isometry of each family of super Euclidean
surfaces over the flip of its parameters.  In charts it is the element `-1` of `Spin(2)`.

## Main definitions

* `FurtherTheory.EuclideanFamily.flip`: the flip of a family as an isometry.
-/

open TopologicalSpace

noncomputable section

universe u

namespace FurtherTheory

variable {M N S : CSManifold.{u}}

namespace CSManifold

/-- The flip is natural. -/
theorem comp_flip (f : Hom M N) : f.comp M.flip = N.flip.comp f :=
  Hom.ext rfl (heq_of_eq (funext fun V => ComplexSuperalgebra.Hom.ext (funext fun a =>
    ((f.pullback V).map_parity a).symm)))

theorem HasValue.neg {U : Opens M.space} {a : M.functions U} {x : M.space} {c : ℂ}
    (ha : M.HasValue a x c) : M.HasValue (-a) x (-c) := fun d hd => by
  obtain ⟨V, hV, hx, hu⟩ := ha (-d) fun h => hd (by rw [← h, neg_neg])
  refine ⟨V, hV, hx, ?_⟩
  have := hu.neg
  rwa [map_neg, sub_neg_eq_add, neg_add, ← sub_eq_add_neg, ← map_neg] at this

end CSManifold

variable {U W : Opens M.space} {V : Opens S.space}

/-- The point of the plane with the opposite odd coordinate. -/
def PlanePoint.flip (m : PlanePoint M U) : PlanePoint M U :=
  { m with
    θ := -m.θ
    parity_θ := by rw [map_neg, m.parity_θ] }

theorem PlanePoint.restrict_pullback_flip (m : PlanePoint M U) (h : W ≤ U) :
    (m.pullback M.flip).restrict h = (m.restrict h).flip :=
  PlanePoint.ext (congrArg (M.restrict h).toAlgHom m.parity_z)
    (congrArg (M.restrict h).toAlgHom m.parity_zbar)
    ((congrArg (M.restrict h).toAlgHom m.parity_θ).trans (map_neg _ _))

namespace PlaneIsometry

/-- The isometry of the plane followed by the element `-1` of `Spin(2)`. -/
def neg (g : PlaneIsometry S V) : PlaneIsometry S V where
  shift := g.shift.flip
  spin := -g.spin
  parity_spin := by rw [Units.val_neg, map_neg, g.parity_spin]
  norm_spin x hx := by
    obtain ⟨c, hc, hc'⟩ := g.norm_spin x hx
    exact ⟨-c, by rwa [norm_neg], hc'.neg⟩

theorem neg_act (g : PlaneIsometry S V) (m : PlanePoint S V) : g.neg.act m = (g.act m).flip := by
  have h : (↑g.neg.spin⁻¹ : S.functions V) = -↑g.spin⁻¹ := by rw [neg, inv_neg, Units.val_neg]
  refine PlanePoint.ext ?_ ?_ ?_
  · change _ + (-g.spin : S.functions V) ^ 2 * _ = _ + _
    rw [neg_sq]
    rfl
  · change _ + ↑g.neg.spin⁻¹ ^ 2 * _ + -g.shift.θ * (↑g.neg.spin⁻¹ * _) = _ + _ + _ * _
    rw [h, neg_sq, neg_mul _ m.θ, neg_mul_neg]
    rfl
  · change -g.shift.θ + ↑g.neg.spin⁻¹ * _ = -(_ + _ * _)
    rw [h, neg_add, neg_mul]

/-- The flip of a point differs from the point by the element `-1` of `Spin(2)`. -/
theorem Sends.flip {p : CSManifold.Hom M S} {g : PlaneIsometry S V}
    {hW : W ≤ Opens.comap p.toContinuousMap V} {m m' : PlanePoint M W} (h : g.Sends p hW m m') :
    g.neg.Sends p hW m m'.flip := by
  let r := ((M.restrict hW).comp (p.pullback V)).toAlgHom
  have e : g.neg.along p hW = (g.along p hW).neg :=
    PlaneIsometry.ext (PlanePoint.ext rfl rfl (map_neg r _)) (Units.ext (map_neg r _))
  rw [Sends, e, neg_act, ← h]

end PlaneIsometry

/-- The flip of a chart differs from the chart by the element `-1` of `Spin(2)`. -/
theorem PlaneChart.IsometricAt.flip {p : CSManifold.Hom M S} {c c' : PlaneChart M} {y : M.space}
    (h : c.IsometricAt p c' y) : c.IsometricAt p (c'.pullback M.flip) y := by
  obtain ⟨V, g, W, h, h', hV, hy, e⟩ := h
  exact ⟨V, g.neg, W, h, h', hV, hy, (c'.coords.restrict_pullback_flip h').symm ▸ e.flip⟩

/-- The flip of a family of super Euclidean surfaces. -/
def EuclideanFamily.flip (Y : EuclideanFamily S) : EuclideanFamily.Isometry S.flip Y Y where
  map := Y.total.flip
  proj_comp := CSManifold.comp_flip Y.proj
  isometricAt c' hc' c hc y hy hy' := (Y.isometricAt c' hc' c hc y hy hy').flip

end FurtherTheory

end
