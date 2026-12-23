/-
The corners of the square of the triangulated Fermat surface.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.ProductAction
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.CornerEnd
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.LensSpace.Oriented
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The corners of the square of the Fermat surface

The square of the surface with its action of `ℤ/N` of weights `(1, b)` is charted over `ℝ⁴` by the
real coordinates of its complex charts.  At a pair of vertices of the last colour the element `j`
then acts by the rotation by `exp (2πij/N)` and `exp (2πibj/N)`.

## Main definitions and results

* `Knot.CassonGordon.SquareSurface.cornerRot`: the rotations.
* `Knot.CassonGordon.SquareSurface.cornerData`: the action with its corners.
* `Knot.CassonGordon.SquareSurface.contMDiff_smul_euclidean`: the action is smooth.
-/

open Set Function Topology Manifold3 FurtherProofs.RationalSurgery.Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface

open _root_.Knot.CassonGordon _root_.Knot.CassonGordon.SquareSurface

/-- The real coordinates of a pair of complex numbers. -/
def pairEquiv : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((LinearEquiv.finTwoArrow ℝ ℂ).symm.trans
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℂ)).symm.trans
      coordIsometry.toLinearEquiv)).toContinuousLinearEquiv

/-- The coordinates are the real coordinates of the vector with the two entries. -/
theorem pairEquiv_apply (z : ℂ × ℂ) : pairEquiv z = coordIsometry !₂[z.1, z.2] := rfl

/-- A rotation in the coordinates. -/
theorem realRot_pairEquiv (a c : Circle) (z : ℂ × ℂ) :
    realRot a c (pairEquiv z) = pairEquiv ((a : ℂ) * z.1, (c : ℂ) * z.2) := by
  simp only [realRot, pairEquiv_apply, LinearIsometryEquiv.trans_apply,
    coordIsometry.symm_apply_apply]
  congr 1
  ext i
  fin_cases i <;> simp [ComplexSphere.rotLinear]

/-- The rotations in real coordinates compose. -/
theorem realRot_mul (a a' c c' : Circle) :
    realRot (a * a') (c * c') = realRot a c * realRot a' c' := by
  refine LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨z, rfl⟩ := pairEquiv.surjective v
  show _ = realRot a c (realRot a' c' (pairEquiv z))
  rw [realRot_pairEquiv, realRot_pairEquiv, realRot_pairEquiv, Circle.coe_mul, Circle.coe_mul,
    mul_assoc, mul_assoc]

variable {N : ℕ} [NeZero N] {b : ZMod N}

/-- The rotation of `ℝ⁴` of an element, by its weights `1` and `b`. -/
def cornerRot (N : ℕ) [NeZero N] (b : ZMod N) :
    Multiplicative (ZMod N) →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :=
  MonoidHom.mk' (fun h => realRot (ZMod.toCircle h.toAdd) (ZMod.toCircle (b * h.toAdd)))
    fun h h' => by
      rw [← realRot_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← mul_add]
      rfl

variable [Fact (1 < N)]

/-- The model of the square followed by the real coordinates. -/
def modelCoords : OpenPartialHomeomorph (ModelProd ℂ ℂ) (EuclideanSpace ℝ (Fin 4)) :=
  pairEquiv.toHomeomorph.toOpenPartialHomeomorph

omit [NeZero N] [Fact (1 < N)] in
/-- The real coordinates are smooth. -/
theorem contMDiffOn_modelCoords :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ modelCoords modelCoords.source :=
  Manifold.contMDiffOn_of_model_eq pairEquiv.continuous.continuousOn pairEquiv.contDiff.contDiffOn
    (subset_univ _) fun _ _ => rfl

omit [NeZero N] [Fact (1 < N)] in
/-- Their inverse is smooth. -/
theorem contMDiffOn_modelCoords_symm :
    ContMDiffOn (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ modelCoords.symm modelCoords.target :=
  Manifold.contMDiffOn_of_model_eq pairEquiv.symm.continuous.continuousOn
    pairEquiv.symm.contDiff.contDiffOn (subset_univ _) fun _ _ => rfl

/-- The charts of the square take values in the domain of the coordinates. -/
theorem mem_source_modelCoords (p : SquareSurface N b) :
    chartAt (ModelProd ℂ ℂ) p p ∈ modelCoords.source :=
  mem_univ _

instance instChartedSpaceEuclidean :
    ChartedSpace (EuclideanSpace ℝ (Fin 4)) (SquareSurface N b) :=
  Manifold.ModelChange.instChartedSpace modelCoords (SquareSurface N b) mem_source_modelCoords

instance instIsManifoldEuclidean : IsManifold (𝓡 4) ∞ (SquareSurface N b) :=
  Manifold.ModelChange.isManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡 4) contMDiffOn_modelCoords
    contMDiffOn_modelCoords_symm (SquareSurface N b) mem_source_modelCoords

/-- The action is smooth in the real coordinates. -/
theorem contMDiff_smul_euclidean (g : Multiplicative (ZMod N)) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ fun p : SquareSurface N b => g • p := by
  have h := Manifold.ModelChange.contMDiff_equiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡 4)
    contMDiffOn_modelCoords contMDiffOn_modelCoords_symm (SquareSurface N b) mem_source_modelCoords
  exact h.1.comp ((SquareSurface.contMDiff_smul g).comp h.2)

/-- The domain of the chart at a pair of last vertices is the product of the stars. -/
theorem source_chartAt_cornerPoint (x y : ZMod N) :
    (chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint x y : SquareSurface N b)).source =
      (CyclicSurface.star 2 x ×ˢ CyclicSurface.star 2 y : Set (SquareSurface N b)) := by
  have hp : (chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint x y : SquareSurface N b)).source =
      ((chartAt ℂ (CyclicSurface.lastVertex x)).source ×ˢ
        (chartAt ℂ (CyclicSurface.lastVertex y)).source : Set (SquareSurface N b)) :=
    Subset.antisymm (fun _ h => h.1) fun _ h => ⟨h, mem_univ _⟩
  rw [hp, CyclicSurface.chartAt_lastVertex, CyclicSurface.chartAt_lastVertex,
    CyclicSurface.chart_source, CyclicSurface.chart_source]

/-- The stars at the last vertices are invariant under the rotations. -/
theorem smul_mem_chartAt_source (h : Multiplicative (ZMod N)) (x y : ZMod N)
    {p : SquareSurface N b} (hp : p ∈
      (chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint x y : SquareSurface N b)).source) :
    h • p ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint x y : SquareSurface N b)).source := by
  rw [source_chartAt_cornerPoint] at hp ⊢
  have key : ∀ (j z : ZMod N) (q : CyclicSurface N), q ∈ CyclicSurface.star 2 z →
      CyclicSurface.rotate j q ∈ CyclicSurface.star 2 z := fun j z q hq => by
    have h1 := (CyclicSurface.chart_translate 2 z (-j) j hq).1
    simpa [CyclicSurface.rotate] using h1
  exact ⟨key _ _ _ hp.1, key _ _ _ hp.2⟩

/-- The action in the chart at a pair of last vertices. -/
theorem chartAt_smul_euclidean (h : Multiplicative (ZMod N)) (x y : ZMod N) {p : SquareSurface N b}
    (hp : p ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint x y : SquareSurface N b)).source) :
    chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint x y : SquareSurface N b) (h • p) =
      cornerRot N b h
        (chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint x y : SquareSurface N b) p) := by
  show pairEquiv (chartAt (ModelProd ℂ ℂ) (cornerPoint x y : SquareSurface N b) (h • p)) =
    realRot _ _ (pairEquiv (chartAt (ModelProd ℂ ℂ) (cornerPoint x y : SquareSurface N b) p))
  rw [chartAt_smul h x y hp.1, realRot_pairEquiv]
  rfl

/-- A pair of last vertices has coordinate zero. -/
theorem chartAt_cornerPoint_self (x y : ZMod N) :
    chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint x y : SquareSurface N b) (cornerPoint x y) =
      0 := by
  have key : ∀ z : ZMod N,
      chartAt ℂ (CyclicSurface.lastVertex z) (CyclicSurface.lastVertex z) = 0 := fun z => by
    have h1 := CyclicSurface.chartAt_lastVertex_rotate 1 z (mem_chart_source ℂ
      (CyclicSurface.lastVertex z))
    rw [CyclicSurface.rotate_lastVertex] at h1
    refine by_contra fun hne => one_ne_zero (α := ZMod N) (ZMod.injective_toCircle ?_)
    rw [AddChar.map_zero_eq_one]
    exact Subtype.ext ((mul_eq_right₀ hne).1 h1.symm)
  show pairEquiv (chartAt ℂ (CyclicSurface.lastVertex x) (CyclicSurface.lastVertex x),
    chartAt ℂ (CyclicSurface.lastVertex y) (CyclicSurface.lastVertex y)) = 0
  rw [key, key]
  exact map_zero pairEquiv

/-- Closed balls of one radius lie in the targets of all the charts at the corners. -/
theorem exists_closedBall_subset_target :
    ∃ r : ℝ, 0 < r ∧ ∀ q : ZMod N × ZMod N, Metric.closedBall 0 r ⊆
      (chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint q.1 q.2 : SquareSurface N b)).target := by
  have hmem : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ⋂ q : ZMod N × ZMod N,
      (chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint q.1 q.2 : SquareSurface N b)).target :=
    mem_iInter.2 fun q => chartAt_cornerPoint_self (b := b) q.1 q.2 ▸
      OpenPartialHomeomorph.map_source _
      (mem_chart_source _ _)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_iInter_of_finite fun q : ZMod N × ZMod N => (chartAt (EuclideanSpace ℝ (Fin 4))
      (cornerPoint q.1 q.2 : SquareSurface N b)).open_target).mem_nhds hmem)
  exact ⟨r, hr, subset_iInter_iff.1 hsub⟩

/-- **The square of the surface with its corners.** -/
def cornerData (hb : IsUnit b) : CassonGordon.CornerData (Multiplicative (ZMod N))
    (SquareSurface N b) (ZMod N × ZMod N) where
  chart q := chartAt (EuclideanSpace ℝ (Fin 4)) (cornerPoint q.1 q.2)
  contMDiffOn_chart q := contMDiffOn_chart
  contMDiffOn_symm q := contMDiffOn_chart_symm
  rot := cornerRot N b
  centre q := cornerPoint q.1 q.2
  centre_mem q := mem_chart_source _ _
  chart_centre q := chartAt_cornerPoint_self q.1 q.2
  smul_mem h q _ hx := smul_mem_chartAt_source h q.1 q.2 hx
  chart_smul h q _ hx := chartAt_smul_euclidean h q.1 q.2 hx
  disjoint q q' hne := by
    dsimp only
    rw [source_chartAt_cornerPoint, source_chartAt_cornerPoint]
    rcases not_and_or.1 (fun h : q.1 = q'.1 ∧ q.2 = q'.2 => hne (Prod.ext h.1 h.2)) with h | h
    · exact Disjoint.set_prod_left (CyclicSurface.disjoint_star 2 h) _ _
    · exact Disjoint.set_prod_right (CyclicSurface.disjoint_star 2 h) _ _
  radius := exists_closedBall_subset_target.choose
  radius_pos := exists_closedBall_subset_target.choose_spec.1
  closedBall_subset := exists_closedBall_subset_target.choose_spec.2
  free h p hp e := by_contra fun hh =>
    hp ((eq_cornerPoint_of_smul_eq hb hh e).elim fun x ⟨y, hxy⟩ => ⟨(x, y), hxy.symm⟩)

end FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface
