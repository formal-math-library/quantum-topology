/-
An obstructed instanton with finite index on the product cylinder over the flat torus.
-/
import Canon.Lemmas.GaugeAnalysis.WebCritical
import Canon.Lemmas.GaugeAnalysis.WebObstructed.Index
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Regular

/-!
# A cobordism that is not good

On the product of the line with the flat three-torus, with no marked region and no perturbation,
the product connection of the trivial bundle is an instanton of index `-12` that is not regular.
So this cobordism is good up to no index from `-12` on.

## Main results

* `GaugeAnalysis.WebObstructed.isInstanton_product`, `GaugeAnalysis.WebObstructed.hasIndex_cobordism`,
  `GaugeAnalysis.WebObstructed.not_isRegular_cobordism`.
* `GaugeAnalysis.WebObstructed.not_isGoodUpTo`: the cobordism is not good.
-/

open Set Filter InstantonWeb
open scoped Manifold ContDiff Topology
open InstantonFloer.Admissible.TorusModel (atlas bundle metric jacobian_lift Torus)
open GaugeAnalysis.WebProductCylinder (cobordism marked noPerturbation)

noncomputable section

namespace GaugeAnalysis.WebObstructed

/-- The atlas of the torus is oriented. -/
theorem isOriented_atlas : atlas.IsOriented := fun i j U ψ hl r hr => by
  rw [jacobian_lift hl hr, Matrix.det_one]
  exact one_pos

/-- The charts of the torus are balls, so they are convex. -/
theorem convex_domain_atlas (i : atlas.Index) : Convex ℝ (atlas.domain i) := convex_ball _ _

/-- The trivial bundle with the product connection and no marked region. -/
def productConnection : MarkedConnection atlas (∅ : Set Torus) (∅ : Set Torus) where
  bundle := bundle
  form := 0
  isConnection := ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl,
    fun _ _ _ => by simp [FlatModel.star_zero_end], fun _ _ _ _ _ r _ _ μ => by
      simp [bundle, pderiv, FlatModel.smul_zero_end]⟩
  spin :=
    { pieces := ∅
      isOpen_piece := fun _ h => h.elim
      exists_piece := fun _ h => h.1.elim
      lift := fun _ _ _ _ => 1
      liftsRotation := fun _ h => h.elim
      lift_comp := fun _ h => h.elim
      continuousOn_lift := fun _ h => h.elim }
  isMarking := ⟨rfl, fun _ h => h.1.1.elim⟩

/-- The product connection is flat. -/
theorem curvature_productConnection (i : atlas.Index) (x : Coord 3) (μ ν : Fin 3) :
    curvature productConnection.form i x μ ν = 0 := by
  simp [productConnection, curvature, pderiv]

/-- The product connection is critical. -/
theorem productConnection_mem_criticalSet :
    productConnection.form ∈
      criticalForms metric (noPerturbation atlas ∅ ∅) productConnection.spin :=
  (mem_criticalSet_nil_iff metric productConnection.spin).2
    ⟨productConnection.isConnection, fun i x _ μ ν => curvature_productConnection i x μ ν⟩

/-- The cylinder over the torus without marking. -/
abbrev torusCylinder :=
  cobordism isOriented_atlas convex_domain_atlas metric (noPerturbation atlas ∅ ∅)

/-- The constant connection on the cylinder is an instanton. -/
theorem isInstanton_product :
    torusCylinder.IsInstanton (marked productConnection, productConnection, productConnection) :=
  WebProductCylinder.isInstanton_marked_nil isOriented_atlas
    fun i x _ μ ν => curvature_productConnection i x μ ν

/-- Its index is `-12`. -/
theorem hasIndex_cobordism {d : ℤ} :
    torusCylinder.HasIndex
      (marked productConnection, productConnection, productConnection) d ↔ d = -12 :=
  (WebProductCylinder.hasIndex_marked_iff isOriented_atlas productConnection_mem_criticalSet d).trans
    (hasIndex_product_iff productConnection.spin)

/-- It is not regular. -/
theorem not_isRegular_cobordism :
    ¬ torusCylinder.IsRegular
      (marked productConnection, productConnection, productConnection) := fun h =>
  not_isRegular_product productConnection.spin
    ((WebProductCylinder.isRegular_marked_iff isOriented_atlas).1 h)

/-- The cobordism is good up to no index from `-12` on. -/
theorem not_isGoodUpTo {k : ℤ} (hk : -12 ≤ k) : ¬ torusCylinder.IsGoodUpTo k := fun h =>
  not_isRegular_cobordism (h _ isInstanton_product (-12) hk (hasIndex_cobordism.2 rfl))

end GaugeAnalysis.WebObstructed

end
