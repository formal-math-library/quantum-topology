import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Category
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointRepresentation
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Structure
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Action

/-!
# The sections of an equivariant sheaf over the charts

The torus acts algebraically on the sections of an equivariant quasi-coherent sheaf over the charts
of the space of flags, compatibly with the action on functions and with restriction.

## Main definitions and results

* `Supplements.HilbertKTheory.ChartSections`: the sections over a chart.
* `Supplements.HilbertKTheory.chartRep`: the action; `chartRep_mem_regularMaps`, `chartRep_smul`,
  `restrict_chartRep`: its properties.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.GluedSpectra
open ComplementaryLemmas MatrixFactorization

namespace Supplements.HilbertKTheory

open Functions

attribute [local instance] semilatticeSupChartSet

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {s : Finset ℕ} (E : (flagScheme s).Modules) (M : ChartSet s)

/-- The constant functions on a chart. -/
theorem constants_openChart (c : ℂ) : constants (X := flagOver s) (openChart M) c =
    chartFunctions M (algebraMap ℂ (Functions M.1) c) :=
  ConcreteCategory.congr_hom (appLE_chart (chartRings s) (f := (flagOver s).hom)
    (φ := CommRingCat.ofHom (algebraMap ℂ ((chartRings s).obj M))) (Over.w (chartIncl M))) c

theorem fres_chartFunctions {M N : ChartSet s} (h : M ≤ N) (f : Functions M.1) :
    (flagScheme s).fres (chart_mono _ h) (chartFunctions M f) = chartFunctions N (res h f) :=
  ConcreteCategory.congr_hom (chartIso_naturality (chartRings s) h) f

/-- The sections over a chart. -/
def ChartSections : Type :=
  Γ(E, openChart M)

namespace ChartSections

variable {E M} {N : ChartSet s}

instance : AddCommGroup (ChartSections E M) :=
  inferInstanceAs (AddCommGroup Γ(E, openChart M))

instance : Module (Functions M.1) (ChartSections E M) :=
  Module.compHom Γ(E, openChart M) (chartFunctions M).toRingHom

instance : Module ℂ (ChartSections E M) :=
  Module.compHom _ (algebraMap ℂ (Functions M.1))

instance : IsScalarTower ℂ (Functions M.1) (ChartSections E M) where
  smul_assoc c f m := by
    rw [Algebra.smul_def, mul_smul]
    rfl

/-- The action of the numbers in terms of the constant functions. -/
theorem complex_smul_eq (c : ℂ) (m : ChartSections E M) : c • m = (show ChartSections E M from
    constants (X := flagOver s) (openChart M) c • (show Γ(E, openChart M) from m)) := by
  rw [constants_openChart]
  rfl

variable (E) in
/-- The restriction of sections to a smaller chart. -/
def restrict (h : M ≤ N) : ChartSections E M →ₛₗ[(res h).toRingHom] ChartSections E N where
  toFun m := E.res (chart_mono _ h) m
  map_add' := res_add _
  map_smul' f m := (QuasicoherentCharts.res_smul' (chart_mono _ h) (chartFunctions M f)
    (show Γ(E, openChart M) from m)).trans
      (congrArg (· • (show Γ(E, openChart N) from _)) (fres_chartFunctions h f))

end ChartSections

/-! ### The representation -/

/-- The points of the torus separate its functions. -/
theorem eq_zero_of_torusPoint (f : Γ(torus.left, ⊤))
    (hf : ∀ τ : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ torus, τ.left.appTop f = 0) : f = 0 := by
  refine torusFunctionEquiv.injective (Subtype.ext (funext fun τ => ?_))
  rw [torusFunctionEquiv_apply, map_zero]
  exact (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom.hom (hf _)).trans (map_zero _)

/-- The charts cover the space of flags. -/
theorem exists_mem_openChart (x : flagScheme s) : ∃ M : ChartSet s, x ∈ openChart M :=
  TopologicalSpace.Opens.mem_iSup.1 ((iSup_chart (chartRings s)).ge trivial)

variable {E} [hE : E.IsQuasicoherent] (φ : SheafEquivariance torus (flagOver s) E)

/-- The torus acts on the sections over a chart. -/
theorem exists_chartRep : ∃ ρ : Representation ℂ (ℂˣ × ℂˣ) (ChartSections E M), ∀ τ m,
    ρ τ m = actionAtPoint φ.iso.hom (isStableOpen_openChart M) (torusPoint _ τ) m :=
  letI : Module ℂ Γ(E, openChart M) := inferInstanceAs (Module ℂ (ChartSections E M))
  ⟨pointRep (pt := fun τ => torusPoint _ τ) φ.iso.hom (isStableOpen_openChart M)
    (ChartSections.complex_smul_eq (E := E)) (map_one _)
    (fun σ τ => by rw [mul_comm, map_mul])
    (DFunLike.congr_fun (actionAtPoint_one_eq_id φ.iso_unit (isStableOpen_openChart M)))
    ((iso_cocycle_iff isField_sections eq_zero_of_torusPoint isStableOpen_openChart
      (isAffineOpen_chart _) exists_mem_openChart φ.iso).1 φ.iso_cocycle M), fun _ _ => rfl⟩

/-- The action of the torus on the sections over a chart: `τ m` is `x ↦ τ⁻¹ m(τ x)`, so that the
functions of degree `w` have the weight `w`. -/
def chartRep : Representation ℂ (ℂˣ × ℂˣ) (ChartSections E M) :=
  (exists_chartRep M φ).choose

theorem chartRep_apply (τ : ℂˣ × ℂˣ) (m : ChartSections E M) : chartRep M φ τ m =
    actionAtPoint φ.iso.hom (isStableOpen_openChart M) (torusPoint _ τ) m :=
  (exists_chartRep M φ).choose_spec τ m

/-- The action is algebraic. -/
theorem chartRep_mem_regularMaps (m : ChartSections E M) : (fun τ => chartRep M φ τ m) ∈
    regularMaps pointFunctions.range (ChartSections E M) := by
  let : Module ℂ Γ(E, openChart M) := inferInstanceAs (Module ℂ (ChartSections E M))
  have h := actionAtPoint_mem_regularMaps φ.iso.hom (isStableOpen_openChart M)
    (ChartSections.complex_smul_eq (E := E)) torusFunctionEquiv torusFunctionEquiv_apply
    (isAffineOpen_chart _ M) m
  simp only [chartRep_apply]
  exact h

/-- The action on the product of a function and a section. -/
theorem chartRep_smul (τ : ℂˣ × ℂˣ) (f : Functions M.1) (m : ChartSections E M) :
    chartRep M φ τ (f • m) = scale (subset_refl M.1) τ f • chartRep M φ τ m := by
  rw [chartRep_apply, chartRep_apply]
  exact (actionAtPoint_smul φ.iso.hom (isStableOpen_openChart M) (torusPoint _ τ)
    (chartFunctions M f) m).trans (congrArg (· • (show Γ(E, openChart M) from _))
      (appLE_chartFunctions τ M f))

/-- The action commutes with restriction. -/
theorem restrict_chartRep {M N : ChartSet s} (h : M ≤ N) (τ : ℂˣ × ℂˣ) (m : ChartSections E M) :
    ChartSections.restrict E h (chartRep M φ τ m) =
      chartRep N φ τ (ChartSections.restrict E h m) := by
  rw [chartRep_apply, chartRep_apply]
  exact res_actionAtPoint φ.iso.hom (isStableOpen_openChart M) (isStableOpen_openChart N) _
    (chart_mono _ h) m

end Supplements.HilbertKTheory

end
