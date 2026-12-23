/-
The meridian of the core of the solid torus.
-/
import Canon.Lemmas.Checks.RibbonGraph.Meridian.FreelyHomotopic
import Canon.Lemmas.FurtherTheory.HandlebodySpine.SolidTorus
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Lemmas.SingularCohomology.One

/-!
# The meridian of the core of the solid torus

The core of the solid torus as a ribbon graph of the manifold.  Pushed to the boundary torus, its
meridians are freely homotopic to the boundary of a disc of the solid torus.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB CategoryTheory MonoidalCategory Set Function Filter AlgebraicTopology

noncomputable section

universe v u

namespace FurtherTheory.SolidTorus

/-! ### Coordinates -/

/-- The position of a point of the solid torus across and along it. -/
def coords (x : solid.carrier) : ℂ × Circle := (val (solidProd x).1, (solidProd x).2)

/-- The position of a point depends continuously on it. -/
theorem continuous_coords : Continuous coords :=
  (isStandardDisc_val.1.continuous.comp solidProd.continuous.fst).prodMk solidProd.continuous.snd

/-- The position of a point of the tube. -/
theorem coords_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ tube) :
    coords (chart p) = (across p, PlanarDomain.dir (around p)) := by
  rw [coords, chart, solidProd.apply_symm_apply, val_point (le_of_lt hp)]

/-- The position of a point of the boundary. -/
theorem coords_outEnd (p : flatTorusExtended.surface.carrier) :
    coords (solid.outEnd p) = (((torusProd p).1 : ℂ), (torusProd p).2) := by
  have h : solidProd (solid.outEnd p) = (disc.outCollar (Manifold.halfLineMk 0, (torusProd p).1),
      (torusProd p).2) :=
    toProd_outCollar_prodCircleBordism disc CircleChart.empty.prod CircleChart.empty.isProd.1
      CircleChart.flat.prod CircleChart.flat.isProd.1 _ _
  rw [coords, h]
  exact Prod.ext ((isStandardDisc_val.2.2 _).trans (by simp [Manifold.halfLineMk])) rfl

/-! ### The core -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The core of the solid torus, coloured by `X`, drawn in the manifold. -/
def coreDrawing (X : C) : InManifold.Drawing C solid.orientation :=
  InManifold.Drawing.mk (Diagram.roundAnnulus X true) tube chart isOpen_tube
    (by
      rw [Diagram.roundAnnulus_support]
      rintro _ ⟨s, rfl⟩
      simp [tube, across_roundStrand])
    (fun _ hp => (contMDiffAt_chart hp).contMDiffWithinAt) injOn_chart
    fun _ hp => preservesAt_chart hp

/-- The core of the solid torus, coloured by `X`, as a ribbon graph of the manifold. -/
abbrev core (X : C) : InManifold C solid.orientation := (coreDrawing X).graph

/-- The core is the graph of the solid torus with its core. -/
theorem figure_core (X : C) (w : ℤ) : (core X).figure = (solidTorus X w).graph.figure := by
  have hcube : ({z ∈ (Diagram.roundAnnulus X true).figure.1 | z.1 ∈ openCube},
      (Diagram.roundAnnulus X true).figure.2) = (Diagram.roundAnnulus X true).figure := by
    refine Prod.ext (Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩) rfl
    have h : z.1 ∈ (Diagram.roundAnnulus X true).support := by
      rw [Diagram.support_eq_figure]
      exact Or.inl ⟨z, hz, rfl⟩
    rw [Diagram.roundAnnulus_support] at h
    obtain ⟨s, hs⟩ := h
    exact hs ▸ roundStrand_mem_openCube s
  have hne : tube.Nonempty := ⟨roundStrand 0, by simp [tube, across_roundStrand]⟩
  show _ = ⨆ _ : tube.Nonempty, Figure.image (𝓡∂ (2 + 1)) chart
    ({z ∈ (Diagram.roundAnnulus X true).figure.1 | z.1 ∈ openCube},
      (Diagram.roundAnnulus X true).figure.2)
  rw [iSup_pos hne, hcube]
  rfl

/-- The points of the core. -/
theorem mem_support_core_iff (X : C) (x : solid.carrier) :
    x ∈ (core X).support ↔ (coords x).1 = 0 := by
  rw [core, (coreDrawing X).support_graph]
  show x ∈ chart '' (Diagram.roundAnnulus X true).support ↔ _
  rw [Diagram.roundAnnulus_support]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [coords_chart (by simp [tube, across_roundStrand]), across_roundStrand]
  · intro h
    obtain ⟨t, ht⟩ := Circle.exp_surjective (solidProd x).2
    refine ⟨_, ⟨t / (2 * Real.pi), rfl⟩, solidProd.injective ?_⟩
    show solidProd (solidProd.symm _) = _
    rw [solidProd.apply_symm_apply, across_roundStrand, dir_around_roundStrand,
      mul_div_cancel₀ _ (by positivity), ht, ← show val (solidProd x).1 = 0 from h, point_val]
    rfl

/-! ### The meridian -/

/-- The projection of the complement of the core to the boundary torus. -/
def toTorus (X : C) : C(↥((core X).support)ᶜ, flatTorusExtended.surface.carrier) :=
  ⟨fun x => torusProd.symm (PlanarDomain.dir (coords x.1).1, (coords x.1).2),
    torusProd.symm.continuous.comp ((continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (f := fun x : ↥((core X).support)ᶜ => (coords x.1).1)
        (PlanarDomain.contMDiffAt_dir fun h =>
          x.2 ((mem_support_core_iff X x.1).2 h)).continuousAt
        (continuous_coords.fst.comp continuous_subtype_val).continuousAt).prodMk
      (continuous_coords.snd.comp continuous_subtype_val))⟩

/-- The projection fixes the boundary torus. -/
theorem toTorus_eq (X : C) {x : ↥((core X).support)ᶜ} {p : flatTorusExtended.surface.carrier}
    (h : (x : solid.carrier) = solid.outEnd p) : toTorus X x = p := by
  refine torusProd.injective ((torusProd.apply_symm_apply _).trans ?_)
  rw [h, coords_outEnd]
  exact Prod.ext (by simpa using PlanarDomain.dir_mul_coe one_pos (torusProd p).1) rfl

/-- The boundary of a disc of the solid torus, on the boundary torus. -/
def rim : C(Circle, flatTorusExtended.surface.carrier) :=
  ⟨fun z => torusProd.symm (z, 1), torusProd.symm.continuous.comp (by fun_prop)⟩

/-- The core has a small round meridian. -/
theorem exists_isMeridian_core (X : C) :
    ∃ μ : C(Circle, ↥((core X).support)ᶜ),
      (core X).IsMeridian ((coreDrawing X).edge (0 : Fin 1)) μ ∧ ∀ z,
        coords (μ z : solid.carrier) = ((1 / 4 : ℝ) * (z : ℂ), Circle.exp Real.pi) := by
  have hplace : ∀ x y : ℝ, roundStrand (1 / 2) + x • ((-1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
      y • ((0, 0, -1 / 4) : ℝ × ℝ × ℝ) = place (x / 4, y / 4, Real.pi) := fun x y => by
    have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    rw [roundStrand, place, h, Real.cos_pi, Real.sin_pi]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  have hsq : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → -1 < x / 4 ∧
      ‖((x / 4 : ℝ) : ℂ) + ((y / 4 : ℝ) : ℂ) * Complex.I‖ < 1 := fun x y h => by
    have hx : -1 ≤ x := by nlinarith
    refine ⟨by linarith, ?_⟩
    rw [Complex.norm_add_mul_I, Real.sqrt_lt' one_pos]
    nlinarith
  have htube : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      place (x / 4, y / 4, Real.pi) ∈ tube := fun x y h => by
    show ‖across _‖ < 1
    rw [across_place (hsq x y h).1]
    exact (hsq x y h).2
  have hdisc : (coreDrawing X).diagram.IsMeridianDisc (0 : Fin 1) (roundStrand (1 / 2))
      (-1 / 16, 0, 0) (0, 0, -1 / 4) := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl, fun x y hxy h => ?_, ?_⟩
    · rw [hplace] at h
      obtain ⟨s, hs⟩ := (Diagram.roundAnnulus_support X true).subset h
      have h1 := across_place (hsq x y hxy).1 (q := (x / 4, y / 4, Real.pi))
      rw [← hs, across_roundStrand] at h1
      exact ⟨by simpa using (congrArg Complex.re h1).symm,
        by simpa using (congrArg Complex.im h1).symm⟩
    · have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
      show 0 < det3 _ _ (outward true • deriv roundStrand (1 / 2))
      rw [deriv_roundStrand, h, Real.cos_pi, Real.sin_pi]
      simp [det3, outward]
      linarith [Real.pi_pos]
  obtain ⟨μ, hμ, hμz⟩ := (coreDrawing X).exists_isMeridian_of_isMeridianDisc hdisc fun x y h => by
    rw [hplace]
    exact htube x y h
  refine ⟨μ, hμ, fun z => ?_⟩
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
    have := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    nlinarith
  rw [hμz, hplace]
  show coords (chart _) = _
  rw [coords_chart (htube _ _ hz), across_place (hsq _ _ hz).1, dir_around_place (hsq _ _ hz).1]
  refine Prod.ext ?_ rfl
  conv_rhs => rw [← Complex.re_add_im (z : ℂ)]
  push_cast
  ring

/-- A closed curve of the boundary torus that is freely homotopic to a meridian of the core is
freely homotopic to the boundary of a disc. -/
theorem homotopic_rim_of_isMeridian {X : C} {e : Set solid.carrier}
    {μ ν : C(Circle, ↥((core X).support)ᶜ)} (h : (core X).IsMeridian e μ) (hμν : μ.Homotopic ν)
    {γ : C(Circle, flatTorusExtended.surface.carrier)}
    (hν : ∀ z, (ν z : solid.carrier) = solid.outEnd (γ z)) : γ.Homotopic rim := by
  obtain rfl : (toTorus X).comp ν = γ := ContinuousMap.ext fun z => toTorus_eq X (hν z)
  obtain ⟨μ₀, h₀, hμ₀⟩ := exists_isMeridian_core X
  obtain ⟨Y, hY⟩ := h.exists_isEdge
  obtain ⟨ρ, rfl, -⟩ := (coreDrawing X).isEdge_iff.1 hY
  obtain rfl : ρ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine ((ContinuousMap.Homotopic.refl (toTorus X)).comp
    (hμν.symm.trans (Checks.RibbonGraph.homotopic_of_isMeridian h h₀))).trans
    ⟨⟨⟨fun q => torusProd.symm (q.2, Circle.exp (Real.pi * (1 - q.1))),
      torusProd.symm.continuous.comp (by fun_prop)⟩, fun z => ?_, fun z => ?_⟩⟩
  · show torusProd.symm _ = torusProd.symm _
    rw [hμ₀]
    refine congrArg torusProd.symm (Prod.ext ?_ (by simp))
    exact (PlanarDomain.dir_mul_coe (by norm_num) z).symm
  · show torusProd.symm _ = torusProd.symm _
    simp

/-! ### Classes of the boundary torus -/

variable {A : Type*} [AddCommGroup A]

/-- The value of a class on a closed curve is read on the circle. -/
theorem evalLoop_circleLoop {Y : Type} [TopologicalSpace Y] (γ : C(Circle, Y))
    (c : singularCohomologyB ℤ Y A 1) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop γ) c =
      singularCohomologyOneCircle ℤ A (singularCohomologyB.map ℤ A 1 γ c) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  rw [singularCohomologyB.map_mk, singularCohomologyOneCircle_mk, singularCohomologyB.evalLoop_mk]
  refine congrArg φ.1 (Eq.symm ?_)
  rw [SingularSimplex.toSSet_map_ofPath]
  refine SingularSimplex.ext_toMap fun t => ?_
  rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
  show γ (Circle.exp _) = γ (Circle.exp _)
  congr 2
  push_cast
  ring

/-- Freely homotopic closed curves have the same value. -/
theorem evalLoop_eq_of_homotopic {Y : Type} [TopologicalSpace Y] {γ γ' : C(Circle, Y)}
    (h : γ.Homotopic γ') (c : singularCohomologyB ℤ Y A 1) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop γ) c =
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop γ') c := by
  rw [evalLoop_circleLoop, evalLoop_circleLoop, singularCohomologyB.map_eq_of_homotopic ℤ A 1 h]

/-- A class of the boundary torus may take any value on the boundary of a disc. -/
theorem exists_evalLoop_rim_eq (a : A) :
    ∃ c : singularCohomologyB ℤ flatTorusExtended.surface.carrier A 1,
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop rim) c = a := by
  let p : C(flatTorusExtended.surface.carrier, Circle) :=
    ⟨fun x => (torusProd x).1, torusProd.continuous.fst⟩
  have hp : p.comp rim = ContinuousMap.id Circle := ContinuousMap.ext fun z =>
    congrArg Prod.fst (torusProd.apply_symm_apply (z, 1))
  refine ⟨singularCohomologyB.map ℤ A 1 p ((singularCohomologyOneCircle ℤ A).symm a), ?_⟩
  rw [evalLoop_circleLoop, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hp,
    singularCohomologyB.map_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

end FurtherTheory.SolidTorus
