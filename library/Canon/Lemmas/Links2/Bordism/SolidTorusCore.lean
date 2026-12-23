/-
The solid torus as a bordism from the empty surface to the torus, with a tube around its core.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.Surface.Circle
import Canon.Published2.SolidTori.Longitude
import Canon.Topology.Knot.Isotopy.CircleLoop

/-!
# The solid torus as a bordism

The product `D² × S¹` is a bordism from the empty surface to the flat torus.  It contains the
smaller solid torus of the points `(w, z)` with `|w| ≤ 1 / 2`, whose core is `{0} × S¹`.
-/

open Metric AlgebraicTopology BordismB
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Bordism.SolidTorus

/-- The value of a class on a closed curve is read on the circle. -/
theorem evalLoop_circleLoop {X : Type} [TopologicalSpace X] (γ : C(Circle, X))
    (a : singularCohomologyB ℝ X ℝ 1) :
    singularCohomologyB.evalLoop ℝ ℝ γ.circleLoop a =
      singularCohomologyOneCircle ℝ ℝ (singularCohomologyB.map ℝ ℝ 1 γ a) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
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
theorem evalLoop_eq_of_homotopic {X : Type} [TopologicalSpace X] {γ γ' : C(Circle, X)}
    (h : γ.Homotopic γ') (a : singularCohomologyB ℝ X ℝ 1) :
    singularCohomologyB.evalLoop ℝ ℝ γ.circleLoop a =
      singularCohomologyB.evalLoop ℝ ℝ γ'.circleLoop a := by
  rw [evalLoop_circleLoop, evalLoop_circleLoop, singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 h]

/-- The value of a pulled back class on a closed curve is that of the class on the image. -/
theorem evalLoop_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (γ : C(Circle, X)) (a : singularCohomologyB ℝ Y ℝ 1) :
    singularCohomologyB.evalLoop ℝ ℝ γ.circleLoop (singularCohomologyB.map ℝ ℝ 1 f a) =
      singularCohomologyB.evalLoop ℝ ℝ (f.comp γ).circleLoop a := by
  rw [evalLoop_circleLoop, evalLoop_circleLoop, singularCohomologyB.map_comp, LinearMap.comp_apply]

/-- A closed curve that extends to the disc has the value zero. -/
theorem evalLoop_eq_zero {X : Type} [TopologicalSpace X] (d : C(closedBall (0 : ℂ) 1, X))
    (a : singularCohomologyB ℝ X ℝ 1) :
    singularCohomologyB.evalLoop ℝ ℝ (d.comp Circle.toClosedBall).circleLoop a = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := Circle.contractibleSpace_closedBall
  rw [← evalLoop_map, (subsingleton_singularCohomology_one (R := ℝ) (X := closedBall (0 : ℂ) 1)
    (A := ℝ)).elim (singularCohomologyB.map ℝ ℝ 1 d a) 0, map_zero]

/-- The class of a map to the circle, the pull-back of the generator, counts turns. -/
theorem evalLoop_turns {X : Type} [TopologicalSpace X] (f : C(X, Circle)) (γ : C(Circle, X)) (n : ℤ)
    (h : ∀ z, f (γ z) = z ^ n) :
    singularCohomologyB.evalLoop ℝ ℝ γ.circleLoop
      (singularCohomologyB.map ℝ ℝ 1 f ((singularCohomologyOneCircle ℝ ℝ).symm 1)) = n := by
  have e : f.comp γ = Circle.zpowMap n := ContinuousMap.ext h
  rw [evalLoop_map, evalLoop_circleLoop, e, singularCohomologyOneCircle_map_zpow,
    LinearEquiv.apply_symm_apply, zsmul_one]

/-- The standard model of the disc. -/
def discVal : disc.carrier → ℂ := (Classical.choose_spec exists_isStandardDisc).choose

/-- The standard model of the disc has the properties that define it. -/
theorem isStandardDisc_discVal : IsStandardDisc disc discVal :=
  (Classical.choose_spec exists_isStandardDisc).choose_spec

/-- The disc is homeomorphic to the closed unit disc of the plane. -/
def discHomeo : disc.carrier ≃ₜ closedBall (0 : ℂ) 1 :=
  (isStandardDisc_discVal.1.2.1.continuous.isClosedEmbedding
    isStandardDisc_discVal.1.1).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr isStandardDisc_discVal.2.1)

/-- The circle goes to the boundary of the unit disc. -/
theorem discHomeo_outEnd (z : Circle) : (discHomeo (disc.outEnd z) : ℂ) = z := by
  refine (isStandardDisc_discVal.2.2 _).trans ?_
  simp [Manifold.halfLineMk]

/-- The solid torus `D² × S¹` as a bordism from the empty surface to the flat torus. -/
abbrev solidTorus : BordismB (ClosedOrientedManifold.empty 2) flatTorus :=
  (CircleChart.empty.bordism CircleChart.flat disc).toBordismB

/-- The solid torus is the product of the unit disc and the circle. -/
def solidTorusHomeo : solidTorus.carrier ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
  (CircleBordism.toProd disc).toHomeomorph.trans (discHomeo.prodCongr (Homeomorph.refl Circle))

/-- The flat torus is the boundary of the solid torus: the point with the angles `(u, z)` goes to
the point `(u, z)` of `S¹ × S¹`. -/
theorem solidTorusHomeo_outEnd (u z : Circle) :
    solidTorusHomeo (solidTorus.outEnd (Manifold.FlatTorus.circleProd.symm (u, z))) =
      (Circle.toClosedBall u, z) := by
  have h := toProd_outCollar_prodCircleBordism disc CircleChart.empty.prod CircleChart.empty.isProd.1
    CircleChart.flat.prod CircleChart.flat.isProd.1 (Manifold.halfLineMk 0)
    (Manifold.FlatTorus.circleProd.symm (u, z))
  have h2 : CircleChart.flat.prod (Manifold.FlatTorus.circleProd.symm (u, z)) = (u, z) :=
    Manifold.FlatTorus.circleProd.apply_symm_apply _
  rw [h2] at h
  refine (congrArg (Prod.map discHomeo id) h).trans ?_
  exact Prod.ext (Subtype.ext (discHomeo_outEnd u)) rfl

/-- The solid torus of half the radius around the core `{0} × S¹`. -/
def tube (_ : Unit) (p : Circle × closedBall (0 : ℂ) 1) : solidTorus.carrier :=
  solidTorusHomeo.symm (⟨(p.2 : ℂ) / 2, by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 p.2.2]⟩, p.1)

/-- The solid torus of half the radius is embedded. -/
theorem isDisjointFamily_tube : Published2.SolidTori.IsDisjointFamily tube where
  isEmbedding i := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    refine (Continuous.isClosedEmbedding ?_ fun p q h => ?_).isEmbedding
    · exact solidTorusHomeo.symm.continuous.comp (by fun_prop)
    · have h1 := solidTorusHomeo.symm.injective h
      have h2 := congrArg Subtype.val (congrArg Prod.fst h1)
      exact Prod.ext (congrArg Prod.snd h1) (Subtype.ext (by simpa using h2))
  disjoint i j hij := (hij (Subsingleton.elim i j)).elim

/-- The complement of the core consists of the points `(w, z)` with `w ≠ 0`. -/
theorem mem_coresComplement_tube (x : solidTorus.carrier) :
    x ∈ Published2.SolidTori.coresComplement tube ↔ ((solidTorusHomeo x).1 : ℂ) ≠ 0 := by
  refine not_congr ⟨fun h => ?_, fun h => Set.mem_iUnion.2 ⟨(), (solidTorusHomeo x).2, ?_⟩⟩
  · obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.1 h
    simp [tube]
  · refine (Homeomorph.symm_apply_eq _).2 (Prod.ext (Subtype.ext ?_) rfl)
    simp [h]

/-- The boundary of the solid torus does not meet the core. -/
theorem outEnd_mem_coresComplement (y : flatTorus.carrier) :
    solidTorus.outEnd y ∈ Published2.SolidTori.coresComplement tube := by
  rw [mem_coresComplement_tube, ← Manifold.FlatTorus.circleProd.symm_apply_apply y]
  obtain ⟨u, z⟩ := Manifold.FlatTorus.circleProd y
  rw [solidTorusHomeo_outEnd]
  exact Circle.coe_ne_zero u

/-- The map `(w, z) ↦ w / |w|` from the complement of the core to the circle. -/
def around : C(Published2.SolidTori.coresComplement tube, Circle) :=
  Circle.ofNonzero.comp ⟨fun x => ⟨(solidTorusHomeo x).1, (mem_coresComplement_tube x).1 x.2⟩,
    by fun_prop⟩

/-- The map `(w, z) ↦ z` from the complement of the core to the circle. -/
def along : C(Published2.SolidTori.coresComplement tube, Circle) :=
  ⟨fun x => (solidTorusHomeo x).2, by fun_prop⟩

/-- The map `around` in terms of the disc coordinate. -/
theorem around_eq (x : Published2.SolidTori.coresComplement tube) (r : ℝ) (hr : 0 < r) (u : Circle)
    (h : ((solidTorusHomeo x).1 : ℂ) = r * u) : around x = u := by
  refine Circle.ext ?_
  show ((solidTorusHomeo x).1 : ℂ) / ‖((solidTorusHomeo x).1 : ℂ)‖ = u
  rw [h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')

/-- The meridian turns once around the core. -/
theorem around_meridian (u : Circle) :
    around (Published2.SolidTori.meridian isDisjointFamily_tube () 1 u) = u :=
  around_eq _ (1 / 2) (by norm_num) u <|
    (congrArg (fun q => (q.1 : ℂ)) (solidTorusHomeo.apply_symm_apply _)).trans (by push_cast; ring)

/-- The meridian does not run along the core. -/
theorem along_meridian (u : Circle) :
    along (Published2.SolidTori.meridian isDisjointFamily_tube () 1 u) = 1 :=
  congrArg Prod.snd (solidTorusHomeo.apply_symm_apply _)

/-- The longitude does not turn around the core. -/
theorem around_longitude (z : Circle) :
    around (Published2.SolidTori.longitude isDisjointFamily_tube () 1 z) = 1 :=
  around_eq _ (1 / 2) (by norm_num) 1 <|
    (congrArg (fun q => (q.1 : ℂ)) (solidTorusHomeo.apply_symm_apply _)).trans (by push_cast; ring)

/-- The longitude runs once along the core. -/
theorem along_longitude (z : Circle) :
    along (Published2.SolidTori.longitude isDisjointFamily_tube () 1 z) = z :=
  congrArg Prod.snd (solidTorusHomeo.apply_symm_apply _)

/-- The boundary of a disc `D² × {1}`, on the flat torus. -/
def rim : C(Circle, flatTorus.carrier) :=
  ⟨fun u => Manifold.FlatTorus.circleProd.symm (u, 1),
    Manifold.FlatTorus.circleProd.symm.continuous.comp (by fun_prop)⟩

/-- The circle `{1} × S¹` on the flat torus. -/
def fibre : C(Circle, flatTorus.carrier) :=
  ⟨fun z => Manifold.FlatTorus.circleProd.symm (1, z),
    Manifold.FlatTorus.circleProd.symm.continuous.comp (by fun_prop)⟩

/-- The inclusion of the boundary into the complement of the core. -/
def boundary : C(flatTorus.carrier, Published2.SolidTori.coresComplement tube) :=
  ⟨fun y => ⟨solidTorus.outEnd y, outEnd_mem_coresComplement y⟩,
    solidTorus.outEnd.continuous.subtype_mk _⟩

/-- The boundary of a disc turns once around the core. -/
theorem around_rim (u : Circle) : around (boundary (rim u)) = u :=
  around_eq _ 1 one_pos u <|
    (congrArg (fun q => (q.1 : ℂ)) (solidTorusHomeo_outEnd u 1)).trans (by simp [Circle.toClosedBall])

/-- The circles of the boundary torus shrink to those of the tube. -/
theorem homotopic_boundary (γ : C(Circle, Circle × Circle))
    (b : C(Circle, flatTorus.carrier)) (hb : ∀ z, b z = Manifold.FlatTorus.circleProd.symm (γ z))
    (m : C(Circle, Published2.SolidTori.coresComplement tube))
    (hm : ∀ z, (m z : solidTorus.carrier) = tube () ((γ z).2, Circle.toClosedBall (γ z).1)) :
    (boundary.comp b).Homotopic m := by
  have hr (s : unitInterval) : 0 < 1 - (s : ℝ) / 2 := by linarith [s.2.2]
  have hball (s : unitInterval) (u : Circle) :
      ((1 - (s : ℝ) / 2 : ℝ) : ℂ) * u ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hr s).le]
    linarith [s.2.1]
  refine ⟨⟨⟨fun q => ⟨solidTorusHomeo.symm (⟨_, hball q.1 (γ q.2).1⟩, (γ q.2).2), ?_⟩, ?_⟩,
    fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
  · rw [mem_coresComplement_tube, solidTorusHomeo.apply_symm_apply]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hr q.1).ne') (Circle.coe_ne_zero _)
  · exact Continuous.subtype_mk (solidTorusHomeo.symm.continuous.comp (by fun_prop)) _
  · refine (Homeomorph.symm_apply_eq _).2 (Eq.symm ?_)
    show solidTorusHomeo (solidTorus.outEnd (b z)) = _
    rw [hb, solidTorusHomeo_outEnd]
    exact Prod.ext (Subtype.ext (by simp [Circle.toClosedBall])) rfl
  · rw [hm]
    refine congrArg solidTorusHomeo.symm (Prod.ext (Subtype.ext ?_) rfl)
    simp [Circle.toClosedBall]
    ring

end Published2.Bordism.SolidTorus
