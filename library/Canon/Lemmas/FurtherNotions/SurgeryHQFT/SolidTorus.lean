/-
The solid torus as a cobordism from the empty surface to the torus.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherNotions.SurgeryHQFT.OutEndSign

/-!
# The solid torus

The solid torus fills the flat torus.  A class of the torus extends over it if it vanishes on the
meridian, so the Lagrangian subspace of the filling is the line of one winding class.

## Main definitions

* `FurtherNotions.SurgeryHQFT.cobordismOf`: a collared bordism from an empty surface, as an
  X-cobordism.
* `FurtherNotions.SurgeryHQFT.solidTorus`: the solid torus.

## Main results

* `FurtherNotions.SurgeryHQFT.range_map_solidTorusEnd`: the classes of the torus that extend.
-/

open Set HQFT DefectTQFT AlgebraicTopology
open scoped Manifold ContDiff

universe v

noncomputable section

namespace FurtherNotions.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- A collared bordism from an empty surface, with chart signs and base points for the surface at
its outgoing end and a map to the target, as an X-cobordism. -/
def cobordismOf {E N : BordismB.ClosedOrientedManifold 2} [IsEmpty E.carrier] (V : BordismB E N)
    (s : ManifoldOrientation (𝓡 2) N.carrier) (hs : s.toOrientation = N.orientation)
    (B : Set N.carrier) (hB : ∀ m : N.carrier, ∃! p, p ∈ B ∧ p ∈ connectedComponent m)
    (g : C(V.carrier, X)) (hg : ∀ p ∈ B, g (V.outEnd p) = x) : XCobordism.{0} X x 2 where
  W := V.carrier
  orientation := SphereCobordism.ofOrientation V.orientation
  base₀ := SphereCobordism.emptySurface
  base₁ := { M := N.carrier, orientation := s, basepoints := B, existsUnique_basepoint := hB }
  incl₀ e := isEmptyElim e
  incl₁ := V.outEnd
  isClosedEmbedding₀ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  isClosedEmbedding₁ := V.outEnd.continuous.isClosedEmbedding fun a b h =>
    congrArg Prod.snd (V.injective_outCollar h)
  contMDiff₀ e := isEmptyElim e
  contMDiff₁ := V.contMDiff_outEnd
  disjoint_range := by simp [Set.range_eq_empty]
  range_union := by
    refine Eq.trans ?_ V.boundary_eq.symm
    ext w
    constructor
    · rintro (⟨e, -⟩ | ⟨y, rfl⟩)
      · exact isEmptyElim e
      · exact Or.inr ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    · rintro (⟨p, -, -⟩ | ⟨⟨u, y⟩, hu, rfl⟩)
      · exact isEmptyElim p.2
      · refine Or.inr ⟨y, ?_⟩
        obtain rfl : u = Manifold.halfLineMk 0 := by
          rw [← Manifold.halfLineMk_coord u]
          exact congrArg Manifold.halfLineMk hu
        rfl
  orientation₀ e := isEmptyElim e
  orientation₁ m := boundaryOrientationDet_outEnd_pos V s hs m
  charMap := g
  charMap_basepoint₀ e := isEmptyElim e
  charMap_basepoint₁ := hg

/-- The chart signs of the torus are those of its standard orientation. -/
theorem toOrientation_torus :
    SurfaceModel.torus.orientation.toOrientation = BordismB.flatTorus.orientation := by
  have h : ∀ (o : ManifoldOrientation (𝓡 2) (Manifold.FlatTorus 2)), (∀ p, o.sign p = 1) →
      ∀ p, o.toOrientation.toFun p = (Manifold.FlatTorus.orientation 2).toFun p := fun o h p =>
    (if_pos (h p)).trans (Module.Basis.orientation_reindex _ _)
  exact Manifold.Orientation.ext (h _ fun _ => rfl)

/-- The solid torus `D² × S¹` as a bordism from the empty surface to the flat torus. -/
def solidTorusBordism : BordismB (BordismB.ClosedOrientedManifold.empty 2) BordismB.flatTorus :=
  (BordismB.CircleChart.empty.bordism BordismB.CircleChart.flat BordismB.disc).toBordismB

variable (x) in
/-- The solid torus with the constant map. -/
def solidTorus : XCobordism.{0} X x 2 :=
  cobordismOf solidTorusBordism SurfaceModel.torus.orientation toOrientation_torus
    SurfaceModel.torus.basepoints SurfaceModel.torus.existsUnique_basepoint
    (ContinuousMap.const _ x) fun _ _ => rfl

theorem xBase₁_solidTorus : (solidTorus x).xBase₁ = SurfaceModel.torusX x := rfl

/-- The boundary of the solid torus. -/
def solidTorusEnd : C(Manifold.FlatTorus 2, solidTorusBordism.carrier) :=
  solidTorusBordism.outEnd

/-- The meridian bounds a disc in the solid torus. -/
theorem exists_solidTorusEnd_comp_circleSlice :
    ∃ (f : C(Circle, BordismB.disc.carrier)) (i : C(BordismB.disc.carrier,
      solidTorusBordism.carrier)), solidTorusEnd.comp Manifold.FlatTorus.circleSlice = i.comp f := by
  let T := BordismB.CircleBordism.toProd BordismB.disc
  refine ⟨BordismB.disc.outEnd, ⟨fun d => T.symm (d, 1),
    T.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩, ContinuousMap.ext fun z => ?_⟩
  have h := BordismB.toProd_outCollar_prodCircleBordism BordismB.disc
    BordismB.CircleChart.empty.prod BordismB.CircleChart.empty.isProd.1
    BordismB.CircleChart.flat.prod BordismB.CircleChart.flat.isProd.1 (Manifold.halfLineMk 0)
    (Manifold.FlatTorus.circleSlice z)
  have hz : Manifold.FlatTorus.circleProd (Manifold.FlatTorus.circleSlice z) = (z, 1) :=
    Manifold.FlatTorus.circleProd.apply_symm_apply (z, 1)
  refine T.injective (h.trans (Eq.trans ?_ (T.apply_symm_apply _).symm))
  exact congrArg (fun q : Circle × Circle =>
    (BordismB.disc.outCollar (Manifold.halfLineMk 0, q.1), q.2)) hz

/-- The classes of the torus that extend over the solid torus are those that vanish on the
meridian. -/
theorem range_map_solidTorusEnd : LinearMap.range (singularCohomologyB.map ℝ ℝ 1 solidTorusEnd) =
    Submodule.span ℝ {Manifold.FlatTorus.windingClassTwo ℝ} := by
  have hle : LinearMap.range (singularCohomologyB.map ℝ ℝ 1 solidTorusEnd) ≤
      Submodule.span ℝ {Manifold.FlatTorus.windingClassTwo ℝ} := by
    rw [← Manifold.FlatTorus.ker_map_circleSlice]
    rintro _ ⟨c, rfl⟩
    obtain ⟨f, i, hi⟩ := exists_solidTorusEnd_comp_circleSlice
    have := BordismB.SolidTorus.contractibleSpace_disc
    have hs : Subsingleton (singularCohomologyB ℝ BordismB.disc.carrier ℝ 1) :=
      subsingleton_singularCohomology_of_contractibleSpace (X := BordismB.disc.carrier) _ _
        one_ne_zero
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hi,
      singularCohomologyB.map_comp, LinearMap.comp_apply,
      Subsingleton.elim (singularCohomologyB.map ℝ ℝ 1 i c) 0, map_zero]
  have : IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier := inferInstance
  obtain ⟨β, hβ, hL⟩ := BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty
    (BordismB.ClosedOrientedManifold.empty 2) ⊤
  have key := solidTorusBordism.isLagrangianB_pushLagrangian hβ
    (BordismB.isIntersectionForm_flatTorus_periodForm ℝ) hL
  rw [BordismB.pushLagrangian, Submodule.comap_top, Submodule.map_top] at key
  exact le_antisymm hle (key.2 _ hle (Manifold.FlatTorus.isLagrangian_periodForm_span_singleton
    (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ)).1)

end FurtherNotions.SurgeryHQFT
