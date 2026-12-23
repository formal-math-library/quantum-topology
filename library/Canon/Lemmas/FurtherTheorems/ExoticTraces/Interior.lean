/-
The interiors of knot traces and diffeomorphisms between them.
-/
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Kirby.ExoticTrace.CocoreSurface.CoreClass
import Canon.Lemmas.Kirby.ExoticTrace.TraceTopology.Basic
import Canon.Lemmas.Kirby.KnotTraceData
import Canon.Lemmas.Kirby.ZeroTrace.Boundary
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# The interior of a knot trace

The interior of a knot trace is a connected manifold without boundary that is not compact, and its
inclusion is a homotopy equivalence.  So a diffeomorphism between the interiors of two traces
carries an embedded sphere that generates the second homology to one that does so too.

## Main results

* `FurtherTheorems.ExoticTraces.connectedSpace_interior`, `boundarylessManifold_interior` and
  `noncompactSpace_interior`: the interior is an open manifold.
* `FurtherTheorems.ExoticTraces.surjective_homologyMap_interiorSphereMap`: spheres that generate the
  second homology are carried to such spheres.
-/

open AlgebraicTopology Function Metric Set TopologicalSpace
open Kirby Kirby.ExoticTrace
open scoped ContDiff ContinuousMap Manifold

noncomputable section

namespace FurtherTheorems.ExoticTraces

section General

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  {U : Opens X}

/-- The interior of a manifold has no boundary. -/
theorem boundarylessManifold_interior (hU : (U : Set X) = (𝓡∂ n).interior X) :
    BoundarylessManifold (𝓡∂ n) U :=
  ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hU.le x.2)⟩

variable [IsManifold (𝓡∂ n) ∞ X] [T2Space X] [CompactSpace X]

/-- The inclusion of the interior of a compact manifold is a homotopy equivalence. -/
theorem exists_homotopyEquiv_subtypeVal (hU : (U : Set X) = (𝓡∂ n).interior X) :
    ∃ e : ContinuousMap.HomotopyEquiv U X,
      e.toFun = (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) := by
  obtain ⟨e, he, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ n) (F := X)
  exact ⟨(Homeomorph.setCongr hU).toHomotopyEquiv.trans e, ContinuousMap.ext fun x => he _⟩

/-- The interior of a connected compact manifold is connected. -/
theorem connectedSpace_interior [PathConnectedSpace X] (hU : (U : Set X) = (𝓡∂ n).interior X) :
    ConnectedSpace U := by
  obtain ⟨e, -⟩ := exists_homotopyEquiv_subtypeVal hU
  have := e.pathConnectedSpace
  infer_instance

/-- The interior of a connected compact manifold with non-empty boundary is not compact. -/
theorem noncompactSpace_interior [PathConnectedSpace X] (hU : (U : Set X) = (𝓡∂ n).interior X)
    (hb : ((𝓡∂ n).boundary X).Nonempty) : NoncompactSpace U := by
  have := connectedSpace_interior hU
  refine not_compactSpace_iff.1 fun _ => ?_
  have hc : IsCompact (U : Set X) := isCompact_iff_compactSpace.2 ‹_›
  have h : (U : Set X) = univ :=
    IsClopen.eq_univ ⟨hc.isClosed, U.isOpen⟩ (nonempty_coe_sort.1 (inferInstance : Nonempty U))
  obtain ⟨x, hx⟩ := hb
  rw [← (𝓡∂ n).compl_interior, ← hU, h, compl_univ] at hx
  exact hx

end General

section Spheres

variable {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] {U : Opens W} {U' : Opens W'}

/-- A diffeomorphism between open subsets carries immersions to immersions. -/
theorem goodAt_diffeomorph_comp (Φ : U' ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ U) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : E → U'} {x : E} (h : GoodAt (fun y => (s y : W')) x) :
    GoodAt (fun y => (Φ (s y) : W)) x := by
  have hs : ContMDiffAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ s x := (ContMDiffAt.subtypeVal_comp_iff U' s x).1 h.1
  have hd : Injective (mfderiv 𝓘(ℝ, E) (𝓡∂ 4) s x) := by
    have e := h.2
    rw [show (fun y => (s y : W')) = Subtype.val ∘ s from rfl, mfderiv_comp x
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hs.mdifferentiableAt (by simp))] at e
    exact Injective.of_comp e
  have hΦ := Φ.contMDiff.contMDiffAt.comp x hs
  refine ⟨(ContMDiffAt.subtypeVal_comp_iff U (Φ ∘ s) x).2 hΦ, ?_⟩
  rw [show (fun y => (Φ (s y) : W)) = Subtype.val ∘ Φ ∘ s from rfl, mfderiv_comp x
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (hΦ.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val,
    mfderiv_comp x (Φ.mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp))]
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp hd

/-- A diffeomorphism between the interiors carries spheres to spheres. -/
def interiorSphereMap (hU : (U : Set W) = (𝓡∂ 4).interior W)
    (hU' : (U' : Set W') = (𝓡∂ 4).interior W') (Φ : U' ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ U)
    (S : InteriorSphere W') : InteriorSphere W where
  toFun x := Φ ⟨S.toFun x, hU'.ge (S.mem_interior x)⟩
  goodAt_coe z := goodAt_diffeomorph_comp Φ
    (s := fun z : ℂ => ⟨S.toFun z, hU'.ge (S.mem_interior z)⟩) (S.goodAt_coe z)
  goodAt_inf := goodAt_diffeomorph_comp Φ
    (s := fun z : ℂ => ⟨S.toFun (infChart z), hU'.ge (S.mem_interior _)⟩) S.goodAt_inf
  injective := Subtype.val_injective.comp (Φ.injective.comp fun _ _ h =>
    S.injective (congrArg Subtype.val h))
  mem_interior _ := hU.le (Φ _).2

variable [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W] [IsManifold (𝓡∂ 4) ∞ W']
  [T2Space W'] [CompactSpace W']

/-- A diffeomorphism between the interiors carries a sphere that generates the second homology to
one that does so too. -/
theorem surjective_homologyMap_interiorSphereMap (hU : (U : Set W) = (𝓡∂ 4).interior W)
    (hU' : (U' : Set W') = (𝓡∂ 4).interior W') (Φ : U' ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ U)
    {S : InteriorSphere W'} (hS : Surjective (HomologicalComplex.homologyMap
      (singularChainMap ℤ (⟨S.toFun, S.continuous⟩ : C(OnePoint ℂ, W'))) 2).hom) :
    Surjective (HomologicalComplex.homologyMap (singularChainMap ℤ
      (⟨(interiorSphereMap hU hU' Φ S).toFun, (interiorSphereMap hU hU' Φ S).continuous⟩ :
        C(OnePoint ℂ, W))) 2).hom := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_subtypeVal hU
  obtain ⟨e', he'⟩ := exists_homotopyEquiv_subtypeVal hU'
  have h {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
      Bijective (HomologicalComplex.homologyMap (singularChainMap ℤ e.toFun) 2).hom :=
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 e).bijective
  let σ : C(OnePoint ℂ, U') :=
    ⟨fun x => ⟨S.toFun x, hU'.ge (S.mem_interior x)⟩, S.continuous.subtype_mk _⟩
  have hσ : Surjective (HomologicalComplex.homologyMap (singularChainMap ℤ σ) 2).hom := by
    rw [show (⟨S.toFun, S.continuous⟩ : C(OnePoint ℂ, W')) = e'.toFun.comp σ by rw [he']; rfl,
      singularChainMap_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
      LinearMap.coe_comp] at hS
    exact hS.of_comp_left (h e').1
  rw [show (⟨(interiorSphereMap hU hU' Φ S).toFun, _⟩ : C(OnePoint ℂ, W)) =
      e.toFun.comp (Φ.toHomeomorph.toHomotopyEquiv.toFun.comp σ) by rw [he]; rfl,
    singularChainMap_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
    LinearMap.coe_comp, singularChainMap_comp, HomologicalComplex.homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.coe_comp]
  exact (h e).2.comp ((h _).2.comp hσ)

end Spheres

end FurtherTheorems.ExoticTraces
