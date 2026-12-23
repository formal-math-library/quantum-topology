import Canon.HigherCat.LoopAction
import Canon.Lemmas.Links3.Proofs.HigherCat.SegalHomotopy
import Canon.Lemmas.Links3.Proofs.SegalSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgeClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleClass
import Canon.Published3.SegalSpace.Composition

/-!
# Morphisms of the homotopy category of a Segal space given by arrows and by paths

An arrow of a Segal space has a class in the homotopy category, and a path of objects gives an
isomorphism.  Under the identification `Published3.Links.SegalHomotopy.homClassEquiv` of the two
homotopy categories these morphisms are the official ones.

## Main results

* `Published3.Links.EdgeClasses.edgeClass_agreement`: the classes of arrows agree.
* `Published3.Links.EdgeClasses.isoOfEdge_agreement`: the isomorphisms of paths agree.
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace Canon.SimplicialSpace.HomotopyCategory
open Canon.PathGroupoid (cls_id exists_symm triangle_congr)

namespace Published3.Links.EdgeClasses

open SegalHomotopy

section Level

variable {X : NUpleSimplicialSpace.{0} 1} (hX : IsSegalSpace X.zeroSlice)

/-- The official morphism of a path `q` of objects is the class of the path. -/
theorem toSegalHomotopy_map_homOfPath {x y : X.Obj} (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    (Bridge.toSegalHomotopy hX).map (hoCat.homOfPath q h₀ h₁) =
      pathHom (hX := Bridge.canon_isSegalSpace hX) (Bridge.pathToEdge q h₀ h₁) := by
  have : ∀ a, SSet.KanComplex (X.zeroSlice.obj a) := fun a => hX.1 a.unop.len
  obtain ⟨e, he, he'⟩ := exists_symm (Bridge.pathToEdge q h₀ h₁)
  -- the degenerate arrow at `x` with the reversed path at its target
  let τ : (X.zeroSlice _⦋1⦌) _⦋0⦌ := (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x)
  have hτ : τ = (X.zeroSlice.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (X.objZero x) :=
    congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (X.zeroSlice.map f.op).app (op ⦋0⦌) (X.objZero x))
      (Subsingleton.elim _ _)
  have hv : ∀ i : Fin 2,
      (Canon.SimplicialSpace.vertexMap X.zeroSlice ⦋1⦌ i).app _ τ = X.objZero x := fun i => by
    rw [hτ]
    exact vertexMap_σ (X.objZero x) i
  let p : ∀ i, SSet.Edge (![X.objZero x, X.objZero y] i)
      ((Canon.SimplicialSpace.vertexMap X.zeroSlice ⦋1⦌ i).app _ τ) :=
    Fin.cons ((SSet.Edge.id (X.objZero x)).ofEq rfl (hv 0).symm)
      fun j => e.ofEq (by fin_cases j; rfl) (hv _).symm
  have hrev : Bridge.IsReversal (SSet.yonedaEquiv
      (mapSpace.pathPoint X.zeroSlice τ (SSet.const (X.objZero x)) q
        (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
        (by rw [h₀, mapSpace.edgeTarget_σ]) h₁))
      (Canon.SimplicialSpace.pathPoint τ p) := by
    refine ⟨![SSet.const (X.objZero x), q], Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩, rfl, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (SSet.comp_const _ _).trans (congrArg SSet.const (hv 0).symm)
    · exact h₀.trans (congrArg SSet.const (hv 1).symm)
    · exact SSet.comp_const _ _
    · exact h₁
    · refine (triangle_congr (a := SSet.Edge.id (X.objZero x)) (b := SSet.Edge.id (X.objZero x))
        (c := SSet.Edge.id (X.objZero x)) (by rw [cls_id, Category.comp_id])
        (Canon.SimplicialSpace.pathPoint_edge τ p 0).symm ?_ rfl).trans (cls_id _)
      exact (Canon.SimplicialSpace.yonedaEquiv_const_edge _).symm.trans
        (Bridge.pathToEdge_edge _ _ _).symm
    · exact (triangle_congr (c := SSet.Edge.id (X.objZero y)) (he'.trans (cls_id _).symm)
        (Canon.SimplicialSpace.pathPoint_edge τ p 1).symm rfl rfl).trans (cls_id _)
  refine (hoCat.lift_map_homMk _ _ _ _ _).trans ((Bridge.reversalEquiv_mk hrev).trans ?_)
  -- it is inverse to the class of the reversed path
  let d : ∀ i, SSet.Edge (![X.objZero x, X.objZero x] i)
      ((Canon.SimplicialSpace.vertexMap X.zeroSlice ⦋1⦌ i).app _ τ) := fun i =>
    (SSet.Edge.id (X.objZero x)).ofEq (by fin_cases i <;> rfl) (hv i).symm
  have h := pathPoint_comp (hX := Bridge.canon_isSegalSpace hX) (hv 0) (hv 1)
    (SSet.Edge.id (X.objZero x)) e p rfl rfl d rfl rfl
  rw [← pathHom_eq (hX := Bridge.canon_isSegalSpace hX) (SSet.Edge.id (X.objZero x)) hτ d rfl rfl,
    pathHom_id] at h
  rw [← cancel_mono (pathHom (hX := Bridge.canon_isSegalSpace hX) e)]
  exact h.trans ((Category.comp_id _).trans ((pathHom_id _).symm.trans (pathHom_comp
    (hX := Bridge.canon_isSegalSpace hX) (he.trans (cls_id _).symm)).symm))

end Level

variable {X : Canon.SimplicialSpace.{0}} (hX : X.IsSegalSpace)

/-- A path of objects begins at its source. -/
theorem path_zero {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) :
    intervalVertex 0 ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.const ((ofSimplicial.obj X).objZero x) :=
  (intervalVertex_zero_comp_edge e).trans (congrArg SSet.const (ofSimplicial_objZero X x).symm)

/-- A path of objects ends at its target. -/
theorem path_one {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) :
    intervalVertex 1 ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.const ((ofSimplicial.obj X).objZero y) :=
  (intervalVertex_one_comp_edge e).trans (congrArg SSet.const (ofSimplicial_objZero X y).symm)

/-- **Isomorphisms of paths.**  A path `e` of objects from `x` to `y` gives an isomorphism of the
homotopy category from `y` to `x`, whose inverse is the official morphism of the path. -/
theorem isoOfEdge_agreement {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) :
    homClassEquiv hX x y (isoOfEdge (hX := hX) e).inv =
      hoCat.homOfPath (X := ofSimplicial.obj X) (SSet.yonedaEquiv.symm e.edge) (path_zero e)
        (path_one e) := by
  refine (comparison_map_bijective hX _ _).1 ((comparison_map_homClassEquiv hX _).trans ?_)
  refine (pathHom_congr_edge (hX := hX) e (Bridge.pathToEdge (SSet.yonedaEquiv.symm e.edge)
    (path_zero e) (path_one e)) (ofSimplicial_objZero X x).symm (ofSimplicial_objZero X y).symm
    (Equiv.apply_symm_apply _ _).symm).trans ?_
  exact (congrArg (fun f => eqToHom _ ≫ f ≫ eqToHom _) (toSegalHomotopy_map_homOfPath
    (X := ofSimplicial.obj X) (Bridge.isSegalSpace_of_canon hX) _ (path_zero e) (path_one e))).symm

/-- An edge is an arrow between its own ends. -/
theorem mem_mappingSpace (σ : (X _⦋1⦌) _⦋0⦌) (k : (Fin 0 → SimplexCategory)ᵒᵖ) :
    σ ∈ (SegalSpace.chainSpace.level (ofSimplicial.obj X)
      ![(X.vertexMap ⦋1⦌ 0).app _ σ, (X.vertexMap ⦋1⦌ 1).app _ σ] k).obj (op ⦋0⦌) :=
  (SegalSpace.mem_level_zero_iff _ _ _).2 (Fin.forall_fin_two.2
    ⟨(MappingSpace.objectImage_ofSimplicial X _ k).symm,
      (MappingSpace.objectImage_ofSimplicial X _ k).symm⟩)

/-- **Classes of arrows.**  The class of an edge of a Segal space, between its own ends, is the
official class of this arrow. -/
theorem edgeClass_agreement (σ : (X _⦋1⦌) _⦋0⦌) :
    homClassEquiv hX _ _ (edgeClass hX σ) =
      SegalSpace.arrowClass (X := ofSimplicial.obj X) (x := (X.vertexMap ⦋1⦌ 0).app _ σ)
        (y := (X.vertexMap ⦋1⦌ 1).app _ σ) ⟨σ, mem_mappingSpace σ _⟩ :=
  homClassEquiv_ofSimplex hX σ rfl rfl _

end Published3.Links.EdgeClasses
