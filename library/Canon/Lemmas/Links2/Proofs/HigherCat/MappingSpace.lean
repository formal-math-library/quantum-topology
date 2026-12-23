/-
Strict and homotopy mapping spaces of an (n+1)-uple simplicial space.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.HigherCat.MappingSpace
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.PathHom

/-!
# Strict mapping spaces and mapping spaces

For two objects `x`, `y` of an (n+1)-uple simplicial space `X` there are two spaces of arrows from
`x` to `y`. `Canon.MultiSimplicialSpace.Hom x y` is the strict fibre of source and target over the
degenerate images of `x` and `y`; `HigherCat.NUpleSimplicialSpace.mappingSpace` is the homotopy
fibre `{x} ×ʰ X_{1, •} ×ʰ {y}`. Constant paths map the first to the second. The map lies over the
space of all arrows, is natural in `X`, and is a weak homotopy equivalence at every multi-index at
which source and target form a Kan fibration, so at every multi-index if `X` is injectively
fibrant. Without that the two differ: in the constant diagram on a Kan complex `K` there is a
strict arrow from `x` to `y` only for `x = y`, and an arrow as soon as a path joins `x` to `y`.

## Main definitions and results

* `Published2.Links.HigherCat.homToMappingSpace`: the map given by constant paths.
* `Published2.Links.HigherCat.isWeakEquivalence_homToMappingSpace`: it is a weak homotopy
  equivalence at every multi-index for injectively fibrant `X`.
* `Published2.Links.HigherCat.exists_isEmpty_hom_nonempty_mappingSpace`: in general it is not.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen
open Canon.MultiSimplicialSpace (sliceMap sourceMap targetMap objectSimplex homι mapHom)

namespace Published2.Links.HigherCat

open _root_.HigherCat _root_.HigherCat.NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj)

/-- A strict arrow from `x` to `y` as a point of the mapping space: the arrow itself, with
constant paths at its two ends. -/
noncomputable def homToMappingSpace :
    Canon.MultiSimplicialSpace.Hom x y ⟶ X.mappingSpace x y :=
  homTo X x y

/-- The map to the mapping space does not change the underlying arrow. -/
theorem homToMappingSpace_comp_fst :
    homToMappingSpace X x y ≫ hoPullbackFunctor.fst _ _ =
      homι x y ≫ (sliceIso X).hom.app (op ⦋1⦌) :=
  NatTrans.ext (funext fun k => hoPullback.lift_fst (homι_sliceIso_ends_app x y k))

/-- At a multi-index where source and target form a Kan fibration, the strict arrows from `x` to
`y` and the mapping space are weakly homotopy equivalent. -/
theorem isWeakEquivalence_homToMappingSpace_of_fibration (k : (Fin n → SimplexCategory)ᵒᵖ)
    [Fibration (lift ((sourceMap X).app k) ((targetMap X).app k))] :
    IsWeakEquivalence ((homToMappingSpace X x y).app k) := by
  have h := isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (isPullback_homι x y k.unop)
  have hγ : (lift (SSet.const (objectSimplex x k.unop)) (SSet.const (objectSimplex y k.unop))) ≫
      (((sliceIso X).hom.app (op ⦋0⦌)).app k ⊗ₘ ((sliceIso X).hom.app (op ⦋0⦌)).app k) =
      𝟙 _ ≫ (lift (X.objPoint x) (X.objPoint y)).app k := by
    rw [lift_map, Category.id_comp]
    exact congrArg₂ lift (const_objectSimplex_comp_sliceIso x k.unop)
      (const_objectSimplex_comp_sliceIso y k.unop)
  have hi := hoPullback.isIso_map _ (𝟙 (Δ[0] : SSet.{u})) _
    (lift_sourceMap_comp_sliceIso X k) hγ
  refine (congrArg IsWeakEquivalence ((hoPullback.lift_map (isPullback_homι x y k.unop).w _ _ _
    (lift_sourceMap_comp_sliceIso X k) hγ).trans (hoPullback.lift_congr
      (p' := (homι x y ≫ (sliceIso X).hom.app (op ⦋1⦌)).app k)
      (q' := (toTerminal (Canon.MultiSimplicialSpace.Hom x y)).app k) _ rfl
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))).mp ?_
  exact h.comp (@isWeakEquivalence_of_isIso _ _ _ hi)

/-- For an injectively fibrant space the strict arrows from `x` to `y` and the mapping space are
weakly homotopy equivalent at every multi-index. -/
theorem isWeakEquivalence_homToMappingSpace (hX : Canon.IsInjectivelyFibrant X)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((homToMappingSpace X x y).app k) :=
  isWeakEquivalence_homTo hX x y k

/-- The map from strict arrows to the mapping space is natural in the space. -/
theorem mapHom_comp_homToMappingSpace {Y : NUpleSimplicialSpace.{u} (n + 1)} (F : X ⟶ Y) :
    mapHom F x y ≫ homToMappingSpace Y (objMap F x) (objMap F y) =
      homToMappingSpace X x y ≫ homSpaceMap F x y :=
  mapHom_comp_homTo F x y

/-- The identity arrows of the two spaces of arrows correspond. -/
theorem objMap_homToMappingSpace_identity :
    objMap (homToMappingSpace X x x) (Canon.MultiSimplicialSpace.identity x) = X.idHom x :=
  objMap_homTo_identity x

/-! ### A space where the two differ -/

/-- In the constant diagram on a simplicial set there is a strict arrow from `x` to `y` only when
`x = y`. -/
theorem nonempty_hom_const_iff (n : ℕ) (K : SSet.{u}) (x y : K _⦋0⦌) :
    Nonempty (Canon.MultiSimplicialSpace.Object (Canon.MultiSimplicialSpace.Hom (n := n)
      (X := NUpleSimplicialSpace.const (n + 1) K) x y)) ↔ x = y := by
  have key : ∀ a b : K _⦋0⦌, a ∈ (SSet.Subcomplex.ofSimplex b).obj (op ⦋0⦌) ↔ a = b := by
    intro a b
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    constructor
    · rintro ⟨f, rfl⟩
      rw [Subsingleton.elim f (𝟙 _)]
      exact Functor.map_id_apply K (op ⦋0⦌) b
    · rintro rfl
      exact ⟨𝟙 _, Functor.map_id_apply K (op ⦋0⦌) a⟩
  constructor
  · rintro ⟨σ, h₁, h₂⟩
    exact ((key σ x).1 h₁).symm.trans ((key σ y).1 h₂)
  · rintro rfl
    exact ⟨⟨x, (key x x).2 rfl, (key x x).2 rfl⟩⟩

/-- In the constant diagram on a simplicial set every edge from `x` to `y` is an arrow from `x` to
`y`. -/
theorem nonempty_mappingSpace_const (n : ℕ) {K : SSet.{u}} {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    Nonempty (mappingSpace (n := n) (NUpleSimplicialSpace.const (n + 1) K) x y).Obj := by
  obtain ⟨p, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge x y).2 ⟨e⟩
  exact ⟨objMap (pathToHomSpaceConst n K x y) (SSet.yonedaEquiv (hoPullback.mk (𝟙 _) (𝟙 _) p
    ((Category.id_comp _).trans h₀.symm) ((Category.id_comp _).trans h₁.symm)))⟩

/-- In general strict arrows and the mapping space differ: in the constant diagram on a contractible
Kan complex with two vertices there is no strict arrow from one vertex to the other, but an arrow
with paths. -/
theorem exists_isEmpty_hom_nonempty_mappingSpace (n : ℕ) :
    ∃ (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj),
      IsEmpty (Canon.MultiSimplicialSpace.Hom x y).Object ∧ Nonempty (X.mappingSpace x y).Obj := by
  let x : (nerve (Codiscrete (ULift.{u} Bool))) _⦋0⦌ := nerveEquiv.symm (.mk ⟨true⟩)
  let y : (nerve (Codiscrete (ULift.{u} Bool))) _⦋0⦌ := nerveEquiv.symm (.mk ⟨false⟩)
  refine ⟨NUpleSimplicialSpace.const (n + 1) _, x, y, not_nonempty_iff.1 fun h => ?_,
    nonempty_mappingSpace_const n (nerve.edgeMk ⟨⟩)⟩
  have e := nerveEquiv.symm.injective ((nonempty_hom_const_iff n _ x y).1 h)
  simp at e

end Published2.Links.HigherCat
