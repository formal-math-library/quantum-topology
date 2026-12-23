import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.InfinityCat.CylinderFamilyGluing
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.NerveMapping
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Ideal

/-!
# The Segal condition of the classifying diagram of the nerve of a category

For a category `D` and a fixed `l`, the `l`-simplices of the spaces of the classifying diagram of
the nerve of `D` are the simplices of the simplicial set of maps from the `l`-simplex to the nerve
whose vertices are chains of isomorphisms.  This simplicial set is strict Segal, so the
`l`-simplices of the space in degree `m` are the chains of `m` composable `l`-simplices of the
space of arrows.

## Main results

* `FurtherTheory.isStrictSegal_classifyingSegalSpace_nerve`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open SSet

namespace FurtherTheory

variable {D : Type u} [SmallCategory D]

/-- The simplicial set of maps into the nerve of a category is strict Segal. -/
theorem isStrictSegal_ihom_nerve (A : SSet.{u}) : IsStrictSegal ((ihom A).obj (nerve D)) := by
  have : PreservesLimitsOfShape (Discrete WalkingPair) (reflector nerveFunctor.{u, u}) :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete WalkingPair) SSet.hoFunctor.{u})
  have : ExponentialIdeal nerveFunctor.{u, u} := exponentialIdeal_of_preservesBinaryProducts _
  obtain ⟨E, ⟨e⟩⟩ := this.exp_closed (B := nerve D) ⟨Cat.of D, ⟨Iso.refl _⟩⟩ A
  refine ⟨fun n => ?_⟩
  have hb := IsStrictSegal.segal (X := nerve E) n
  have hφ : ∀ k, Function.Bijective (e.hom.app (op ⦋k⦌)) := fun k =>
    (isIso_iff_bijective _).1 inferInstance
  refine ⟨fun x y h => ?_, fun p => ?_⟩
  · obtain ⟨x', rfl⟩ := (hφ n).2 x
    obtain ⟨y', rfl⟩ := (hφ n).2 y
    refine congrArg _ (hb.1 (Path.ext (funext fun i => (hφ 0).1 ?_) (funext fun i => (hφ 1).1 ?_)))
    · exact (NatTrans.naturality_apply e.hom _ x').trans
        ((Path.congr_vertex h i).trans (NatTrans.naturality_apply e.hom _ y').symm)
    · exact (NatTrans.naturality_apply e.hom _ x').trans
        ((Path.congr_arrow h i).trans (NatTrans.naturality_apply e.hom _ y').symm)
  · obtain ⟨x, hx⟩ := hb.2 (p.map e.inv)
    refine ⟨e.hom.app _ x, Path.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · refine (NatTrans.naturality_apply e.hom _ x).symm.trans ?_
      refine (congrArg _ (Path.congr_vertex hx i)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) _
    · refine (NatTrans.naturality_apply e.hom _ x).symm.trans ?_
      refine (congrArg _ (Path.congr_arrow hx i)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) _

/-- An edge of the maps from a simplex to a nerve is invertible exactly when it is so at every
vertex of the simplex. -/
theorem isInvertibleEdge_ihom_nerve_iff {k : ℕ} (s : ((ihom Δ[k]).obj (nerve D)) _⦋1⦌) :
    IsInvertibleEdge (Edge.mk' s) ↔ ∀ i : Fin (k + 1), IsInvertibleEdge
      (Edge.mk' (((MonoidalClosed.pre (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i))).app
        (nerve D)).app _ s)) := by
  obtain ⟨H, rfl⟩ := mapSimplex_surjective s
  have key : ∀ i : Fin (k + 1),
      ((MonoidalClosed.pre (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i))).app
        (nerve D)).app _ (mapSimplex H) =
      mapSimplex (stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ▷ Δ[1] ≫ H) := fun i => by
    unfold mapSimplex
    rw [← SSet.yonedaEquiv_comp, MonoidalClosed.curry_pre_app]
  refine (isInvertibleEdge_mapSimplex_iff_of_iso (stdSimplex.isoNerve.{u} k) H).trans ?_
  constructor
  · intro h i
    rw [key, isInvertibleEdge_mapSimplex_iff_of_iso (stdSimplex.isoNerve.{u} 0)]
    intro w
    refine isInvertibleEdge_of_edge_eq ?_ (h ((stdSimplex.{u}.map
      (SimplexCategory.const ⦋0⦌ ⦋k⦌ i)).app _ w))
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc, lift_whiskerRight, const_comp]
  · intro h v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.{u}.symm.surjective v
    have h' := h i
    rw [key, isInvertibleEdge_mapSimplex_iff_of_iso (stdSimplex.isoNerve.{u} 0)] at h'
    refine isInvertibleEdge_of_edge_eq ?_ (h' (stdSimplex.obj₀Equiv.{u}.symm 0))
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc, lift_whiskerRight, const_comp]
    refine congrArg (· ≫ H) (congrArg (fun v => lift (SSet.const v) (𝟙 Δ[1])) ?_)
    exact stdSimplex.obj₀Equiv.{u}.injective
      (Equiv.apply_symm_apply stdSimplex.obj₀Equiv.{u} i).symm

variable (l : ℕ)

/-- The `l`-simplices of the spaces of the classifying Segal space, as one simplicial set. -/
noncomputable abbrev simplexRow (X : SSet.{u}) : SSet.{u} :=
  (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op ⋙ classifyingSegalSpace.obj X ⋙
    (evaluation _ _).obj (op ⦋l⦌)

/-- A simplex of a space of the classifying Segal space, read as a simplex of the maps out of the
`l`-simplex. -/
noncomputable def toRow (X : SSet.{u}) : simplexRow l X ⟶ (ihom Δ[l]).obj X where
  app k := ↾fun s => SSet.yonedaEquiv (flipHom (SSet.yonedaEquiv.symm s.1))
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    show SSet.yonedaEquiv (flipHom (SSet.yonedaEquiv.symm
        (((MonoidalClosed.pre (stdSimplex.map θ.unop)).app X).app _ s.1))) =
      ((ihom Δ[l]).obj X).map θ (SSet.yonedaEquiv (flipHom (SSet.yonedaEquiv.symm s.1)))
    refine (congrArg SSet.yonedaEquiv ((congrArg flipHom
      (SSet.yonedaEquiv_symm_comp _ _).symm).trans (flipHom_comp_pre _ _))).trans ?_
    exact (SSet.yonedaEquiv_naturality θ.unop _).symm

/-- The reading is injective. -/
theorem toRow_injective (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((toRow l X).app k) := fun _ _ h =>
  Subtype.ext (SSet.yonedaEquiv.symm.injective (flipHom_injective (SSet.yonedaEquiv.injective h)))

/-- A simplex with image in the core has edges with invertible images. -/
theorem isInvertibleEdge_app_map_of_mem_core {A B : SSet.{u}} (F : A ⟶ B) {n : ℕ} (s : A _⦋n⦌)
    (w : (core B : SSet.{u}) _⦋n⦌) (hw : w.1 = F.app _ s) (e : ⦋1⦌ ⟶ ⦋n⦌) :
    IsInvertibleEdge (Edge.mk' (F.app _ (A.map e.op s))) := by
  refine isInvertibleEdge_of_edge_eq ?_ (w.2 e)
  show B.map e.op w.1 = F.app _ (A.map e.op s)
  rw [hw, NatTrans.naturality_apply]

/-- When invertibility of edges of maps out of simplices is tested at the vertices, a simplex whose
vertices are read from the row is read from the row. -/
theorem exists_toRow_of_vertices {X : SSet.{u}} {k : ℕ}
    (hX : ∀ s : ((ihom Δ[k]).obj X) _⦋1⦌, (∀ i : Fin (k + 1), IsInvertibleEdge
      (Edge.mk' (((MonoidalClosed.pre (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i))).app
        X).app _ s))) → IsInvertibleEdge (Edge.mk' s))
    (y : ((ihom Δ[l]).obj X) _⦋k⦌)
    (h : ∀ i : Fin (k + 1), ∃ v, (toRow l X).app (op ⦋0⦌) v =
      ((ihom Δ[l]).obj X).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op y) :
    ∃ z, (toRow l X).app (op ⦋k⦌) z = y := by
  let s : ((ihom Δ[k]).obj X) _⦋l⦌ :=
    SSet.yonedaEquiv (flipHom (SSet.yonedaEquiv.symm y))
  have hy : SSet.yonedaEquiv (flipHom (SSet.yonedaEquiv.symm s)) = y := by
    simp only [s, Equiv.symm_apply_apply, flipHom_flipHom, Equiv.apply_symm_apply]
  suffices hmem : s ∈ (core ((ihom Δ[k]).obj X)).obj (op ⦋l⦌) from ⟨⟨s, hmem⟩, hy⟩
  intro e
  refine hX _ fun i => ?_
  obtain ⟨v, hv⟩ := h i
  let F : (ihom Δ[k]).obj X ⟶ (ihom Δ[0]).obj X :=
    (MonoidalClosed.pre (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i))).app X
  have hs : v.1 = F.app (op ⦋l⦌) s := by
    refine SSet.yonedaEquiv.symm.injective (flipHom_injective (SSet.yonedaEquiv.injective
      (hv.trans ?_)))
    refine (congrArg (((ihom Δ[l]).obj X).map _) hy.symm).trans ?_
    refine (SSet.yonedaEquiv_naturality _ _).trans (Eq.symm ?_)
    exact congrArg SSet.yonedaEquiv ((congrArg flipHom (SSet.yonedaEquiv_symm_comp _ _).symm).trans
      (flipHom_comp_pre _ _))
  let w : (core ((ihom Δ[0]).obj X) : SSet.{u}).obj (op ⦋l⦌) := v
  have hw : w.1 = F.app (op ⦋l⦌) s := hs
  clear_value w
  exact isInvertibleEdge_app_map_of_mem_core F s w hw e

/-- An injective map to a strict Segal simplicial set, whose image contains the simplices all of
whose vertices are in it, has a strict Segal source. -/
theorem isStrictSegal_of_vertices {Z Y : SSet.{u}} [IsStrictSegal Y] (φ : Z ⟶ Y)
    (hinj : ∀ k, Function.Injective (φ.app k))
    (hfull : ∀ (k : ℕ) (y : Y _⦋k⦌), (∀ i : Fin (k + 1), ∃ v, φ.app (op ⦋0⦌) v =
      Y.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op y) → ∃ z, φ.app (op ⦋k⦌) z = y) :
    IsStrictSegal Z := by
  refine ⟨fun n => ⟨fun x y h => ?_, fun p => ?_⟩⟩
  · refine hinj _ ((IsStrictSegal.segal (X := Y) n).1
      (Path.ext (funext fun i => ?_) (funext fun i => ?_)))
    · exact (NatTrans.naturality_apply φ _ x).symm.trans
        ((congrArg _ (Path.congr_vertex h i)).trans (NatTrans.naturality_apply φ _ y))
    · exact (NatTrans.naturality_apply φ _ x).symm.trans
        ((congrArg _ (Path.congr_arrow h i)).trans (NatTrans.naturality_apply φ _ y))
  · obtain ⟨y, hy⟩ := (IsStrictSegal.segal (X := Y) n).2 (p.map φ)
    obtain ⟨z, rfl⟩ := hfull n y fun i => ⟨p.vertex i, (Path.congr_vertex hy i).symm⟩
    refine ⟨z, Path.ext (funext fun i => hinj _ ?_) (funext fun i => hinj _ ?_)⟩
    · exact (NatTrans.naturality_apply φ _ z).trans (Path.congr_vertex hy i)
    · exact (NatTrans.naturality_apply φ _ z).trans (Path.congr_arrow hy i)

/-- The classifying Segal space of the nerve of a category satisfies the Segal condition strictly:
in each simplicial degree the space in degree `m` is the `m`-fold fibre product of the space of
arrows over the space of objects. -/
theorem isStrictSegal_classifyingSegalSpace_nerve : IsStrictSegal (simplexRow l (nerve D)) :=
  @isStrictSegal_of_vertices _ _ (isStrictSegal_ihom_nerve Δ[l]) (toRow l (nerve D))
    (toRow_injective l (nerve D)) fun _ y h =>
      exists_toRow_of_vertices l (fun s => (isInvertibleEdge_ihom_nerve_iff s).2) y h

end FurtherTheory
