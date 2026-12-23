/-
The cells of a lax functor between (∞,2)-categories.
-/
import Canon.CategoryTheory.InfinityTwo.Functor
import Canon.Lemmas.InfinityTwo.RelativeNerveCells

/-!
# The cells of a lax functor

A lax functor `F : S ⇢ T` has a functor `Seq_n(S) ⟶ Seq_n(T)` for each `n`, a 2-cell for each map of
`Δ`, and a cell of dimension `p` for each chain of `p` maps. These cells fit together
(`AdditionalLemmas.RelativeNerve.whiskerLeft_cells`). Here we give the ends of the 2-cells, and show that
the 2-cells over the maps at which `F` is strict are invertible.

## Main results

* `CategoryTheory.SimplicialObject.DeltaMap.cell_zero`, `cell_one`: the 2-cell over `θ` runs from
  `θ^* ∘ F_m` to `F_n ∘ θ^*`.
* `CategoryTheory.SimplicialObject.DeltaMap.isInvertibleEdge_cell`: the 2-cells over the maps at
  which a lax functor is strict are invertible.
* `CategoryTheory.SimplicialObject.DeltaMap.ofHom`: a map of simplicial objects is a lax functor
  with identity 2-cells.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity

namespace CategoryTheory.SimplicialObject.DeltaMap

open AdditionalLemmas FurtherTheory.InertLifts

variable {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {S T : SimplicialObject SSet.{u}}
  (F : DeltaMap W S T)

/-- The functor `F_n` is the restriction of `F` to the fibres over `[n]`. -/
theorem app_eq (n : SimplexCategoryᵒᵖ) :
    F.app n = RelativeNerve.valueMap F.hom F.hom_proj (AsSmall.up.obj n) :=
  RelativeNerve.cells_mk₀ F.hom F.hom_proj (AsSmall.up.obj n)

section

variable {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)

/-- The 2-cell over `θ` starts at `θ^* ∘ F_m`. -/
theorem cell_zero : ι₀ ≫ F.cell θ = F.app m ≫ T.map θ := by
  rw [app_eq]
  exact RelativeNerve.ι₀_arrowCell F.hom F.hom_proj (AsSmall.up.map θ)

/-- The 2-cell over `θ` ends at `F_n ∘ θ^*`. -/
theorem cell_one : ι₁ ≫ F.cell θ = S.map θ ≫ F.app n := by
  rw [app_eq]
  exact RelativeNerve.ι₁_arrowCell F.hom F.hom_proj (AsSmall.up.map θ)

/-- The 2-cells over the maps of `W` are invertible. -/
theorem isInvertibleEdge_cell (hS : ∀ n, SSet.Quasicategory (S.obj n))
    (hT : ∀ n, SSet.Quasicategory (T.obj n)) (hθ : W θ.unop) (x : (S.obj m) _⦋0⦌) :
    (T.obj n).IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ)) := by
  refine RelativeNerve.isInvertibleEdge_arrowCell F.hom F.hom_proj (fun _ => hT _)
    (AsSmall.up.map θ) x ?_
  have h := isCoCartesianEdge_pushHom (F := seqDiagram S) (AsSmall.up.map θ) (fun _ => hS _) x
  exact (isCocartesianEdge_iff _ _).1 (F.preserves _ hθ ((isCocartesianEdge_iff _ _).2 h))

end

/-! ### Restriction along a map of simplicial objects -/

section

variable {W' : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {S' : SimplicialObject SSet.{u}}
  (f : S' ⟶ S) (F' : DeltaMap W' S' T) (h : F'.hom = totalSpace.map f ≫ F.hom)

include h

/-- The cells of a lax functor restricted along a map of simplicial objects. -/
theorem cells_restrict {p : ℕ} (c : ComposableArrows DeltaOp.{u} p) :
    F'.cells c = (f.app (AsSmall.down.obj c.left) ▷ Δ[p]) ≫ F.cells c := by
  obtain ⟨_, hp, _⟩ := F'
  subst h
  exact RelativeNerve.cells_nerveMapNat_comp F.hom F.hom_proj
    (Functor.whiskerLeft (AsSmall.down : DeltaOp.{u} ⥤ SimplexCategoryᵒᵖ) f) c hp

/-- The functors of a lax functor restricted along a map of simplicial objects. -/
theorem app_restrict (n : SimplexCategoryᵒᵖ) : F'.app n = f.app n ≫ F.app n := by
  rw [app, cells_restrict F f F' h]
  rfl

end

/-! ### Maps of simplicial objects -/

/-- A map of simplicial objects of quasicategories is a lax functor, and a strict one. -/
noncomputable def ofHom (hS : ∀ n, SSet.Quasicategory (S.obj n))
    (hT : ∀ n, SSet.Quasicategory (T.obj n)) (f : S ⟶ T) : DeltaMap W S T :=
  ⟨totalSpace.map f, nerveMapNat_proj _, fun e _ he => (isCocartesianEdge_iff _ _).2
    (mapsCoCartesianEdges_nerveMapNat (fun _ => hS _) (fun _ => hT _) _ e
      ((isCocartesianEdge_iff _ _).1 he))⟩

variable (hS : ∀ n, SSet.Quasicategory (S.obj n)) (hT : ∀ n, SSet.Quasicategory (T.obj n))
  (f : S ⟶ T)

/-- The lax functor of a map of simplicial objects has the map at each `[n]`. -/
theorem ofHom_app (n : SimplexCategoryᵒᵖ) : (ofHom (W := W) hS hT f).app n = f.app n :=
  (app_eq _ n).trans (RelativeNerve.valueMap_nerveMapNat
    (Functor.whiskerLeft (AsSmall.down : DeltaOp.{u} ⥤ SimplexCategoryᵒᵖ) f))

/-- The lax functor of a map of simplicial objects has identity 2-cells. -/
theorem ofHom_cell {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    (ofHom (W := W) hS hT f).cell θ = fst _ _ ≫ S.map θ ≫ f.app n :=
  RelativeNerve.arrowCell_nerveMapNat (AsSmall.up.map θ)
    (Functor.whiskerLeft (AsSmall.down : DeltaOp.{u} ⥤ SimplexCategoryᵒᵖ) f)

end CategoryTheory.SimplicialObject.DeltaMap
