import Canon.DerivedGeometry.CotangentSpace

/-!
# Maps of deformations

A map of prestacks that takes the point `σ` to `σ'` takes the deformations of `σ` to those of
`σ'`, over simplicial modules and functorially.

## Main definitions

* `LanglandsSpectral.deformationsOver`: the deformations, over simplicial modules.
* `LanglandsSpectral.deformationsMap`: the map, with `deformationsMap_comp`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry DerivedGeometry.Prestack

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k)

/-- The deformations of a point, over simplicial modules. -/
abbrev deformationsOver (Y : Prestack k) (σ : Y.points _⦋0⦌) :
    Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) :=
  Over.mk (deformations.proj K Y σ)

variable {K} {Y Y' Y'' : Prestack k}

/-- The edges over augmentations of a prestack, mapped. -/
def augmentedEdgesMap (f : Y.obj ⟶ Y'.obj) :
    (pullback ((ihom (Δ[1] : SSet.{u + 1})).map Y.proj) (augmentations K) : SSet.{u + 1}) ⟶
      pullback ((ihom (Δ[1] : SSet.{u + 1})).map Y'.proj) (augmentations K) :=
  pullback.map _ _ _ _ ((ihom (Δ[1] : SSet.{u + 1})).map f.left) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Functor.map_comp]; exact (congrArg _ (Over.w f)).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The end of a mapped edge is the image of the end. -/
theorem augmentedEdgesMap_end (f : Y.obj ⟶ Y'.obj) :
    augmentedEdgesMap (K := K) f ≫ pullback.fst _ _ ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫
          (ihom.ev (Δ[1] : SSet.{u + 1})).app Y'.points =
      (pullback.fst _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫
        (ihom.ev (Δ[1] : SSet.{u + 1})).app Y.points) ≫ f.left := by
  have h := (ihom.ev (Δ[1] : SSet.{u + 1})).naturality f.left
  dsimp at h
  rw [augmentedEdgesMap, pullback.lift_fst_assoc, Category.assoc, Category.assoc, Category.assoc]
  refine congrArg (pullback.fst _ _ ≫ ·) ?_
  rw [← h, comp_lift_assoc, lift_whiskerLeft_assoc, Category.id_comp, Category.comp_id,
    SSet.comp_const]

variable {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}

/-- A map of prestacks takes deformations to deformations of the image. -/
theorem range_augmentedEdgesMap_le (f : Y.obj ⟶ Y'.obj) (hσ : f.left.app _ σ = σ') :
    Subcomplex.range ((deformations K Y σ).ι ≫ augmentedEdgesMap f) ≤
      deformations K Y' σ' := by
  rintro n _ ⟨⟨x, hx⟩, rfl⟩
  change _ ∈ (Subcomplex.ofSimplex σ).obj n at hx
  change _ ∈ (Subcomplex.ofSimplex σ').obj n
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (augmentedEdgesMap_end (K := K) f) n) x
  obtain ⟨g, hg⟩ := hx
  refine ⟨g, ?_⟩
  refine Eq.trans ?_ h.symm
  refine Eq.trans ?_ (congrArg (fun z => f.left.app n z) hg)
  rw [← hσ]
  exact (ConcreteCategory.congr_hom (f.left.naturality g) σ).symm

/-- **The map of deformations** of a map of prestacks. -/
def deformationsMap (f : Y.obj ⟶ Y'.obj) (hσ : f.left.app _ σ = σ') :
    deformationsOver K Y σ ⟶ deformationsOver K Y' σ' :=
  Over.homMk (Subcomplex.lift _ (range_augmentedEdgesMap_le f hσ)) (by
    change Subcomplex.lift _ (range_augmentedEdgesMap_le f hσ) ≫ (deformations K Y' σ').ι ≫
      pullback.snd _ _ = _
    rw [← Category.assoc, Subcomplex.lift_ι _ (range_augmentedEdgesMap_le f hσ), Category.assoc,
      augmentedEdgesMap, pullback.lift_snd]
    exact congrArg (_ ≫ ·) (Category.comp_id _))

/-- The underlying map of the map of deformations. -/
theorem deformationsMap_ι (f : Y.obj ⟶ Y'.obj) (hσ : f.left.app _ σ = σ') :
    (deformationsMap (K := K) f hσ).left ≫ (deformations K Y' σ').ι =
      (deformations K Y σ).ι ≫ augmentedEdgesMap f :=
  Subcomplex.lift_ι _ (range_augmentedEdgesMap_le f hσ)

/-- Maps of deformations compose. -/
theorem deformationsMap_comp {σ'' : Y''.points _⦋0⦌} (f : Y.obj ⟶ Y'.obj) (g : Y'.obj ⟶ Y''.obj)
    (hσ : f.left.app _ σ = σ') (hσ' : g.left.app _ σ' = σ'') :
    deformationsMap (K := K) f hσ ≫ deformationsMap g hσ' =
      deformationsMap (f ≫ g) (by rw [← hσ', ← hσ]; rfl) := by
  refine Over.OverMorphism.ext ((cancel_mono (deformations K Y'' σ'').ι).1 ?_)
  rw [Over.comp_left, Category.assoc, deformationsMap_ι, reassoc_of% deformationsMap_ι,
    deformationsMap_ι]
  refine congrArg (_ ≫ ·) (pullback.hom_ext ?_ ?_)
  · simp [augmentedEdgesMap, pullback.lift_fst_assoc, pullback.lift_fst]
  · simp [augmentedEdgesMap, pullback.lift_snd]

end LanglandsSpectral

end
