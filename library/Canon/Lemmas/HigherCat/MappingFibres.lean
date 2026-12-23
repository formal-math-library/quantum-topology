/-
Maps with homotopies of their images to a constant map.
-/
import Canon.Lemmas.HigherCat.HomotopicFibres

/-!
# Maps into a homotopy fibre, up to homotopy

For a map `f : X ⟶ Y` and a point `z` of `Y`, the maps of a simplicial set `K` to `X` with a
homotopy of their images to the constant map at `z` form the homotopy fibre of composition with
`f` on the simplicial sets of maps.  They are natural in squares and in `K`.

## Main definitions

* `HigherCat.mappingFibre`: maps with homotopies of their images to a constant map.
* `HigherCat.mappingFibre.point`: a map with such a homotopy, as a point.

## Main results

* `HigherCat.mappingFibre.point_map`: **naturality in squares.**
* `HigherCat.mappingFibre.point_precomp`: **naturality in the source.**
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

variable {X X' Y Y' K K' : SSet.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {z : Y _⦋0⦌} {z' : Y' _⦋0⦌}

/-- The constant map at a point, as a point of the maps. -/
abbrev constMapPoint (K : SSet.{u}) (z : Y _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj Y :=
  MonoidalClosed.curry (SSet.const z)

/-- **Maps with homotopies of their images** to the constant map at `z`. -/
abbrev mappingFibre (K : SSet.{u}) (f : X ⟶ Y) (z : Y _⦋0⦌) : SSet.{u} :=
  hoPullback ((ihom K).map f) (constMapPoint K z)

/-- A homotopy as a path of the maps has its sides as ends. -/
theorem ofHom_curry_ev (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (i : Fin 2) {s : K ⟶ Y}
    (hs : lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h = s) :
    pathSpace.ofHom (MonoidalClosed.curry h) ≫ pathSpace.ev ((ihom K).obj Y) i =
      MonoidalClosed.curry (fst K Δ[0] ≫ s) := by
  rw [pathSpace.ofHom_ev]
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
  rw [← hs, ← Category.assoc]
  refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp [SSet.comp_const]

namespace mappingFibre

/-- **A map with a homotopy** of its image to the constant map, as a point. -/
def point (x : K ⟶ X) (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (h₀ : SSet.ι₀ ≫ h = x ≫ f)
    (h₁ : SSet.ι₁ ≫ h = SSet.const z) : (Δ[0] : SSet.{u}) ⟶ mappingFibre K f z :=
  hoPullback.mk (MonoidalClosed.curry (fst K Δ[0] ≫ x)) (𝟙 _)
    (pathSpace.ofHom (MonoidalClosed.curry h))
    (by
      rw [ofHom_curry_ev h 0 h₀, ← Category.assoc (fst K Δ[0])]
      exact (MonoidalClosed.curry_natural_right _ _).symm)
    (by
      rw [Category.id_comp, ofHom_curry_ev h 1 h₁, constMapPoint, SSet.comp_const])

/-- The maps of a square on the maps with homotopies. -/
def map (α : X ⟶ X') (β : Y ⟶ Y') (w : f ≫ β = α ≫ f') (hz : β.app (op ⦋0⦌) z = z') :
    mappingFibre K f z ⟶ mappingFibre K f' z' :=
  hoPullback.map ((ihom K).map α) (𝟙 _) ((ihom K).map β)
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])
    (by rw [Category.id_comp, constMapPoint, ← MonoidalClosed.curry_natural_right, SSet.const_comp,
      hz])

/-- Pulling back along a map of the sources. -/
def precomp (k : K' ⟶ K) : mappingFibre K f z ⟶ mappingFibre K' f z :=
  hoPullback.map ((MonoidalClosed.pre k).app X) (𝟙 _) ((MonoidalClosed.pre k).app Y)
    ((MonoidalClosed.pre k).naturality f)
    (by rw [Category.id_comp, constMapPoint, MonoidalClosed.curry_pre_app, SSet.comp_const])

/-- **Naturality of points in squares.** -/
theorem point_map (x : K ⟶ X) (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (h₀ : SSet.ι₀ ≫ h = x ≫ f)
    (h₁ : SSet.ι₁ ≫ h = SSet.const z) (α : X ⟶ X') (β : Y ⟶ Y') (w : f ≫ β = α ≫ f')
    (hz : β.app (op ⦋0⦌) z = z') :
    point x h h₀ h₁ ≫ map α β w hz =
      point (x ≫ α) (h ≫ β)
        (by rw [← Category.assoc, h₀, Category.assoc, Category.assoc, w])
        (by rw [← Category.assoc, h₁, SSet.const_comp, hz]) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [point, map, Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc,
      hoPullback.mk_fst]
    rw [← MonoidalClosed.curry_natural_right, Category.assoc]
  · simp [point, map]
  · simp only [point, map, Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
      hoPullback.mk_path]
    rw [pathSpace.ofHom, pathSpace.ofHom, ← MonoidalClosed.curry_natural_right, Category.assoc,
      ← MonoidalClosed.curry_natural_right]

/-- **Naturality of points in the sources.** -/
theorem point_precomp (x : K ⟶ X) (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (h₀ : SSet.ι₀ ≫ h = x ≫ f)
    (h₁ : SSet.ι₁ ≫ h = SSet.const z) (k : K' ⟶ K) :
    point x h h₀ h₁ ≫ precomp k =
      point (k ≫ x) (k ▷ Δ[1] ≫ h)
        (by
          rw [← Category.assoc,
            show SSet.ι₀ ≫ k ▷ (Δ[1] : SSet.{u}) = k ≫ SSet.ι₀ by
              simp [SSet.ι₀, CartesianMonoidalCategory.comp_lift, SSet.comp_const],
            Category.assoc, h₀, Category.assoc])
        (by
          rw [← Category.assoc,
            show SSet.ι₁ ≫ k ▷ (Δ[1] : SSet.{u}) = k ≫ SSet.ι₁ by
              simp [SSet.ι₁, CartesianMonoidalCategory.comp_lift, SSet.comp_const],
            Category.assoc, h₁, SSet.comp_const]) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [point, precomp, Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc,
      hoPullback.mk_fst]
    rw [MonoidalClosed.curry_pre_app, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · simp [point, precomp]
  · simp only [point, precomp, Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
      hoPullback.mk_path]
    rw [pathSpace.ofHom, pathSpace.ofHom, ← MonoidalClosed.curry_natural_right, Category.assoc,
      MonoidalClosed.curry_pre_app]

end mappingFibre

end HigherCat

end
