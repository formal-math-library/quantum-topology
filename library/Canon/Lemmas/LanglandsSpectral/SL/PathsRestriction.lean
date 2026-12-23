import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy

/-!
# Restriction of fibre products by paths over a discrete space of parameters

Let `f : X ⟶ V` and `g : U ⟶ V` be maps over `B`, `π : V ⟶ R` a map to a discrete left
fibration, `t : M ⟶ R` a map and `ρ` a map from the pullback of `V` along `t` to `V`.  The paths
between images lie over constant points of `R`, so they are moved by `ρ`: from points with
parameter `t m` to points with the images of their `ρ`.  For finite subsets of a curve, paths of
sections near a larger subset restrict to paths near a smaller one.

## Main definitions and results

* `LanglandsSpectral.pathFibreProduct.restrictPath`: the map, with its projections and naturality.
* `LanglandsSpectral.pathFibreProduct.restrictPath_eq_self`: trivial case.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open InfinityCat InfinityCat.pathFibreProduct

noncomputable section

namespace LanglandsSpectral.pathFibreProduct

variable {B : SSet.{u}} {X U V R M T : Over B} {f : X ⟶ V} {g : U ⟶ V} {π : V ⟶ R}
  (hR : IsDiscreteLeftFibration R.hom) {t : M ⟶ R} (τ : T ⟶ pathFibreProduct f g) (m : T ⟶ M)
  (hm : τ ≫ fst f g ≫ f ≫ π = m ≫ t)

include hR in
/-- The paths lie over constant parameters. -/
theorem homotopy_parameter :
    homotopy f g ≫ π.left =
      CartesianMonoidalCategory.fst _ _ ≫ (fst f g).left ≫ f.left ≫ π.left := by
  refine (hR.eq_fst_comp_of_homotopy _ ?_ (b := (pathFibreProduct f g).hom)).trans ?_
  · rw [Category.assoc, Over.w π, homotopy_hom]
  · rw [reassoc_of% (ι₀_homotopy f g)]

include hR hm in
/-- The parameter is the same at the second end. -/
theorem snd_parameter : τ ≫ snd f g ≫ g ≫ π = m ≫ t := by
  rw [← hm]
  refine congrArg (τ ≫ ·) (Over.OverMorphism.ext ?_)
  change (snd f g).left ≫ g.left ≫ π.left = (fst f g).left ≫ f.left ≫ π.left
  rw [← reassoc_of% (ι₁_homotopy f g), homotopy_parameter hR, ι₁_fst_assoc]

/-- The path of a point with the parameter, in the pullback of the target. -/
def parameterPath : T.left ⊗ Δ[1] ⟶ pullback π.left t.left :=
  pullback.lift ((τ.left ▷ Δ[1]) ≫ homotopy f g) (CartesianMonoidalCategory.fst _ _ ≫ m.left) (by
    rw [Category.assoc, homotopy_parameter hR, whiskerRight_fst_assoc, Category.assoc]
    exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) (congrArg CommaMorphism.left hm))

variable (ρ : pullback π.left t.left ⟶ V.left) (hρ : ρ ≫ V.hom = pullback.snd _ _ ≫ M.hom)
  (x : T ⟶ X) (y : T ⟶ U)
  (hx : pullback.lift (τ ≫ fst f g ≫ f).left m.left
      (congrArg CommaMorphism.left (((Category.assoc _ _ _).trans
        (congrArg (τ ≫ ·) (Category.assoc _ _ _))).trans hm)) ≫ ρ = x.left ≫ f.left)
  (hy : pullback.lift (τ ≫ snd f g ≫ g).left m.left
      (congrArg CommaMorphism.left (((Category.assoc _ _ _).trans
        (congrArg (τ ≫ ·) (Category.assoc _ _ _))).trans (snd_parameter hR τ m hm))) ≫ ρ =
      y.left ≫ g.left)

/-- **Restriction of the paths.** -/
def restrictPath : T ⟶ pathFibreProduct f g :=
  ofPath x y (parameterPath hR τ m hm ≫ ρ)
    (by rw [Category.assoc, hρ, parameterPath, pullback.lift_snd_assoc, Category.assoc, Over.w m])
    (by
      rw [← hx, ← Category.assoc]
      refine congrArg (· ≫ ρ) (pullback.hom_ext ?_ ?_)
      · rw [Category.assoc, parameterPath, pullback.lift_fst, pullback.lift_fst, ι₀_comp_assoc,
          ι₀_homotopy]
        rfl
      · rw [Category.assoc, parameterPath, pullback.lift_snd, pullback.lift_snd, ι₀_fst_assoc])
    (by
      rw [← hy, ← Category.assoc]
      refine congrArg (· ≫ ρ) (pullback.hom_ext ?_ ?_)
      · rw [Category.assoc, parameterPath, pullback.lift_fst, pullback.lift_fst, ι₁_comp_assoc,
          ι₁_homotopy]
        rfl
      · rw [Category.assoc, parameterPath, pullback.lift_snd, pullback.lift_snd, ι₁_fst_assoc])

/-- The first point of a restricted path. -/
theorem restrictPath_fst : restrictPath hR τ m hm ρ hρ x y hx hy ≫ fst f g = x :=
  ofPath_fst _ _ _ _ _ _

/-- The second point of a restricted path. -/
theorem restrictPath_snd : restrictPath hR τ m hm ρ hρ x y hx hy ≫ snd f g = y :=
  ofPath_snd _ _ _ _ _ _

/-- Restriction is natural. -/
theorem comp_restrictPath {T' : Over B} (k : T' ⟶ T)
    (hm' : (k ≫ τ) ≫ fst f g ≫ f ≫ π = (k ≫ m) ≫ t) (x' : T' ⟶ X) (y' : T' ⟶ U) (hx' hy')
    (ex : x' = k ≫ x) (ey : y' = k ≫ y) :
    k ≫ restrictPath hR τ m hm ρ hρ x y hx hy =
      restrictPath hR (k ≫ τ) (k ≫ m) hm' ρ hρ x' y' hx' hy' := by
  refine Over.OverMorphism.ext (hom_ext ?_ ?_ ?_)
  · rw [← Over.comp_left, ← Over.comp_left, Category.assoc, restrictPath_fst, restrictPath_fst, ex]
  · rw [← Over.comp_left, ← Over.comp_left, Category.assoc, restrictPath_snd, restrictPath_snd, ey]
  · rw [Over.comp_left, comp_whiskerRight, Category.assoc, restrictPath, ofPath_homotopy,
      restrictPath, ofPath_homotopy, ← Category.assoc]
    refine congrArg (· ≫ ρ) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, parameterPath, pullback.lift_fst, parameterPath, pullback.lift_fst,
        Over.comp_left, comp_whiskerRight_assoc]
    · rw [Category.assoc, parameterPath, pullback.lift_snd, parameterPath, pullback.lift_snd,
        whiskerRight_fst_assoc]
      rfl

/-- **Restriction is trivial along a trivial parameter.** -/
theorem restrictPath_eq_self (e : R ⟶ M) (he : e ≫ t = 𝟙 R)
    (hρe : pullback.lift (𝟙 V.left) (π.left ≫ e.left)
      (by rw [Category.assoc, ← Over.comp_left, he]; simp) ≫ ρ = 𝟙 _)
    (hme : m = τ ≫ fst f g ≫ f ≫ π ≫ e) (ex : x = τ ≫ fst f g) (ey : y = τ ≫ snd f g) :
    restrictPath hR τ m hm ρ hρ x y hx hy = τ := by
  refine Over.OverMorphism.ext (hom_ext ?_ ?_ ?_)
  · rw [← Over.comp_left, ← Over.comp_left, restrictPath_fst, ex]
  · rw [← Over.comp_left, ← Over.comp_left, restrictPath_snd, ey]
  · rw [restrictPath, ofPath_homotopy]
    refine Eq.trans ?_ ((congrArg ((τ.left ▷ Δ[1] ≫ homotopy f g) ≫ ·) hρe).trans
      (Category.comp_id _))
    rw [← Category.assoc _ _ ρ]
    refine congrArg (· ≫ ρ) (pullback.hom_ext ?_ ?_)
    · rw [parameterPath, pullback.lift_fst, Category.assoc (τ.left ▷ Δ[1] ≫ homotopy f g),
        pullback.lift_fst, Category.comp_id]
    · rw [parameterPath, pullback.lift_snd, Category.assoc (τ.left ▷ Δ[1] ≫ homotopy f g),
        pullback.lift_snd, Category.assoc, reassoc_of% (homotopy_parameter (π := π) hR),
        whiskerRight_fst_assoc, hme]
      rfl

/-- Restriction is trivial on points with a trivial parameter. -/
theorem comp_restrictPath_eq_self (e : R ⟶ M) (he : e ≫ t = 𝟙 R)
    (hρe : pullback.lift (𝟙 V.left) (π.left ≫ e.left)
      (by rw [Category.assoc, ← Over.comp_left, he]; simp) ≫ ρ = 𝟙 _)
    {T' : Over B} (k : T' ⟶ T) (hme : k ≫ m = (k ≫ τ) ≫ fst f g ≫ f ≫ π ≫ e)
    (ex : k ≫ x = (k ≫ τ) ≫ fst f g) (ey : k ≫ y = (k ≫ τ) ≫ snd f g) :
    k ≫ restrictPath hR τ m hm ρ hρ x y hx hy = k ≫ τ := by
  have hm' : (k ≫ τ) ≫ fst f g ≫ f ≫ π = (k ≫ m) ≫ t := by
    rw [Category.assoc, hm, Category.assoc]
  rw [comp_restrictPath hR τ m hm ρ hρ x y hx hy k hm' (k ≫ x) (k ≫ y) ?_ ?_ rfl rfl]
  · exact restrictPath_eq_self hR _ _ hm' ρ hρ _ _ _ _ e he hρe hme ex ey
  · refine Eq.trans ?_ ((congrArg (k.left ≫ ·) hx).trans (Category.assoc _ _ _).symm)
    rw [← Category.assoc k.left]
    refine congrArg (· ≫ ρ) (pullback.hom_ext ?_ ?_)
    · simp only [Category.assoc, pullback.lift_fst, Over.comp_left]
    · simp only [Category.assoc, pullback.lift_snd, Over.comp_left]
  · refine Eq.trans ?_ ((congrArg (k.left ≫ ·) hy).trans (Category.assoc _ _ _).symm)
    rw [← Category.assoc k.left]
    refine congrArg (· ≫ ρ) (pullback.hom_ext ?_ ?_)
    · simp only [Category.assoc, pullback.lift_fst, Over.comp_left]
    · simp only [Category.assoc, pullback.lift_snd, Over.comp_left]

end LanglandsSpectral.pathFibreProduct

end
