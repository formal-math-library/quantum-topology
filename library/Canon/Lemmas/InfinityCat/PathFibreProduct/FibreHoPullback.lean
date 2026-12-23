import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.PathFibreProductComparison

/-!
# Fibres of fibre products by paths are homotopy fibre products

Over a vertex of the base a path lying over a constant path is a path in the fibre, so the fibre
of a fibre product by paths is the homotopy fibre product of the maps of fibres.

## Main definitions and results

* `InfinityCat.pathFibreProduct.toFibreHoPullback`: the comparison, an isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open SSet HigherCat

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V) (s : B _⦋0⦌)

/-- The paths of the fibre at a vertex, the interval first. -/
def fibrePath : Δ[1] ⊗ pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) s) ⟶
    pullback V.hom (SSet.const (X := Δ[0]) s) :=
  pullback.lift ((β_ _ _).hom ≫ (pullback.fst _ _ ▷ Δ[1]) ≫ homotopy f g)
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, Category.assoc, homotopy_hom, whiskerRight_fst_assoc,
        pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const])

/-- The ends of the paths are the images of the two projections. -/
theorem incl_fibrePath :
    pathSpace.incl _ 0 ≫ fibrePath f g s =
        pullbackFibreMap (fst f g).left (Over.w _) _ ≫ pullbackFibreMap f.left (Over.w f) _ ∧
      pathSpace.incl _ 1 ≫ fibrePath f g s =
        pullbackFibreMap (snd f g).left (Over.w _) _ ≫ pullbackFibreMap g.left (Over.w g) _ := by
  constructor <;> refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · simp only [Category.assoc, pullbackFibreMap_fst_assoc, fibrePath,
      pullback.lift_fst]
    rw [← ι₀_homotopy, ← ι₀_comp_assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)
  · simp only [Category.assoc, pullbackFibreMap_fst_assoc, fibrePath,
      pullback.lift_fst]
    rw [← ι₁_homotopy, ← ι₁_comp_assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)

/-- **The fibre of a fibre product by paths to the homotopy fibre product of the fibres.** -/
def toFibreHoPullback : pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) s) ⟶
    hoPullback (pullbackFibreMap f.left (Over.w f) (SSet.const (X := Δ[0]) s))
      (pullbackFibreMap g.left (Over.w g) (SSet.const (X := Δ[0]) s)) :=
  hoPullback.mk (pullbackFibreMap (fst f g).left (Over.w _) _)
    (pullbackFibreMap (snd f g).left (Over.w _) _) (curry (fibrePath f g s))
    (by rw [pathSpace.comp_ev, uncurry_curry, (incl_fibrePath f g s).1])
    (by rw [pathSpace.comp_ev, uncurry_curry, (incl_fibrePath f g s).2])

/-- A map into the fibre is determined by its image in the homotopy fibre product. -/
instance mono_toFibreHoPullback : Mono (toFibreHoPullback f g s) := by
  refine ⟨fun {Z} z z' h ↦ pullback.hom_ext (hom_ext ?_ ?_ ?_)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · simpa [toFibreHoPullback, pullbackFibreMap_fst] using
      congrArg (· ≫ hoPullback.fst _ _ ≫ pullback.fst _ _) h
  · simpa [toFibreHoPullback, pullbackFibreMap_fst] using
      congrArg (· ≫ hoPullback.snd _ _ ≫ pullback.fst _ _) h
  · have h' := congrArg (fun φ ↦ uncurry (φ ≫ hoPullback.path _ _) ≫ pullback.fst _ _) h
    simp only [toFibreHoPullback, Category.assoc, hoPullback.mk_path, uncurry_natural_left,
      uncurry_curry, fibrePath, pullback.lift_fst] at h'
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, cancel_epi] at h'
    simpa only [comp_whiskerRight, Category.assoc] using h'

omit f g s in
/-- The inclusion at a vertex of the interval, the interval first. -/
theorem _root_.HigherCat.pathSpace.incl_zero (K : SSet.{u}) :
    pathSpace.incl K 0 = ι₀ ≫ (β_ K Δ[1]).hom :=
  CartesianMonoidalCategory.hom_ext _ _ rfl rfl

omit f g s in
/-- The inclusion at the other vertex of the interval, the interval first. -/
theorem _root_.HigherCat.pathSpace.incl_one (K : SSet.{u}) :
    pathSpace.incl K 1 = ι₁ ≫ (β_ K Δ[1]).hom :=
  CartesianMonoidalCategory.hom_ext _ _ rfl rfl

/-- Two points of the fibres and a path between their images give a point of the fibre of the
fibre product by paths. -/
theorem exists_of_fibrePaths {K : SSet.{u}} (a : K ⟶ pullback X.hom (SSet.const (X := Δ[0]) s))
    (b : K ⟶ pullback U.hom (SSet.const (X := Δ[0]) s))
    (q : Δ[1] ⊗ K ⟶ pullback V.hom (SSet.const (X := Δ[0]) s))
    (h₀ : pathSpace.incl K 0 ≫ q = a ≫ pullbackFibreMap f.left (Over.w f) _)
    (h₁ : pathSpace.incl K 1 ≫ q = b ≫ pullbackFibreMap g.left (Over.w g) _) :
    ∃ ψ : K ⟶ pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) s),
      ψ ≫ pullbackFibreMap (fst f g).left (Over.w _) _ = a ∧
        ψ ≫ pullbackFibreMap (snd f g).left (Over.w _) _ = b ∧
          Δ[1] ◁ ψ ≫ fibrePath f g s = q := by
  let Φ : K ⊗ Δ[1] ⟶ V.left := (β_ K Δ[1]).hom ≫ q ≫ pullback.fst _ _
  have hΦ : Φ ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ SSet.const s := by
    simp only [Φ, Category.assoc, pullback.condition, SSet.comp_const]
  have hs : ι₀ ≫ Φ = a ≫ pullback.fst _ _ ≫ f.left := by
    rw [← pullbackFibreMap_fst f.left (Over.w f), ← reassoc_of% h₀, pathSpace.incl_zero,
      Category.assoc]
  have ht : ι₁ ≫ Φ = b ≫ pullback.fst _ _ ≫ g.left := by
    rw [← pullbackFibreMap_fst g.left (Over.w g), ← reassoc_of% h₁, pathSpace.incl_one,
      Category.assoc]
  let y : K ⟶ (pathFibreProduct f g).left :=
    pullback.lift (pullback.lift (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _)
      (by simp only [Category.assoc, pullback.condition, SSet.comp_const]))
      (VerticalPath.curry V.hom Φ hΦ) (by
        apply pullback.hom_ext
        · refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
            (pullback.lift_fst_assoc _ _ _ _)).trans ?_)
          rw [Category.assoc, Category.assoc, VerticalPath.ends_fst, VerticalPath.comp_source,
            VerticalPath.whiskerRight_curry_ev, hs]
        · refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
            (pullback.lift_snd_assoc _ _ _ _)).trans ?_)
          rw [Category.assoc, Category.assoc, VerticalPath.ends_snd, VerticalPath.comp_target,
            VerticalPath.whiskerRight_curry_ev, ht])
  have hy₁ : y ≫ (fst f g).left = a ≫ pullback.fst _ _ :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  have hy₂ : y ≫ (snd f g).left = b ≫ pullback.fst _ _ :=
    (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have hy₃ : (y ▷ Δ[1]) ≫ homotopy f g = Φ := by
    unfold homotopy
    erw [← comp_whiskerRight_assoc, pullback.lift_snd, VerticalPath.whiskerRight_curry_ev]
  have hy : y ≫ (pathFibreProduct f g).hom = SSet.const s := by
    rw [← Over.w (fst f g), reassoc_of% hy₁, pullback.condition, SSet.comp_const, SSet.comp_const]
  refine ⟨pullback.lift y (stdSimplex.isTerminalObj₀.from _) (by rw [hy, SSet.comp_const]),
    pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _),
    pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _),
    pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · rw [Category.assoc, pullbackFibreMap_fst, pullback.lift_fst_assoc, hy₁]
  · rw [Category.assoc, pullbackFibreMap_fst, pullback.lift_fst_assoc, hy₂]
  · simp only [fibrePath, Category.assoc, pullback.lift_fst]
    rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
      pullback.lift_fst, hy₃]
    simp only [Φ, SymmetricCategory.symmetry_assoc]

/-- Every map into the homotopy fibre product of the fibres comes from the fibre. -/
theorem exists_comp_toFibreHoPullback {K : SSet.{u}}
    (φ : K ⟶ hoPullback (pullbackFibreMap f.left (Over.w f) (SSet.const (X := Δ[0]) s))
      (pullbackFibreMap g.left (Over.w g) (SSet.const (X := Δ[0]) s))) :
    ∃ ψ, ψ ≫ toFibreHoPullback f g s = φ := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := exists_of_fibrePaths f g s (φ ≫ hoPullback.fst _ _)
    (φ ≫ hoPullback.snd _ _) (uncurry (φ ≫ hoPullback.path _ _))
    (by rw [← pathSpace.comp_ev, Category.assoc, Category.assoc, hoPullback.condition₀])
    (by rw [← pathSpace.comp_ev, Category.assoc, Category.assoc, hoPullback.condition₁])
  refine ⟨ψ, hoPullback.hom_ext ?_ ?_ (uncurry_injective ?_)⟩
  · rw [toFibreHoPullback, Category.assoc, hoPullback.mk_fst, hψ₁]
  · rw [toFibreHoPullback, Category.assoc, hoPullback.mk_snd, hψ₂]
  · rw [toFibreHoPullback, Category.assoc, hoPullback.mk_path, uncurry_natural_left,
      uncurry_curry, hψ₃]

instance isIso_toFibreHoPullback : IsIso (toFibreHoPullback f g s) := by
  obtain ⟨ψ, hψ⟩ := exists_comp_toFibreHoPullback f g s (𝟙 _)
  exact ⟨ψ, (cancel_mono (toFibreHoPullback f g s)).1 (by
    rw [Category.assoc, hψ, Category.comp_id, Category.id_comp]), hψ⟩

end InfinityCat.pathFibreProduct

end
