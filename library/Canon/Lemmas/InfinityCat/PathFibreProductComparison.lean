/-
Fibre products along left fibrations agree with fibre products by paths.
-/
import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ArrowRetraction

/-!
# Strict fibre products along a left fibration

For maps `f : X ⟶ V` and `g : U ⟶ V` over `B` with `f` a left fibration, the comparison from the
strict fibre product to the fibre product by paths is a homotopy equivalence over `B`: lift the
path from its source to `X`, keep the point of `U`, and contract the path onto its target. In
particular a cone that commutes up to a homotopy over `B` gives a map to the strict fibre product.
Applied to restriction of mapping objects along a monomorphism, this identifies maps out of a glued
prestack with the fibre product by paths of maps out of the pieces.

## Main results

* `InfinityCat.pathFibreProduct.hom_ext`
* `InfinityCat.pathFibreProduct.exists_strictification`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet Opposite
open SSet.modelCategoryQuillen SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)

/-- The homotopy starts at the image of the first projection. -/
theorem ι₀_homotopy : ι₀ ≫ homotopy f g = (fst f g).left ≫ f.left := by
  change ι₀ ≫ pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom) ▷ Δ[1] ≫ _ =
    (pullback.fst _ _ ≫ pullback.fst X.hom U.hom) ≫ f.left
  rw [← VerticalPath.comp_source, ← VerticalPath.ends_fst, ← pullback.condition_assoc]
  erw [pullback.lift_fst]
  rfl

/-- The homotopy ends at the image of the second projection. -/
theorem ι₁_homotopy : ι₁ ≫ homotopy f g = (snd f g).left ≫ g.left := by
  change ι₁ ≫ pullback.snd (imagesOfPair f g) (VerticalPath.ends V.hom) ▷ Δ[1] ≫ _ =
    (pullback.fst _ _ ≫ pullback.snd X.hom U.hom) ≫ g.left
  rw [← VerticalPath.comp_target, ← VerticalPath.ends_snd, ← pullback.condition_assoc]
  erw [pullback.lift_snd]
  rfl

/-- The homotopy lies over constant paths of the base. -/
theorem homotopy_hom : homotopy f g ≫ V.hom =
    CartesianMonoidalCategory.fst _ _ ≫ (pathFibreProduct f g).hom := by
  unfold homotopy
  erw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc]
  rw [← VerticalPath.source_comp, ← VerticalPath.ends_fst]
  erw [Category.assoc, ← pullback.condition_assoc]
  congr 2
  erw [pullback.lift_fst_assoc]
  rw [Category.assoc, Over.w f]

variable {f g}

/-- Maps to the fibre product by paths are determined by their projections and homotopy. -/
theorem hom_ext {Z : SSet.{u}} {z z' : Z ⟶ (pathFibreProduct f g).left}
    (h₁ : z ≫ (fst f g).left = z' ≫ (fst f g).left)
    (h₂ : z ≫ (snd f g).left = z' ≫ (snd f g).left)
    (h₃ : (z ▷ Δ[1]) ≫ homotopy f g = (z' ▷ Δ[1]) ≫ homotopy f g) : z = z' := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (VerticalPath.hom_ext _ ?_)
  · exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)
  · unfold homotopy at h₃
    exact (comp_whiskerRight_assoc _ _ _ _).trans (h₃.trans (comp_whiskerRight_assoc _ _ _ _).symm)

/-- The projections of the map of a strict cone, and its homotopy, which is constant. -/
theorem lift_projections {T : Over B} (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g) :
    (lift a b h).left ≫ (fst f g).left = a.left ∧ (lift a b h).left ≫ (snd f g).left = b.left ∧
      ((lift a b h).left ▷ Δ[1]) ≫ homotopy f g =
        CartesianMonoidalCategory.fst _ _ ≫ a.left ≫ f.left := by
  refine ⟨?_, ?_, ?_⟩
  · change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom = _
    erw [pullback.lift_fst_assoc, pullback.lift_fst]
  · change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.snd X.hom U.hom = _
    erw [pullback.lift_fst_assoc, pullback.lift_snd]
  · unfold homotopy
    erw [← comp_whiskerRight_assoc, pullback.lift_snd]
    rw [comp_whiskerRight_assoc, VerticalPath.refl, VerticalPath.whiskerRight_curry_ev,
      whiskerRight_fst]
    rfl

variable (f g)

/-- The strict fibre product, over the base through its first projection. -/
abbrev strict : Over B :=
  Over.mk (pullback.fst f.left g.left ≫ X.hom)

/-- The comparison from the strict fibre product, by constant paths. -/
def ofStrict : strict f g ⟶ pathFibreProduct f g :=
  lift (Over.homMk (pullback.fst f.left g.left) rfl)
    (Over.homMk (pullback.snd f.left g.left) (by
      change _ ≫ U.hom = pullback.fst f.left g.left ≫ X.hom
      rw [← Over.w f, ← Over.w g, pullback.condition_assoc]))
    (Over.OverMorphism.ext pullback.condition)

/-- The empty map into a simplicial set. -/
abbrev emptyIncl (Z : SSet.{u}) : ((⊥ : Z.Subcomplex) : SSet.{u}) ⟶ Z :=
  (⊥ : Z.Subcomplex).ι

/-- **Strictification.** Along a left fibration the fibre product by paths retracts onto the strict
one by a homotopy equivalence over the base, which keeps the second projection. -/
theorem exists_strictification (hf : leftFibrations f.left) :
    ∃ r : pathFibreProduct f g ⟶ strict f g,
      r.left ≫ pullback.snd f.left g.left = (snd f g).left ∧
      (∃ Φ : (strict f g).left ⊗ Δ[1] ⟶ (strict f g).left,
        ι₀ ≫ Φ = 𝟙 _ ∧ ι₁ ≫ Φ = (ofStrict f g).left ≫ r.left ∧
          Φ ≫ (strict f g).hom = CartesianMonoidalCategory.fst _ _ ≫ (strict f g).hom) ∧
      (∃ Ψ : (pathFibreProduct f g).left ⊗ Δ[1] ⟶ (pathFibreProduct f g).left,
        ι₀ ≫ Ψ = 𝟙 _ ∧ ι₁ ≫ Ψ = r.left ≫ (ofStrict f g).left ∧
          Ψ ≫ (pathFibreProduct f g).hom =
            CartesianMonoidalCategory.fst _ _ ≫ (pathFibreProduct f g).hom) := by
  let P := pathFibreProduct f g
  let G : P.left ⊗ Δ[1] ⟶ V.left := homotopy f g
  have he : ∀ {W : SSet.{u}} (x y : ((⊥ : P.left.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ W), x = y :=
    fun x y => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim
  obtain ⟨L, hL, -, hL₀⟩ := hf.exists_homotopy_lift (emptyIncl P.left) G
    (CartesianMonoidalCategory.fst _ _ ≫ SSet.Subcomplex.isInitialBot.to X.left) (fst f g).left
    (he _ _) (ι₀_homotopy f g).symm (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have hLX : L ≫ X.hom = CartesianMonoidalCategory.fst _ _ ≫ P.hom := by
    rw [← Over.w f, reassoc_of% hL]
    exact homotopy_hom f g
  have hr : (ι₁ ≫ L) ≫ f.left = (snd f g).left ≫ g.left := by
    rw [Category.assoc, hL]
    exact ι₁_homotopy f g
  let r : P ⟶ strict f g := Over.homMk (pullback.lift (ι₁ ≫ L) (snd f g).left hr) (by
    change pullback.lift (ι₁ ≫ L) (snd f g).left hr ≫ pullback.fst _ _ ≫ X.hom = P.hom
    rw [pullback.lift_fst_assoc, Category.assoc, hLX, ι₁_fst_assoc])
  have hr₁ : r.left ≫ pullback.fst f.left g.left = ι₁ ≫ L := pullback.lift_fst _ _ _
  have hr₂ : r.left ≫ pullback.snd f.left g.left = (snd f g).left := pullback.lift_snd _ _ _
  have hi := lift_projections (f := f) (g := g)
    (T := strict f g) (Over.homMk (pullback.fst f.left g.left) rfl)
    (Over.homMk (pullback.snd f.left g.left) (by
      change _ ≫ U.hom = pullback.fst f.left g.left ≫ X.hom
      rw [← Over.w f, ← Over.w g, pullback.condition_assoc]))
    (Over.OverMorphism.ext pullback.condition)
  let i := (ofStrict f g).left
  have hi₁ : i ≫ (fst f g).left = pullback.fst f.left g.left := hi.1
  have hi₂ : i ≫ (snd f g).left = pullback.snd f.left g.left := hi.2.1
  have hi₃ : (i ▷ Δ[1]) ≫ G =
      CartesianMonoidalCategory.fst _ _ ≫ pullback.fst f.left g.left ≫ f.left := hi.2.2
  refine ⟨r, hr₂, ?_, ?_⟩
  · refine ⟨pullback.lift ((i ▷ Δ[1]) ≫ L)
      (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd f.left g.left)
      (by rw [Category.assoc, hL, hi₃, Category.assoc, pullback.condition]; rfl), ?_, ?_, ?_⟩
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, hL₀, hi₁, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.id_comp]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, Category.assoc, hr₁]
      · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.assoc, hr₂, hi₂]
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ X.hom = _
      rw [pullback.lift_fst_assoc, Category.assoc, hLX]
      exact (whiskerRight_fst_assoc _ _ _).trans
        (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) (Over.w (ofStrict f g)))
  · let M : (P.left ⊗ Δ[1]) ⊗ Δ[1] ⟶ V.left :=
      (α_ P.left Δ[1] Δ[1]).hom ≫ (P.left ◁ maxMap) ≫ G
    have hM : M ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫
        CartesianMonoidalCategory.fst _ _ ≫ P.hom := by
      simp only [M, G, Category.assoc, homotopy_hom]
      exact ((congrArg ((α_ P.left Δ[1] Δ[1]).hom ≫ ·) (whiskerLeft_fst_assoc _ _ _))).trans
        (associator_hom_fst_assoc _ _ _ _)
    have hM₀ : ι₀ ≫ M = G := by
      have : ι₀ ≫ (α_ P.left Δ[1] Δ[1]).hom ≫ (P.left ◁ maxMap) = 𝟙 (P.left ⊗ Δ[1]) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp
        · simp only [Category.assoc, whiskerLeft_snd]
          rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc, Category.id_comp]
          convert lift_maxMap_zero (CartesianMonoidalCategory.snd P.left Δ[1]) using 2
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
      exact (congrArg (· ≫ G) this).trans (Category.id_comp G) |> (fun h => by
        simpa only [M, Category.assoc] using h)
    have hM₁ : ι₁ ≫ M = CartesianMonoidalCategory.fst _ _ ≫ ι₁ ≫ G := by
      have : ι₁ ≫ (α_ P.left Δ[1] Δ[1]).hom ≫ (P.left ◁ maxMap) =
          CartesianMonoidalCategory.fst _ _ ≫ ι₁ := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp
        · simp only [Category.assoc, whiskerLeft_snd, ι₁_snd]
          rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc]
          refine Eq.trans ?_ ((lift_maxMap_one (CartesianMonoidalCategory.snd P.left Δ[1])).trans
            (SSet.comp_const _ _).symm)
          congr 1
      simpa only [M, Category.assoc] using congrArg (· ≫ G) this
    let c := VerticalPath.curry V.hom M hM
    have hLU : L ≫ X.hom =
        (CartesianMonoidalCategory.fst _ _ ≫ (snd f g).left) ≫ U.hom := by
      rw [hLX, Category.assoc, Over.w (snd f g)]
    let Ψ : P.left ⊗ Δ[1] ⟶ P.left := pullback.lift
      (pullback.lift L (CartesianMonoidalCategory.fst _ _ ≫ (snd f g).left) hLU) c (by
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, Category.assoc, VerticalPath.ends_fst, imagesOfPair,
            pullback.lift_fst, pullback.lift_fst_assoc, hL, VerticalPath.comp_source,
            VerticalPath.whiskerRight_curry_ev, hM₀]
        · rw [Category.assoc, Category.assoc, VerticalPath.ends_snd, imagesOfPair,
            pullback.lift_snd, pullback.lift_snd_assoc, VerticalPath.comp_target,
            VerticalPath.whiskerRight_curry_ev, hM₁, ι₁_homotopy, Category.assoc])
    have hΨ₁ : Ψ ≫ (fst f g).left = L := by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom = _
      rw [pullback.lift_fst_assoc, pullback.lift_fst]
    have hΨ₂ : Ψ ≫ (snd f g).left = CartesianMonoidalCategory.fst _ _ ≫ (snd f g).left := by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.snd X.hom U.hom = _
      rw [pullback.lift_fst_assoc, pullback.lift_snd]
    have hΨ₃ : (Ψ ▷ Δ[1]) ≫ G = M := by
      change (pullback.lift _ _ _ ▷ Δ[1]) ≫ pullback.snd _ _ ▷ Δ[1] ≫ VerticalPath.ev V.hom = _
      rw [← comp_whiskerRight_assoc, pullback.lift_snd, VerticalPath.whiskerRight_curry_ev]
    refine ⟨Ψ, hom_ext ?_ ?_ ?_, hom_ext ?_ ?_ ?_, ?_⟩
    · rw [Category.assoc, hΨ₁, hL₀, Category.id_comp]
    · rw [Category.assoc, hΨ₂, ι₀_fst_assoc, Category.id_comp]
    · rw [comp_whiskerRight_assoc, hΨ₃, id_whiskerRight, Category.id_comp]
      refine Eq.trans ?_ (congrArg (· ≫ G) (show
        (ι₀ ▷ Δ[1]) ≫ (α_ P.left Δ[1] Δ[1]).hom ≫ (P.left ◁ maxMap) = 𝟙 (P.left ⊗ Δ[1]) from ?_))
        |>.trans (Category.id_comp G)
      · simp only [M, Category.assoc]
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp
        · simp only [Category.assoc, whiskerLeft_snd]
          rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc, Category.id_comp]
          convert lift_zero_maxMap (CartesianMonoidalCategory.snd P.left Δ[1]) using 2
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    · rw [Category.assoc, hΨ₁, Category.assoc, hi₁, hr₁]
    · rw [Category.assoc, hΨ₂, ι₁_fst_assoc, Category.assoc, hi₂, hr₂]
    · rw [comp_whiskerRight_assoc, hΨ₃, comp_whiskerRight_assoc, hi₃]
      erw [whiskerRight_fst_assoc]
      rw [reassoc_of% hr₁, hL]
      refine Eq.trans (?_ : _ = ((ι₁ ▷ Δ[1]) ≫ (α_ P.left Δ[1] Δ[1]).hom ≫ (P.left ◁ maxMap)) ≫ G) ?_
      · simp only [M, Category.assoc]
      rw [show (ι₁ ▷ Δ[1]) ≫ (α_ P.left Δ[1] Δ[1]).hom ≫ (P.left ◁ maxMap) =
        CartesianMonoidalCategory.fst _ _ ≫ ι₁ from ?_, Category.assoc]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, ι₁_snd]
        rw [← Category.assoc (α_ _ _ _).hom, ← Category.assoc]
        refine Eq.trans ?_ ((lift_one_maxMap (CartesianMonoidalCategory.snd P.left Δ[1])).trans
          (SSet.comp_const _ _).symm)
        congr 1
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom ≫ X.hom = _
      rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, hLX]

end InfinityCat.pathFibreProduct

end
