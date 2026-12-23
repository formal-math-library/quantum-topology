import Canon.Lemmas.FurtherTheory.ExteriorProduct.Products
import Canon.Lemmas.FurtherTheory.ProductTensor.ProductAlgebraModule
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# Exterior products of product algebras

Let `B = B₀ × B₁` and `E = E₀ × E₁` be products of monoidal infinity-categories, over `N(Δᵒᵖ)`.  If
exterior products exhibit `E₀` and `E₁` as the tensor products over `A` of `B₀` and `B₁` with `C`,
then the exterior product exhibits `E` as that of `B` with `C`.

## Main results

* `FurtherTheory.isExteriorProduct_moduleBarMap_comp`: exterior products restrict along monoidal
  functors.
* `FurtherTheory.isStableRelativeTensor_of_isPullback`: exterior products of product algebras.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

/-- The fibres of a fibre product over the base are the products of the fibres. -/
theorem isIso_lift_fibreMap_of_isPullback {P X Y S : SSet.{u}} {q : P ⟶ S} {qX : X ⟶ S}
    {qY : Y ⟶ S} {t : P ⟶ X} {v : P ⟶ Y} (sq : IsPullback t v qX qY) (ht : t ≫ qX = q)
    (hv : v ≫ qY = q) (s : S _⦋0⦌) :
    IsIso (CartesianMonoidalCategory.lift (fibreMap t ht s) (fibreMap v hv s)) := by
  let i : (fibre qX s : SSet.{u}) ⊗ (fibre qY s : SSet.{u}) ⟶ P :=
    sq.lift (fst _ _ ≫ (fibre qX s).ι) (snd _ _ ≫ (fibre qY s).ι) (by
      rw [Category.assoc, Category.assoc, fibre_ι_comp, fibre_ι_comp, comp_const, comp_const])
  have hi : i ≫ q = SSet.const s := by
    rw [← ht, sq.lift_fst_assoc, Category.assoc, fibre_ι_comp, comp_const]
  refine ⟨Subcomplex.lift i (range_le_fibre _ _ _ hi), ?_, ?_⟩
  · refine (cancel_mono (fibre q s).ι).1 (sq.hom_ext ?_ ?_)
    · simp only [Category.assoc, Subcomplex.lift_ι_assoc, Category.id_comp]
      rw [sq.lift_fst, lift_fst_assoc]
      exact Subcomplex.lift_ι _ _
    · simp only [Category.assoc, Subcomplex.lift_ι_assoc, Category.id_comp]
      rw [sq.lift_snd, lift_snd_assoc]
      exact Subcomplex.lift_ι _ _
  · refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (fibre qX s).ι).1 ?_)
      ((cancel_mono (fibre qY s).ι).1 ?_)
    · rw [Category.assoc, Category.assoc, lift_fst_assoc, fibreMap, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc, sq.lift_fst, Category.id_comp]
    · rw [Category.assoc, Category.assoc, lift_snd_assoc, fibreMap, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc, sq.lift_snd, Category.id_comp]

variable {A B B' C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qB' : B' ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {g : A ⟶ C} {β : B ⟶ B'} {h : B' ⟶ E} {k : C ⟶ E}

/-- An exterior product of `B'` and `C`, restricted along a monoidal functor `B ⟶ B'`, is one of
`B` and `C`. -/
theorem isExteriorProduct_moduleBarMap_comp (hf : IsMonoidalFunctor p qB f)
    (hβ : IsMonoidalFunctor qB qB' β)
    {P : functorBar qB' qC (f ≫ β) g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB' qC qE (f ≫ β) g h k p P) :
    IsExteriorProduct qB qC qE f g (β ≫ h) k p
      (moduleBarMap _ (rightModuleMap_toAlgebra f hβ) ≫ P) := by
  obtain ⟨-, hg, hh, hk, hfg, hP⟩ := hP
  refine ⟨hf, hg, ⟨by rw [Category.assoc, hh.1, hβ.1], fun e he => hh.2 _ (hβ.2 e he)⟩, hk,
    by rw [← Category.assoc, hfg], ?_⟩
  have hs : functorBar.sides qB qC f g (β ≫ h) k =
      moduleBarMap _ (rightModuleMap_toAlgebra f hβ) ≫
        functorBar.sides qB' qC (f ≫ β) g h k := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [functorBar.sides, functorBar.sides, lift_fst, Category.assoc, lift_fst,
        reassoc_of% moduleBarMap_fst (rightModuleMap_toAlgebra f hβ),
        reassoc_of% rightModuleMap_arrow f hβ, Functor.map_comp]
    · rw [functorBar.sides, functorBar.sides, lift_snd, Category.assoc, lift_snd,
        reassoc_of% moduleBarMap_snd (rightModuleMap_toAlgebra f hβ)]
  have e := hP.comp_left (pullback.map (functorBar.sides qB qC f g (β ≫ h) k) _ _
    (exteriorSquares.sides qE) (moduleBarMap _ (rightModuleMap_toAlgebra f hβ)) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, hs]) (by rw [Category.comp_id, Category.id_comp]))
  simpa only [pullback.map, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc,
    Category.id_comp] using e

variable {B₀ B₁ E₀ E₁ : SSet.{u}} {q₀ : B₀ ⟶ NDelta.{u} 1} {q₁ : B₁ ⟶ NDelta.{u} 1}
  {s₀ : E₀ ⟶ NDelta.{u} 1} {s₁ : E₁ ⟶ NDelta.{u} 1} {b₀ : B ⟶ B₀} {b₁ : B ⟶ B₁} {e₀ : E ⟶ E₀}
  {e₁ : E ⟶ E₁} {h : B ⟶ E} {h₀ : B₀ ⟶ E₀} {h₁ : B₁ ⟶ E₁}

/-- **Exterior products of product algebras are relative tensor products** if those of the factors
are. -/
theorem isStableRelativeTensor_of_isPullback (sqB : IsPullback b₀ b₁ q₀ q₁)
    (sqE : IsPullback e₀ e₁ s₀ s₁) (hb₀ : IsMonoidalFunctor qB q₀ b₀)
    (hb₁ : IsMonoidalFunctor qB q₁ b₁) (he₀ : IsMonoidalFunctor qE s₀ e₀)
    (he₁ : IsMonoidalFunctor qE s₁ e₁) (hE : IsDeltaMonoidal 1 qE) (hs₀ : IsDeltaMonoidal 1 s₀)
    (hs₁ : IsDeltaMonoidal 1 s₁) (hh₀ : h ≫ e₀ = b₀ ≫ h₀) (hh₁ : h ≫ e₁ = b₁ ≫ h₁)
    (hr₀ : IsPresentablyLeftTensored.{w} (reversedMonoidal p)
      (rightModuleOfFunctor.toAlgebra q₀ (f ≫ b₀)))
    (hr₁ : IsPresentablyLeftTensored.{w} (reversedMonoidal p)
      (rightModuleOfFunctor.toAlgebra q₁ (f ≫ b₁)))
    (hl : IsLeftTensored p (leftModuleOfFunctor.toAlgebra qC g))
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    {P₀ : functorBar q₀ qC (f ≫ b₀) g ⟶ (deltaUnderlying 1 s₀ : SSet.{u})}
    {P₁ : functorBar q₁ qC (f ≫ b₁) g ⟶ (deltaUnderlying 1 s₁ : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g h k p P)
    (hP₀ : IsExteriorProduct q₀ qC s₀ (f ≫ b₀) g h₀ (k ≫ e₀) p P₀)
    (hP₁ : IsExteriorProduct q₁ qC s₁ (f ≫ b₁) g h₁ (k ≫ e₁) p P₁)
    (ht₀ : IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra q₀ (f ≫ b₀))
      (leftModuleOfFunctor.toAlgebra qC g) P₀)
    (ht₁ : IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra q₁ (f ≫ b₁))
      (leftModuleOfFunctor.toAlgebra qC g) P₁)
    (hT : ∃ _ : Quasicategory (deltaUnderlying 1 qE : SSet.{u}),
      InfinityCat.IsPresentable.{w} (deltaUnderlying 1 qE : SSet.{u}))
    (hTs : SSet.IsStableCategory (deltaUnderlying 1 qE : SSet.{u})) :
    IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g) P := by
  obtain ⟨_, hT⟩ := hT
  have := isIso_lift_fibreMap_of_isPullback sqE he₀.1 he₁.1 (NDelta.corolla 1)
  let c := asIso (CartesianMonoidalCategory.lift (fibreMap e₀ he₀.1 (NDelta.corolla 1))
    (fibreMap e₁ he₁.1 (NDelta.corolla 1)))
  have := quasicategory_of_iso c
  have hc := isEquivalence_of_isIso c.hom
  have ht := isStableRelativeTensor_productAlgebra sqB hb₀ hb₁ f hr₀ hr₁ hl ht₀ ht₁
    ⟨this, hc.isPresentable_iff.1 hT⟩ (isStableCategory_of_iso c hTs)
  have a₀ := (ExteriorProduct.isExteriorProduct_iff hs₀
    (isExteriorProduct_moduleBarMap_comp hP.1 hb₀ hP₀)).1
      (hh₀ ▸ ExteriorProduct.isExteriorProduct_comp hE hs₀ he₀ hP)
  have a₁ := (ExteriorProduct.isExteriorProduct_iff hs₁
    (isExteriorProduct_moduleBarMap_comp hP.1 hb₁ hP₁)).1
      (hh₁ ▸ ExteriorProduct.isExteriorProduct_comp hE hs₁ he₁ hP)
  have a := (Operators.areNaturallyEquivalent_lift a₀ a₁).comp_right c.inv
  refine (ht.comp_equivalence (e := c.inv) (e' := c.hom) hT hTs
    (fun _ _ _ _ h => SSet.mapsToColimit_of_isIso _ h)
    (fun _ _ _ _ h => SSet.mapsToColimit_of_isIso _ h) ?_ ?_).of_areNaturallyEquivalent ?_
  · rw [c.inv_hom_id]
    exact areNaturallyEquivalent_refl _
  · rw [c.hom_inv_id]
    exact areNaturallyEquivalent_refl _
  · rwa [← comp_lift, Category.assoc, show CartesianMonoidalCategory.lift _ _ ≫ c.inv = 𝟙 _ from
      c.hom_inv_id, Category.comp_id] at a

end FurtherTheory
