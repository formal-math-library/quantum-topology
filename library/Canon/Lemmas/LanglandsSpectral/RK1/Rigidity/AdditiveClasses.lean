import Canon.Lemmas.InfinityCat.Operators.BraidedFunctor
import Canon.Lemmas.InfinityCat.Operators.ColourExact
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.ShiftedUnit

/-!
# Additive classes of degree two in homotopy categories

For three symmetric monoidal exact functors of stable tensor categories, a class of degree two of
the unit of the source whose images under the first is the sum of those under the other two is
zero, if high classes of the source vanish, natural numbers are invertible on the unit of the
target and the latter two functors detect products.  All is read in the homotopy categories of the
underlying infinity-categories.

## Main results

* `LanglandsSpectral.eq_zero_of_additive_class`: the vanishing.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory InfinityFoundations InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsSpectral

/-- The functor of homotopy categories of a symmetric monoidal functor. -/
abbrev hoUnderlying {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) :
    hoFunctor.obj (underlyingSSet C) ⥤ hoFunctor.obj (underlyingSSet D) :=
  (hoFunctor.map (underlyingFunctor hf).hom).toFunctor

variable {C D : SymmetricMonoidalInfinityCategory.{u}} [UnivLE.{w, u}]
  [HasShift (hoFunctor.obj (underlyingSSet C)) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet C))]
  [Preadditive (hoFunctor.obj (underlyingSSet C))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet C)) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet C))]
  [HasShift (hoFunctor.obj (underlyingSSet D)) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet D))]
  [Preadditive (hoFunctor.obj (underlyingSSet D))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet D)) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet D))]
  [Quasicategory (underlyingSSet C)] [Quasicategory (underlyingSSet D)]
  {f f₁ f₂ : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
  (hf₁ : IsSymmetricMonoidalFunctor C D f₁) (hf₂ : IsSymmetricMonoidalFunctor C D f₂)

/-- **An additive class of degree two is zero.** -/
theorem eq_zero_of_additive_class
    (φ : SuspensionIso (underlyingSSet C)
      (shiftFunctor (hoFunctor.obj (underlyingSSet C)) (1 : ℤ)))
    (hdC : ∀ T : Triangle (hoFunctor.obj (underlyingSSet C)),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (ψ : SuspensionIso (underlyingSSet D)
      (shiftFunctor (hoFunctor.obj (underlyingSSet D)) (1 : ℤ)))
    (hdD : ∀ T : Triangle (hoFunctor.obj (underlyingSSet D)),
      T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    (hzC : ∃ z, IsZeroVertex (underlyingSSet C) z) (hzD : ∃ z, IsZeroVertex (underlyingSSet D) z)
    (hcoC : SSet.IsCocomplete.{w} (underlyingSSet C))
    (hcoD : SSet.IsCocomplete.{w} (underlyingSSet D))
    (hTC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    (hTD : ∀ T, D.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    (hR : SSet.PreservesSmallColimits.{w} (underlyingFunctor hf).hom)
    (hR₁ : SSet.PreservesSmallColimits.{w} (underlyingFunctor hf₁).hom)
    (hR₂ : SSet.PreservesSmallColimits.{w} (underlyingFunctor hf₂).hom)
    {oC : (underlyingSSet C) _⦋0⦌} (hoC : C.IsUnitObject oC)
    {oD : (underlyingSSet D) _⦋0⦌} (hoD : D.IsUnitObject oD)
    {L : hoFunctor.obj (underlyingSSet C)} (i : L ≅ (hoObj oC)⟦(2 : ℤ)⟧)
    {L' : hoFunctor.obj (underlyingSSet D)} (i' : L' ≅ (hoObj oD)⟦(2 : ℤ)⟧)
    (e : hoObj oC ⟶ L)
    (ι : hoObj oD ≅ (hoUnderlying hf).obj (hoObj oC)) (ι₁ : hoObj oD ≅
        (hoUnderlying hf₁).obj (hoObj oC))
    (ι₂ : hoObj oD ≅ (hoUnderlying hf₂).obj (hoObj oC))
    (σ : (hoUnderlying hf).obj L ≅ L') (σ₁ : (hoUnderlying hf₁).obj L ≅ L')
        (σ₂ : (hoUnderlying hf₂).obj L ≅ L')
    (hadd : ι.hom ≫ (hoUnderlying hf).map e ≫ σ.hom =
      ι₁.hom ≫ (hoUnderlying hf₁).map e ≫ σ₁.hom + ι₂.hom ≫ (hoUnderlying hf₂).map e ≫ σ₂.hom)
    (hN : ∀ N : ℕ, N ≠ 0 → IsIso (N • 𝟙 (hoObj oD : hoFunctor.obj (underlyingSSet D))))
    (hnil : ∃ n : ℕ, Subsingleton ((hoObj oC : hoFunctor.obj (underlyingSSet C)) ⟶
      (hoObj oC)⟦(2 * n : ℤ)⟧))
    (hdet : ∀ (n : ℕ) (x : (hoObj oC : hoFunctor.obj (underlyingSSet C)) ⟶
        (hoObj oC)⟦(2 * n : ℤ)⟧), x ≠ 0 →
      ∀ (τ : (hoUnderlying hf₁).obj ((hoObj oC)⟦(2 * n : ℤ)⟧) ≅
          (hoUnderlying hf₂).obj ((hoObj oC)⟦(2 * n : ℤ)⟧))
        (Y : hoFunctor.obj (underlyingSSet C)) (g : (hoObj oC)⟦(2 * n : ℤ)⟧ ⟶ Y),
        (hoUnderlying hf₁).map x ≫ τ.hom ≫ (hoUnderlying hf₂).map g = 0 → g = 0) :
    e = 0 := by
  obtain ⟨_, _, _, _, _, _, _, LC, _, hLC, _, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hcoC hTC hzC φ hdC
  obtain ⟨_, _, _, _, _, _, _, LD, _, hLD, _, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hcoD hTD hzD ψ hdD
  have : LC.IsEquivalence := hLC ▸ isEquivalence_underlyingToColours C
  have : LD.IsEquivalence := hLD ▸ isEquivalence_underlyingToColours D
  obtain ⟨_, _, -⟩ := exists_isTriangulated_colourMap LC hLC LD hLD hf φ hdC ψ hdD hzC hzD hcoC hR
  obtain ⟨_, _, -⟩ :=
    exists_isTriangulated_colourMap LC hLC LD hLD hf₁ φ hdC ψ hdD hzC hzD hcoC hR₁
  obtain ⟨_, _, -⟩ :=
    exists_isTriangulated_colourMap LC hLC LD hLD hf₂ φ hdC ψ hdD hzC hzD hcoC hR₂
  have hiso : ∀ {h : C.total ⟶ D.total} (hh : IsSymmetricMonoidalFunctor C D h),
      Nonempty (LC ⋙ colourMap hh ≅ (hoUnderlying hh) ⋙ LD) := fun hh => by
    subst hLC hLD
    exact ⟨underlyingToColoursIso hh⟩
  obtain ⟨a⟩ := hiso hf
  obtain ⟨a₁⟩ := hiso hf₁
  obtain ⟨a₂⟩ := hiso hf₂
  obtain ⟨jC⟩ : Nonempty (LC.obj (hoObj oC) ≅ 𝟙_ _) := by
    subst hLC; exact nonempty_objColour_iso_unit hoC
  obtain ⟨jD⟩ : Nonempty (LD.obj (hoObj oD) ≅ 𝟙_ _) := by
    subst hLD; exact nonempty_objColour_iso_unit hoD
  let kC : ∀ n : ℤ, LC.obj ((hoObj oC)⟦n⟧) ≅ (𝟙_ _)⟦n⟧ := fun n =>
    (LC.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso jC
  let lift : ∀ {h : C.total ⟶ D.total} (hh : IsSymmetricMonoidalFunctor C D h),
      (LC ⋙ colourMap hh ≅ (hoUnderlying hh) ⋙ LD) → (hoObj oD ≅ (hoUnderlying hh).obj (hoObj oC)) →
        (𝟙_ _ ≅ (colourMap hh).obj (𝟙_ _)) := fun hh b j =>
    jD.symm ≪≫ LD.mapIso j ≪≫ (b.app _).symm ≪≫ (colourMap hh).mapIso jC
  let deg : ∀ {h : C.total ⟶ D.total} (hh : IsSymmetricMonoidalFunctor C D h),
      (LC ⋙ colourMap hh ≅ (hoUnderlying hh) ⋙ LD) → ((hoUnderlying hh).obj L ≅ L') →
        ((colourMap hh).obj (LC.obj L) ≅ LD.obj L') := fun hh b s => b.app L ≪≫ LD.mapIso s
  have hmap : ∀ {h : C.total ⟶ D.total} (hh : IsSymmetricMonoidalFunctor C D h)
      (b : LC ⋙ colourMap hh ≅ (hoUnderlying hh) ⋙ LD) (j : hoObj oD ≅
          (hoUnderlying hh).obj (hoObj oC))
      (s : (hoUnderlying hh).obj L ≅ L'),
      (lift hh b j).hom ≫ (colourMap hh).map (jC.inv ≫ LC.map e) ≫ (deg hh b s).hom =
        jD.inv ≫ LD.map (j.hom ≫ (hoUnderlying hh).map e ≫ s.hom) := fun hh b j s => by
    have n : LD.map ((hoUnderlying hh).map e) =
        b.inv.app _ ≫ (colourMap hh).map (LC.map e) ≫ b.hom.app _ :=
      (NatIso.naturality_1 b e).symm
    simp only [lift, deg, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom,
      Functor.map_comp, Category.assoc, n, Iso.map_hom_inv_id_assoc]
  have he : jC.inv ≫ LC.map e = 0 := eq_zero_of_additive_class_shift (colourMap hf)
    (colourMap hf₁) (colourMap hf₂) (LC.mapIso i ≪≫ kC 2)
    (LD.mapIso i' ≪≫ (LD.commShiftIso (2 : ℤ)).app _ ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso jD)
    (jC.inv ≫ LC.map e) (lift hf a ι) (lift hf₁ a₁ ι₁) (lift hf₂ a₂ ι₂) (deg hf a σ)
    (deg hf₁ a₁ σ₁) (deg hf₂ a₂ σ₂)
    (by rw [hmap hf a, hmap hf₁ a₁, hmap hf₂ a₂, ← Preadditive.comp_add, ← LD.map_add, hadd])
    (fun N h0 => by
      have := hN N h0
      have h : jD.inv ≫ LD.map (N • 𝟙 (hoObj oD)) ≫ jD.hom = N • 𝟙 _ := by
        rw [LD.map_nsmul, LD.map_id]; simp
      rw [← h]; infer_instance)
    (by
      obtain ⟨n, hn⟩ := hnil
      exact ⟨n, ((Functor.FullyFaithful.ofFullyFaithful LC).homEquiv.trans
        (jC.homCongr (kC (2 * n)))).symm.subsingleton⟩)
    (fun n x hx τ Y g h => by
      let k := kC (2 * n)
      obtain ⟨x', hx'⟩ := LC.map_surjective (jC.hom ≫ x ≫ k.inv)
      obtain ⟨g', hg'⟩ := LC.map_surjective (k.hom ≫ g ≫ (LC.objObjPreimageIso Y).inv)
      have hg : g' = 0 := hdet n x'
        (fun h0 => hx ((cancel_epi jC.hom).1 ((cancel_mono k.inv).1 (by
          rw [Category.assoc, ← hx', h0, LC.map_zero, comp_zero, zero_comp]))))
        (LD.preimageIso ((a₁.app _).symm ≪≫ (colourMap hf₁).mapIso k ≪≫ τ ≪≫
          (colourMap hf₂).mapIso k.symm ≪≫ a₂.app _)) _ g' (LD.map_injective (by
          have n₁ : LD.map ((hoUnderlying hf₁).map x') =
              a₁.inv.app _ ≫ (colourMap hf₁).map (LC.map x') ≫ a₁.hom.app _ :=
            (NatIso.naturality_1 a₁ x').symm
          have n₂ : LD.map ((hoUnderlying hf₂).map g') =
              a₂.inv.app _ ≫ (colourMap hf₂).map (LC.map g') ≫ a₂.hom.app _ :=
            (NatIso.naturality_1 a₂ g').symm
          rw [LD.map_comp, LD.map_comp, LD.map_zero, Functor.preimageIso_hom,
            Functor.map_preimage, n₁, n₂, hx', hg']
          simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom,
            Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc, Iso.map_inv_hom_id_assoc]
          rw [reassoc_of% h]
          simp))
      rw [hg, LC.map_zero] at hg'
      exact (cancel_epi k.hom).1 ((cancel_mono (LC.objObjPreimageIso Y).inv).1 (by
        rw [Category.assoc, ← hg', comp_zero, zero_comp])))
  exact LC.map_injective ((cancel_epi jC.inv).1 (he.trans (by simp)))

end LanglandsSpectral
