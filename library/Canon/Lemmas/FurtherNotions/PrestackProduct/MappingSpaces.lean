import Canon.Lemmas.InfinityCat.LeftFibrationHomotopies
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.FurtherNotions.PrestackProduct.Pointwise

/-!
# The universal property of products of prestacks

Two maps out of a prestack exhibit a product exactly if the maps into it are the pairs of maps into
the two factors, up to equivalence of mapping spaces.  Likewise a map of prestacks is an equivalence
exactly if composition with it is one of mapping spaces.

## Main results

* `FurtherNotions.isEquivalence_points_iff_forall_sHom`
* `FurtherNotions.isProduct_iff_forall_sHom`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack SimplicialCategory

namespace FurtherNotions

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- The maps into the prestack of pairs are the pairs of maps. -/
theorem isIso_lift_sHom_prod (W X Y : Prestack k) :
    IsIso (lift (eHomWhiskerLeft SSet W (prod.fst X Y))
      (eHomWhiskerLeft SSet W (prod.snd X Y))) := by
  let a := overSHomIsoMapOver W.obj X.obj
  let b := overSHomIsoMapOver W.obj Y.obj
  let f := lift (mapOver.postcomp W.proj (Hom.points (prod.fst X Y)) (Hom.points_proj _))
    (mapOver.postcomp W.proj (Hom.points (prod.snd X Y)) (Hom.points_proj _))
  have hf : IsIso f := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro s t h
      exact Subtype.ext (pullback.hom_ext (congrArg (fun w => w.1.1) h)
        (congrArg (fun w => w.2.1) h))
    · rintro ⟨s, t⟩
      refine ⟨⟨pullback.lift s.1 t.1 (s.2.trans t.2.symm), ?_⟩, ?_⟩
      · exact (pullback.lift_snd_assoc _ _ _ _).trans t.2
      · exact Prod.ext (Subtype.ext (pullback.lift_fst _ _ _))
          (Subtype.ext (pullback.lift_snd _ _ _))
  exact (inferInstance :
    IsIso ((overSHomIsoMapOver W.obj (prod X Y).obj).hom ≫ f ≫ (a.inv ⊗ₘ b.inv)))

/-- An edge of maps of prestacks is a natural equivalence over the animated algebras. -/
theorem areNaturallyEquivalentOver_of_edge {a b : (sHom X Y) _⦋0⦌} (e : SSet.Edge a b) :
    AreNaturallyEquivalentOver Y.proj (Hom.points ((homEquiv' X Y).symm a))
      (Hom.points ((homEquiv' X Y).symm b)) := by
  have := animatedAlgebras.quasicategory k
  have hY := isCoCartesianFibration_of_leftFibrations Y.2
  obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_sHomEdge (f := (homEquiv' X Y).symm a)
    (g := (homEquiv' X Y).symm b) e.edge (by rw [Equiv.apply_symm_apply]; exact e.src_eq)
    (by rw [Equiv.apply_symm_apply]; exact e.tgt_eq)
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hY).2
    ⟨H, ⟨?_, fun _ => CatTransfer.isCoCartesianEdge_of_leftFibrations Y.2 _⟩, h₀, h₁⟩
  rw [hH, Hom.points_proj]

/-- **A map of prestacks is an equivalence exactly if it is one on mapping spaces.** -/
theorem isEquivalence_points_iff_forall_sHom (r : X ⟶ Y) :
    IsEquivalence (Hom.points r) ↔ ∀ W : Prestack k, IsEquivalence (eHomWhiskerLeft SSet W r) := by
  have := animatedAlgebras.quasicategory k
  have hX := isCoCartesianFibration_of_leftFibrations X.2
  have hY := isCoCartesianFibration_of_leftFibrations Y.2
  have hK (V W : Prestack k) : KanComplex (sHom V W) := kanComplex_overSHom V.obj W.obj W.2
  refine ⟨fun h W => ?_, fun h => ?_⟩
  · obtain ⟨-, g, hg, h₁, h₂⟩ := h.isEquivalenceOver hX hY (Hom.points_proj r)
    obtain ⟨-, Φ, hΦ₀, hΦ₁, hΦ, -⟩ := CatTransfer.areNaturallyEquivalentOver_symm hX h₁
    obtain ⟨-, Ψ, hΨ₀, hΨ₁, hΨ, -⟩ := CatTransfer.areNaturallyEquivalentOver_symm hY h₂
    have := leftFibrations.kanComplex_mapOver X.2 W.proj
    have := leftFibrations.kanComplex_mapOver Y.2 W.proj
    have hp := (isEquivalence_iff_isWeakEquivalence _).2 (mapOver.isWeakEquivalence_postcomp W.proj
      (Hom.points r) (Hom.points_proj r) g hg Φ hΦ₀ hΦ₁ (by
        rw [hΦ, Category.assoc, hg, Hom.points_proj]) Ψ hΨ₀ hΨ₁ (by rw [hΨ, Category.id_comp]))
    exact hp.iso_comp_iso (overSHomIsoMapOver W.obj X.obj) (overSHomIsoMapOver W.obj Y.obj).symm
  · have := hX.1
    have := hY.1
    have : Quasicategory X.points := quasicategory_of_innerFibration X.proj
    have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
    obtain ⟨-, -, G, -, hG⟩ := h Y
    obtain ⟨-, -, K, hK, -⟩ := h X
    obtain ⟨g, hg⟩ := (homEquiv' Y X).surjective (G.app _ (homEquiv' Y Y (𝟙 Y)))
    obtain ⟨e : SSet.Edge ((eHomWhiskerLeft SSet Y r).app _ (G.app _ (homEquiv' Y Y (𝟙 Y))))
      (homEquiv' Y Y (𝟙 Y)), -⟩ := hG.exists_edge (homEquiv' Y Y (𝟙 Y))
    obtain ⟨e₁, -⟩ := hK.exists_edge (homEquiv' X X (𝟙 X))
    obtain ⟨e₂, -⟩ := hK.exists_edge (homEquiv' X X (r ≫ g))
    rw [← hg] at e
    -- `r ≫ g` and the identity have equivalent images under the inverse of composition with `r`
    have h₁ := CatTransfer.areNaturallyEquivalentOver_trans hX
      (areNaturallyEquivalentOver_of_edge e₂)
      (areNaturallyEquivalentOver_of_edge ((e.map (eHomWhiskerRight SSet r Y)).map K))
    exact IsEquivalenceOver.isEquivalence (p := X.proj) (q := Y.proj)
      ⟨Hom.points_proj r, Hom.points g, Hom.points_proj g,
        CatTransfer.areNaturallyEquivalentOver_trans hX (areNaturallyEquivalentOver_of_edge e₁)
          (CatTransfer.areNaturallyEquivalentOver_symm hX h₁), areNaturallyEquivalentOver_of_edge e⟩

/-- **The universal property of products of prestacks**: `p : Z ⟶ X` and `q : Z ⟶ Y` exhibit `Z` as
the product exactly if for every prestack `W` the space of maps `W ⟶ Z` is, by composition with
them, the product of the spaces of maps `W ⟶ X` and `W ⟶ Y`. -/
theorem isProduct_iff_forall_sHom (p : Z ⟶ X) (q : Z ⟶ Y) :
    IsProduct p q ↔ ∀ W : Prestack k,
      IsEquivalence (lift (eHomWhiskerLeft SSet W p) (eHomWhiskerLeft SSet W q)) := by
  refine (isEquivalence_points_iff_forall_sHom (prod.lift p q)).trans (forall_congr' fun W => ?_)
  have := isIso_lift_sHom_prod W X Y
  let i := asIso (lift (eHomWhiskerLeft SSet W (prod.fst X Y))
    (eHomWhiskerLeft SSet W (prod.snd X Y)))
  have e₁ : prod.lift p q ≫ prod.fst X Y = p :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
  have e₂ : prod.lift p q ≫ prod.snd X Y = q :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))
  have e : eHomWhiskerLeft SSet W (prod.lift p q) ≫ i.hom =
      lift (eHomWhiskerLeft SSet W p) (eHomWhiskerLeft SSet W q) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, asIso_hom, lift_fst, lift_fst, ← eHomWhiskerLeft_comp, e₁]
    · rw [Category.assoc, asIso_hom, lift_snd, lift_snd, ← eHomWhiskerLeft_comp, e₂]
  rw [← e]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.iso_comp_iso (Iso.refl _) i
    rwa [Iso.refl_hom, Category.id_comp] at this
  · have := h.iso_comp_iso (Iso.refl _) i.symm
    rwa [Iso.refl_hom, Category.id_comp, Category.assoc, Iso.symm_hom, Iso.hom_inv_id,
      Category.comp_id] at this

end FurtherNotions
