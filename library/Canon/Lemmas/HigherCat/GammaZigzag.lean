import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Duality from zigzags in a diagram of categories over Segal's category

In a monoidal category a morphism from the unit to `X ⊗ Y` is the coevaluation of a duality as soon
as it has an invertible zigzag on either side; the two evaluations need not agree beforehand. For a
diagram of categories over `Γ` with invertible Segal functors such zigzags are given by morphisms
over `⟨2⟩`, whose parts are a strand and a cup, or a cap and a strand, and whose folds compose to an
isomorphism.

## Main results

* `AdditionalLemmas.nonempty_exactPairing_of_isIso`: a duality from two invertible zigzags.
* `AdditionalLemmas.nonempty_exactPairing_of_zigzags`: the same for morphisms over `⟨2⟩`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace AdditionalLemmas

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y X' Y' : C}

/-- A morphism `c` from the unit to `X ⊗ Y` is the coevaluation of a duality as soon as it has an
invertible zigzag with some `d : Y' ⊗ X ⟶ 𝟙` and one with some `e : Y ⊗ X' ⟶ 𝟙`. -/
theorem nonempty_exactPairing_of_isIso (c : 𝟙_ C ⟶ X ⊗ Y) (d : Y' ⊗ X ⟶ 𝟙_ C)
    (e : Y ⊗ X' ⟶ 𝟙_ C) (hd : IsIso (Y' ◁ c ≫ (α_ Y' X Y).inv ≫ d ▷ Y))
    (he : IsIso (c ▷ X' ≫ (α_ X Y X').hom ≫ X ◁ e)) : Nonempty (ExactPairing X Y) := by
  obtain ⟨z, hz⟩ : ∃ z : Y' ≅ Y, Y' ◁ c ≫ (α_ Y' X Y).inv ≫ d ▷ Y =
      (ρ_ Y').hom ≫ z.hom ≫ (λ_ Y).inv :=
    ⟨(ρ_ Y').symm ≪≫ asIso (Y' ◁ c ≫ (α_ Y' X Y).inv ≫ d ▷ Y) ≪≫ λ_ Y, by simp⟩
  obtain ⟨w, hw⟩ : ∃ w : X' ≅ X, c ▷ X' ≫ (α_ X Y X').hom ≫ X ◁ e =
      (λ_ X').hom ≫ w.hom ≫ (ρ_ X).inv :=
    ⟨(λ_ X').symm ≪≫ asIso (c ▷ X' ≫ (α_ X Y X').hom ≫ X ◁ e) ≪≫ ρ_ X, by simp⟩
  let d' := z.inv ▷ X ≫ d
  let e' := Y ◁ w.inv ≫ e
  have h₁ : Y ◁ c ≫ (α_ Y X Y).inv ≫ d' ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv := by
    rw [← cancel_epi (z.hom ▷ 𝟙_ C), comp_whiskerRight, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hom_inv_whiskerRight,
      id_whiskerRight, Category.id_comp, hz, rightUnitor_naturality_assoc]
  have h₂ : c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e' = (λ_ X).hom ≫ (ρ_ X).inv := by
    rw [← cancel_epi (𝟙_ C ◁ w.hom), whiskerLeft_comp, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, whiskerLeft_hom_inv,
      whiskerLeft_id, Category.id_comp, hw, leftUnitor_naturality_assoc]
  -- the two evaluations agree
  have h : d' = e' := by
    calc d' = 𝟙 _ ⊗≫ Y ◁ (c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e') ⊗≫ d' := by rw [h₂]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ c ▷ X ⊗≫ ((Y ⊗ X) ◁ e' ≫ d' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Y ◁ c ≫ (α_ Y X Y).inv ≫ d' ▷ Y) ▷ X ⊗≫ e' := by
        rw [whisker_exchange]
        monoidal
      _ = e' := by rw [h₁]; monoidal
  exact ⟨⟨c, d', h₁, h ▸ h₂⟩⟩

/-- A zigzag that begins with the cup on the right is invertible together with its product with two
isomorphisms. -/
theorem isIso_zigzag_of_tensorHom {A₁ A₂ B₁ B₂ Z : C} (f : A₁ ⟶ X) (c : A₂ ⟶ Y ⊗ Z)
    (d : X ⊗ Y ⟶ B₁) (g : Z ⟶ B₂) (hf : IsIso f) (hg : IsIso g)
    (h : IsIso ((f ⊗ₘ c) ≫ (α_ X Y Z).inv ≫ (d ⊗ₘ g))) :
    IsIso (X ◁ c ≫ (α_ X Y Z).inv ≫ d ▷ Z) := by
  rw [← isIso_comp_right_iff _ (B₁ ◁ g), ← isIso_comp_left_iff (f ▷ A₂)]
  simpa [tensorHom_def] using h

/-- A zigzag that begins with the cup on the left is invertible together with its product with two
isomorphisms. -/
theorem isIso_zigzag_of_tensorHom' {A₁ A₂ B₁ B₂ Z : C} (c : A₁ ⟶ X ⊗ Y) (f : A₂ ⟶ Z)
    (g : X ⟶ B₁) (d : Y ⊗ Z ⟶ B₂) (hf : IsIso f) (hg : IsIso g)
    (h : IsIso ((c ⊗ₘ f) ≫ (α_ X Y Z).hom ≫ (g ⊗ₘ d))) :
    IsIso (c ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ d) := by
  rw [← isIso_comp_right_iff _ (g ▷ B₂), ← isIso_comp_left_iff (A₁ ◁ f)]
  simpa [tensorHom_def'] using h

end Monoidal

section Diagram

open HigherCat HigherCat.SegalDiagram CategoryTheory.Prod

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : SegalDiagram P) {m : ℕ} {W : gammaLevel P m}
  {A B A' B' : gammaLevel P 2}

/-- The part, along a map `d` to `⟨1⟩`, of a morphism into the image of `W` over `⟨2⟩`. -/
def partInto {g : @Quiver.Hom SegalGamma _ m (2 : ℕ)} (f : A ⟶ (gammaPr P g).obj W)
    (d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) {p : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (h : g ≫ d = p) : (gammaPr P d).obj A ⟶ (gammaPr P p).obj W :=
  (gammaPr P d).map f ≫ ((cmp g d h).app W).inv

/-- The part, along a map `d` to `⟨1⟩`, of a morphism out of the image of `W` over `⟨2⟩`. -/
def partFrom {g : @Quiver.Hom SegalGamma _ m (2 : ℕ)} (f : (gammaPr P g).obj W ⟶ B)
    (d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) {p : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (h : g ≫ d = p) : (gammaPr P p).obj W ⟶ (gammaPr P d).obj B :=
  ((cmp g d h).app W).hom ≫ (gammaPr P d).map f

/-- The fold of a morphism over `⟨2⟩` is the tensor product of its two parts: morphisms into an
image. -/
theorem fold_partInto {p q r : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit p q r)
    (f : A ⟶ (gammaPr P s.map).obj W) :
    hP.fold split₂ (𝟙 _) (𝟙 _) ≫ partInto f gammaFold s.fold_eq =
      hP.fold s (partInto f _ s.fst_eq) (partInto f _ s.snd_eq) := by
  rw [← cancel_mono ((cmp s.map _ s.fold_eq).app W).hom,
    hP.fold_comp split₂ s.map s.fst_eq s.snd_eq s.fold_eq, partInto, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, hP.fold_comp_map]
  simp [partInto]

/-- The fold of a morphism over `⟨2⟩` is the tensor product of its two parts: morphisms out of an
image. -/
theorem fold_partFrom {p q r : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit p q r)
    (f : (gammaPr P s.map).obj W ⟶ B) {x y : gammaLevel P 1}
    (j : x ⟶ (gammaPr P p).obj W) (k : y ⟶ (gammaPr P q).obj W) :
    hP.fold s j k ≫ partFrom f gammaFold s.fold_eq =
      hP.tensorFunctor.map ((j ≫ partFrom f _ s.fst_eq) ×ₘ (k ≫ partFrom f _ s.snd_eq)) ≫
        hP.fold split₂ (𝟙 _) (𝟙 _) := by
  rw [hP.map_comp_fold, partFrom, ← Category.assoc,
    hP.fold_comp split₂ s.map s.fst_eq s.snd_eq s.fold_eq, hP.fold_comp_map]
  simp [partFrom]

variable {a b c ab bc r : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (sab : GammaSplit a b ab)
  (sbc : GammaSplit b c bc) (sl : GammaSplit ab c r) (sr : GammaSplit a bc r)

/-- A strand and a cup, followed by a cap and a strand, give an invertible zigzag if the folds
compose to an isomorphism. -/
theorem isIso_zigzag_left (f : A ⟶ (gammaPr P sr.map).obj W) (g : (gammaPr P sl.map).obj W ⟶ B)
    (hf : IsIso (partInto f _ sr.fst_eq)) (hg : IsIso (partFrom g _ sl.snd_eq))
    (hfg : IsIso (partInto f gammaFold sr.fold_eq ≫ partFrom g gammaFold sl.fold_eq)) :
    letI := hP.monoidalCategory
    IsIso ((gammaPr P a).obj W ◁ (partInto f _ sr.snd_eq ≫ inv (hP.fold sbc (𝟙 _) (𝟙 _))) ≫
      (α_ ((gammaPr P a).obj W) ((gammaPr P b).obj W) ((gammaPr P c).obj W)).inv ≫
        (hP.fold sab (𝟙 _) (𝟙 _) ≫ partFrom g _ sl.fst_eq) ▷ (gammaPr P c).obj W) := by
  let := hP.monoidalCategory
  let k := hP.fold sbc (W := W) (𝟙 _) (𝟙 _)
  let l := hP.fold sab (W := W) (𝟙 _) (𝟙 _)
  have h₁ : (α_ _ _ _).hom ≫ hP.fold sr (𝟙 _) k = hP.fold sl l (𝟙 _) :=
    hP.assocIso_fold sab sbc sl sr (𝟙 _) (𝟙 _) (𝟙 _)
  have h₂ := fold_partFrom hP sl g l (𝟙 _)
  have h₃ := hP.map_comp_fold sr (partInto f _ sr.fst_eq) (partInto f _ sr.snd_eq ≫ inv k)
    (𝟙 _) k
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.comp_id,
    ← fold_partInto hP sr f] at h₃
  rw [Category.id_comp, ← h₁] at h₂
  have h : ((partInto f _ sr.fst_eq ⊗ₘ (partInto f _ sr.snd_eq ≫ inv k)) ≫
      (α_ _ _ _).inv ≫ ((l ≫ partFrom g _ sl.fst_eq) ⊗ₘ partFrom g _ sl.snd_eq)) ≫
        hP.fold split₂ (𝟙 _) (𝟙 _) = hP.fold split₂ (𝟙 _) (𝟙 _) ≫
          (partInto f gammaFold sr.fold_eq ≫ partFrom g gammaFold sl.fold_eq) := by
    rw [Category.assoc, Category.assoc]
    refine (congrArg (fun t => _ ≫ _ ≫ t) h₂.symm).trans ?_
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans (Category.assoc _ _ _))
  refine isIso_zigzag_of_tensorHom _ _ _ _ hf hg ?_
  rw [(IsIso.eq_comp_inv _).2 h]
  infer_instance

/-- A cup and a strand, followed by a strand and a cap, give an invertible zigzag if the folds
compose to an isomorphism. -/
theorem isIso_zigzag_right (f : A ⟶ (gammaPr P sl.map).obj W) (g : (gammaPr P sr.map).obj W ⟶ B)
    (hf : IsIso (partInto f _ sl.snd_eq)) (hg : IsIso (partFrom g _ sr.fst_eq))
    (hfg : IsIso (partInto f gammaFold sl.fold_eq ≫ partFrom g gammaFold sr.fold_eq)) :
    letI := hP.monoidalCategory
    IsIso ((partInto f _ sl.fst_eq ≫ inv (hP.fold sab (𝟙 _) (𝟙 _))) ▷ (gammaPr P c).obj W ≫
      (α_ ((gammaPr P a).obj W) ((gammaPr P b).obj W) ((gammaPr P c).obj W)).hom ≫
        (gammaPr P a).obj W ◁ (hP.fold sbc (𝟙 _) (𝟙 _) ≫ partFrom g _ sr.snd_eq)) := by
  let := hP.monoidalCategory
  let k := hP.fold sbc (W := W) (𝟙 _) (𝟙 _)
  let l := hP.fold sab (W := W) (𝟙 _) (𝟙 _)
  have h₁ : (α_ _ _ _).hom ≫ hP.fold sr (𝟙 _) k = hP.fold sl l (𝟙 _) :=
    hP.assocIso_fold sab sbc sl sr (𝟙 _) (𝟙 _) (𝟙 _)
  have h₂ := fold_partFrom hP sr g (𝟙 _) k
  have h₃ := hP.map_comp_fold sl (partInto f _ sl.fst_eq ≫ inv l) (partInto f _ sl.snd_eq)
    l (𝟙 _)
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.comp_id,
    ← fold_partInto hP sl f, ← h₁] at h₃
  rw [Category.id_comp] at h₂
  have h : (((partInto f _ sl.fst_eq ≫ inv l) ⊗ₘ partInto f _ sl.snd_eq) ≫
      (α_ _ _ _).hom ≫ (partFrom g _ sr.fst_eq ⊗ₘ (k ≫ partFrom g _ sr.snd_eq))) ≫
        hP.fold split₂ (𝟙 _) (𝟙 _) = hP.fold split₂ (𝟙 _) (𝟙 _) ≫
          (partInto f gammaFold sl.fold_eq ≫ partFrom g gammaFold sr.fold_eq) := by
    rw [Category.assoc, Category.assoc]
    refine (congrArg (fun t => _ ≫ _ ≫ t) h₂.symm).trans ?_
    refine Eq.trans ?_ ((congrArg (· ≫ partFrom g gammaFold sr.fold_eq) h₃).trans
      (Category.assoc _ _ _))
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  refine isIso_zigzag_of_tensorHom' _ _ _ _ hf hg ?_
  rw [(IsIso.eq_comp_inv _).2 h]
  infer_instance

/-- **Two zigzags with the same cup make the two objects at the cup dual.** Of the four places
`a`, `b`, `c`, `d` of an object `W` over `⟨m⟩` the cup joins `b` and `c`, the first cap `a` and `b`
and the second cap `c` and `d`. -/
theorem nonempty_exactPairing_of_zigzags {d cd r' : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (sab : GammaSplit a b ab) (sbc : GammaSplit b c bc) (scd : GammaSplit c d cd)
    (sl : GammaSplit ab c r) (sr : GammaSplit a bc r) (sl' : GammaSplit bc d r')
    (sr' : GammaSplit b cd r')
    (f : A ⟶ (gammaPr P sr.map).obj W) (g : (gammaPr P sl.map).obj W ⟶ B)
    (f' : A' ⟶ (gammaPr P sl'.map).obj W) (g' : (gammaPr P sr'.map).obj W ⟶ B')
    (hf : IsIso (partInto f _ sr.fst_eq)) (hg : IsIso (partFrom g _ sl.snd_eq))
    (hfg : IsIso (partInto f gammaFold sr.fold_eq ≫ partFrom g gammaFold sl.fold_eq))
    (hf' : IsIso (partInto f' _ sl'.snd_eq)) (hg' : IsIso (partFrom g' _ sr'.fst_eq))
    (hfg' : IsIso (partInto f' gammaFold sl'.fold_eq ≫ partFrom g' gammaFold sr'.fold_eq))
    (i : hP.unitObj ≅ (gammaPr P (SegalGamma.segalMorphism 2 1)).obj A)
    (i' : hP.unitObj ≅ (gammaPr P (SegalGamma.segalMorphism 2 0)).obj A')
    (hi : i.hom ≫ partInto f _ sr.snd_eq = i'.hom ≫ partInto f' _ sl'.fst_eq)
    (j : (gammaPr P (SegalGamma.segalMorphism 2 0)).obj B ≅ hP.unitObj)
    (j' : (gammaPr P (SegalGamma.segalMorphism 2 1)).obj B' ≅ hP.unitObj) :
    letI := hP.monoidalCategory
    Nonempty (ExactPairing ((gammaPr P b).obj W) ((gammaPr P c).obj W)) := by
  let := hP.monoidalCategory
  refine nonempty_exactPairing_of_isIso
    (i.hom ≫ partInto f _ sr.snd_eq ≫ inv (hP.fold sbc (𝟙 _) (𝟙 _)))
    ((hP.fold sab (𝟙 _) (𝟙 _) ≫ partFrom g _ sl.fst_eq) ≫ j.hom)
    ((hP.fold scd (𝟙 _) (𝟙 _) ≫ partFrom g' _ sr'.snd_eq) ≫ j'.hom) ?_ ?_
  · rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      isIso_comp_left_iff]
    simpa only [Category.assoc] using (isIso_comp_right_iff _ (j.hom ▷ _)).2
      (isIso_zigzag_left hP sab sbc sl sr f g hf hg hfg)
  · rw [← Category.assoc i.hom, hi, Category.assoc, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, isIso_comp_left_iff]
    simpa only [Category.assoc] using (isIso_comp_right_iff _ (_ ◁ j'.hom)).2
      (isIso_zigzag_right hP sbc scd sl' sr' f' g' hf' hg' hfg')

end Diagram

end AdditionalLemmas
