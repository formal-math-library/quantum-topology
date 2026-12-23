/-
Equivalences of localised categories from an adjunction of the categories localised.
-/
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# A derived functor that is an equivalence

Let `Q₁ : C₁ ⥤ D₁` and `Q₂ : C₂ ⥤ D₂` be localisations, let every object of `C₁` have a
resolution by an object of `P`, between which `Q₁` is full, and let the functor `K` on the
localised categories agree on `P` with a functor `T`.  If `T` agrees on `P` with a left adjoint
`L` of a functor `R` that descends to the localised categories, the unit becomes invertible on `P`
and `R` detects the maps that become invertible, then `K` is an equivalence.  This is how a
derived tensor product with a tilting bimodule is shown to be an equivalence: `L` is the tensor
product with a resolution of the bimodule and `R` the complex of maps out of the resolution.

## Main results

* `FloerLinks.Webster.nonempty_natIso_of_resolutions`: functors on a localised category that
  agree naturally on `P` are isomorphic.
* `FloerLinks.Webster.isEquivalence_of_adjoint_resolutions`: the criterion.
-/

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

variable {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category D₁] [Category D₂]
  {Q₁ : C₁ ⥤ D₁} {Q₂ : C₂ ⥤ D₂} {P : ObjectProperty C₁}

/-- Two functors out of a category onto which `Q₁` is essentially surjective and, on `P`, full
are isomorphic if they are so on the objects of `P`, naturally for the maps of `C₁`. -/
theorem nonempty_natIso_of_resolutions {E : Type*} [Category E] {Φ Ψ : D₁ ⥤ E}
    (hess : ∀ Y : D₁, ∃ X : C₁, P X ∧ Nonempty (Q₁.obj X ≅ Y))
    (hfull : ∀ X X' : C₁, P X → P X' → ∀ h : Q₁.obj X ⟶ Q₁.obj X', ∃ g, Q₁.map g = h)
    (e : ∀ X, P X → (Φ.obj (Q₁.obj X) ≅ Ψ.obj (Q₁.obj X)))
    (he : ∀ X X' (hX : P X) (hX' : P X') (g : X ⟶ X'),
      Φ.map (Q₁.map g) ≫ (e X' hX').hom = (e X hX).hom ≫ Ψ.map (Q₁.map g)) :
    Nonempty (Φ ≅ Ψ) := by
  choose X hX i using hess
  refine ⟨NatIso.ofComponents
    (fun Y => Φ.mapIso (i Y).some.symm ≪≫ e _ (hX Y) ≪≫ Ψ.mapIso (i Y).some) fun {Y Y'} f => ?_⟩
  obtain ⟨g, hg⟩ := hfull _ _ (hX Y) (hX Y') ((i Y).some.hom ≫ f ≫ (i Y').some.inv)
  have h1 : Φ.map f ≫ Φ.map (i Y').some.inv =
      Φ.map (i Y).some.inv ≫ Φ.map (Q₁.map g) := by
    rw [← Φ.map_comp, ← Φ.map_comp, hg, Iso.inv_hom_id_assoc]
  have h2 : Ψ.map (Q₁.map g) ≫ Ψ.map (i Y').some.hom =
      Ψ.map (i Y).some.hom ≫ Ψ.map f := by
    rw [← Ψ.map_comp, ← Ψ.map_comp, hg]
    simp
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, h1, Category.assoc, reassoc_of% (he _ _ (hX Y) (hX Y') g), h2]

variable {L T : C₁ ⥤ C₂} {K : D₁ ⥤ D₂}

/-- A functor on the localised category that agrees on `P` with a functor isomorphic to `L` there
maps naturally to `L` on all objects, invertibly on `P`. -/
theorem exists_natTrans_of_resolutions
    (hres : ∀ X : C₁, ∃ (X' : C₁) (p : X' ⟶ X), P X' ∧ IsIso (Q₁.map p))
    (hfull : ∀ X X' : C₁, P X → P X' → ∀ h : Q₁.obj X ⟶ Q₁.obj X', ∃ g, Q₁.map g = h)
    (hL : ∀ (X Y : C₁), P X → ∀ f g : X ⟶ Y, Q₁.map f = Q₁.map g →
      Q₂.map (L.map f) = Q₂.map (L.map g))
    (α : Q₁ ⋙ K ⟶ T ⋙ Q₂) (hα : ∀ X, P X → IsIso (α.app X))
    (τ : L ⟶ T) (hτ : ∀ X, P X → IsIso (Q₂.map (τ.app X))) :
    ∃ α' : Q₁ ⋙ K ⟶ L ⋙ Q₂, ∀ X, P X → IsIso (α'.app X) := by
  choose X' p hX' hp using hres
  have hc : ∀ X, IsIso (Q₂.map (τ.app (X' X))) := fun X => hτ _ (hX' X)
  let c (X : C₁) : K.obj (Q₁.obj X) ⟶ Q₂.obj (L.obj X) :=
    K.map (inv (Q₁.map (p X))) ≫ α.app (X' X) ≫ inv (Q₂.map (τ.app (X' X))) ≫
      Q₂.map (L.map (p X))
  have key : ∀ (X Y : C₁) (g : X' X ⟶ X' Y),
      K.map (Q₁.map g) ≫ α.app (X' Y) ≫ inv (Q₂.map (τ.app (X' Y))) =
        α.app (X' X) ≫ inv (Q₂.map (τ.app (X' X))) ≫ Q₂.map (L.map g) := by
    intro X Y g
    have h1 : K.map (Q₁.map g) ≫ α.app (X' Y) = α.app (X' X) ≫ Q₂.map (T.map g) :=
      α.naturality g
    rw [reassoc_of% h1]
    congr 1
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, ← Q₂.map_comp, ← Q₂.map_comp,
      τ.naturality]
  refine ⟨{ app := c, naturality := fun X Y f => ?_ }, fun X hX => ?_⟩
  · obtain ⟨g, hg⟩ := hfull _ _ (hX' X) (hX' Y) (Q₁.map (p X) ≫ Q₁.map f ≫ inv (Q₁.map (p Y)))
    have hg' : Q₂.map (L.map (g ≫ p Y)) = Q₂.map (L.map (p X ≫ f)) :=
      hL _ _ (hX' X) _ _ (by rw [Q₁.map_comp, Q₁.map_comp, hg]; simp)
    have h1 : K.map (Q₁.map f) ≫ K.map (inv (Q₁.map (p Y))) =
        K.map (inv (Q₁.map (p X))) ≫ K.map (Q₁.map g) := by
      rw [← K.map_comp, ← K.map_comp, hg, IsIso.inv_hom_id_assoc]
    show K.map (Q₁.map f) ≫ c Y = c X ≫ Q₂.map (L.map f)
    simp only [c, Category.assoc]
    rw [reassoc_of% h1, reassoc_of% (key X Y g)]
    simp only [← Q₂.map_comp, ← L.map_comp, hg']
  · obtain ⟨g, hg⟩ := hfull X (X' X) hX (hX' X) (inv (Q₁.map (p X)))
    have h1 : Q₂.map (L.map (g ≫ p X)) = Q₂.map (L.map (𝟙 X)) :=
      hL X X hX _ _ (by rw [Q₁.map_comp, hg, IsIso.inv_hom_id, Q₁.map_id])
    have h2 : Q₂.map (L.map (p X ≫ g)) = Q₂.map (L.map (𝟙 _)) :=
      hL _ _ (hX' X) _ _ (by rw [Q₁.map_comp, hg, IsIso.hom_inv_id, Q₁.map_id])
    have : IsIso (Q₂.map (L.map (p X))) :=
      ⟨Q₂.map (L.map g), by simpa using h2, by simpa using h1⟩
    have := hα _ (hX' X)
    show IsIso (c X)
    infer_instance

/-- **The equivalence criterion.**  `L` is left adjoint to `R`, which descends to `R'` on the
localised categories; the functor `K` agrees on the resolving objects `P` with `T`, which agrees
there with `L`; the unit becomes invertible on `P`; and a map whose image under `R` becomes
invertible becomes invertible.  Then `K` is an equivalence, with inverse `R'`. -/
theorem isEquivalence_of_adjoint_resolutions
    {R : C₂ ⥤ C₁} (adj : L ⊣ R) (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
    [Q₁.IsLocalization W₁] [Q₂.IsLocalization W₂]
    {R' : D₂ ⥤ D₁} (β : Q₂ ⋙ R' ≅ R ⋙ Q₁)
    (hres : ∀ X : C₁, ∃ (X' : C₁) (p : X' ⟶ X), P X' ∧ IsIso (Q₁.map p))
    (hfull : ∀ X X' : C₁, P X → P X' → ∀ h : Q₁.obj X ⟶ Q₁.obj X', ∃ g, Q₁.map g = h)
    (hL : ∀ (X Y : C₁), P X → ∀ f g : X ⟶ Y, Q₁.map f = Q₁.map g →
      Q₂.map (L.map f) = Q₂.map (L.map g))
    (α : Q₁ ⋙ K ⟶ T ⋙ Q₂) (hα : ∀ X, P X → IsIso (α.app X))
    (τ : L ⟶ T) (hτ : ∀ X, P X → IsIso (Q₂.map (τ.app X)))
    (hunit : ∀ X, P X → IsIso (Q₁.map (adj.unit.app X)))
    (hdetect : ∀ {Y Y' : C₂} (g : Y ⟶ Y'), IsIso (Q₁.map (R.map g)) → IsIso (Q₂.map g)) :
    K.IsEquivalence ∧ Nonempty (K ⊣ R') := by
  obtain ⟨α', hα'⟩ := exists_natTrans_of_resolutions hres hfull hL α hα τ hτ
  have := Localization.essSurj Q₁ W₁
  -- the counit
  let γ : Q₂ ⋙ R' ⋙ K ⟶ Q₂ :=
    (Functor.associator Q₂ R' K).inv ≫ Functor.whiskerRight β.hom K ≫
      (Functor.associator R Q₁ K).hom ≫ Functor.whiskerLeft R α' ≫
      (Functor.associator R L Q₂).inv ≫ Functor.whiskerRight adj.counit Q₂ ≫ Q₂.leftUnitor.hom
  have hγ : ∀ Y, IsIso (γ.app Y) := by
    intro Y
    obtain ⟨Z, p, hZ, hp⟩ := hres (R.obj Y)
    have := hα' Z hZ
    have := hunit Z hZ
    have hg : IsIso (Q₂.map (L.map p ≫ adj.counit.app Y)) := by
      refine hdetect _ ?_
      have h : adj.unit.app Z ≫ R.map (L.map p ≫ adj.counit.app Y) = p := by simp
      have h' : Q₁.map (adj.unit.app Z) ≫ Q₁.map (R.map (L.map p ≫ adj.counit.app Y)) =
          Q₁.map p := by rw [← Q₁.map_comp, h]
      exact IsIso.of_isIso_fac_left h'
    have h : K.map (Q₁.map p) ≫ α'.app (R.obj Y) = α'.app Z ≫ Q₂.map (L.map p) :=
      α'.naturality p
    have h2 : IsIso (α'.app (R.obj Y) ≫ Q₂.map (adj.counit.app Y)) := by
      have h3 : K.map (Q₁.map p) ≫ α'.app (R.obj Y) ≫ Q₂.map (adj.counit.app Y) =
          α'.app Z ≫ Q₂.map (L.map p ≫ adj.counit.app Y) := by
        rw [reassoc_of% h, Q₂.map_comp]
      have : IsIso (K.map (Q₁.map p) ≫ α'.app (R.obj Y) ≫ Q₂.map (adj.counit.app Y)) := by
        rw [h3]; infer_instance
      exact IsIso.of_isIso_comp_left (K.map (Q₁.map p)) _
    have hγY : γ.app Y = K.map (β.hom.app Y) ≫ α'.app (R.obj Y) ≫ Q₂.map (adj.counit.app Y) := by
      simp [γ]
    rw [hγY]
    infer_instance
  have : IsIso γ := NatIso.isIso_of_isIso_app γ
  let : Localization.Lifting Q₂ W₂ (Q₂ ⋙ R' ⋙ K) (R' ⋙ K) := ⟨Iso.refl _⟩
  let : Localization.Lifting Q₂ W₂ Q₂ (𝟭 D₂) := ⟨Q₂.rightUnitor⟩
  let eε : R' ⋙ K ≅ 𝟭 D₂ :=
    Localization.liftNatIso Q₂ W₂ (Q₂ ⋙ R' ⋙ K) Q₂ (R' ⋙ K) (𝟭 D₂) (asIso γ)
  -- the unit
  have hess : ∀ Y : D₁, ∃ X : C₁, P X ∧ Nonempty (Q₁.obj X ≅ Y) := fun Y => by
    obtain ⟨X', p, hX', hp⟩ := hres (Q₁.objPreimage Y)
    exact ⟨X', hX', ⟨asIso (Q₁.map p) ≪≫ Q₁.objObjPreimageIso Y⟩⟩
  obtain ⟨eη⟩ := nonempty_natIso_of_resolutions (Φ := K ⋙ R') (Ψ := 𝟭 D₁) hess hfull
    (fun X hX => @asIso _ _ _ _ (R'.map (α'.app X)) (by have := hα' X hX; infer_instance) ≪≫
      β.app (L.obj X) ≪≫ (@asIso _ _ _ _ (Q₁.map (adj.unit.app X)) (hunit X hX)).symm)
    (fun X X' hX hX' g => by
      have h1 : R'.map (K.map (Q₁.map g)) ≫ R'.map (α'.app X') =
          R'.map (α'.app X) ≫ R'.map (Q₂.map (L.map g)) := by
        rw [← R'.map_comp, ← R'.map_comp]
        exact congrArg R'.map (α'.naturality g)
      have h2 : R'.map (Q₂.map (L.map g)) ≫ β.hom.app (L.obj X') =
          β.hom.app (L.obj X) ≫ Q₁.map (R.map (L.map g)) := β.hom.naturality (L.map g)
      have h3 : Q₁.map g ≫ Q₁.map (adj.unit.app X') =
          Q₁.map (adj.unit.app X) ≫ Q₁.map (R.map (L.map g)) := by
        rw [← Q₁.map_comp, ← Q₁.map_comp]
        exact congrArg Q₁.map (adj.unit.naturality g)
      have h4 : Q₁.map (R.map (L.map g)) ≫
          (@asIso _ _ _ _ (Q₁.map (adj.unit.app X')) (hunit X' hX')).inv =
            (@asIso _ _ _ _ (Q₁.map (adj.unit.app X)) (hunit X hX)).inv ≫ Q₁.map g := by
        rw [Iso.comp_inv_eq, Category.assoc, asIso_hom, h3]
        simp
      simp only [Functor.comp_map, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, asIso_hom,
        Functor.id_map, Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, h4])
  let E := CategoryTheory.Equivalence.mk K R' eη.symm eε
  exact ⟨E.isEquivalence_functor, ⟨E.toAdjunction⟩⟩

end FloerLinks.Webster
