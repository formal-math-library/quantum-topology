import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.CentralLift
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The commutation of two factors as a half-braiding

Let `T : W × Z ⥤ N` be a monoidal functor. For `w` in `W` and `z` in `Z` the objects `T (w, 𝟙)` and
`T (𝟙, z)` commute. If `w` is the value at `γ` of a functor `E ⥤ W` and `T (w, z)` is the action of
`γ` on an object of `N`, naturally and monoidally, then this commutation is the half-braiding of the
central object that `γ` gives in `N`. So it is the sign as soon as the half-braiding of that object
with itself is, and the two factors are isomorphic.

## Main results

* `FurtherProofs.EmergentFermions.exists_commutation_eq_centralSwap`
* `FurtherProofs.EmergentFermions.commutation_eq_neg`
* `FurtherProofs.EmergentFermions.isEmpty_iso_unit_of_centralSwap`
-/

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open BraidedDualizability.ThreeCells HigherFusion.Reduction

namespace FurtherProofs.EmergentFermions

/-- The image of the commutation of the unit with an object, by the unitors. -/
theorem mappedCommutation_unit_symm {P : Type*} [Category P] [MonoidalCategory P] {D : Type*}
    [Category D] [MonoidalCategory D] (F : P ⥤ D) [F.Monoidal] (q : P) :
    (mappedCommutation F (ρ_ q ≪≫ (λ_ q).symm)).hom =
      F.obj q ◁ η F ≫ (ρ_ (F.obj q)).hom ≫ (λ_ (F.obj q)).inv ≫ ε F ▷ F.obj q := by
  simp [mappedCommutation]

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] {W : Type u₂} [Category.{v₂} W]
  [MonoidalCategory W] {Z : Type u₃} [Category.{v₃} Z] [MonoidalCategory Z] {N : Type u₄}
  [Category.{v₄} N] [MonoidalCategory N]

/-- The commutation of two factors, the first in the image of a functor. -/
theorem mappedCommutation_left (T : W × Z ⥤ N) [T.Monoidal] (L : E ⥤ W) [L.Monoidal] (γ : E)
    (z : Z) :
    (𝟙 _ ⊗ₘ T.map (Prod.mkHom (ε L) (𝟙 z))) ≫
        (mappedCommutation (L.prod (𝟭 Z) ⋙ T) (crossCommutation γ z)).hom =
      (mappedCommutation T (crossCommutation (L.obj γ) z)).hom ≫
        (T.map (Prod.mkHom (ε L) (𝟙 z)) ⊗ₘ 𝟙 _) := by
  have h := mappedCommutation_naturality T (𝟙 ((L.obj γ, 𝟙_ Z) : W × Z))
    (Prod.mkHom (ε L) (𝟙 z) : ((𝟙_ W, z) : W × Z) ⟶ (L.obj (𝟙_ E), z))
    (s := crossCommutation (L.obj γ) z)
    (s' := mappedCommutation (L.prod (𝟭 Z)) (crossCommutation γ z)) (by
      refine Prod.ext ?_ ?_
      · change (𝟙 (L.obj γ) ⊗ₘ ε L) ≫ (mappedCommutation L (ρ_ γ ≪≫ (λ_ γ).symm)).hom =
          ((ρ_ (L.obj γ)).hom ≫ (λ_ (L.obj γ)).inv) ≫ (ε L ⊗ₘ 𝟙 (L.obj γ))
        rw [mappedCommutation_unit_symm, tensorHom_id, id_tensorHom,
          Functor.Monoidal.whiskerLeft_ε_η_assoc, Category.assoc]
      · simp [mappedCommutation, crossCommutation])
  rw [mappedCommutation_comp]
  have e : T.map (𝟙 ((L.obj γ, 𝟙_ Z) : W × Z)) = 𝟙 _ := T.map_id _
  rw [e] at h
  exact h

/-- The commutation of two factors, the second in the image of a functor. -/
theorem mappedCommutation_right (T : E × N ⥤ W) [T.Monoidal] (R : Z ⥤ N) [R.Monoidal] (γ : E)
    (z : Z) :
    (T.map (Prod.mkHom (𝟙 γ) (ε R)) ⊗ₘ 𝟙 _) ≫
        (mappedCommutation ((𝟭 E).prod R ⋙ T) (crossCommutation γ z)).hom =
      (mappedCommutation T (crossCommutation γ (R.obj z))).hom ≫
        (𝟙 _ ⊗ₘ T.map (Prod.mkHom (𝟙 γ) (ε R))) := by
  have h := mappedCommutation_naturality T
    (Prod.mkHom (𝟙 γ) (ε R) : ((γ, 𝟙_ N) : E × N) ⟶ (γ, R.obj (𝟙_ Z)))
    (𝟙 ((𝟙_ E, R.obj z) : E × N))
    (s := crossCommutation γ (R.obj z))
    (s' := mappedCommutation ((𝟭 E).prod R) (crossCommutation γ z)) (by
      refine Prod.ext ?_ ?_
      · simp [mappedCommutation, crossCommutation]
      · change (ε R ⊗ₘ 𝟙 (R.obj z)) ≫ (mappedCommutation R (λ_ z ≪≫ (ρ_ z).symm)).hom =
          ((λ_ (R.obj z)).hom ≫ (ρ_ (R.obj z)).inv) ≫ (𝟙 (R.obj z) ⊗ₘ ε R)
        rw [mappedCommutation_unit, tensorHom_id, id_tensorHom,
          Functor.Monoidal.whiskerRight_ε_η_assoc, Category.assoc])
  rw [mappedCommutation_comp]
  have e : T.map (𝟙 ((𝟙_ E, R.obj z) : E × N)) = 𝟙 _ := T.map_id _
  rw [e] at h
  exact h

section Exchange

variable (act : E × N ⥤ N) [act.Monoidal] (G : E ⥤ N) (u : ∀ h, act.obj (𝟙_ E, h) ≅ h)
  (j : ∀ γ, act.obj (γ, 𝟙_ N) ≅ G.obj γ) (T : W × Z ⥤ N) [T.Monoidal] (L : E ⥤ W) [L.Monoidal]
  (R : Z ⥤ N) [R.Monoidal]
  (i : ∀ p : E × Z, (L.prod (𝟭 Z) ⋙ T).obj p ≅ ((𝟭 E).prod R ⋙ act).obj p)
  (hi : ∀ {p q : E × Z} (f : p ⟶ q), (L.prod (𝟭 Z) ⋙ T).map f ≫ (i q).hom =
    (i p).hom ≫ ((𝟭 E).prod R ⋙ act).map f)
  (him : ∀ p q : E × Z, μ (L.prod (𝟭 Z) ⋙ T) p q ≫ (i (p ⊗ q)).hom =
    ((i p).hom ⊗ₘ (i q).hom) ≫ μ ((𝟭 E).prod R ⋙ act) p q)

include hi him in
/-- **The commutation of two factors is a half-braiding** if the first factor comes from a central
action. -/
theorem exists_commutation_eq_centralSwap (γ : E) (z : Z) :
    ∃ (a : T.obj (L.obj γ, 𝟙_ Z) ≅ G.obj γ) (b : T.obj (𝟙_ W, z) ≅ R.obj z),
      (mappedCommutation T (crossCommutation (L.obj γ) z)).hom ≫ (b.hom ⊗ₘ a.hom) =
        (a.hom ⊗ₘ b.hom) ≫ (centralSwap act G u j γ (R.obj z)).hom := by
  let s : T.obj (𝟙_ W, z) ≅ T.obj (L.obj (𝟙_ E), z) :=
    T.mapIso (Iso.prod (Functor.Monoidal.εIso L) (Iso.refl z))
  let t : act.obj (γ, 𝟙_ N) ≅ act.obj (γ, R.obj (𝟙_ Z)) :=
    act.mapIso (Iso.prod (Iso.refl γ) (Functor.Monoidal.εIso R))
  let a₁ : T.obj (L.obj γ, 𝟙_ Z) ≅ act.obj (γ, R.obj (𝟙_ Z)) := i (γ, 𝟙_ Z)
  let b₁ : T.obj (L.obj (𝟙_ E), z) ≅ act.obj (𝟙_ E, R.obj z) := i (𝟙_ E, z)
  have hs : (𝟙 (T.obj (L.obj γ, 𝟙_ Z)) ⊗ₘ s.hom) ≫
      (mappedCommutation (L.prod (𝟭 Z) ⋙ T) (crossCommutation γ z)).hom =
      (mappedCommutation T (crossCommutation (L.obj γ) z)).hom ≫ (s.hom ⊗ₘ 𝟙 _) :=
    mappedCommutation_left T L γ z
  have ht : (t.hom ⊗ₘ 𝟙 (act.obj (𝟙_ E, R.obj z))) ≫
      (mappedCommutation ((𝟭 E).prod R ⋙ act) (crossCommutation γ z)).hom =
      (mappedCommutation act (crossCommutation γ (R.obj z))).hom ≫ (𝟙 _ ⊗ₘ t.hom) :=
    mappedCommutation_right act R γ z
  have hn : (a₁.hom ⊗ₘ b₁.hom) ≫
      (mappedCommutation ((𝟭 E).prod R ⋙ act) (crossCommutation γ z)).hom =
      (mappedCommutation (L.prod (𝟭 Z) ⋙ T) (crossCommutation γ z)).hom ≫
        (b₁.hom ⊗ₘ a₁.hom) :=
    mappedCommutation_natIso _ _ i hi him (crossCommutation γ z)
  refine ⟨a₁ ≪≫ t.symm ≪≫ j γ, s ≪≫ b₁ ≪≫ u (R.obj z), ?_⟩
  rw [centralSwap_hom]
  calc _ = ((mappedCommutation T (crossCommutation (L.obj γ) z)).hom ≫ (s.hom ⊗ₘ 𝟙 _)) ≫
        (b₁.hom ⊗ₘ a₁.hom) ≫ ((u (R.obj z)).hom ⊗ₘ t.inv ≫ (j γ).hom) := by
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, tensorHom_comp_tensorHom,
          Category.id_comp]
    _ = ((a₁.hom ≫ t.inv) ⊗ₘ s.hom ≫ b₁.hom) ≫ ((t.hom ⊗ₘ 𝟙 _) ≫
          (mappedCommutation ((𝟭 E).prod R ⋙ act) (crossCommutation γ z)).hom) ≫
            ((u (R.obj z)).hom ⊗ₘ t.inv ≫ (j γ).hom) := by
        rw [← hs, Category.assoc, ← reassoc_of% hn]
        simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Category.id_comp,
          Category.comp_id, Iso.inv_hom_id]
    _ = _ := by
        rw [ht]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Iso.hom_inv_id,
          Iso.hom_inv_id_assoc]

variable (hu : ∀ {h h' : N} (g : h ⟶ h'),
    act.map (Prod.mkHom (𝟙 (𝟙_ E)) g) ≫ (u h').hom = (u h).hom ≫ g)
  (hj : ∀ {γ γ' : E} (f : γ ⟶ γ'),
    act.map (Prod.mkHom f (𝟙 (𝟙_ N))) ≫ (j γ').hom = (j γ).hom ≫ G.map f)
  [Preadditive N]

include hi him hu hj in
/-- **The commutation of two isomorphic factors is the sign** if the first factor comes from a
central action and the swap with itself is the sign. -/
theorem commutation_eq_neg {γ : E}
    (hγ : (centralSwap act G u j γ (G.obj γ)).hom = -𝟙 (G.obj γ ⊗ G.obj γ)) {z : Z}
    (v : T.obj (L.obj γ, 𝟙_ Z) ≅ T.obj (𝟙_ W, z)) :
    (mappedCommutation T (crossCommutation (L.obj γ) z)).hom = -(v.hom ⊗ₘ v.inv) := by
  obtain ⟨a, b, h⟩ := exists_commutation_eq_centralSwap act G u j T L R i hi him γ z
  let w : R.obj z ≅ G.obj γ := b.symm ≪≫ v.symm ≪≫ a
  have hw := centralSwap_naturality act G u j hu hj (𝟙 γ) w.hom
  rw [hγ, G.map_id] at hw
  have hw' : (centralSwap act G u j γ (R.obj z)).hom = -(w.inv ⊗ₘ w.hom) := by
    rw [← cancel_mono (w.hom ⊗ₘ 𝟙 (G.obj γ)), ← hw, Preadditive.comp_neg, Preadditive.neg_comp,
      tensorHom_comp_tensorHom]
    simp
  rw [← cancel_mono (b.hom ⊗ₘ a.hom), h, hw']
  simp [w]

variable (hum : ∀ h h', μ act (𝟙_ E, h) (𝟙_ E, h') ≫
    act.map (Prod.mkHom (λ_ (𝟙_ E)).hom (𝟙 (h ⊗ h'))) ≫ (u (h ⊗ h')).hom =
      (u h).hom ⊗ₘ (u h').hom)

omit [Preadditive N] in
include hu hum hj in
/-- The swap with the unit. -/
theorem centralSwap_unit (γ : E) : (centralSwap act G u j γ (𝟙_ N)).hom =
    (ρ_ (G.obj γ)).hom ≫ (λ_ (G.obj γ)).inv :=
  (centralHalfBraiding act G u j hu hum hj γ).β_tensorUnit_hom_eq

include hu hum hj in
/-- An object whose swap with itself is the sign is not the unit. -/
theorem isEmpty_iso_unit_of_centralSwap {γ : E}
    (hγ : (centralSwap act G u j γ (G.obj γ)).hom = -𝟙 (G.obj γ ⊗ G.obj γ))
    (h : 𝟙 (𝟙_ N) ≠ -𝟙 (𝟙_ N)) : IsEmpty (G.obj γ ≅ 𝟙_ N) := by
  refine ⟨fun e => h ?_⟩
  have hw := centralSwap_naturality act G u j hu hj (𝟙 γ) e.hom
  rw [hγ, G.map_id, centralSwap_unit act G u j hu hj hum, id_tensorHom, tensorHom_id,
    Preadditive.neg_comp, Category.id_comp] at hw
  have h₁ : (G.obj γ ◁ e.hom ≫ (ρ_ (G.obj γ)).hom ≫ (λ_ (G.obj γ)).inv) ≫
      (λ_ (G.obj γ)).hom ≫ e.hom = (-(e.hom ▷ G.obj γ)) ≫ (λ_ (G.obj γ)).hom ≫ e.hom :=
    congrArg (· ≫ _) hw
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← rightUnitor_naturality,
    Preadditive.neg_comp, ← leftUnitor_naturality, ← tensorHom_def'_assoc,
    ← tensorHom_def_assoc, ← MonoidalCategory.unitors_equal] at h₁
  rw [← cancel_epi ((e.hom ⊗ₘ e.hom) ≫ (λ_ (𝟙_ N)).hom)]
  simpa using h₁

end Exchange

end FurtherProofs.EmergentFermions
