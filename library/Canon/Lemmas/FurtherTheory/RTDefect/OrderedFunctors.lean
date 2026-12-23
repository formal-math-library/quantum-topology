/-
Tensor products of monoidal functors, and what units in them do.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.RegionProductUnique

/-!
# Ordered tensor products of monoidal functors

The ordered tensor product `FurtherTheory.RTDefect.orderedFunctor` of braided functors whose images
centralise each other is braided.  Two of its natural isomorphisms are monoidal.

* If all but one of the functors become trivial after a monoidal functor `K`, their ordered tensor
  product becomes the remaining one (`FurtherTheory.RTDefect.collapseFunctorIso`).
* If two braided functors agree on the images of the functors, they agree on the images of their
  ordered tensor product (`FurtherTheory.RTDefect.comparisonIso`).

The second is compatible with the first (`FurtherTheory.RTDefect.orderedComparison_collapseIso`).
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe v v₁ v₂ u u₁ u₂

namespace FurtherTheory.RTDefect

section Collapse

variable {W : Type u₁} [Category.{v₁} W] {D : Type u₂} [Category.{v₂} D]
  {E : Type u} [Category.{v} E] [MonoidalCategory E]

/-- Functors that are trivial after `K` have a trivial ordered tensor product after `K`. -/
def unitsFunctorIso {m : ℕ} (K : W ⥤ D) (A : Fin m → D ⥤ E)
    (e : ∀ a, K ⋙ A a ≅ (Functor.const W).obj (𝟙_ E)) :
    K ⋙ orderedFunctor A ≅ (Functor.const W).obj (𝟙_ E) :=
  NatIso.ofComponents (fun X => unitsIso _ fun a => (e a).app X) fun f =>
    (unitsIso_naturality _ _ _ fun a => ((e a).hom.naturality f).trans (Category.comp_id _)).trans
      (Category.comp_id _).symm

/-- If all but one of some functors are trivial after `K`, their ordered tensor product is the
remaining one after `K`. -/
def collapseFunctorIso {m : ℕ} (l : Fin m) (K : W ⥤ D) (A : Fin m → D ⥤ E) {B : W ⥤ E}
    (e : K ⋙ A l ≅ B) (eu : ∀ a, a ≠ l → (K ⋙ A a ≅ (Functor.const W).obj (𝟙_ E))) :
    K ⋙ orderedFunctor A ≅ B :=
  NatIso.ofComponents (fun X => collapseIso l _ (e.app X) fun a ha => (eu a ha).app X) fun f =>
    collapseIso_naturality l _ _ _ _ _ _ (e.hom.naturality f) fun a ha =>
      ((eu a ha).hom.naturality f).trans (Category.comp_id _)

variable [MonoidalCategory W] [MonoidalCategory D] [BraidedCategory E]

/-- The comparison of the units for a functor followed by the tensor product of two functors. -/
theorem ε_comp_tensor (K : W ⥤ D) (A O : D ⥤ E) [K.Monoidal] [A.Monoidal] [O.Monoidal] :
    ε (K ⋙ Functor.prod' A O ⋙ tensor E) = (λ_ (𝟙_ E)).inv ≫ (ε (K ⋙ A) ⊗ₘ ε (K ⋙ O)) := by
  rw [comp_ε, comp_ε, comp_ε, comp_ε]
  simp [← tensorHom_comp_tensorHom]

/-- The comparison of the tensor products for a functor followed by the tensor product of two
functors. -/
theorem μ_comp_tensor (K : W ⥤ D) (A O : D ⥤ E) [K.Monoidal] [A.Monoidal] [O.Monoidal] (X Y : W) :
    μ (K ⋙ Functor.prod' A O ⋙ tensor E) X Y =
      tensorμ _ _ _ _ ≫ (μ (K ⋙ A) X Y ⊗ₘ μ (K ⋙ O) X Y) := by
  rw [comp_μ, comp_μ, comp_μ, comp_μ]
  simp [← tensorHom_comp_tensorHom]

attribute [local instance] Functor.constUnitMonoidalB

/-- A tensor product of monoidal functors of which the second is trivial is the first one, as a
monoidal functor. -/
theorem isMonoidal_rightUnit (K : W ⥤ D) (A O : D ⥤ E) {B : W ⥤ E} [K.Monoidal] [A.Monoidal]
    [O.Monoidal] [B.Monoidal] (a : K ⋙ A ⟶ B) [a.IsMonoidal]
    (o : K ⋙ O ⟶ (Functor.const W).obj (𝟙_ E)) [o.IsMonoidal]
    (e : K ⋙ Functor.prod' A O ⋙ tensor E ⟶ B)
    (he : ∀ X, e.app X = (a.app X ⊗ₘ o.app X) ≫ (ρ_ (B.obj X)).hom) : e.IsMonoidal where
  unit := by
    rw [he, ε_comp_tensor, Category.assoc, tensorHom_comp_tensorHom_assoc,
      NatTrans.IsMonoidal.unit, NatTrans.IsMonoidal.unit]
    change _ ≫ (ε B ⊗ₘ 𝟙 (𝟙_ E)) ≫ _ = _
    rw [tensorHom_id, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  tensor X Y := by
    rw [he, he, he, μ_comp_tensor, Category.assoc, tensorHom_comp_tensorHom_assoc,
      NatTrans.IsMonoidal.tensor, NatTrans.IsMonoidal.tensor,
      ← tensorHom_comp_tensorHom (a.app X ⊗ₘ o.app X), rightUnitor_monoidal, Category.assoc,
      Category.assoc, tensorμ_natural_assoc (Y₂ := 𝟙_ E) (V₂ := 𝟙_ E) (a.app X) (o.app X)
        (a.app Y) (o.app Y), ← tensorHom_comp_tensorHom]
    change _ ≫ (_ ≫ (μ B X Y ⊗ₘ (λ_ (𝟙_ E)).hom)) ≫ _ = _
    simp [tensorHom_def']

/-- A tensor product of monoidal functors of which the first is trivial is the second one, as a
monoidal functor. -/
theorem isMonoidal_leftUnit (K : W ⥤ D) (A O : D ⥤ E) {B : W ⥤ E} [K.Monoidal] [A.Monoidal]
    [O.Monoidal] [B.Monoidal] (a : K ⋙ A ⟶ (Functor.const W).obj (𝟙_ E)) [a.IsMonoidal]
    (o : K ⋙ O ⟶ B) [o.IsMonoidal] (e : K ⋙ Functor.prod' A O ⋙ tensor E ⟶ B)
    (he : ∀ X, e.app X = (a.app X ⊗ₘ o.app X) ≫ (λ_ (B.obj X)).hom) : e.IsMonoidal where
  unit := by
    rw [he, ε_comp_tensor, Category.assoc, tensorHom_comp_tensorHom_assoc,
      NatTrans.IsMonoidal.unit, NatTrans.IsMonoidal.unit]
    change _ ≫ (𝟙 (𝟙_ E) ⊗ₘ ε B) ≫ _ = _
    rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  tensor X Y := by
    rw [he, he, he, μ_comp_tensor, Category.assoc, tensorHom_comp_tensorHom_assoc,
      NatTrans.IsMonoidal.tensor, NatTrans.IsMonoidal.tensor,
      ← tensorHom_comp_tensorHom (a.app X ⊗ₘ o.app X), leftUnitor_monoidal, Category.assoc,
      Category.assoc, tensorμ_natural_assoc (Y₁ := 𝟙_ E) (V₁ := 𝟙_ E) (a.app X) (o.app X)
        (a.app Y) (o.app Y), ← tensorHom_comp_tensorHom]
    change _ ≫ (_ ≫ ((λ_ (𝟙_ E)).hom ⊗ₘ μ B X Y)) ≫ _ = _
    simp [tensorHom_def]

variable [BraidedCategory D]

/-- The ordered tensor product of trivial monoidal functors is trivial as a monoidal functor. -/
theorem isMonoidal_unitsFunctorIso (K : W ⥤ D) [K.Monoidal] : ∀ {m : ℕ} (A : Fin m → D ⥤ E)
    [∀ i, (A i).Braided] (h : ∀ i j, i ≠ j → ∀ X Y, Centralize ((A i).obj X) ((A j).obj Y))
    (e : ∀ a, K ⋙ A a ≅ (Functor.const W).obj (𝟙_ E)) (_ : ∀ a, NatTrans.IsMonoidal (e a).hom),
    letI := orderedBraided A h
    NatTrans.IsMonoidal (unitsFunctorIso K A e).hom
  | 0, A, _, h, e, he => by
    let := orderedBraided A h
    exact
    { unit := (Category.comp_id _).trans (Category.comp_id _)
      tensor := fun X Y => by
        refine (Category.comp_id _).trans ((Category.comp_id _).trans ?_)
        refine Eq.trans ?_ (congrArg (· ≫ _) (id_tensorHom_id _ _)).symm
        exact (Category.id_comp _).symm }
  | m + 1, A, _, h, e, he => by
    let h' := fun i j (hij : i ≠ j) => h i.succ j.succ fun e => hij (Fin.succ_injective _ e)
    have := isMonoidal_unitsFunctorIso K (fun i => A i.succ) h' (fun i => e i.succ) fun i =>
      he i.succ
    let := orderedBraided (fun i => A i.succ) h'
    exact isMonoidal_leftUnit K (A 0) (orderedFunctor fun i => A i.succ) (e 0).hom
      (unitsFunctorIso K (fun i => A i.succ) fun i => e i.succ).hom _ fun X => rfl

/-- An ordered tensor product of monoidal functors of which all but one are trivial is the remaining
one, as a monoidal functor. -/
theorem isMonoidal_collapseFunctorIso (K : W ⥤ D) [K.Monoidal] : ∀ {m : ℕ} (l : Fin m)
    (A : Fin m → D ⥤ E) [∀ i, (A i).Braided]
    (h : ∀ i j, i ≠ j → ∀ X Y, Centralize ((A i).obj X) ((A j).obj Y)) {B : W ⥤ E} [B.Monoidal]
    (e : K ⋙ A l ≅ B) (_ : NatTrans.IsMonoidal e.hom)
    (eu : ∀ a, a ≠ l → (K ⋙ A a ≅ (Functor.const W).obj (𝟙_ E)))
    (_ : ∀ a ha, NatTrans.IsMonoidal (eu a ha).hom),
    letI := orderedBraided A h
    NatTrans.IsMonoidal (collapseFunctorIso l K A e eu).hom
  | 0, l, _, _, _, _, _, _, _, _, _ => l.elim0
  | m + 1, ⟨0, hl⟩, A, _, h, B, _, e, he, eu, heu => by
    let h' := fun i j (hij : i ≠ j) => h i.succ j.succ fun e => hij (Fin.succ_injective _ e)
    let eu' := fun i : Fin m => eu i.succ (Fin.succ_ne_zero i)
    have := isMonoidal_unitsFunctorIso K (fun i => A i.succ) h' eu' fun i => heu i.succ _
    let := orderedBraided (fun i => A i.succ) h'
    let e' : K ⋙ A 0 ≅ B := e
    have : NatTrans.IsMonoidal e'.hom := he
    exact isMonoidal_rightUnit K (A 0) (orderedFunctor fun i => A i.succ) e'.hom
      (unitsFunctorIso K (fun i => A i.succ) eu').hom _ fun X => rfl
  | m + 1, ⟨l + 1, hl⟩, A, _, h, B, _, e, he, eu, heu => by
    let l' : Fin m := ⟨l, Nat.lt_of_succ_lt_succ hl⟩
    let h' := fun i j (hij : i ≠ j) => h i.succ j.succ fun e => hij (Fin.succ_injective _ e)
    have hz : (0 : Fin (m + 1)) ≠ ⟨l + 1, hl⟩ :=
      fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero l).symm
    let eu' := fun (i : Fin m) (hi : i ≠ l') => eu i.succ fun h => hi (Fin.succ_injective _ h)
    have := isMonoidal_collapseFunctorIso K l' (fun i => A i.succ) h' e he eu' fun i _ =>
      heu i.succ _
    have := heu 0 hz
    let := orderedBraided (fun i => A i.succ) h'
    exact isMonoidal_leftUnit K (A 0) (orderedFunctor fun i => A i.succ) (eu 0 hz).hom
      (collapseFunctorIso l' K (fun i => A i.succ) e eu').hom _ fun X => rfl

end Collapse

section Comparison

variable {D : Type u₂} [Category.{v₂} D] {E : Type u} [Category.{v} E] [MonoidalCategory E]
  {E' : Type u} [Category.{v} E'] [MonoidalCategory E']

/-- A monoidal functor commutes with the tensor product of two functors. -/
def tensorMapIso (F : E ⥤ E') [F.Monoidal] (A O : D ⥤ E) :
    Functor.prod' (A ⋙ F) (O ⋙ F) ⋙ tensor E' ≅ (Functor.prod' A O ⋙ tensor E) ⋙ F :=
  NatIso.ofComponents (fun X => Functor.Monoidal.μIso F (A.obj X) (O.obj X)) fun f =>
    μ_natural F (A.map f) (O.map f)

/-- The functor constant at the unit is trivial before every monoidal functor. -/
def constUnitIso (F : E ⥤ E') [F.Monoidal] :
    (Functor.const D).obj (𝟙_ E) ⋙ F ≅ (Functor.const D).obj (𝟙_ E') :=
  NatIso.ofComponents (fun _ => (Functor.Monoidal.εIso F).symm) fun _ =>
    (congrArg (· ≫ _) (F.map_id _)).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

variable {F F' : E ⥤ E'} [F.Monoidal] [F'.Monoidal]

/-- Two monoidal functors that agree on the members of an ordered tensor product agree on it. -/
def orderedComparison : ∀ {m : ℕ} {Z : Fin m → E} (_ : ∀ i, F.obj (Z i) ≅ F'.obj (Z i)),
    F.obj (orderedTensor Z) ≅ F'.obj (orderedTensor Z)
  | 0, _, _ => (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso F'
  | _ + 1, _, f => (Functor.Monoidal.μIso F _ _).symm ≪≫
      (f 0 ⊗ᵢ orderedComparison fun i => f i.succ) ≪≫ Functor.Monoidal.μIso F' _ _

/-- The comparison is natural in the members. -/
theorem orderedComparison_naturality : ∀ {m : ℕ} {Z Z' : Fin m → E}
    (f : ∀ i, F.obj (Z i) ≅ F'.obj (Z i)) (f' : ∀ i, F.obj (Z' i) ≅ F'.obj (Z' i))
    (g : ∀ i, Z i ⟶ Z' i) (_ : ∀ i, F.map (g i) ≫ (f' i).hom = (f i).hom ≫ F'.map (g i)),
    F.map (orderedTensorHom g) ≫ (orderedComparison f').hom =
      (orderedComparison f).hom ≫ F'.map (orderedTensorHom g)
  | 0, _, _, f, f', g, h => by
    change F.map (𝟙 (𝟙_ E)) ≫ η F ≫ ε F' = (η F ≫ ε F') ≫ F'.map (𝟙 (𝟙_ E))
    rw [F.map_id, F'.map_id, Category.comp_id, Category.id_comp]
  | m + 1, Z, Z', f, f', g, h => by
    have ih := orderedComparison_naturality (fun i => f i.succ) (fun i => f' i.succ)
      (fun i => g i.succ) fun i => h i.succ
    change F.map (g 0 ⊗ₘ _) ≫
        δ F _ _ ≫ ((f' 0).hom ⊗ₘ (orderedComparison fun i => f' i.succ).hom) ≫ μ F' _ _ =
      (δ F _ _ ≫ ((f 0).hom ⊗ₘ (orderedComparison fun i => f i.succ).hom) ≫ μ F' _ _) ≫
        F'.map (g 0 ⊗ₘ _)
    rw [← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, h 0, ih, ← tensorHom_comp_tensorHom,
      Category.assoc, Category.assoc, Category.assoc, μ_natural]

/-- Two functors that agree on the images of some functors agree on the images of their ordered
tensor product. -/
def comparisonIso {m : ℕ} (A : Fin m → D ⥤ E) (t : ∀ i, A i ⋙ F ≅ A i ⋙ F') :
    orderedFunctor A ⋙ F ≅ orderedFunctor A ⋙ F' :=
  NatIso.ofComponents (fun X => orderedComparison fun i => (t i).app X) fun f =>
    orderedComparison_naturality _ _ _ fun i => (t i).hom.naturality f

/-- The comparison of two functors on the tensor product of the unit and an object. -/
theorem comparison_leftUnitor {X : E} (g : F.obj X ⟶ F'.obj X) :
    δ F (𝟙_ E) X ≫ ((η F ≫ ε F') ⊗ₘ g) ≫ μ F' (𝟙_ E) X ≫ F'.map (λ_ X).hom =
      F.map (λ_ X).hom ≫ g := by
  rw [Functor.Monoidal.map_leftUnitor F, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    Functor.LaxMonoidal.left_unitality F', tensorHom_def, comp_whiskerRight]
  simp only [Category.assoc, whisker_exchange_assoc]

/-- The comparison of two functors on the tensor product of an object and the unit. -/
theorem comparison_rightUnitor {X : E} (g : F.obj X ⟶ F'.obj X) :
    δ F X (𝟙_ E) ≫ (g ⊗ₘ (η F ≫ ε F')) ≫ μ F' X (𝟙_ E) ≫ F'.map (ρ_ X).hom =
      F.map (ρ_ X).hom ≫ g := by
  rw [Functor.Monoidal.map_rightUnitor F, Category.assoc, Category.assoc, ← rightUnitor_naturality,
    Functor.LaxMonoidal.right_unitality F', tensorHom_def', MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, ← whisker_exchange_assoc]

/-- The comparison is compatible with tensor products of units. -/
theorem orderedComparison_unitsIso : ∀ {m : ℕ} {Z : Fin m → E}
    (f : ∀ i, F.obj (Z i) ≅ F'.obj (Z i)) (e : ∀ i, Z i ≅ 𝟙_ E)
    (_ : ∀ i, F.map (e i).hom ≫ η F ≫ ε F' = (f i).hom ≫ F'.map (e i).hom),
    F.map (unitsIso Z e).hom ≫ η F ≫ ε F' = (orderedComparison f).hom ≫ F'.map (unitsIso Z e).hom
  | 0, _, f, e, h => by
    change F.map (𝟙 (𝟙_ E)) ≫ η F ≫ ε F' = (η F ≫ ε F') ≫ F'.map (𝟙 (𝟙_ E))
    rw [F.map_id, F'.map_id, Category.comp_id, Category.id_comp]
  | m + 1, Z, f, e, h => by
    have ih := orderedComparison_unitsIso (fun i => f i.succ) (fun i => e i.succ) fun i => h i.succ
    change F.map (((e 0).hom ⊗ₘ (unitsIso (fun a => Z a.succ) fun a => e a.succ).hom) ≫ (λ_ _).hom)
        ≫ _ = (δ F _ _ ≫ ((f 0).hom ⊗ₘ (orderedComparison fun i => f i.succ).hom) ≫ μ F' _ _) ≫
      F'.map (((e 0).hom ⊗ₘ (unitsIso (fun a => Z a.succ) fun a => e a.succ).hom) ≫ (λ_ _).hom)
    rw [F.map_comp, F'.map_comp, Category.assoc, ← comparison_leftUnitor, ← δ_natural_assoc,
      tensorHom_comp_tensorHom_assoc, h 0, ih, ← tensorHom_comp_tensorHom, Category.assoc,
      Category.assoc, Category.assoc, μ_natural_assoc]

/-- The comparison is compatible with tensor products in which all factors but one are units. -/
theorem orderedComparison_collapseIso : ∀ {m : ℕ} (l : Fin m) {Z : Fin m → E} {X : E}
    (f : ∀ i, F.obj (Z i) ≅ F'.obj (Z i)) (g : F.obj X ⟶ F'.obj X) (e : Z l ≅ X)
    (_ : F.map e.hom ≫ g = (f l).hom ≫ F'.map e.hom) (eu : ∀ i, i ≠ l → (Z i ≅ 𝟙_ E))
    (_ : ∀ i hi, F.map (eu i hi).hom ≫ η F ≫ ε F' = (f i).hom ≫ F'.map (eu i hi).hom),
    F.map (collapseIso l Z e eu).hom ≫ g =
      (orderedComparison f).hom ≫ F'.map (collapseIso l Z e eu).hom
  | 0, l, _, _, _, _, _, _, _, _ => l.elim0
  | m + 1, ⟨0, hl⟩, Z, X, f, g, e, h, eu, hu => by
    have ih := orderedComparison_unitsIso (fun i => f i.succ)
      (fun i => eu i.succ (Fin.succ_ne_zero i)) fun i => hu i.succ _
    change F.map ((e.hom ⊗ₘ (unitsIso (fun a => Z a.succ) fun a => eu a.succ _).hom) ≫ (ρ_ _).hom)
        ≫ _ = (δ F _ _ ≫ ((f 0).hom ⊗ₘ (orderedComparison fun i => f i.succ).hom) ≫ μ F' _ _) ≫
      F'.map ((e.hom ⊗ₘ (unitsIso (fun a => Z a.succ) fun a => eu a.succ _).hom) ≫ (ρ_ _).hom)
    rw [F.map_comp, F'.map_comp, Category.assoc, ← comparison_rightUnitor, ← δ_natural_assoc,
      tensorHom_comp_tensorHom_assoc, h, ih, ← tensorHom_comp_tensorHom, Category.assoc,
      Category.assoc, Category.assoc, μ_natural_assoc]
    rfl
  | m + 1, ⟨l + 1, hl⟩, Z, X, f, g, e, h, eu, hu => by
    have ih := orderedComparison_collapseIso ⟨l, Nat.lt_of_succ_lt_succ hl⟩ (fun i => f i.succ) g e
      h (fun i hi => eu i.succ fun h => hi (Fin.succ_injective _ h)) fun i hi => hu i.succ _
    have hz : (0 : Fin (m + 1)) ≠ ⟨l + 1, hl⟩ :=
      fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero l).symm
    change F.map (((eu 0 hz).hom ⊗ₘ (collapseIso ⟨l, _⟩ (fun a => Z a.succ) e _).hom) ≫ (λ_ _).hom)
        ≫ _ = (δ F _ _ ≫ ((f 0).hom ⊗ₘ (orderedComparison fun i => f i.succ).hom) ≫ μ F' _ _) ≫
      F'.map (((eu 0 hz).hom ⊗ₘ (collapseIso ⟨l, _⟩ (fun a => Z a.succ) e _).hom) ≫ (λ_ _).hom)
    rw [F.map_comp, F'.map_comp, Category.assoc, ← comparison_leftUnitor, ← δ_natural_assoc,
      tensorHom_comp_tensorHom_assoc, hu 0 hz, ih, ← tensorHom_comp_tensorHom, Category.assoc,
      Category.assoc, Category.assoc, μ_natural_assoc]

section Monoidal

variable [MonoidalCategory D]

attribute [local instance] Functor.constUnitMonoidalB

instance isMonoidal_constUnitIso (F : E ⥤ E') [F.Monoidal] :
    NatTrans.IsMonoidal (constUnitIso (D := D) F).hom where
  unit := by
    rw [comp_ε]
    change (ε F ≫ F.map (𝟙 (𝟙_ E))) ≫ η F = 𝟙 (𝟙_ E')
    rw [F.map_id, Category.comp_id, Functor.Monoidal.ε_η]
  tensor X Y := by
    rw [comp_μ]
    change (μ F (𝟙_ E) (𝟙_ E) ≫ F.map (λ_ (𝟙_ E)).hom) ≫ η F = (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ E')).hom
    rw [Functor.Monoidal.map_leftUnitor, Functor.Monoidal.μ_δ_assoc, Category.assoc,
      ← leftUnitor_naturality, tensorHom_def, Category.assoc]

variable [BraidedCategory E] [BraidedCategory E']

instance isMonoidal_tensorMapIso (F : E ⥤ E') [F.Braided] (A O : D ⥤ E) [A.Monoidal]
    [O.Monoidal] : NatTrans.IsMonoidal (tensorMapIso F A O).hom where
  unit := by
    change _ ≫ μ F _ _ = _
    rw [comp_ε, comp_ε, comp_ε]
    simp only [tensor_ε, tensor_map, Functor.prod'_ε_fst, Functor.prod'_ε_snd, comp_ε,
      Category.assoc, F.map_comp]
    rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural, ← left_unitality_inv, Category.assoc,
      leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc, Category.assoc]
    rfl
  tensor X Y := by
    change _ ≫ μ F _ _ = (μ F _ _ ⊗ₘ μ F _ _) ≫ _
    rw [comp_μ, comp_μ, comp_μ]
    simp only [tensor_μ, tensor_map, Functor.prod'_μ_fst, Functor.prod'_μ_snd, comp_μ,
      Category.assoc, F.map_comp]
    rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural]
    exact tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc F _ _ _ _ _

variable [BraidedCategory D] {F F' : E ⥤ E'} [F.Braided] [F'.Braided]

/-- If the given isomorphisms are monoidal, so is their comparison on the ordered tensor product. -/
theorem isMonoidal_comparisonIso : ∀ {m : ℕ} (A : Fin m → D ⥤ E) [∀ i, (A i).Braided]
    (h : ∀ i j, i ≠ j → ∀ X Y, Centralize ((A i).obj X) ((A j).obj Y))
    (t : ∀ i, A i ⋙ F ≅ A i ⋙ F') (_ : ∀ i, NatTrans.IsMonoidal (t i).hom),
    letI := orderedBraided A h
    NatTrans.IsMonoidal (comparisonIso A t).hom
  | 0, A, _, h, t, _ =>
    inferInstanceAs (NatTrans.IsMonoidal ((constUnitIso (D := D) F).hom ≫ (constUnitIso F').inv))
  | m + 1, A, _, h, t, ht => by
    let h' := fun i j (hij : i ≠ j) => h i.succ j.succ fun e => hij (Fin.succ_injective _ e)
    have := isMonoidal_comparisonIso (fun i => A i.succ) h' (fun i => t i.succ) fun i => ht i.succ
    let := orderedBraided (fun i => A i.succ) h'
    let O := orderedFunctor fun i => A i.succ
    have := ht 0
    exact inferInstanceAs (NatTrans.IsMonoidal ((tensorMapIso F (A 0) O).inv ≫
      Functor.whiskerRight (NatTrans.prod' (t 0).hom (comparisonIso _ fun i => t i.succ).hom)
        (tensor E') ≫ (tensorMapIso F' (A 0) O).hom))

end Monoidal

end Comparison

end FurtherTheory.RTDefect

end
