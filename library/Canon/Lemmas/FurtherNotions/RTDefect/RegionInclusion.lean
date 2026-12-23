/-
Braided functors from the product of some regions to that of more regions.
-/
import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.BraidedDualizability.ReverseBraided
import Canon.Lemmas.FurtherTheory.RTDefect.RegionExtension

/-!
# More regions

The product of the categories of some regions maps to that of more regions by a braided functor that
respects the regions, in an essentially unique way, and the algebras of the walls correspond.

## Main results

* `FurtherNotions.RTDefect.exists_inclusion`, `FurtherNotions.RTDefect.existsUnique_iso_inclusion`: the
  functor and its uniqueness.
* `FurtherNotions.RTDefect.exists_wallFunctor_monoidalIso`: the algebras of the walls.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect
open Functor.LaxMonoidal Functor.OplaxMonoidal RefinedNotions

noncomputable section

universe v u w u₁ u₂ v₁ v₂

namespace FurtherNotions.RTDefect

section Slots

variable {k : Type v} [Field k] {n : ℕ} {C : Fin n → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (R : RegionProduct k θ)

/-- A monoidal transformation is determined on a product of objects by its values at the factors. -/
theorem app_orderedTensor_congr {B : Type u} [Category.{v} B] [MonoidalCategory B] {D : Type w}
    [Category.{v} D] [MonoidalCategory D] {F F' : B ⥤ D} [F.Monoidal] [F'.Monoidal] {κ κ' : F ⟶ F'}
    [NatTrans.IsMonoidal κ] [NatTrans.IsMonoidal κ'] :
    ∀ {m : ℕ} (X : Fin m → B), (∀ i, κ.app (X i) = κ'.app (X i)) →
      κ.app (orderedTensor X) = κ'.app (orderedTensor X)
  | 0, _, _ => (cancel_epi (ε F)).1 ((NatTrans.IsMonoidal.unit (τ := κ)).trans
      (NatTrans.IsMonoidal.unit (τ := κ')).symm)
  | m + 1, X, h => by
    refine (cancel_epi (μ F (X 0) (orderedTensor fun i => X i.succ))).1 ?_
    refine (NatTrans.IsMonoidal.tensor (τ := κ) _ _).trans (Eq.trans ?_
      (NatTrans.IsMonoidal.tensor (τ := κ') _ _).symm)
    rw [h 0, app_orderedTensor_congr _ fun i => h i.succ]

/-- Monoidal transformations between functors on a product of regions are determined by their values
at the objects of the regions. -/
theorem eq_of_app_slot {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]
    {F F' : R.carrier ⥤ D} [F.Monoidal] [F.Additive] [F'.Monoidal] {κ κ' : F ⟶ F'}
    [NatTrans.IsMonoidal κ] [NatTrans.IsMonoidal κ']
    (h : ∀ i X, κ.app ((R.slot i).obj X) = κ'.app ((R.slot i).obj X)) : κ = κ' := by
  ext Z
  refine (generates_familyFunctor R).hom_ext_one fun X s => ?_
  rw [κ.naturality, κ'.naturality]
  exact congrArg (· ≫ _) (app_orderedTensor_congr _ fun i => h i (X i))

end Slots

section Comparison

/-- A square with two isomorphisms commutes if it does with their inverses. -/
theorem iso_comp_eq_iff {B : Type*} [Category* B] {X X' Y Y' : B} (a : X ≅ X') (b : Y ≅ Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') : f ≫ b.hom = a.hom ≫ g ↔ a.inv ≫ f = g ≫ b.inv := by
  rw [← Iso.eq_comp_inv, Iso.inv_comp_eq, Category.assoc]

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {D : Type w} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  {I : Type u₁} [Category.{v₁} I] [MonoidalCategory I]
  {J : Type u₂} [Category.{v₂} J] [MonoidalCategory J]

/-- A braided functor respects products of objects in monoidal categories. -/
theorem exists_tensor_comparison (F : B ⥤ D) [F.Braided] {G : I ⥤ B} {H : J ⥤ B} {G' : I ⥤ D}
    {H' : J ⥤ D} [G.Monoidal] [H.Monoidal] [G'.Monoidal] [H'.Monoidal] (s : G ⋙ F ≅ G')
    (t : H ⋙ F ≅ H') [NatTrans.IsMonoidal s.hom] [NatTrans.IsMonoidal t.hom] :
    ∃ τ : (G.prod H ⋙ tensor B) ⋙ F ≅ G'.prod H' ⋙ tensor D, NatTrans.IsMonoidal τ.hom ∧
      ∀ p, τ.hom.app p = δ F _ _ ≫ (s.hom.app p.1 ⊗ₘ t.hom.app p.2) := by
  let τ : G'.prod H' ⋙ tensor D ≅ (G.prod H ⋙ tensor B) ⋙ F :=
    NatIso.ofComponents (fun p => (s.symm.app p.1 ⊗ᵢ t.symm.app p.2) ≪≫ Functor.Monoidal.μIso F _ _)
      fun {p q} f => by
        change (G'.map f.1 ⊗ₘ H'.map f.2) ≫ (s.inv.app _ ⊗ₘ t.inv.app _) ≫ μ F _ _ =
          ((s.inv.app _ ⊗ₘ t.inv.app _) ≫ μ F _ _) ≫ F.map (G.map f.1 ⊗ₘ H.map f.2)
        rw [Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc]
        exact congrArg₂ (fun a b => (a ⊗ₘ b) ≫ μ F _ _) (s.inv.naturality f.1)
          (t.inv.naturality f.2)
  have : NatTrans.IsMonoidal τ.hom := by
    refine ⟨?_, fun p q => ?_⟩
    · change ((λ_ _).inv ≫ (ε G' ⊗ₘ ε H')) ≫ (s.inv.app _ ⊗ₘ t.inv.app _) ≫ μ F _ _ =
        ε F ≫ F.map ((λ_ _).inv ≫ (ε G ⊗ₘ ε H))
      have h₁ : ε G' ≫ s.inv.app _ = ε F ≫ F.map (ε G) := NatTrans.IsMonoidal.unit (τ := s.inv)
      have h₂ : ε H' ≫ t.inv.app _ = ε F ≫ F.map (ε H) := NatTrans.IsMonoidal.unit (τ := t.inv)
      have h₃ : (λ_ (𝟙_ D)).inv ≫ (ε F ⊗ₘ ε F) ≫ μ F _ _ = ε F ≫ F.map (λ_ (𝟙_ B)).inv := by
        rw [← left_unitality_inv, tensorHom_def'_assoc, leftUnitor_inv_naturality_assoc]
      rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h₁, h₂, ← tensorHom_comp_tensorHom_assoc,
        μ_natural, reassoc_of% h₃, F.map_comp]
    · change (tensorμ _ _ _ _ ≫ (μ G' _ _ ⊗ₘ μ H' _ _)) ≫ (s.inv.app _ ⊗ₘ t.inv.app _) ≫ μ F _ _ =
        (((s.inv.app _ ⊗ₘ t.inv.app _) ≫ μ F _ _) ⊗ₘ ((s.inv.app _ ⊗ₘ t.inv.app _) ≫ μ F _ _)) ≫
          μ F _ _ ≫ F.map (tensorμ _ _ _ _ ≫ (μ G _ _ ⊗ₘ μ H _ _))
      have h₁ : μ G' p.1 q.1 ≫ s.inv.app _ =
          (s.inv.app _ ⊗ₘ s.inv.app _) ≫ μ F _ _ ≫ F.map (μ G _ _) :=
        NatTrans.IsMonoidal.tensor (τ := s.inv) _ _
      have h₂ : μ H' p.2 q.2 ≫ t.inv.app _ =
          (t.inv.app _ ⊗ₘ t.inv.app _) ≫ μ F _ _ ≫ F.map (μ H _ _) :=
        NatTrans.IsMonoidal.tensor (τ := t.inv) _ _
      rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h₁, h₂, ← tensorHom_comp_tensorHom,
        Category.assoc, ← tensorμ_natural_assoc, ← tensorHom_comp_tensorHom, Category.assoc,
        μ_natural, ← tensorHom_comp_tensorHom, Category.assoc, F.map_comp]
      exact congrArg (_ ≫ ·) (tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc F _ _ _ _ _)
  exact ⟨τ.symm, (inferInstance : NatTrans.IsMonoidal τ.inv), fun p => rfl⟩

/-- So it does if the factors cross by the inverse braidings. -/
theorem exists_foldedTensor_comparison (F : B ⥤ D) [F.Braided] {G : I ⥤ B} {H : J ⥤ B} {G' : I ⥤ D}
    {H' : J ⥤ D} [G.Monoidal] [H.Monoidal] [G'.Monoidal] [H'.Monoidal] (s : G ⋙ F ≅ G')
    (t : H ⋙ F ≅ H') [NatTrans.IsMonoidal s.hom] [NatTrans.IsMonoidal t.hom] :
    ∃ τ : (G.prod H ⋙ foldedTensor B) ⋙ F ≅ G'.prod H' ⋙ foldedTensor D,
      NatTrans.IsMonoidal τ.hom ∧
        ∀ p, τ.hom.app p = δ F _ _ ≫ (s.hom.app p.1 ⊗ₘ t.hom.app p.2) :=
  @exists_tensor_comparison B _ _ (reverseBraiding B) D _ _ (reverseBraiding D) I _ _ J _ _ F
    (BraidedDualizability.braidedOfReverse F) G H G' H' _ _ _ _ s t _ _

end Comparison

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

instance {n : ℕ} (f : Fin n → ι) (a : Fin n) : ∀ {i : ι} (h : f a = i),
    (factorFunctor @E f a h).Additive
  | _, rfl => inferInstanceAs ((E f).slot a).Additive

instance {n : ℕ} (f : Fin n → ι) (a : Fin n) : ∀ {i : ι} (h : f a = i),
    (factorFunctor @E f a h).Linear k
  | _, rfl => inferInstanceAs (((E f).slot a).Linear k)

/-- The images of different regions centralise each other. -/
theorem centralize_regionFunctor (R : Finset ι) {i j : ι} (hi : i ∈ R) (hj : j ∈ R) (h : i ≠ j)
    (X : C i) (Y : C j) :
    Centralize ((regionFunctor E R hi).obj X) ((regionFunctor E R hj).obj Y) := by
  have key {n : ℕ} (f : Fin n → ι) (a b : Fin n) {i j : ι} (hi : f a = i) (hj : f b = j)
      (h : i ≠ j) (X : C i) (Y : C j) :
      Centralize ((factorFunctor @E f a hi).obj X) ((factorFunctor @E f b hj).obj Y) := by
    subst hi hj
    exact (E f).braiding_slot a b (fun e => h (congrArg f e)) X Y
  exact key _ _ _ _ _ h X Y

variable {S R : Finset ι} (hR : S ⊆ R)

/-- The product of some regions maps to that of more regions. -/
theorem exists_inclusion :
    ∃ (F : (regionProduct E S).carrier ⥤ (regionProduct E R).carrier) (_ : F.Braided)
      (σ : ∀ i (h : i ∈ S), regionFunctor E S h ⋙ F ≅ regionFunctor E R (hR h)),
      (∀ i h, NatTrans.IsMonoidal (σ i h).hom) ∧ F.Additive ∧ F.Linear k := by
  have := (regionProduct E R).hasFiniteBiproducts
  have hS (a) : S.toList.get a ∈ S := S.mem_toList.1 (List.get_mem _ _)
  obtain ⟨F, h₁, h₂, h₃, σ, hσ⟩ := exists_extension_slots (regionProduct E S)
    (fun a => regionFunctor E R (hR (hS a))) fun a b h => centralize_regionFunctor E R _ _ fun e =>
      h (S.nodup_toList.injective_get e)
  have key (a) {i : ι} (ha : S.toList.get a = i) (h : i ∈ S) :
      ∃ s : factorFunctor @E S.toList.get a ha ⋙ F ≅ regionFunctor E R (hR h),
        NatTrans.IsMonoidal s.hom := by
    subst ha
    exact ⟨σ a, hσ a⟩
  classical
  exact ⟨F, h₁, fun i h => (key _ (List.idxOf_get _) h).choose,
    fun i h => (key _ (List.idxOf_get _) h).choose_spec, h₂, h₃⟩

/-- Functors from the product of some regions that agree on the regions are related by exactly one
monoidal isomorphism that respects this. -/
theorem existsUnique_iso_inclusion
    {F F' : (regionProduct E S).carrier ⥤ (regionProduct E R).carrier} [F.Braided] [F.Additive]
    [F.Linear k] [F'.Braided] [F'.Additive] [F'.Linear k]
    (σ : ∀ i (h : i ∈ S), regionFunctor E S h ⋙ F ≅ regionFunctor E R (hR h))
    (hσ : ∀ i h, NatTrans.IsMonoidal (σ i h).hom)
    (σ' : ∀ i (h : i ∈ S), regionFunctor E S h ⋙ F' ≅ regionFunctor E R (hR h))
    (hσ' : ∀ i h, NatTrans.IsMonoidal (σ' i h).hom) :
    ∃! κ : F ≅ F', NatTrans.IsMonoidal κ.hom ∧ ∀ i h X,
      κ.hom.app ((regionFunctor E S h).obj X) ≫ (σ' i h).hom.app X = (σ i h).hom.app X := by
  have hS (a) : S.toList.get a ∈ S := S.mem_toList.1 (List.get_mem _ _)
  have key (a b) (hb : S.toList.get b = S.toList.get a)
      (t : factorFunctor @E S.toList.get b hb ⋙ F ≅ factorFunctor @E S.toList.get b hb ⋙ F')
      (ht : NatTrans.IsMonoidal t.hom) :
      ∃ t' : (regionProduct E S).slot a ⋙ F ≅ (regionProduct E S).slot a ⋙ F',
        NatTrans.IsMonoidal t'.hom ∧ ∀ κ : F ⟶ F',
          (∀ X, κ.app (((regionProduct E S).slot a).obj X) = t'.hom.app X) ↔
          ∀ X, κ.app ((factorFunctor @E S.toList.get b hb).obj X) = t.hom.app X := by
    obtain rfl : b = a := S.nodup_toList.injective_get hb
    exact ⟨t, ht, fun κ => Iff.rfl⟩
  classical
  choose τ hτ hτ' using fun a => key a _ (List.idxOf_get _) (σ _ (hS a) ≪≫ (σ' _ (hS a)).symm) (by
    have := hσ _ (hS a)
    have := hσ' _ (hS a)
    exact inferInstanceAs (NatTrans.IsMonoidal ((σ _ (hS a)).hom ≫ (σ' _ (hS a)).inv)))
  obtain ⟨κ, hκ, hκ'⟩ := exists_iso_slots (regionProduct E S) τ hτ
  refine ⟨κ, ⟨hκ, fun i h X => ?_⟩, fun κ' ⟨h₁, h₂⟩ => Iso.ext ?_⟩
  · obtain ⟨a, rfl⟩ := List.get_of_mem (S.mem_toList.2 h)
    rw [(hτ' a κ.hom).1 (hκ' a) X]
    simp
  · refine eq_of_app_slot (regionProduct E S) fun a X => ((hτ' a κ'.hom).2 (fun X => ?_) X).trans
      (hκ' a X).symm
    rw [← cancel_mono ((σ' _ (hS a)).hom.app X), h₂]
    simp

/-- A functor between products of regions carries the algebras of the walls to those of the walls,
by exactly one isomorphism that respects the pairs of objects. -/
theorem exists_wallFunctor_monoidalIso
    (F : (regionProduct E S).carrier ⥤ (regionProduct E R).carrier) [F.Braided] [F.Additive]
    [F.Linear k] (σ : ∀ i (h : i ∈ S), regionFunctor E S h ⋙ F ≅ regionFunctor E R (hR h))
    (hσ : ∀ i h, NatTrans.IsMonoidal (σ i h).hom) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    ∃ ω : wallFunctor P E S hi hj ⋙ F ≅ wallFunctor P E R (hR hi) (hR hj),
      NatTrans.IsMonoidal ω.hom ∧ ∀ ψ, ψ = ω.hom ↔ ∀ X Y,
        F.map ((wallFunctorIso P E S hi hj).inv.app (X, Y)) ≫
            ψ.app ((P i j).pairing.obj (X, Y)) =
          δ F _ _ ≫ ((σ i hi).hom.app X ⊗ₘ (σ j hj).hom.app Y) ≫
            (wallFunctorIso P E R (hR hi) (hR hj)).inv.app (X, Y) := by
  have := hσ i hi
  have := hσ j hj
  have := isMonoidal_wallFunctorIso P E S hi hj
  obtain ⟨τ, hτ, hτ'⟩ := exists_foldedTensor_comparison F (σ i hi) (σ j hj)
  let e : (P i j).pairing ⋙ wallFunctor P E S hi hj ⋙ F ≅
      (regionFunctor E R (hR hi)).prod (regionFunctor E R (hR hj)) ⋙ foldedTensor _ :=
    (Functor.associator _ _ F).symm ≪≫
      (Functor.isoWhiskerRight (wallFunctorIso P E S hi hj) F :) ≪≫ τ
  have he : NatTrans.IsMonoidal e.hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ F).inv ≫
      Functor.whiskerRight (wallFunctorIso P E S hi hj).hom F ≫ τ.hom))
  have := isMonoidal_wallFunctorIso P E R (hR hi) (hR hj)
  obtain ⟨ω, hω, h₁, h₂⟩ := exists_unique_extension_iso (P i j).isDeligneProduct e
    (wallFunctorIso P E R (hR hi) (hR hj))
  refine ⟨ω, hω, fun ψ => Iff.trans ⟨fun hψ => hψ ▸ h₁, h₂ ψ⟩
    (Prod.forall.trans (forall₂_congr fun X Y => ?_))⟩
  have h : e.hom.app (X, Y) = (F.mapIso ((wallFunctorIso P E S hi hj).app (X, Y))).hom ≫
      δ F _ _ ≫ ((σ i hi).hom.app X ⊗ₘ (σ j hj).hom.app Y) :=
    (Category.id_comp _).trans (congrArg (_ ≫ ·) (hτ' (X, Y)))
  refine (Eq.congr_right h).trans ((iso_comp_eq_iff _
    ((wallFunctorIso P E R (hR hi) (hR hj)).app (X, Y)) _ _).trans (Eq.congr_right ?_))
  exact Category.assoc _ _ _

end FurtherNotions.RTDefect

end
