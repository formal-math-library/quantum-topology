/-
The multimodules of lines among more regions.
-/
import Canon.FurtherNotions.RTDefect.LineMultimodule

/-!
# Lines among more regions

The multimodule of a line is carried to the product of more regions.  Any braided functor that
respects the regions gives the same, and without new regions nothing changes.

## Main results

* `FurtherNotions.RTDefect.exists_iso_lineMultimodule`: the comparison with any other functor.
* `FurtherNotions.RTDefect.exists_iso_lineMultimodule_self`: no new regions.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

section Actions

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {D : Type w} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

omit [BraidedCategory B] [BraidedCategory D] in
/-- A monoidal transformation respects the comparisons of products. -/
theorem app_tensor_comp_δ {F F' : B ⥤ D} [F.Monoidal] [F'.Monoidal] (κ : F ⟶ F')
    [NatTrans.IsMonoidal κ] (X Y : B) :
    κ.app (X ⊗ Y) ≫ δ F' X Y = δ F X Y ≫ (κ.app X ⊗ₘ κ.app Y) := by
  rw [← cancel_epi (μ F X Y), reassoc_of% NatTrans.IsMonoidal.tensor (τ := κ) X Y]
  simp

/-- Isomorphic monoidal functors carry an action to isomorphic actions. -/
theorem imageAct_comp_app {F F' : B ⥤ D} [F.Braided] [F'.Braided] (κ : F ⟶ F')
    [NatTrans.IsMonoidal κ] {X M : B} (a : X ⊗ M ⟶ M) {Y : D} (w : F.obj X ≅ Y) (w' : F'.obj X ≅ Y)
    (h : κ.app X ≫ w'.hom = w.hom) :
    (w.inv ▷ F.obj M ≫ imageAct F a) ≫ κ.app M =
      Y ◁ κ.app M ≫ w'.inv ▷ F'.obj M ≫ imageAct F' a := by
  have h' : w.inv ≫ κ.app X = w'.inv := by
    rw [Iso.inv_comp_eq, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₁ := NatTrans.IsMonoidal.tensor (τ := κ) X M
  simp only [imageAct, Category.assoc, κ.naturality]
  rw [reassoc_of% h₁, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h', Category.id_comp,
    tensorHom_def', Category.assoc]

/-- A faithful monoidal functor does not change whether a morphism respects actions. -/
theorem imageAct_comp_map_iff (F : B ⥤ D) [F.Braided] [F.Faithful] {X M N : B} {Y : D}
    (w : Y ⟶ F.obj X) [IsIso w] (a : X ⊗ M ⟶ M) (b : X ⊗ N ⟶ N) (f : M ⟶ N) :
    Y ◁ F.map f ≫ w ▷ F.obj N ≫ imageAct F b = (w ▷ F.obj M ≫ imageAct F a) ≫ F.map f ↔
      X ◁ f ≫ b = a ≫ f := by
  rw [whisker_exchange_assoc, imageAct, imageAct, μ_natural_right_assoc]
  simp only [Category.assoc, ← F.map_comp, cancel_epi, F.map_injective.eq_iff]

end Actions

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

section Inclusion

variable {S R : Finset ι} (hR : S ⊆ R)

section Walls

variable {i j : ι} (hi : i ∈ S) (hj : j ∈ S)

variable (P E) in
/-- The comparison of the algebras of the walls is determined by what it does on the products
`X ⊠ Y`. -/
theorem eq_wallInclusionIso_iff (ψ : wallFunctor P E S hi hj ⋙ regionInclusion E hR ⟶
      wallFunctor P E R (hR hi) (hR hj)) :
    ψ = (wallInclusionIso P E hR hi hj).hom ↔ ∀ X Y,
      (regionInclusion E hR).map ((wallFunctorIso P E S hi hj).inv.app (X, Y)) ≫
          ψ.app ((P i j).pairing.obj (X, Y)) =
        δ (regionInclusion E hR) _ _ ≫ ((regionInclusionIso E hR i hi).hom.app X ⊗ₘ
          (regionInclusionIso E hR j hj).hom.app Y) ≫
            (wallFunctorIso P E R (hR hi) (hR hj)).inv.app (X, Y) :=
  (exists_wallInclusionIso P E hR hi hj).choose_spec.2 ψ

end Walls

/-- The functors between products of regions that respect the regions carry the algebras of the
walls to the same algebras. -/
theorem exists_iso_regionInclusion
    (F : (regionProduct E S).carrier ⥤ (regionProduct E R).carrier) [F.Braided] [F.Additive]
    [F.Linear k] (σ : ∀ i (h : i ∈ S), regionFunctor E S h ⋙ F ≅ regionFunctor E R (hR h))
    (hσ : ∀ i h, NatTrans.IsMonoidal (σ i h).hom) :
    ∃ κ : regionInclusion E hR ≅ F, NatTrans.IsMonoidal κ.hom ∧
      ∀ {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
        (ω : wallFunctor P E S hi hj ⋙ F ≅ wallFunctor P E R (hR hi) (hR hj)),
        (∀ X Y, F.map ((wallFunctorIso P E S hi hj).inv.app (X, Y)) ≫
            ω.hom.app ((P i j).pairing.obj (X, Y)) =
          δ F _ _ ≫ ((σ i hi).hom.app X ⊗ₘ (σ j hj).hom.app Y) ≫
            (wallFunctorIso P E R (hR hi) (hR hj)).inv.app (X, Y)) →
          ∀ A, κ.hom.app _ ≫ ω.hom.app A = (wallInclusionIso P E hR hi hj).hom.app A := by
  obtain ⟨κ, ⟨hκ, hκ'⟩, -⟩ := existsUnique_iso_inclusion E hR
    (regionInclusionIso E hR) (isMonoidal_regionInclusionIso E hR) σ hσ
  refine ⟨κ, hκ, fun {i j} hi hj ω hω A => ?_⟩
  refine congrArg (fun t => NatTrans.app t A) ((eq_wallInclusionIso_iff P E hR hi hj
    (Functor.whiskerLeft (wallFunctor P E S hi hj) κ.hom ≫ ω.hom)).2 fun X Y => ?_)
  have h₁ := κ.hom.naturality ((wallFunctorIso P E S hi hj).inv.app (X, Y))
  have h₂ := app_tensor_comp_δ κ.hom ((regionFunctor E S hi).obj X) ((regionFunctor E S hj).obj Y)
  refine ((reassoc_of% h₁) (ω.hom.app _)).trans ((congrArg (_ ≫ ·) (hω X Y)).trans ?_)
  refine ((reassoc_of% h₂) _).trans (congrArg (_ ≫ ·) ?_)
  rw [tensorHom_comp_tensorHom_assoc, hκ', hκ']

/-- Without new regions the inclusion is the identity. -/
theorem nonempty_regionInclusion_iso (S : Finset ι) :
    Nonempty (regionInclusion E (subset_refl S) ≅ 𝟭 _) :=
  (existsUnique_iso_inclusion E (subset_refl S) (F' := 𝟭 _) _ (isMonoidal_regionInclusionIso E _)
    (fun _ _ => Functor.rightUnitor _) fun _ _ => inferInstance).exists.nonempty

instance (S : Finset ι) : (regionInclusion E (subset_refl S)).Faithful :=
  .of_iso (nonempty_regionInclusion_iso S).some.symm

instance (S : Finset ι) : (regionInclusion E (subset_refl S)).Full :=
  .of_iso (nonempty_regionInclusion_iso S).some.symm

end Inclusion

variable (x : LineLabel P E) {R : Finset ι} (hR : loopRegions x.region ⊆ R)

/-- Any braided functor that respects the regions carries the multimodule of a line to the one among
more regions. -/
theorem exists_iso_lineMultimodule
    (F : (regionProduct E (loopRegions x.region)).carrier ⥤ (regionProduct E R).carrier) [F.Braided]
    [F.Additive] [F.Linear k]
    (σ : ∀ i (h : i ∈ loopRegions x.region), regionFunctor E _ h ⋙ F ≅ regionFunctor E R (hR h))
    (hσ : ∀ i h, NatTrans.IsMonoidal (σ i h).hom) :
    ∃ e : (lineMultimodule x hR).1.1 ≅ F.obj x.obj, ∀ (i : Fin x.size)
      (ω : wallFunctor P E _ (x.wall i).2.1 (x.wall i).2.2 ⋙ F ≅ wallFunctor P E R _ _),
      (∀ X Y, F.map ((wallFunctorIso P E _ (x.wall i).2.1 (x.wall i).2.2).inv.app (X, Y)) ≫
          ω.hom.app ((P _ _).pairing.obj (X, Y)) =
        δ F _ _ ≫ ((σ _ (x.wall i).2.1).hom.app X ⊗ₘ (σ _ (x.wall i).2.2).hom.app Y) ≫
          (wallFunctorIso P E R (hR (x.wall i).2.1) (hR (x.wall i).2.2)).inv.app (X, Y)) →
        (lineMultimodule x hR).1.2 i ≫ e.hom =
          _ ◁ e.hom ≫ ω.inv.app _ ▷ _ ≫ imageAct F (x.act i) := by
  obtain ⟨κ, hκ, h⟩ := exists_iso_regionInclusion (P := P) hR F σ hσ
  exact ⟨κ.app _, fun i ω hω => imageAct_comp_app κ.hom (x.act i)
    ((wallInclusionIso P E hR (x.wall i).2.1 (x.wall i).2.2).app _) (ω.app _) (h _ _ ω hω _)⟩

/-- Without new regions the multimodule of a line stays as it is. -/
theorem exists_iso_lineMultimodule_self :
    ∃ e : (lineMultimodule x subset_rfl).1.1 ≅ x.obj,
      ∀ i, (lineMultimodule x subset_rfl).1.2 i ≫ e.hom = _ ◁ e.hom ≫ x.act i := by
  obtain ⟨e, he⟩ := exists_iso_lineMultimodule x subset_rfl (𝟭 _)
    (fun i h => Functor.rightUnitor _) fun i h => inferInstance
  refine ⟨e, fun i => (he i (Functor.rightUnitor _) fun X Y => ?_).trans (congrArg (_ ≫ ·) ?_)⟩
  · exact (Category.comp_id _).trans ((Category.id_comp _).trans
      ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _))).symm
  · exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans
      ((Category.id_comp _).trans (Category.id_comp _))

end FurtherNotions.RTDefect

end
