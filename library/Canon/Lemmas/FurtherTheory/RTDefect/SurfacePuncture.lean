/-
What the wall of an algebra of one category puts at a puncture.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.OrientedWalls

/-!
# Crossings of walls inside a region

A wall inside a region is labelled by an algebra `A` of the category of the region, as `A ⊠ 𝟙`.
Where it crosses the tangent vector it puts the object `A` and the multiplications from both sides.

## Main results

* `FurtherTheory.RTDefect.regularAct_iso`, `FurtherTheory.RTDefect.regularAct_map`: isomorphisms of
  algebras and braided functors respect the actions of an algebra on itself.
* `FurtherTheory.RTDefect.exists_iso_surface`: the object and the actions at a crossing.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj DefectTQFT.RTDefect

noncomputable section

universe v v' u u'

namespace FurtherTheory.RTDefect

section Functors

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

/-- An isomorphism of algebras respects their actions on themselves. -/
theorem regularAct_iso (θ : 𝟭 B ≅ 𝟭 B) (first : Bool) (sign : ℤˣ) {A A' : Mon B} (φ : A ≅ A') :
    regularAct θ first sign A ≫ φ.hom.hom =
      (φ.hom.hom ⊗ₘ φ.hom.hom) ≫ regularAct θ first sign A' := by
  have h : μ ≫ φ.hom.hom = (φ.hom.hom ⊗ₘ φ.hom.hom) ≫ μ := IsMonHom.mul_hom φ.hom.hom
  have ht : θ.inv.app A.X ≫ φ.hom.hom = φ.hom.hom ≫ θ.inv.app A'.X :=
    (θ.inv.naturality φ.hom.hom).symm
  unfold regularAct strandCrossing
  split
  · exact h
  · cases first
    · simp [h]
    · simp only [if_true, Category.assoc, h, ← BraidedCategory.braiding_inv_naturality_assoc]
      simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
      exact congrArg (fun f => (f ⊗ₘ φ.hom.hom) ≫ _) ht

/-- So does a braided functor that respects the twists. -/
theorem regularAct_map (F : B ⥤ D) [F.Braided] {θ : 𝟭 B ≅ 𝟭 B} {τ : 𝟭 D ≅ 𝟭 D}
    (h : ∀ X, τ.hom.app (F.obj X) = F.map (θ.hom.app X)) (first : Bool) (sign : ℤˣ) (A : Mon B) :
    regularAct τ first sign (F.mapMon.obj A) =
      Functor.LaxMonoidal.μ F A.X A.X ≫ F.map (regularAct θ first sign A) := by
  have ht : τ.inv.app (F.obj A.X) = F.map (θ.inv.app A.X) := by
    rw [← cancel_epi (τ.hom.app (F.obj A.X)), Iso.hom_inv_id_app, h, ← F.map_comp,
      Iso.hom_inv_id_app]
    exact (F.map_id _).symm
  unfold regularAct strandCrossing
  split
  · rfl
  · cases first
    · exact (Category.id_comp _).symm.trans (by simp; rfl)
    · have hb : Functor.LaxMonoidal.μ F A.X A.X ≫ F.map (β_ A.X A.X).inv =
          (β_ (F.obj A.X) (F.obj A.X)).inv ≫ Functor.LaxMonoidal.μ F A.X A.X := by
        rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← F.map_comp, Iso.hom_inv_id,
          F.map_id, Category.comp_id]
      simp only [if_true, F.map_comp]
      dsimp only [Functor.id_obj]
      rw [← Functor.LaxMonoidal.μ_natural_left_assoc, reassoc_of% hb]
      exact congrArg (· ▷ F.obj A.X ≫ (β_ _ _).inv ≫ Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ) ht

end Functors

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- At a point of the wall of an algebra of one category there is this algebra, with the
multiplication from the left at the positive end of the wall and from the right at the negative
one. -/
theorem exists_iso_surface {R : Finset ι} {r : ι} (hr : r ∈ R) (h : IsRibbon (θ r))
    (A : C r) [FrobeniusObj A] (hA : letI := twistPivotal (θ r) h.1; IsDeltaSeparableSymmetric A) :
    let F := regionFunctor E R hr
    let w : WallAmong P R := ⟨⟨r, r, surfaceLeft P h h A hA⟩, hr, hr⟩
    ∃ φ : (w.mon E).X ≅ F.obj A, ∀ s : ℤˣ, ∃ f g : (w.mon E).X ⊗ (w.mon E).X ⟶ (w.mon E).X,
      StrandLabel.actions (.inr (w, s)) = (if s = 1 then [⟨w, -1, g⟩, ⟨w, 1, f⟩]
        else [⟨w, 1, f⟩, ⟨w, -1, g⟩]) ∧
      f ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ Functor.LaxMonoidal.μ F A A ≫ F.map μ ∧
      g ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ Functor.LaxMonoidal.μ F A A ≫
        F.map (if s = 1 then (θ r).inv.app A ▷ A ≫ (β_ A A).inv ≫ μ else (β_ A A).hom ≫ μ) := by
  intro F w
  let φ : w.mon E ≅ F.mapMon.obj ⟨A⟩ :=
    pairOneIso F F (P r r) _ (wallFunctorIso P E _ hr hr)
      (isMonoidal_wallFunctorIso P E _ hr hr) ⟨A⟩
  have key (first sign) := (regularAct_iso (regionProduct E R).twist first sign φ).trans
    (congrArg (_ ≫ ·) (regularAct_map F (θ := θ r) (τ := (regionProduct E R).twist)
      (twist_factorFunctor E _ _ _) first sign ⟨A⟩))
  have right (b : Bool) : regularAct (θ r) (!b) (-1) ⟨A⟩ =
      if b then (β_ A A).hom ≫ μ else (θ r).inv.app A ▷ A ≫ (β_ A A).inv ≫ μ := by
    cases b
    · exact if_neg (by decide)
    · exact (if_neg (by decide)).trans ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
        (Category.id_comp _))
  refine ⟨(Mon.forget _).mapIso φ, fun s => ?_⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨_, _, rfl, key false 1,
      (key true (-1)).trans (congrArg (fun z => _ ≫ _ ≫ F.map z) (right false))⟩
  · exact ⟨_, _, rfl, key true 1,
      (key false (-1)).trans (congrArg (fun z => _ ≫ _ ≫ F.map z) (right true))⟩

end FurtherTheory.RTDefect

end
