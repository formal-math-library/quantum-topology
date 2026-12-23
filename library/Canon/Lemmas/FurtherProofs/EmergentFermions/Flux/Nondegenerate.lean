/-
Transparent endomorphisms of the unit of the centre of a connected fusion 2-category.
-/
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.DoubleBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.HalfBraidingOfPassing
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.MonoidalPoints
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.TransparentCommuting
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.ConnectedCentre

/-!
# Transparent endomorphisms of the unit of the centre

Let every nonzero object of a fusion 2-category receive a nonzero 1-morphism from the unit. Its
Drinfeld centre contains objects whose points are the centre of the category of endomorphisms of the
unit. An endomorphism of the unit of the Drinfeld centre that is transparent at these objects is
transparent in the centre of that category, so it is a sum of copies of the identity.

* `FurtherProofs.EmergentFermions.exists_unit_sum_of_isTransparentAt`: the sum.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion TensorCat FarTopology.Fusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {k : Type w₀} [Field k]
  [IsAlgClosed k] [CharZero k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- **An endomorphism of the unit of the centre of a connected fusion 2-category that is transparent
at all objects** is a sum of copies of the identity. -/
theorem exists_unit_sum_of_isTransparentAt (hC : IsFusionTwoCategory k MC)
    (hconn : ∀ d : M, ¬ IsZero (𝟙 d) → ∃ f : MC.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (L : CentreLaws MC) {f : L.unitObj ⟶ L.unitObj}
    (hf : ∀ b : HalfBraided MC, IsTransparentAt L.braided f b) :
    ∃ (n : ℕ) (ι : Fin n → (𝟙 L.unitObj ⟶ f)) (π : Fin n → (f ⟶ 𝟙 L.unitObj)),
      ∑ i, (π i).1 ≫ (ι i).1 = 𝟙 (TwoHalfBraiding.Hom.hom f) := by
  have := hC.isLinear.toLocallyLinear
  have hM := hC.isFiniteSemisimpleTwoCategory
  have := isFusion_endUnit hC
  let I := MC.tensorUnit.unit
  have hr (x : M) : Nonempty (PointRetraction I x) :=
    let ⟨r, _⟩ := Reduction.exists_pointRetraction_of_connected hM _ hconn x
    ⟨r⟩
  have hid (a b : M) : IsIdempotentComplete (a ⟶ b) :=
    have := (hM.isFiniteSemisimple a b).1
    inferInstance
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := EndMonoidal I)
  have := IsMultitensor.monoidalLinear (k := k) (C := EndMonoidal I)
  have := DrinfeldCenter.isFusion_of_isFusion_of_charZero (C := EndMonoidal I) k
  let _ := IsMultitensor.rigidCategory k (EndMonoidal I)
  have hZ : HasTrivialMugerCenter (DrinfeldCenter (EndMonoidal I)) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  let F : EndMonoidal I ⥤ DrinfeldCenter (EndMonoidal I) := Center.ofBraided (EndMonoidal I)
  let _ : F.Monoidal := inferInstanceAs (Center.ofBraided (EndMonoidal I)).Monoidal
  have : F.Additive := ⟨rfl⟩
  have : F.Linear k := ⟨fun _ _ => rfl⟩
  obtain ⟨a, Φ, _, m, hl, hm, ha⟩ := exists_points_equivalence hC F
  obtain ⟨σ, hσ⟩ := exists_pointPassing (θ := θ) F (fun p q => Center.Hom.ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)) Φ m hl hm ha
  obtain ⟨h, hh⟩ := exists_twoHalfBraiding_of_pointPassing (fun x => (hr x).some) hid σ
  obtain ⟨τ, hτ⟩ := hh L.unitObj.braiding (TwoHalfBraiding.Hom.hom f)
    (commutesWith_of_isTransparentAt L (hf L.unitObj) (hf ⟨a, h⟩))
  obtain ⟨n, c, ⟨hc⟩, ⟨e⟩⟩ := hZ (F.obj (TwoHalfBraiding.Hom.hom f)) fun z _ => hσ _ τ hτ z
  refine ⟨n, fun i => ⟨(c.ι i ≫ e.inv).f, cellCompatible_of_retraction (fun x => (hr x).some) _⟩,
    fun i => ⟨(e.hom ≫ c.π i).f, cellCompatible_of_retraction (fun x => (hr x).some) _⟩, ?_⟩
  have h₁ : ∑ i, (e.hom ≫ c.π i) ≫ c.ι i ≫ e.inv = 𝟙 _ := by
    simp_rw [Category.assoc, ← Category.assoc (c.π _)]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hc, Category.id_comp,
      e.hom_inv_id]
  have h₂ := congrArg (DrinfeldCenter.forget (EndMonoidal I)).map h₁
  rw [Functor.map_sum] at h₂
  exact h₂

end FurtherProofs.EmergentFermions

end
