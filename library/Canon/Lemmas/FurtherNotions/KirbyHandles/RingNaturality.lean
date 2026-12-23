/-
Dotted unknots pass every Kirby tangle.
-/
import Canon.Lemmas.Kirby.Handlebody.HandleIntegrals
import Canon.Lemmas.FurtherNotions.KirbyHandles.RingedBundle

/-!
# Dotted unknots are natural

A dotted unknot around all strands below a Kirby tangle may be moved up to the strands above it.
For crossings, maxima and minima this is a move of diagrams.  Two dotted unknots change places
since each of them slides over the other.

## Main results

* `FurtherNotions.KirbyHandles.isRingNatural`: every Kirby tangle passes dotted unknots around it and
  further strands.
* `FurtherNotions.KirbyHandles.ringAt_naturality`: dotted unknots are natural.
* `FurtherNotions.KirbyHandles.ringAt_tensor_comp_ringAt`: a dotted unknot slides off strands which fill
  another one above it.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyHandles

open Kirby Kirby.KirbyTangleCat Kirby.HandlebodyCat

attribute [local instance] strandPairing

/-- The cointegral absorbs every factor before it. -/
theorem proj_comp_cointegral_mul : proj ≫ (λ_ pair).inv ≫ cointegralTangle ▷ pair ≫ mulT =
    proj ≫ counitTangle ≫ cointegralTangle := by
  obtain ⟨_, _, e, -⟩ := (represents_leftUnitor pairs_one).2.comp
    ((represents_cointegralHandle.whiskerRight pairs_one).comp represents_mulHandle)
  obtain ⟨_, _, e', -⟩ := represents_counitHandle.comp represents_cointegralHandle
  rw [cointegralHandle_mul, e', show idClass one.genus = proj from idClass_one] at e
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using e.symm

/-- A dotted unknot around the bundle erases an action before it. -/
theorem action_comp_ringAt (A : KirbyTangleCat) :
    action A ≫ ringAt A = counitTangle ▷ A ≫ (λ_ A).hom ≫ ringAt A := by
  have h := congrArg (fun t => t ▷ A ≫ action A) proj_comp_cointegral_mul
  simp only [comp_whiskerRight, Category.assoc, mulT_action, cointegralTangle_action] at h
  have e : (λ_ pair).inv ▷ A ≫ cointegralTangle ▷ pair ▷ A ≫ (α_ pair pair A).hom ≫
      pair ◁ action A ≫ action A = action A ≫ ringAt A := by
    have e' : ringAt A = (λ_ A).inv ≫ cointegralTangle ▷ A ≫ action A := by
      rw [cointegralTangle_action, Iso.inv_hom_id_assoc]
    rw [e', associator_naturality_left_assoc, ← whisker_exchange_assoc]
    monoidal
  rw [e, ← Category.assoc (proj ▷ A) (action A), proj_action, ← comp_whiskerRight_assoc,
    proj_comp_counitTangle] at h
  exact h

/-- A bundle which fills a dotted unknot above a marked strand leaves the route of the strand. -/
theorem family_comp_ringAt {L M : KirbyTangleCat} {Φ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ M ⊗ A}
    (hΦ : IsArcFamily Φ) (A : KirbyTangleCat) :
    Φ A ≫ M ◁ ringAt A =
      ((ρ_ L).inv ≫ Φ (𝟙_ KirbyTangleCat) ≫ (ρ_ M).hom) ▷ A ≫ M ◁ ringAt A := by
  have hA : ∀ B : KirbyTangleCat, LoopTurn.bendAt (Φ strand) ▷ B ≫ (α_ M pair B).hom ≫
      M ◁ action B = Φ B := fun ⟨n⟩ => hΦ.familyLoop_eq n
  rw [← hA A, ← hA (𝟙_ KirbyTangleCat), action_unit]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, action_comp_ringAt]
  monoidal

/-- A dotted unknot around a bundle and further strands slides off the bundle over a dotted unknot
above it which the bundle fills. -/
theorem ringAt_tensor_comp_ringAt (P A : KirbyTangleCat) :
    ringAt (P ⊗ A) ≫ P ◁ ringAt A = (ringAt P ⊗ₘ ringAt A) := by
  have h := family_comp_ringAt (isArcFamily_ring (𝟙_ KirbyTangleCat) P) A
  rw [ringAt_conj (ρ_ P) _ (rightUnitor_eq P)] at h
  calc _ = (λ_ P).inv ▷ A ≫ (((α_ (𝟙_ KirbyTangleCat) P A).hom ≫
        𝟙_ KirbyTangleCat ◁ ringAt (P ⊗ A) ≫ (α_ (𝟙_ KirbyTangleCat) P A).inv) ≫
          (𝟙_ KirbyTangleCat ⊗ P) ◁ ringAt A) ≫ (λ_ P).hom ▷ A := by monoidal
    _ = _ := by
        rw [h, tensorHom_def]
        monoidal

/-- Two dotted unknots change places. -/
theorem isRingNatural_ringAt (A : KirbyTangleCat) : IsRingNatural (ringAt A) := by
  intro L M
  obtain ⟨e, he, h⟩ : ∃ e : (L ⊗ A) ⊗ M ≅ (L ⊗ M) ⊗ A, IsRingNatural e.hom ∧
      (L ◁ ringAt A) ▷ M ≫ e.hom = e.hom ≫ (L ⊗ M) ◁ ringAt A := by
    refine ⟨α_ L A M ≪≫ whiskerLeftIso L (β_ A M) ≪≫ (α_ L M A).symm,
      (isRingNatural_associator _ _ _).comp (((isRingNatural_braiding A M).whiskerLeft L).comp
        (isRingNatural_associator_inv _ _ _)), ?_⟩
    calc _ = (α_ L A M).hom ≫ L ◁ (ringAt A ▷ M ≫ (β_ A M).hom) ≫ (α_ L M A).inv := by
          simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
          monoidal
      _ = _ := by
          rw [BraidedCategory.braiding_naturality_left]
          simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
          monoidal
  rw [← cancel_mono e.hom, Category.assoc, h, reassoc_of% he.ringAt_comm,
    ringAt_tensor_comp_ringAt, Category.assoc, he.ringAt_comm, reassoc_of% h, ringAt_comp_ringAt]

/-- The Kirby tangle of every diagram passes dotted unknots around it and further strands. -/
theorem isRingNatural_homMk {a b : ℕ} (f : KirbyDiagram a b) : IsRingNatural (homMk f) := by
  induction f with
  | id a => exact isRingNatural_id _
  | comp f g hf hg => exact hf.comp hg
  | @tensor a b c d f g hf hg =>
    change IsRingNatural (homMk f ⊗ₘ homMk g)
    rw [tensorHom_def]
    exact (hf.whiskerRight _).comp (hg.whiskerLeft _)
  | crossing a b => exact isRingNatural_braiding ⟨a⟩ ⟨b⟩
  | crossingInv a b => exact (isRingNatural_braiding ⟨a⟩ ⟨b⟩).inv (β_ (KirbyTangleCat.mk a) ⟨b⟩)
  | cup => exact isRingNatural_cupOne
  | cap => exact isRingNatural_capOne
  | ring n => exact isRingNatural_ringAt ⟨n⟩

/-- Every Kirby tangle passes dotted unknots around it and further strands. -/
theorem isRingNatural {A B : KirbyTangleCat} (f : A ⟶ B) : IsRingNatural f := by
  obtain ⟨f, rfl⟩ := homMk_surjective f
  exact isRingNatural_homMk f

/-- A dotted unknot around all strands passes every Kirby tangle. -/
theorem ringAt_naturality {A B : KirbyTangleCat} (f : A ⟶ B) : ringAt A ≫ f = f ≫ ringAt B :=
  (isRingNatural f).ringAt_comm

end FurtherNotions.KirbyHandles
