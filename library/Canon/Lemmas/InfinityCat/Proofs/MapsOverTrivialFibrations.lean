import Canon.Lemmas.InfinityCat.Proofs.InitialRestriction

/-!
# Maps over a base to a trivial fibration

Let `e : D ⟶ C` be a trivial fibration, and let `C ⟶ N` be a base change of `q : V ⟶ M`.  Then the
maps over `N` from `X` to `D` form a trivial fibration over the maps over `M` from `X` to `V`.

## Main results

* `InfinityCat.exists_trivialFibrations_mapsOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (uncurry uncurry_injective uncurry_natural_left uncurry_natural_right)

noncomputable section

namespace InfinityCat

variable {X D C V M N : SSet.{u}} {e : D ⟶ C} {t : C ⟶ V} {p : C ⟶ N} {q : V ⟶ M} {β : N ⟶ M}

/-- **Maps to a trivial fibration over a base change** form a trivial fibration over the maps to the
original map. -/
theorem exists_trivialFibrations_mapsOver (sq : IsPullback t p q β) (he : trivialFibrations e)
    (x : X ⟶ N) (S : Set (X ⟶ V)) :
    ∃ ω : (mapsOver x (e ≫ p) {a | a ≫ e ≫ t ∈ S} : SSet.{u}) ⟶ (mapsOver (x ≫ β) q S : SSet.{u}),
      ω ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom X).map (e ≫ t) ∧ trivialFibrations ω := by
  have h₀ {K : SSet.{u}} (a : K ⟶ (mapsOver x (e ≫ p) {a | a ≫ e ≫ t ∈ S} : SSet.{u})) :
      (uncurry (a ≫ Subcomplex.ι _) ≫ e ≫ t) ≫ q = fst X K ≫ x ≫ β := by
    rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc e, ← Category.assoc,
      uncurry_mapsOver_comp, Category.assoc]
  obtain ⟨ω, hω⟩ := exists_hom_sectionsWith (P := (· ∈ S)) _ (h₀ (𝟙 _)) fun v => by
    rw [← Category.assoc]
    exact lift_const_comp_uncurry_mem (𝟙 _) v
  have hω' : ω ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom X).map (e ≫ t) :=
    uncurry_injective (by rw [hω, Category.id_comp, uncurry_natural_right])
  refine ⟨ω, hω', fun K L i hi => ⟨fun {a b} w => ?_⟩⟩
  have : Mono i := hi
  let g := sq.lift _ (fst X L ≫ x) ((uncurry_mapsOver_comp b).trans (Category.assoc _ _ _).symm)
  have h : CommSq (uncurry (a ≫ Subcomplex.ι _)) (X ◁ i) e g := by
    refine ⟨sq.hom_ext ?_ ?_⟩
    · rw [Category.assoc, Category.assoc, sq.lift_fst, ← uncurry_natural_left,
        ← uncurry_natural_right, Category.assoc, ← hω', reassoc_of% w.w]
    · rw [Category.assoc, Category.assoc, sq.lift_snd, uncurry_mapsOver_comp, whiskerLeft_fst_assoc]
  have : Mono (X ◁ i) := mono_whiskerLeft _ _
  have := he (X ◁ i) (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨l, hl⟩ := exists_hom_sectionsWith (P := (· ∈ {a | a ≫ e ≫ t ∈ S})) h.lift
    (by rw [h.fac_right_assoc, sq.lift_snd]) fun v => by
      change (_ ≫ _) ≫ e ≫ t ∈ S
      rw [Category.assoc, h.fac_right_assoc, sq.lift_fst]
      exact lift_const_comp_uncurry_mem b v
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩ <;> refine (cancel_mono (Subcomplex.ι _)).1 (uncurry_injective ?_)
  · rw [Category.assoc, uncurry_natural_left, hl, h.fac_left]
  · rw [Category.assoc, hω', ← Category.assoc, uncurry_natural_right, hl, h.fac_right_assoc,
      sq.lift_fst]

end InfinityCat

end
