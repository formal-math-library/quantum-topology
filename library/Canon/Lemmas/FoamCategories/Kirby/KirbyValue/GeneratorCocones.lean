/-
The value at halves of the Kirby colour through the generators a cabling functor prescribes.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.CupCocones
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Periodicity
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.RaiseFactor

/-!
# Comparison of values at halves of the Kirby colour

Cable cocones are given by conditions on cups and on dots alone, and the value at halves is
determined by them: two functors whose cables are isomorphic compatibly with these conditions
have isomorphic values.  The value at a tuple of halves also depends only on the parities.

## Main results

* `FoamCat.KirbyColour.isCableCocone_iff_generators`: cocones by cups and dots.
* `FoamCat.KirbyColour.nonempty_partsValue_iso_of_cocones`: comparison of two values.
* `FoamCat.KirbyColour.nonempty_partsValue_iso_mod_two`: parity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [Field k] [CharZero k] {Φ : MultilinearFunctor k n}

/-- **Cable cocones by generators**: they kill cups and absorb a cup followed by a dot. -/
theorem isCableCocone_iff_generators {p : ℤ × ℤ} {m : Fin n → ℕ} {Z : ModuleCat.{0} k}
    {g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z} :
    IsCableCocone Φ p m g ↔
      (∀ r m₀ l j hj h, Φ.toFunctor.map (cupInto k m r m₀ l j hj h) p ≫ g r = 0) ∧
      ∀ (r : Fin n → ℕ) l, Φ.toFunctor.map (cupAt (k := k)
            (fun i => -((m i + 2 * r i : ℕ) : ℤ)) (fun i => m i + 2 * r i) l
            (m l + 2 * r l) le_rfl) p ≫
          Φ.toFunctor.map (dotAt (k := k) _ (addPair (fun i => m i + 2 * r i) l)
              ⟨l, ⟨m l + 2 * r l + 1, by simp [addPair]⟩⟩) p ≫
            Φ.toFunctor.map (eqToHom (powers_addPair_eq m r l)) p ≫
              g (Function.update r l (r l + 1)) = g r := by
  have key : ∀ (r : Fin n → ℕ) l, Φ.toFunctor.map (raiseAt m r _ l rfl) p ≫
      g (Function.update r l (r l + 1)) =
      Φ.toFunctor.map (cupAt (k := k)
            (fun i => -((m i + 2 * r i : ℕ) : ℤ)) (fun i => m i + 2 * r i) l
            (m l + 2 * r l) le_rfl) p ≫
          Φ.toFunctor.map (dotAt (k := k) _ (addPair (fun i => m i + 2 * r i) l)
              ⟨l, ⟨m l + 2 * r l + 1, by simp [addPair]⟩⟩) p ≫
            Φ.toFunctor.map (eqToHom (powers_addPair_eq m r l)) p ≫
              g (Function.update r l (r l + 1)) := fun r l => by
    rw [raiseAt_eq_cupAt_dotAt]
    exact (congrArg (CategoryStruct.comp · _) ((congrFun (Φ.toFunctor.map_comp _ _) p).trans
      (congrArg (CategoryStruct.comp _) (congrFun (Φ.toFunctor.map_comp _ _) p)))).trans
      ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _) (Category.assoc _ _ _)))
  refine ⟨fun hg => ⟨fun r m₀ l j hj h => hg.cupAt_comp r m₀ l j hj h,
    fun r l => (key r l).symm.trans (hg.raise r _ l rfl)⟩, fun h => ?_⟩
  refine isCableCocone_of_cupAt_comp h.1 fun r r' l hr => ?_
  subst hr
  exact (key r l).trans (h.2 r l)

variable {n' : ℕ} {Φ' : MultilinearFunctor k n'}
  {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
  {Ψ' : (Fin n' → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

/-- Two objects that receive the same maps from one family, universally, are isomorphic. -/
theorem nonempty_iso_of_universal {ι : Type} {C : Type*} [Category C] {A : ι → C} {V V' : C}
    (P : ∀ Z, (∀ i, A i ⟶ Z) → Prop) (c : ∀ i, A i ⟶ V) (c' : ∀ i, A i ⟶ V')
    (hc : P V c) (hc' : P V' c') (hu : ∀ Z g, P Z g → ∃! f : V ⟶ Z, ∀ i, c i ≫ f = g i)
    (hu' : ∀ Z g, P Z g → ∃! f : V' ⟶ Z, ∀ i, c' i ≫ f = g i) : Nonempty (V ≅ V') := by
  obtain ⟨f, hf, -⟩ := hu _ _ hc'
  obtain ⟨f', hf', -⟩ := hu' _ _ hc
  exact ⟨⟨f, f', (hu _ _ hc).unique (fun i => by rw [reassoc_of% (hf i), hf' i])
      (fun i => Category.comp_id _),
    (hu' _ _ hc').unique (fun i => by rw [reassoc_of% (hf' i), hf i])
      (fun i => Category.comp_id _)⟩⟩

/-- **Comparison**: cables isomorphic by isomorphisms that carry cocones to cocones, both ways,
give isomorphic values at halves. -/
theorem nonempty_partsValue_iso_of_cocones (hΨ : IsColourExtension Φ.toFunctor Ψ)
    (hΨ' : IsColourExtension Φ'.toFunctor Ψ') (p p' : ℤ × ℤ) (m : Fin n → ℕ) (m' : Fin n' → ℕ)
    (σ : (Fin n → ℕ) ≃ (Fin n' → ℕ))
    (e : ∀ r, Φ.toFunctor.obj (cablePowers k m r) p ≅
      Φ'.toFunctor.obj (cablePowers k m' (σ r)) p')
    (he : ∀ (Z : ModuleCat.{0} k)
      (g : ∀ r, Φ'.toFunctor.obj (cablePowers k m' r) p' ⟶ Z),
      IsCableCocone Φ p m (fun r => (e r).hom ≫ g (σ r)) ↔ IsCableCocone Φ' p' m' g) :
    Nonempty ((Ψ ⋙ GradedObject.eval p).obj (fun l => kirbyColourPart k (m l)) ≅
      (Ψ' ⋙ GradedObject.eval p').obj (fun l => kirbyColourPart k (m' l))) := by
  let c := cableStage hΨ p m
  let c' : ∀ r, Φ.toFunctor.obj (cablePowers k m r) p ⟶ _ :=
    fun r => (e r).hom ≫ cableStage hΨ' p' m' (σ r)
  refine nonempty_iso_of_universal (fun _ g => IsCableCocone Φ p m g) c c'
    (isCableCocone_cableStage hΨ p m) ((he _ _).2 (isCableCocone_cableStage hΨ' p' m'))
    (fun Z g hg => existsUnique_cableStage_desc hΨ p m hg) fun Z g hg => ?_
  let g' : ∀ r', Φ'.toFunctor.obj (cablePowers k m' r') p' ⟶ Z := fun r' =>
    eqToHom (by rw [σ.apply_symm_apply]) ≫ (e (σ.symm r')).inv ≫ g (σ.symm r')
  have hg' : ∀ r, (e r).hom ≫ g' (σ r) = g r := by
    have key : ∀ r r₀ (h : r₀ = r) (q : Φ'.toFunctor.obj (cablePowers k m' (σ r)) p' =
        Φ'.toFunctor.obj (cablePowers k m' (σ r₀)) p'),
        (e r).hom ≫ eqToHom q ≫ (e r₀).inv ≫ g r₀ = g r := by
      rintro r r₀ rfl q
      simp
    exact fun r => key r _ (σ.symm_apply_apply r) _
  have hc : IsCableCocone Φ' p' m' g' := (he Z g').1 (by simpa only [hg'] using hg)
  obtain ⟨f, hf, huniq⟩ := existsUnique_cableStage_desc hΨ' p' m' hc
  refine ⟨f, fun r => ?_, fun f' hf' => huniq f' fun r' => ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (CategoryStruct.comp _) (hf (σ r))).trans (hg' r))
  · obtain ⟨r, rfl⟩ := σ.surjective r'
    exact (cancel_epi (e r).hom).1
      (((Category.assoc _ _ _).symm.trans (hf' r)).trans (hg' r).symm)

/-- The value at halves depends on the windings only through their parities. -/
theorem nonempty_partsValue_iso_mod_two (p : ℤ × ℤ) (m : Fin n → ℕ) :
    Nonempty ((Ψ ⋙ GradedObject.eval p).obj (fun l => kirbyColourPart k (m l)) ≅
      (Ψ ⋙ GradedObject.eval p).obj (fun l => kirbyColourPart k (m l % 2))) :=
  ⟨(Ψ ⋙ GradedObject.eval p).mapIso
    (Pi.isoMk fun l => (nonempty_kirbyColourPart_mod_two k (m l)).some)⟩

end FoamCat.KirbyColour

end
