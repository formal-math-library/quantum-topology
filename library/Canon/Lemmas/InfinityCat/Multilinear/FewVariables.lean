import Canon.Lemmas.InfinityCat.Multilinear.Basic

/-!
# Multilinear maps in none, one or two variables

A multilinear map in one variable is a colimit preserving map, one in two variables is a map
preserving colimits in each of them, and one in no variable is any map from the point.  So a
universal map of two variables, or an object that generates freely, is a universal multilinear
map.

## Main results

* `InfinityCat.restrictsToEquivalence_single`: one variable.
* `InfinityCat.isUniversalMultilinear_pair`: universal maps of two variables.
* `InfinityCat.isUniversalMultilinear_empty`: universal objects.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {T E : SSet.{u}}

/-- A colimit preserving map is a multilinear map in one variable. -/
theorem restrictsToEquivalence_single [Quasicategory E] :
    RestrictsToEquivalence (piSSetLift (X := fun _ : Unit => T) fun _ => 𝟙 T)
      (multilinearMaps.{w} (fun _ : Unit => T) E) (cocontinuousMaps.{w} T E) := by
  have : IsIso (piSSetLift (X := fun _ : Unit => T) fun _ => 𝟙 T) :=
    ⟨piSSetProj (), piSSetLift_proj _ _,
      piSSet_hom_ext fun _ => (Category.assoc _ _ _).trans ((Category.comp_id _).trans
        (Category.id_comp _).symm)⟩
  have key : ∀ x, piSSetInsert (X := fun _ : Unit => T) () x =
      piSSetLift (X := fun _ : Unit => T) fun _ => 𝟙 T :=
    fun x => piSSet_hom_ext fun _ => (piSSetInsert_proj_self () x).trans (piSSetLift_proj (X := fun _ : Unit => T) (fun _ => 𝟙 T) ()).symm
  refine restrictsToEquivalence_of_isIso _ fun v => ?_
  change PreservesSmallColimits.{w} (homOfVertex _) ↔
    PreservesColimitsSeparately.{w} (homOfVertex v)
  rw [homOfVertex_pre]
  constructor
  · intro h i x
    rw [key]
    exact h
  · intro h
    rw [← key fun i hi => (hi rfl).elim]
    exact h () _

variable {ι : Type} [DecidableEq ι] {X : ι → SSet.{u}}

/-- A universal map of two variables is a universal multilinear map in the two variables. -/
theorem isUniversalMultilinear_pair {a b : ι} (hab : a ≠ b) (hcases : ∀ i, i = a ∨ i = b)
    (P : X a ⊗ X b ⟶ T)
    (hP : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence P (cocontinuousMaps.{w} T E)
          (separatelyCocontinuousMaps.{w} (X a) (X b) E)) :
    IsUniversalMultilinear.{w} (Y := fun _ : Unit => T)
      (piSSetLift fun _ => lift (piSSetProj a) (piSSetProj b) ≫ P) := by
  intro E _ hE
  let g : ∀ i, (X a ⊗ X b ⟶ X i) := fun i =>
    if h : i = a then fst _ _ ≫ eqToHom (congrArg X h.symm)
    else snd _ _ ≫ eqToHom (congrArg X ((hcases i).resolve_left h).symm)
  have ga : g a = fst _ _ := (dif_pos rfl).trans (Category.comp_id _)
  have gb : g b = snd _ _ := (dif_neg hab.symm).trans (Category.comp_id _)
  have : IsIso (lift (piSSetProj (X := X) a) (piSSetProj b)) := by
    refine ⟨piSSetLift g, piSSet_hom_ext fun i => ?_, ?_⟩
    · rw [Category.assoc, piSSetLift_proj, Category.id_comp]
      rcases hcases i with rfl | rfl
      · rw [ga, lift_fst]
      · rw [gb, lift_snd]
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, lift_fst, lift_snd, piSSetLift_proj, Category.id_comp, ga, gb]
  have hψ : RestrictsToEquivalence (lift (piSSetProj (X := X) a) (piSSetProj b))
      (separatelyCocontinuousMaps.{w} (X a) (X b) E) (multilinearMaps.{w} X E) := by
    refine restrictsToEquivalence_of_isIso _ fun v => ?_
    change PreservesColimitsSeparately.{w} (homOfVertex _) ↔ _
    rw [homOfVertex_pre]
    have ka : ∀ x, piSSetInsert a x ≫ lift (piSSetProj a) (piSSetProj b) =
        lift (𝟙 (X a)) (SSet.const (x b hab.symm)) := fun x => by
      rw [comp_lift, piSSetInsert_proj_self, piSSetInsert_proj_of_ne a x hab.symm]
    have kb : ∀ x, piSSetInsert b x ≫ lift (piSSetProj a) (piSSetProj b) =
        lift (SSet.const (x a hab)) (𝟙 (X b)) := fun x => by
      rw [comp_lift, piSSetInsert_proj_self, piSSetInsert_proj_of_ne b x hab]
    constructor
    · intro h
      refine ⟨fun d => ?_, fun c => ?_⟩
      · let x : ∀ i', i' ≠ a → (X i') _⦋0⦌ := fun i' hi' =>
          (eqToHom (congrArg X ((hcases i').resolve_left hi').symm)).app _ d
        have := h a x
        rwa [← Category.assoc, ka, show x b hab.symm = d from rfl] at this
      · let x : ∀ i', i' ≠ b → (X i') _⦋0⦌ := fun i' hi' =>
          (eqToHom (congrArg X ((hcases i').resolve_right hi').symm)).app _ c
        have := h b x
        rwa [← Category.assoc, kb, show x a hab = c from rfl] at this
    · rintro ⟨h₁, h₂⟩ i x
      rcases hcases i with rfl | rfl
      · rw [← Category.assoc, ka]
        exact h₁ _
      · rw [← Category.assoc, kb]
        exact h₂ _
  have e : (piSSetLift (X := fun _ : Unit => T) fun _ =>
      lift (piSSetProj (X := X) a) (piSSetProj b) ≫ P) =
      lift (piSSetProj a) (piSSetProj b) ≫ P ≫ piSSetLift fun _ => 𝟙 T :=
    piSSet_hom_ext fun _ => by
      rw [piSSetLift_proj, Category.assoc, Category.assoc, piSSetLift_proj, Category.comp_id]
  rw [e]
  exact (restrictsToEquivalence_single.comp (hP E hE)).comp hψ

/-- An object that freely generates is a universal multilinear map in no variable. -/
theorem isUniversalMultilinear_empty [IsEmpty ι] (x : T _⦋0⦌)
    (hx : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence (SSet.const x : Δ[0] ⟶ T) (cocontinuousMaps.{w} T E) Set.univ) :
    IsUniversalMultilinear.{w} (X := X) (Y := fun _ : Unit => T)
      (piSSetLift fun _ => SSet.const x) := by
  intro E _ hE
  have : IsIso (SSet.const (X := piSSet X) (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)) :=
    ⟨piSSetLift isEmptyElim, piSSet_hom_ext isEmptyElim,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hψ : RestrictsToEquivalence
      (SSet.const (X := piSSet X) (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌))
      (Set.univ : Set (((ihom Δ[0]).obj E) _⦋0⦌)) (multilinearMaps.{w} X E) :=
    restrictsToEquivalence_of_isIso _ fun v => iff_of_true (fun i => isEmptyElim i) trivial
  have e : (piSSetLift (X := fun _ : Unit => T) fun _ : Unit =>
      (SSet.const x : piSSet X ⟶ T)) =
      SSet.const (X := piSSet X) (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) ≫
        (SSet.const x : Δ[0] ⟶ T) ≫ piSSetLift fun _ => 𝟙 T :=
    piSSet_hom_ext fun _ => by
      rw [piSSetLift_proj, Category.assoc, Category.assoc, piSSetLift_proj, Category.comp_id,
        SSet.comp_const]
  rw [e]
  exact (restrictsToEquivalence_single.comp (hx E hE)).comp hψ

end InfinityCat
