/-
The maps of annuli are composites of essential maps of three stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.MovieSteps

/-!
# The map of an annulus spans the stage moves of its movie

The map of an annulus is a birth, isotopies and a saddle, or the same backwards.  Taken together
with the first isotopy the birth is a stage move of the window of the first segment, and the saddle
with the last isotopy one of the window of the last.  So the map is a composite of stage moves along
the movie of two turnbacks, and such a composite spans all others.

## Main results

* `FoamCat.IsAnnulusBirth.isBirthMovie`, `FoamCat.IsAnnulusDeath.isDeathMovie`.
-/

open CategoryTheory BarNatan Bicategory Diagram.Layered

noncomputable section

namespace FoamCat

open TangleMarking

variable {K : Type} [Field K] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} {i : Fin r} {a p q : ℕ}

/-- Composites of the steps between the stages of a stretching. -/
theorem comp_seqComp_steps {C : Type*} [Category C] {A : C} {X : ℕ → C} (φ : ∀ p, A ≅ X p) :
    ∀ n, (φ 0).hom ≫ seqComp (fun q => (φ q).inv ≫ (φ (q + 1)).hom) n = (φ n).hom
  | 0 => Category.comp_id _
  | n + 1 => by
    rw [seqComp, ← Category.assoc, comp_seqComp_steps φ n, Iso.hom_inv_id_assoc]

/-- A step between two stages of a stretching and the step back. -/
theorem step_comp_step {C : Type*} [Category C] {A X Y : C} (φ : A ≅ X) (ψ : A ≅ Y) :
    (φ.inv ≫ ψ.hom) ≫ ψ.inv ≫ φ.hom = 𝟙 X := by
  simp

/-- An isotopy backwards is one. -/
theorem IsIsotopyMove.back {n b pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerArrow K n S hS ⟶ towerArrow K n S' hS'}
    {g : towerArrow K n S' hS' ⟶ towerArrow K n S hS} (h : IsIsotopyMove pos f)
    (hfg : f ≫ g = 𝟙 _) : IsWindowIso pos 3 3 g := by
  have hw := (isIsotopyMove_iff.1 h).1
  have := hw.isIso
  obtain rfl : g = inv f := IsIso.eq_inv_of_hom_inv_id hfg
  exact hw.inv

/-- An isotopy and its inverse are stage moves where a stage move starts or ends. -/
theorem isStageMove_of_isIsotopyMove {n b pos : ℕ} {S S' Y : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b} {hY : towerAfter n Y = b}
    {f : towerArrow K n S hS ⟶ towerArrow K n S' hS'}
    {g : towerArrow K n S' hS' ⟶ towerArrow K n S hS} (h : IsIsotopyMove pos f)
    (hfg : f ≫ g = 𝟙 _)
    (hF : (∃ F : towerArrow K n S hS ⟶ towerArrow K n Y hY, IsStageMove pos S Y hS hY F) ∨
      ∃ F : towerArrow K n Y hY ⟶ towerArrow K n S hS, IsStageMove pos Y S hY hS F) :
    IsStageMove pos S S' hS hS' f ∧ IsStageMove pos S' S hS' hS g := by
  have hw := (isIsotopyMove_iff.1 h).1
  have := hw.isIso
  obtain rfl : g = inv f := IsIso.eq_inv_of_hom_inv_id hfg
  exact hw.retract.isStageMove_of_source hF

/-- **A map of an annulus born** spans the composites of stage moves along its movie. -/
theorem IsAnnulusBirth.isBirthMovie {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {f : towerObj K u.length (M.colourTower t m) hX ⟶
      towerObj K u.length (M.colourTower t' m') hY}
    (h : IsAnnulusBirth M t t' m m' i a hX hY f) :
    IsBirthMovie M t t' m m' i a hX hY f := by
  obtain ⟨ha, rfl, rfl, hD, φ, b, s, ⟨_, hb⟩, ⟨hφ₀, hφ⟩, ⟨g₁, hs⟩, rfl⟩ := h
  change towerAfter u.length (M.colourTower t' (addTwo m i)) = v.length at hY
  have aux : ∀ L, (M.path i).length = L →
      ∀ s : towerObj K u.length _ (hD L) ⟶ towerObj K u.length (M.colourTower t' (addTwo m i)) hY,
        IsMorseMove (2 * (M.point i).1) [.cap g₁, .cup g₁] [] s →
          IsBirthMovie M t' t' m (addTwo m i) i a hX hY (b ≫ (φ L).hom ≫ s) := by
    intro L hL s hs
    obtain ⟨N, rfl⟩ : ∃ N, L = N + 2 := ⟨L - 2, by have := M.one_lt_length_path i; omega⟩
    let X : ℕ → List TowerStage := fun q => M.movieTower t' m i a (-1) (q + 1)
    let tw := M.birthTower t' t' m (addTwo m i) i a
    have hS : ∀ p, towerAfter u.length (tw p) = v.length := M.towerAfter_birthTower _ _ _ _ i a
    have e₀ : tw 0 = M.colourTower t' m := by simp [tw, birthTower]
    have eL : tw (M.path i).length = M.colourTower t' (addTwo m i) := by simp [tw, birthTower, hL]
    have eX : ∀ q ≤ N, tw (q + 1) = X q := fun q hq => by
      simp only [tw, birthTower, X, if_neg (Nat.succ_ne_zero q),
        if_neg (show ¬ (M.path i).length ≤ q + 1 by omega),
        movieTower_of_lt M (Nat.succ_ne_zero q) (show q + 1 < (M.path i).length by omega)]
    let f : ∀ q, towerArrow K u.length (X q) (hD (q + 1)) ⟶
        towerArrow K u.length (X (q + 1)) (hD (q + 2)) :=
      fun q => (φ (q + 1)).inv ≫ (φ (q + 2)).hom
    refine M.isBirthMovie_of_moves i ha rfl rfl <| exists_isMoveSequence_forward (k := K) (f := f)
      (g := b ≫ (φ 1).hom) (g' := ((φ (N + 1)).inv ≫ (φ (N + 2)).hom) ≫ s)
      (pos := fun q => junctionPosition (((M.path i)[q]?).getD (0, 0)).1) hS e₀ hL eL eX
      ?_ (fun q hq => ?_) ?_ ?_
    · have h := hφ 0 (by omega)
      rw [hφ₀, Iso.refl_inv, Category.id_comp] at h
      rw [← M.stepLevel_eq_getD]
      exact ((IsNonzeroLift.of_isStageMove (isStageMove_birth ha hb)).comp_iso
        (isIsotopyMove_iff.1 h).1).isStageMove
    · obtain ⟨Y, hY, F, hF⟩ := exists_isStageMove_birthTower K M t' ha
        (show q + 1 < (M.path i).length by omega) (eX q hq.le).symm (hD (q + 1))
      rw [← M.stepLevel_eq_getD]
      exact (isStageMove_of_isIsotopyMove (hφ (q + 1) (by omega))
        (step_comp_step (φ (q + 1)) (φ (q + 2))) (Or.inl ⟨F, hF⟩)).1
    · rw [← M.stepLevel_eq_getD]
      exact ((isNonzeroLift_saddle_birth ha hL.symm hs).iso_comp
        (isIsotopyMove_iff.1 (hφ (N + 1) (by omega))).1).isStageMove
    · have h := comp_seqComp_steps (fun q => φ (q + 1)) N
      have h' : (φ 1).hom ≫ seqComp (X := fun q => towerObj K u.length (X q) (hD (q + 1))) f N =
        (φ (N + 1)).hom := h
      simp only [Category.assoc]
      rw [reassoc_of% h', (φ (N + 1)).hom_inv_id_assoc]
  exact aux _ rfl s hs

/-- **A map of an annulus dying** spans the composites of stage moves along its movie. -/
theorem IsAnnulusDeath.isDeathMovie {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {f : towerObj K u.length (M.colourTower t' m') hY ⟶
      towerObj K u.length (M.colourTower t m) hX}
    (h : IsAnnulusDeath M t' t m' m i a hY hX f) :
    IsDeathMovie M t' t m' m i a hY hX f := by
  obtain ⟨ha, rfl, rfl, hD, φ, s, d, ⟨g₁, hs⟩, ⟨hφ₀, hφ⟩, ⟨_, hd⟩, rfl⟩ := h
  change towerAfter u.length (M.colourTower t' (addTwo m i)) = v.length at hY
  have aux : ∀ L, (M.path i).length = L →
      ∀ s : towerObj K u.length (M.colourTower t' (addTwo m i)) hY ⟶ towerObj K u.length _ (hD L),
        IsMorseMove (2 * (M.point i).1) [] [.cap g₁, .cup g₁] s →
          IsDeathMovie M t' t' (addTwo m i) m i a hY hX (s ≫ (φ L).inv ≫ d) := by
    intro L hL s hs
    obtain ⟨N, rfl⟩ : ∃ N, L = N + 2 := ⟨L - 2, by have := M.one_lt_length_path i; omega⟩
    let X : ℕ → List TowerStage := fun q => M.movieTower t' m i a 1 (q + 1)
    let tw := M.deathTower t' t' (addTwo m i) m i a
    have hS : ∀ p, towerAfter u.length (tw p) = v.length := M.towerAfter_deathTower _ _ _ _ i a
    have e₀ : tw 0 = M.colourTower t' (addTwo m i) := by simp [tw, deathTower]
    have eL : tw (M.path i).length = M.colourTower t' m := by simp [tw, deathTower, hL]
    have eX : ∀ j q, q + j = N → tw (j + 1) = X q := fun j q hq => by
      simp only [tw, deathTower, X, if_neg (Nat.succ_ne_zero j),
        if_neg (show ¬ (M.path i).length ≤ j + 1 by omega),
        show (M.path i).length - (j + 1) = q + 1 by omega,
        movieTower_of_lt M (Nat.succ_ne_zero q) (show q + 1 < (M.path i).length by omega)]
    have hpos : ∀ j q, q + j = N + 1 →
        junctionPosition (((M.path i)[(M.path i).length - 1 - j]?).getD (0, 0)).1 =
          2 * M.stepLevel i q := fun j q hq => by
      rw [M.stepLevel_eq_getD, show (M.path i).length - 1 - j = q by omega]
    let f : ∀ q, towerArrow K u.length (X q) (hD (q + 1)) ⟶
        towerArrow K u.length (X (q + 1)) (hD (q + 2)) :=
      fun q => (φ (q + 1)).inv ≫ (φ (q + 2)).hom
    let f' : ∀ q, towerArrow K u.length (X (q + 1)) (hD (q + 2)) ⟶
        towerArrow K u.length (X q) (hD (q + 1)) :=
      fun q => (φ (q + 2)).inv ≫ (φ (q + 1)).hom
    refine M.isDeathMovie_of_moves i ha rfl rfl <| exists_isMoveSequence_backward (k := K)
      (f := f) (f' := f') (g := s ≫ (φ (N + 2)).inv ≫ (φ (N + 1)).hom)
      (back := (φ (N + 1)).inv ≫ (φ 1).hom) (g' := (φ 1).inv ≫ d)
      (pos := fun p => junctionPosition
        (((M.path i)[(M.path i).length - 1 - p]?).getD (0, 0)).1) hS e₀ hL eL
      (fun q hq => ?_) ?_ eX ?_ (fun j q hq => ?_) ?_ ?_
    · exact step_comp_step _ _
    · have h := comp_seqComp_steps (fun q => φ (q + 1)) N
      have h' : (φ 1).hom ≫ seqComp (X := fun q => towerObj K u.length (X q) (hD (q + 1))) f N =
        (φ (N + 1)).hom := h
      rw [Category.assoc, h', (φ (N + 1)).inv_hom_id]
    · rw [hpos 0 (N + 1) rfl]
      exact ((isNonzeroLift_saddle_death ha hL.symm hs).comp_iso
        ((hφ (N + 1) (by omega)).back (step_comp_step (φ (N + 1)) (φ (N + 2))))).isStageMove
    · rw [hpos (j + 1) (q + 1) (by omega)]
      obtain ⟨Y, hY, F, hF⟩ := exists_isStageMove_deathTower K M t' ha
        (show (q + 1) + (j + 1) + 1 = (M.path i).length by omega) (eX (j + 1) q hq).symm
        (hD (q + 1))
      exact (isStageMove_of_isIsotopyMove (hφ (q + 1) (by omega))
        (step_comp_step (φ (q + 1)) (φ (q + 2))) (Or.inr ⟨F, hF⟩)).2
    · rw [hpos (N + 1) 0 (Nat.zero_add _)]
      have h := hφ 0 (by omega)
      rw [hφ₀, Iso.refl_inv, Category.id_comp] at h
      exact ((IsNonzeroLift.of_isStageMove (isStageMove_death ha hd)).iso_comp
        (h.back (φ 1).hom_inv_id)).isStageMove
    · simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact aux _ rfl s hs

end FoamCat

end
