/-
Maps out of and into three thick edges in the disc of a third move.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdChain
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdLocal

/-!
# Maps between one thick edge and three

In the disc of a third move there is no map of degree zero from the web with three thick edges
before the move to that with the last one after it, and none from the first one before to three
after.  Such a map is known from its composites with the steps that smooth one of the three, and
these vanish, as between webs with one thick edge there are few maps.

* `FoamCat.triple_last_eq_zero`: **from three thick edges.**
* `FoamCat.first_triple_eq_zero`: **to three thick edges.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidCorner FloerLinks.ThirdMove
open FloerLinks.Sweep KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Cube

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {S : BraidCorner → Type}
  [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)] {K : SplitCube R S}

/-- A map out of three thick edges after the steps up at the first and the last crossing, in the
other order. -/
theorem comp_up_up {f : S .abc →ₗ[R] M} (h : (f ∘ₗ K.up (show IsDrop 0 .abc .bc by decide)) ∘ₗ
      K.up (show IsDrop 2 .bc .b by decide) = 0) :
    (f ∘ₗ K.up (show IsDrop 2 .abc .ab by decide)) ∘ₗ
      K.up (show IsDrop 0 .ab .b by decide) = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, K.up_up (show IsDrop 2 .abc .ab by decide)
    (show IsDrop 0 .ab .b by decide) (show IsDrop 0 .abc .bc by decide)
    (show IsDrop 2 .bc .b by decide) (by decide)]
  exact LinearMap.congr_fun h v

/-- If it vanishes after the step up at the last crossing and after the section, it does after the
step at the middle one. -/
theorem comp_up_middle {f : S .abc →ₗ[R] M}
    (h : f ∘ₗ K.up (show IsDrop 2 .abc .ab by decide) = 0)
    (hs : (f ∘ₗ K.up (show IsDrop 1 .abc .ac by decide)) ∘ₗ K.sec = 0) :
    f ∘ₗ K.up (show IsDrop 1 .abc .ac by decide) = 0 := by
  refine K.eq_zero_of_up (fun p => LinearMap.congr_fun hs p) fun p => ?_
  rw [LinearMap.comp_apply, K.up_up (show IsDrop 1 .abc .ac by decide)
    (show IsDrop 2 .ac .a by decide) (show IsDrop 2 .abc .ab by decide)
    (show IsDrop 1 .ab .a by decide) (by decide)]
  exact LinearMap.congr_fun h _

/-- A map into three thick edges before the steps down at the first and the last crossing, in the
other order. -/
theorem down_down_comp {g : M →ₗ[R] S .abc} (h : K.down (show IsDrop 2 .bc .b by decide) ∘ₗ
      K.down (show IsDrop 0 .abc .bc by decide) ∘ₗ g = 0) :
    K.down (show IsDrop 0 .ab .b by decide) ∘ₗ
      K.down (show IsDrop 2 .abc .ab by decide) ∘ₗ g = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, K.down_down (show IsDrop 2 .abc .ab by decide)
    (show IsDrop 0 .ab .b by decide) (show IsDrop 0 .abc .bc by decide)
    (show IsDrop 2 .bc .b by decide) (by decide)]
  exact LinearMap.congr_fun h v

/-- If it vanishes before the step down at the last crossing and before the turned retraction, it
does before the step at the middle one. -/
theorem down_middle_comp {g : M →ₗ[R] S .abc}
    (h : K.down (show IsDrop 2 .abc .ab by decide) ∘ₗ g = 0)
    (hr : K.turn ∘ₗ K.ret ∘ₗ K.down (show IsDrop 1 .abc .ac by decide) ∘ₗ g = 0) :
    K.down (show IsDrop 1 .abc .ac by decide) ∘ₗ g = 0 := by
  refine LinearMap.ext fun v => K.eq_zero _ ?_ ?_
  · rw [LinearMap.comp_apply, K.down_down (show IsDrop 1 .abc .ac by decide)
      (show IsDrop 2 .ac .a by decide) (show IsDrop 2 .abc .ab by decide)
      (show IsDrop 1 .ab .a by decide) (by decide)]
    exact (congrArg _ (LinearMap.congr_fun h v)).trans (map_zero _)
  · rw [← K.turnBack_turn_apply (K.ret _)]
    exact (congrArg _ (LinearMap.congr_fun hr v)).trans (map_zero _)

end Cube

section Rims

variable {C : Type*} {v w : Fin 13 → C}

/-- Pigments that leave three thick edges for the last one keep their sides somewhere. -/
theorem slides_triple_last (hx : Runs true .abc v) (hy : Runs false .c w) (hr : SameRim v w) :
    Slides true 0 v ∨ Slides true 1 v ∨ Slides true 2 v := by
  simp [runs_iff, slides_iff, SameRim, Crosses, BraidCorner.mask] at *
  grind

/-- So do those that come to three thick edges from the first one. -/
theorem slides_first_triple (hx : Runs true .a v) (hy : Runs false .abc w) (hr : SameRim v w) :
    Slides false 0 w ∨ Slides false 1 w ∨ Slides false 2 w := by
  simp [runs_iff, slides_iff, SameRim, Crosses, BraidCorner.mask] at *
  grind

end Rims

variable {N : ℕ} {n : ℤ} {P : Placed} {o : Fin P.m → Fin 2}

section Out

variable
  {φ : ∀ (P : Placed) o, PlacedSpace P N true o .abc →ₗ[SymPoly N ℤ] PlacedSpace P N false o .c}
  (hφ : IsGradedPart true false (-2) φ)
include hφ

/-- After the steps up at the first and the last crossing. -/
theorem triple_comp_up_up :
    (φ P o ∘ₗ (placedCube P N true o).up (show IsDrop 0 .abc .bc by decide)) ∘ₗ
      (placedCube P N true o).up (show IsDrop 2 .bc .b by decide) = 0 := by
  have h₂ := (isGradedPart_step (N := N) (l := true) (show IsDrop 2 .bc .b by decide)).2
  have h₀ := (isGradedPart_step (N := N) (l := true) (show IsDrop 0 .abc .bc by decide)).2
  refine second_eq_zero ((hφ.comp h₀).comp h₂) rfl (fun P o γ δ hne => ?_) P o
  rw [LinearMap.comp_assoc] at hne
  obtain ⟨w, hw, hr⟩ := exists_runs ((h₀.comp h₂).keepsRim P o) hne
  have k := rim_ne_before hw hr
  exact ⟨k.1 (.inl rfl), k.2.1 (.inl rfl)⟩

/-- After one of them. -/
theorem triple_comp_up :
    φ P o ∘ₗ (placedCube P N true o).up (show IsDrop 0 .abc .bc by decide) = 0 ∧
      φ P o ∘ₗ (placedCube P N true o).up (show IsDrop 2 .abc .ab by decide) = 0 := by
  have h := triple_comp_up_up hφ (P := P) (o := o)
  have h' := comp_up_up h
  have k₀ := (hφ.comp (isGradedPart_step (show IsDrop 0 .abc .bc by decide)).2).keepsRim P o
  have k₂ := (hφ.comp (isGradedPart_step (show IsDrop 2 .abc .ab by decide)).2).keepsRim P o
  constructor
  · exact k₀.eq_zero fun γ δ hγ hδ hr =>
      mapEntries_eq_zero_of_comp_up _ h (slides_before hγ hδ hr (by simp)) δ
  · exact k₂.eq_zero fun γ δ hγ hδ hr =>
      mapEntries_eq_zero_of_comp_up _ h' (slides_before hγ hδ hr (by simp)) δ

/-- **From three thick edges to the last one** there is no map of degree zero. -/
theorem triple_last_eq_zero : φ P o = 0 := by
  obtain ⟨h₀, h₂⟩ := triple_comp_up hφ (P := P) (o := o)
  have hs := firstLast_eq_zero ((hφ.comp (isGradedPart_step
    (show IsDrop 1 .abc .ac by decide)).2).comp isGradedPart_middleMaps.1) rfl P o
  have h₁ := comp_up_middle h₂ hs
  exact (hφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr => (slides_triple_last hγ hδ hr).elim
    (fun k => mapEntries_eq_zero_of_comp_up _ h₀ k δ) fun k => k.elim
      (fun k => mapEntries_eq_zero_of_comp_up _ h₁ k δ) fun k =>
        mapEntries_eq_zero_of_comp_up _ h₂ k δ

end Out

section Into

variable
  {φ : ∀ (P : Placed) o, PlacedSpace P N true o .a →ₗ[SymPoly N ℤ] PlacedSpace P N false o .abc}
  (hφ : IsGradedPart true false 2 φ)
include hφ

/-- Before the steps down at the first and the last crossing. -/
theorem down_down_comp_triple : (placedCube P N false o).down (show IsDrop 2 .bc .b by decide) ∘ₗ
    (placedCube P N false o).down (show IsDrop 0 .abc .bc by decide) ∘ₗ φ P o = 0 := by
  have h₂ := (isGradedPart_step (N := N) (l := false) (show IsDrop 2 .bc .b by decide)).1
  have h₀ := (isGradedPart_step (N := N) (l := false) (show IsDrop 0 .abc .bc by decide)).1
  refine first_eq_zero (h₂.comp (h₀.comp hφ)) rfl (fun P o γ δ hne => ?_) P o
  rw [← LinearMap.comp_assoc] at hne
  obtain ⟨w, hw, hr⟩ := exists_runs (hφ.keepsRim P o) hne
  have k := rim_ne_after hw hr
  exact ⟨k.1 (.inl rfl), k.2.1 (.inl rfl)⟩

/-- Before one of them. -/
theorem down_comp_triple :
    (placedCube P N false o).down (show IsDrop 0 .abc .bc by decide) ∘ₗ φ P o = 0 ∧
      (placedCube P N false o).down (show IsDrop 2 .abc .ab by decide) ∘ₗ φ P o = 0 := by
  have h := down_down_comp_triple hφ (P := P) (o := o)
  have h' := down_down_comp h
  have k₀ := ((isGradedPart_step (show IsDrop 0 .abc .bc by decide)).1.comp hφ).keepsRim P o
  have k₂ := ((isGradedPart_step (show IsDrop 2 .abc .ab by decide)).1.comp hφ).keepsRim P o
  constructor
  · exact k₀.eq_zero fun γ δ hγ hδ hr =>
      mapEntries_eq_zero_of_down_comp _ h γ (slides_after hγ hδ hr (by simp))
  · exact k₂.eq_zero fun γ δ hγ hδ hr =>
      mapEntries_eq_zero_of_down_comp _ h' γ (slides_after hγ hδ hr (by simp))

/-- **From the first thick edge to three** there is no map of degree zero. -/
theorem first_triple_eq_zero : φ P o = 0 := by
  obtain ⟨h₀, h₂⟩ := down_comp_triple hφ (P := P) (o := o)
  have hr := firstLast_eq_zero (isGradedPart_turn.1.comp (isGradedPart_middleMaps.2.comp
    ((isGradedPart_step (show IsDrop 1 .abc .ac by decide)).1.comp hφ))) rfl P o
  have h₁ := down_middle_comp h₂ hr
  exact (hφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr => (slides_first_triple hγ hδ hr).elim
    (fun k => mapEntries_eq_zero_of_down_comp _ h₀ γ k) fun k => k.elim
      (fun k => mapEntries_eq_zero_of_down_comp _ h₁ γ k) fun k =>
        mapEntries_eq_zero_of_down_comp _ h₂ γ k

end Into

end FoamCat
