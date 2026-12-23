/-
Corners of a third move between which there are no maps of degree zero in the disc.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdLocal

/-!
# Corners without maps of degree zero

The steps up before a third move and the steps down after it turn a map between two corners into a
map of degree two between equal webs.  Where that vanishes, the first map does too, if the pigments
at the rim tell that the steps lose nothing.  So between five pairs of corners there is no map that
is made of pieces in the disc and keeps the degree of foams.

* `FoamCat.middle_eq_zero`: from `{b}` to `{b}`.
* `FoamCat.toFirstTwo_eq_zero`, `FoamCat.ofLastTwo_eq_zero`: from `∅` to `{a, b}` and from `{b, c}`
  to `∅`.
* `FoamCat.firstTwo_eq_zero`, `FoamCat.lastTwo_eq_zero`: from `{a, b}` to `{a, b}` and from `{b, c}`
  to `{b, c}`.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidCorner FloerLinks.ThirdMove
open FloerLinks.Sweep KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {n : ℤ}

section Rims

variable {C : Type*} {v w : Fin 13 → C}

/-- Without thick edges the pigments leave as they came. -/
theorem rim_eq_of_none (h : Runs true .none v) : v 7 = v 0 ∧ v 8 = v 1 := by
  simp [runs_iff, Crosses, BraidCorner.mask] at h
  grind

/-- Where both corners have the first two thick edges, two pigments keep their sides at one. -/
theorem slides_of_firstTwo (hx : Runs true .ab v) (hy : Runs false .ab w) (hr : SameRim v w) :
    Slides false 0 w ∨ Slides false 1 w := by
  simp [runs_iff, slides_iff, SameRim, Crosses, BraidCorner.mask] at *
  grind

/-- Where both have the last two, they do so as well. -/
theorem slides_of_lastTwo (hx : Runs true .bc v) (hy : Runs false .bc w) (hr : SameRim v w) :
    Slides false 1 w ∨ Slides false 2 w := by
  simp [runs_iff, slides_iff, SameRim, Crosses, BraidCorner.mask] at *
  grind

end Rims

/-- **Between the middle crossings** there is nothing. -/
theorem middle_eq_zero
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .b →ₗ[SymPoly N ℤ] PlacedSpace P N false o .b}
    (hφ : IsGradedPart true false n φ) (hn : n = 0) (P : Placed) (o : Fin P.m → Fin 2) :
    φ P o = 0 := by
  subst hn
  have hd : IsDrop 1 BraidCorner.b BraidCorner.none := by decide
  have hu : IsDrop 2 BraidCorner.c BraidCorner.none := by decide
  have h₁ := (isGradedPart_step hd).1.comp hφ
  have key := second_eq_zero ((isGradedPart_step hu).2.comp h₁) rfl (fun P o γ δ hne => by
    rw [← LinearMap.comp_assoc] at hne
    obtain ⟨w, hw, hr⟩ := exists_runs (hφ.keepsRim P o) hne
    have k := rim_ne_after hw hr
    exact ⟨k.2.2.1 ⟨rfl, rfl⟩, k.2.2.2 ⟨rfl, rfl⟩⟩) P o
  have key' := (h₁.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_up_comp hu key γ (slides_after hγ hδ hr (by simp))
  exact (hφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_down_comp hd key' γ (slides_after hγ hδ hr (by simp))

/-- **From no thick edge to the first two crossings after** there is nothing. -/
theorem toFirstTwo_eq_zero
    {φ : ∀ (P : Placed) o,
      PlacedSpace P N true o .none →ₗ[SymPoly N ℤ] PlacedSpace P N false o .ab}
    (hφ : IsGradedPart true false n φ) (hn : n = 2) (P : Placed) (o : Fin P.m → Fin 2) :
    φ P o = 0 := by
  subst hn
  have ha : IsDrop 0 BraidCorner.ab BraidCorner.b := by decide
  have hb : IsDrop 1 BraidCorner.b BraidCorner.none := by decide
  have h₁ := (isGradedPart_step ha).1.comp hφ
  have key := plain_eq_zero ((isGradedPart_step hb).1.comp h₁) rfl (fun P o γ δ hne => by
    rw [← LinearMap.comp_assoc] at hne
    obtain ⟨w, hw, hr⟩ := exists_runs (hφ.keepsRim P o) hne
    have k := rim_ne_after hw hr
    obtain ⟨h₀, h₁⟩ := rim_eq_of_none (runs_cornerStrands γ)
    exact ⟨h₀ ▸ h₁ ▸ k.2.2.2 ⟨rfl, rfl⟩, k.1 (.inl rfl)⟩) P o
  have key' := (h₁.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_down_comp hb key γ (slides_after hγ hδ hr (by simp))
  exact (hφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_down_comp ha key' γ (slides_after hγ hδ hr (by simp))

/-- **From the last two crossings before to no thick edge** there is nothing. -/
theorem ofLastTwo_eq_zero
    {φ : ∀ (P : Placed) o,
      PlacedSpace P N true o .bc →ₗ[SymPoly N ℤ] PlacedSpace P N false o .none}
    (hφ : IsGradedPart true false n φ) (hn : n = -2) (P : Placed) (o : Fin P.m → Fin 2) :
    φ P o = 0 := by
  subst hn
  have hc : IsDrop 2 BraidCorner.bc BraidCorner.b := by decide
  have hb : IsDrop 1 BraidCorner.b BraidCorner.none := by decide
  have h₁ := hφ.comp (isGradedPart_step hc).2
  have h₂ := (isGradedPart_step (N := N) (l := true) hc).2.comp (isGradedPart_step hb).2
  have key := plain_eq_zero (h₁.comp (isGradedPart_step hb).2) rfl (fun P o γ δ hne => by
    rw [LinearMap.comp_assoc] at hne
    obtain ⟨w, hw, hr⟩ := exists_runs (h₂.keepsRim P o) hne
    have k := rim_ne_before hw hr
    obtain ⟨h₀, h₁⟩ := rim_eq_of_none (runs_cornerStrands γ)
    exact ⟨h₀ ▸ h₁ ▸ k.2.1 (.inl rfl), k.2.2.1 ⟨rfl, rfl⟩⟩) P o
  have key' := (h₁.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_comp_up hb key (slides_before hγ hδ hr (by simp)) δ
  exact (hφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_comp_up hc key' (slides_before hγ hδ hr (by simp)) δ

/-- **Between the first two crossings before and after** there is nothing. -/
theorem firstTwo_eq_zero
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .ab →ₗ[SymPoly N ℤ] PlacedSpace P N false o .ab}
    (hφ : IsGradedPart true false n φ) (hn : n = 0) (P : Placed) (o : Fin P.m → Fin 2) :
    φ P o = 0 := by
  subst hn
  have ha : IsDrop 0 BraidCorner.ab BraidCorner.b := by decide
  have hb : IsDrop 1 BraidCorner.ab BraidCorner.a := by decide
  have da := (isGradedPart_step ha).1.comp hφ
  have db := (isGradedPart_step hb).1.comp hφ
  have ua := (isGradedPart_step (N := N) (l := true) ha).2
  have ub := (isGradedPart_step (N := N) (l := true) hb).2
  have ka := first_eq_zero (da.comp ub) rfl (fun P o γ δ hne => by
    obtain ⟨w, hw, hr⟩ := exists_runs (ub.keepsRim P o) hne
    rw [LinearMap.comp_assoc] at hne
    obtain ⟨w', hw', hr'⟩ := exists_runs ((hφ.comp ub).keepsRim P o) hne
    exact ⟨(rim_ne_after hw' hr').1 (.inl rfl), (rim_ne_before hw hr).2.2.2 ⟨rfl, rfl⟩⟩) P o
  have kb := second_eq_zero (isGradedPart_turn.1.comp (db.comp ua)) rfl (fun P o γ δ hne => by
    rw [← LinearMap.comp_assoc] at hne
    obtain ⟨w, hw, hr⟩ := exists_runs (ua.keepsRim P o) hne
    rw [← LinearMap.comp_assoc, LinearMap.comp_assoc] at hne
    obtain ⟨w', hw', hr'⟩ := exists_runs ((hφ.comp ua).keepsRim P o) hne
    exact ⟨(rim_ne_before hw hr).1 (.inl rfl), (rim_ne_after hw' hr').2.2.2 ⟨rfl, rfl⟩⟩) P o
  have ea := (da.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_comp_up hb ka (slides_before hγ hδ hr (by simp)) δ
  have eb := (db.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_comp_up ha (eq_zero_of_injective_comp (Function.LeftInverse.injective
      (placedCube P N false o).turnBack_turn_apply) kb) (slides_before hγ hδ hr (by simp)) δ
  exact (hφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr => (slides_of_firstTwo hγ hδ hr).elim
    (mapEntries_eq_zero_of_down_comp ha ea γ) (mapEntries_eq_zero_of_down_comp hb eb γ)

/-- **Between the last two crossings before and after** there is nothing. -/
theorem lastTwo_eq_zero
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .bc →ₗ[SymPoly N ℤ] PlacedSpace P N false o .bc}
    (hφ : IsGradedPart true false n φ) (hn : n = 0) (P : Placed) (o : Fin P.m → Fin 2) :
    φ P o = 0 := by
  subst hn
  have hb : IsDrop 1 BraidCorner.bc BraidCorner.c := by decide
  have hc : IsDrop 2 BraidCorner.bc BraidCorner.b := by decide
  have db := (isGradedPart_step hb).1.comp hφ
  have dc := (isGradedPart_step hc).1.comp hφ
  have ub := (isGradedPart_step (N := N) (l := true) hb).2.comp isGradedPart_turn.1
  have uc := (isGradedPart_step (N := N) (l := true) hc).2
  have kb := second_eq_zero (db.comp uc) rfl (fun P o γ δ hne => by
    obtain ⟨w, hw, hr⟩ := exists_runs (uc.keepsRim P o) hne
    rw [LinearMap.comp_assoc] at hne
    obtain ⟨w', hw', hr'⟩ := exists_runs ((hφ.comp uc).keepsRim P o) hne
    exact ⟨(rim_ne_after hw' hr').2.2.1 ⟨rfl, rfl⟩, (rim_ne_before hw hr).2.1 (.inl rfl)⟩) P o
  have kc := first_eq_zero (dc.comp ub) rfl (fun P o γ δ hne => by
    obtain ⟨w, hw, hr⟩ := exists_runs (ub.keepsRim P o) hne
    rw [LinearMap.comp_assoc] at hne
    obtain ⟨w', hw', hr'⟩ := exists_runs ((hφ.comp ub).keepsRim P o) hne
    exact ⟨(rim_ne_before hw hr).2.2.1 ⟨rfl, rfl⟩, (rim_ne_after hw' hr').2.1 (.inl rfl)⟩) P o
  have eb := (db.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_comp_up hc kb (slides_before hγ hδ hr (by simp)) δ
  rw [← LinearMap.comp_assoc] at kc
  have kc' := (LinearMap.cancel_right (Function.RightInverse.surjective
    (placedCube P N true o).turn_turnBack_apply)).1 (kc.trans (LinearMap.zero_comp _).symm)
  have ec := (dc.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_comp_up hb kc' (slides_before hγ hδ hr (by simp)) δ
  exact (hφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr => (slides_of_lastTwo hγ hδ hr).elim
    (mapEntries_eq_zero_of_down_comp hb eb γ) (mapEntries_eq_zero_of_down_comp hc ec γ)

end FoamCat
