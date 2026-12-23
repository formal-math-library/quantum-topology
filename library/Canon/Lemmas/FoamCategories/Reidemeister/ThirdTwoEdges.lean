/-
Maps out of the digon of a third move and into it, between webs with two thick edges.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdChain
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdLocal

/-!
# A digon and two other thick edges

Before a third move the first and the last crossing make a digon, and so they do after it.  From
the digon before there are maps of degree zero to the two other webs with two thick edges after the
move.  If they vanish on the section and agree after a step down, they are zero.  The same is true
of maps into the digon after the move.

* `FoamCat.eq_zero_out`: **out of the digon.**
* `FoamCat.eq_zero_into`: **into the digon.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidCorner FloerLinks.ThirdMove
open FloerLinks.Sweep KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the corner spaces are state spaces, whose instances are slow to unify

variable {N : ℕ}

/-- **Out of the digon:** two maps of degree zero to webs with two thick edges are zero if they
vanish on the section and agree after a step down. -/
theorem eq_zero_out
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .ac →ₗ[SymPoly N ℤ] PlacedSpace P N false o .ab}
    {ψ : ∀ (P : Placed) o, PlacedSpace P N true o .ac →ₗ[SymPoly N ℤ] PlacedSpace P N false o .bc}
    (hφ : IsGradedPart true false 0 φ) (hψ : IsGradedPart true false 0 ψ)
    (sφ : ∀ P o p, φ P o ((placedCube P N true o).sec p) = 0)
    (sψ : ∀ P o p, ψ P o ((placedCube P N true o).sec p) = 0)
    (h : ∀ P o p, (placedCube P N false o).down (show IsDrop 0 .ab .b by decide) (φ P o p) =
      (placedCube P N false o).down (show IsDrop 2 .bc .b by decide) (ψ P o p)) (P : Placed)
    (o : Fin P.m → Fin 2) : φ P o = 0 ∧ ψ P o = 0 := by
  have u := (isGradedPart_step (N := N) (l := true) (show IsDrop 2 .ac .a by decide)).2
  have φu := hφ.comp u
  have ψu := hψ.comp u
  have e : ∀ P o, (placedCube P N false o).down (show IsDrop 0 .ab .b by decide) ∘ₗ φ P o ∘ₗ
        (placedCube P N true o).up (show IsDrop 2 .ac .a by decide) =
      (placedCube P N false o).down (show IsDrop 2 .bc .b by decide) ∘ₗ ψ P o ∘ₗ
        (placedCube P N true o).up (show IsDrop 2 .ac .a by decide) := fun P o =>
    LinearMap.ext fun p => h P o _
  have z := first_eq_zero ((isGradedPart_step (N := N) (l := false)
    (show IsDrop 0 .ab .b by decide)).1.comp φu) (by norm_num) fun P o γ δ hne => by
      refine ⟨?_, ?_⟩
      · obtain ⟨w, hw, hr⟩ := exists_runs (φu.keepsRim P o) hne
        exact (rim_ne_after hw hr).1 (.inl rfl)
      · rw [e] at hne
        obtain ⟨w, hw, hr⟩ := exists_runs (ψu.keepsRim P o) hne
        exact (rim_ne_after hw hr).2.1 (.inl rfl)
  have e₁ := (φu.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_down_comp _ (z P o) γ (slides_after hγ hδ hr (by simp))
  have e₂ := (ψu.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_down_comp _ ((e P o).symm.trans (z P o)) γ
      (slides_after hγ hδ hr (by simp))
  exact ⟨(placedCube P N true o).eq_zero_of_up (sφ P o) (LinearMap.congr_fun e₁),
    (placedCube P N true o).eq_zero_of_up (sψ P o) (LinearMap.congr_fun e₂)⟩

/-- **Into the digon:** two maps of degree zero from webs with two thick edges are zero if the
retraction kills them and they agree on a step up. -/
theorem eq_zero_into
    {φ : ∀ (P : Placed) o, PlacedSpace P N true o .ab →ₗ[SymPoly N ℤ] PlacedSpace P N false o .ac}
    {ψ : ∀ (P : Placed) o, PlacedSpace P N true o .bc →ₗ[SymPoly N ℤ] PlacedSpace P N false o .ac}
    (hφ : IsGradedPart true false 0 φ) (hψ : IsGradedPart true false 0 ψ)
    (rφ : ∀ P o p, (placedCube P N false o).ret (φ P o p) = 0)
    (rψ : ∀ P o p, (placedCube P N false o).ret (ψ P o p) = 0)
    (h : ∀ P o p, φ P o ((placedCube P N true o).up (show IsDrop 0 .ab .b by decide) p) =
      ψ P o ((placedCube P N true o).up (show IsDrop 2 .bc .b by decide) p)) (P : Placed)
    (o : Fin P.m → Fin 2) : φ P o = 0 ∧ ψ P o = 0 := by
  have d := (isGradedPart_step (N := N) (l := false) (show IsDrop 0 .ac .c by decide)).1
  have u := (isGradedPart_step (N := N) (l := true) (show IsDrop 0 .ab .b by decide)).2
  have u' := (isGradedPart_step (N := N) (l := true) (show IsDrop 2 .bc .b by decide)).2
  have dφ := d.comp hφ
  have dψ := d.comp hψ
  have e : ∀ P o, ((placedCube P N false o).down (show IsDrop 0 .ac .c by decide) ∘ₗ φ P o) ∘ₗ
        (placedCube P N true o).up (show IsDrop 0 .ab .b by decide) =
      ((placedCube P N false o).down (show IsDrop 0 .ac .c by decide) ∘ₗ ψ P o) ∘ₗ
        (placedCube P N true o).up (show IsDrop 2 .bc .b by decide) := fun P o =>
    LinearMap.ext fun p => congrArg _ (h P o p)
  have z := second_eq_zero (dφ.comp u) (by norm_num) fun P o γ δ hne => by
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw, hr⟩ := exists_runs (u.keepsRim P o) hne
      exact (rim_ne_before hw hr).1 (.inl rfl)
    · rw [e] at hne
      obtain ⟨w, hw, hr⟩ := exists_runs (u'.keepsRim P o) hne
      exact (rim_ne_before hw hr).2.1 (.inl rfl)
  have e₁ := (dφ.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_comp_up _ (z P o) (slides_before hγ hδ hr (by simp)) δ
  have e₂ := (dψ.keepsRim P o).eq_zero fun γ δ hγ hδ hr =>
    mapEntries_eq_zero_of_comp_up _ ((e P o).symm.trans (z P o))
      (slides_before hγ hδ hr (by simp)) δ
  exact ⟨LinearMap.ext fun p => (placedCube P N false o).eq_zero_last _ (LinearMap.congr_fun e₁ p)
      (rφ P o p), LinearMap.ext fun p => (placedCube P N false o).eq_zero_last _
        (LinearMap.congr_fun e₂ p) (rψ P o p)⟩

end FoamCat

end
