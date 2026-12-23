import Canon.Lemmas.Diagram.Erase
import Canon.Lemmas.Diagram.RationalTangleJones

/-!
# The circles of the closures of a tangle diagram

The state sums of the two closures of a tangle diagram with four ends can be computed without
leaving the tangle diagram: its ends stay, and are joined in pairs as the smoothing joins the
darts at the crossings. The smoothings and the numbers of circles are those of the closed
diagrams.

## Main results

* `Published3.Links.smoothAt_oddOver`: the smoothing of a state.
* `Published3.Links.circles_eq_numCircles`: the circles of a state of the numerator and of the
  denominator closure.
-/

namespace Published3.Links

open Diagram Diagram.RationalJones StateCircles StateCircles.Contraction Sum

/-- The smoothing of a state written for the over strands at the crossings is that of the
diagram. -/
theorem smoothAt_oddOver (D : PD) (s : D.State) : smoothAt D.oddOver s = D.smooth s := by
  funext d
  rw [smoothAt, PD.smooth, D.isOver_eq]
  rfl

/-- The circles of a state of a diagram closed up by two arcs can be counted in the tangle diagram
with its ends joined in pairs. -/
theorem numCircles_closeUp (T : TangleB.PD 2 2) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2}
    (h : [e₁, e₁', e₂, e₂'].Nodup)
    (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2)
    {κ : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2}
    (hκ : κ e₁ = e₁' ∧ κ e₁' = e₁ ∧ κ e₂ = e₂' ∧ κ e₂' = e₂) (s : Fin T.numCrossings → Bool) :
    (closeUp T e₁ e₁' e₂ e₂' h hadj).numCircles s =
      StateCircles.numCircles T.edge (Sum.map (smoothAt T.oddOver s) κ) + T.loops := by
  set D := closeUp T e₁ e₁' e₂ e₂' h hadj
  have hends := end_mem_of_nodup e₁ e₁' e₂ e₂' h
  obtain ⟨h₁, h₁', h₂, h₂'⟩ := hκ
  set τ := Sum.map (smoothAt T.oddOver s) κ with hτ
  have hττ : ∀ x, τ (τ x) = x := by
    rintro (d | e)
    · exact congrArg inl (D.smooth_involutive s d)
    · refine congrArg inr ?_
      rcases hends e with rfl | rfl | rfl | rfl <;> simp only [h₁, h₁', h₂, h₂']
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  have n₁ : (inr e₁ : T.Dart) ≠ inr e₁' := by simp [h]
  have n₂ : (inr e₂ : T.Dart) ≠ inr e₂' := by simp [h]
  have c₁ := numCircles_detach T.edge_edge T.edge_ne hττ n₁ (congrArg inr h₁)
  have c₂ := numCircles_detach (detach_detach T.edge_edge (inr e₁) (inr e₁'))
    (detach_ne T.edge_ne _ _) hττ n₂ (congrArg inr h₂)
  set E₁ := detach T.edge (inr e₁) (inr e₁')
  set E := detach E₁ (inr e₂) (inr e₂')
  have hE : ∀ d, E (inl d) = inl (D.edge d) := detach_detach_inl T (by simpa using h)
  have hEE : ∀ x, E (E x) = x := detach_detach (detach_detach T.edge_edge _ _) _ _
  have hE₂ : E (inr e₂) = inr e₂' :=
    detach_left (detach_detach T.edge_edge _ _) (detach_ne T.edge_ne _ _) n₂
  have hE₁ : E (inr e₁) = inr e₁' := by
    have h₁ : E₁ (inr e₁) = inr e₁' := detach_left T.edge_edge T.edge_ne n₁
    have hi : Function.Involutive E₁ := detach_detach T.edge_edge _ _
    exact (detach_of_apply_ne hi (by simp [h]) (by simp [h]) (by simp [h₁, h])
      (by simp [h₁, h])).trans h₁
  -- outside the crossings there are the two circles of the ends
  have hin : ∀ e, ∃ e', E (inr e) = inr e' ∧ (e' = e₁ ∨ e' = e₁' ↔ e = e₁ ∨ e = e₁') := fun e => by
    rcases hends e with rfl | rfl | rfl | rfl
    · exact ⟨_, hE₁, by simp⟩
    · exact ⟨_, hE₁ ▸ hEE _, by simp⟩
    · exact ⟨_, hE₂, by simp [h, eq_comm]⟩
    · exact ⟨_, hE₂ ▸ hEE _, by simp [h, eq_comm]⟩
  have c₃ : StateCircles.numCircles E τ = StateCircles.numCircles D.edge (D.smooth s) + 2 := by
    refine numCircles_eq_add E τ D.edge (D.smooth s) inl (Sum.elim some fun _ => none)
      ![inr e₁, inr e₂] (fun _ => rfl) (fun u => hE u ▸ rel_fst _ _ _)
      (fun u => rel_snd E τ (inl u)) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (d | e)
      · exact Or.inr ⟨d, rfl, Or.inl (by rw [hE]; rfl)⟩
      · obtain ⟨e', he', -⟩ := hin e
        exact Or.inl (by rw [he']; rfl)
    · rintro (d | e)
      · exact Or.inr ⟨d, rfl, Or.inr rfl⟩
      · exact Or.inl rfl
    · rintro (d | e) u hu
      · obtain rfl := Option.some.inj hu
        exact rel_refl _ _ _
      · cases hu
    · exact fun i => by fin_cases i <;> rfl
    · rintro (d | e) hd
      · cases hd
      · have := rel_snd E τ (inr e)
        rcases hends e with rfl | rfl | rfl | rfl
        · exact ⟨0, rel_refl _ _ _⟩
        · exact ⟨0, by simpa [hτ, h₁'] using this⟩
        · exact ⟨1, rel_refl _ _ _⟩
        · exact ⟨1, by simpa [hτ, h₂'] using this⟩
    · have key : circleSetoid E τ ≤
          Setoid.ker (Sum.elim (fun _ => False) fun e => e = e₁ ∨ e = e₁') := by
        refine circleSetoid_le (fun x => ?_) (fun x => ?_) <;> rcases x with d | e
        · rw [hE]
          rfl
        · obtain ⟨e', he', hiff⟩ := hin e
          rw [he']
          exact propext hiff.symm
        · rfl
        · rcases hends e with rfl | rfl | rfl | rfl <;>
            simp [Setoid.ker_def, hτ, h₁, h₁', h₂, h₂', h, eq_comm]
      have hne : ¬ circleSetoid E τ (inr e₁) (inr e₂) := fun hr => by
        simpa [Setoid.ker_def, h, eq_comm] using key hr
      intro i i' hi
      fin_cases i <;> fin_cases i'
      · rfl
      · exact (hne hi).elim
      · exact (hne (rel_symm hi)).elim
      · rfl
  refine (D.numCircles_eq s).trans ?_
  have hl : D.loops = T.loops + (if T.edge (inr e₁) = inr e₁' then 1 else 0) +
    if E₁ (inr e₂) = inr e₂' then 1 else 0 := rfl
  rw [hl]
  split_ifs at c₁ c₂ ⊢ <;> omega

/-- The circles of a state of the two closures of a tangle diagram, counted in the tangle diagram,
are those of the numerator closure for `true` and of the denominator closure for `false`. -/
theorem circles_eq_numCircles (T : TangleB.PD 2 2) (s : Fin T.numCrossings → Bool) :
    circles T s true = (numerator T).numCircles s ∧
      circles T s false = (denominator T).numCircles s :=
  ⟨(numCircles_closeUp T _ _ (by decide) s).symm, (numCircles_closeUp T _ _ (by decide) s).symm⟩

end Published3.Links
