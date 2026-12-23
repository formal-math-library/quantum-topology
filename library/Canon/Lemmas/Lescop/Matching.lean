/-
Matchings of crossings and faces when one face is cut in two by a new face with two sides.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring

/-!
# Matchings when a face is cut in two

A state of the potential function matches the crossings of a diagram with the faces other than two
excluded ones.  A second Reidemeister move cuts a face `F` in two, `none` and `some F` in
`Option Q`, and adds a further face with two sides and two crossings.  A matching of the old faces
extends in exactly one way with an extra crossing matched to one half of `F`.

## Main results

* `Lescop.isMatching_getD_iff`: the matchings of the merged faces are those of the cut faces with
  one more point sent to a half of `F`, each arising once.
* `Lescop.isMatching_bigon`: a matching that also covers the face with two sides sends one of the
  two extra points to it.
-/

namespace Lescop

/-- The map `g` matches its domain with the points of its codomain other than `A` and `B`. -/
def IsMatching {C K : Type*} (g : C → K) (A B : K) : Prop :=
  (∀ c, g c ≠ A ∧ g c ≠ B) ∧ Function.Injective g ∧ ∀ k, k = A ∨ k = B ∨ ∃ c, g c = k

variable {C Q : Type*}

/-- The matchings of the merged points are the matchings of the cut points with one more element
sent to one of the two halves of `F`, and exactly one half occurs. -/
theorem isMatching_getD_iff (F : Q) (g : C → Option Q) (A B : Option Q)
    (hAB : IsMatching (fun c => (g c).getD F) (A.getD F) (B.getD F) → A.getD F ≠ B.getD F) :
    (IsMatching (fun c => (g c).getD F) (A.getD F) (B.getD F) ↔
      IsMatching (fun o : Option C => o.elim none g) A B ∨
        IsMatching (fun o : Option C => o.elim (some F) g) A B) ∧
    ¬ (IsMatching (fun o : Option C => o.elim none g) A B ∧
        IsMatching (fun o : Option C => o.elim (some F) g) A B) := by
  have hfib : ∀ k k' : Option Q, k.getD F = k'.getD F → k = k' ∨
      (k = none ∧ k' = some F) ∨ (k = some F ∧ k' = none) := by
    intro k k' h
    cases k <;> cases k' <;> simp_all
  have hback : ∀ z, z = none ∨ z = some F →
      IsMatching (fun o : Option C => o.elim z g) A B →
        IsMatching (fun c => (g c).getD F) (A.getD F) (B.getD F) := by
    rintro z hz ⟨hav, hinj, hcov⟩
    have hne : ∀ c, g c ≠ z := fun c h => by simpa using hinj (a₁ := some c) (a₂ := none) h
    have hzA : z ≠ A := (hav none).1
    have hzB : z ≠ B := (hav none).2
    have hcA : ∀ c, g c ≠ A := fun c => (hav (some c)).1
    have hcB : ∀ c, g c ≠ B := fun c => (hav (some c)).2
    refine ⟨fun c => ⟨fun h => ?_, fun h => ?_⟩, fun c c' h => ?_, fun f => ?_⟩
    · rcases hfib _ _ h with h' | ⟨h', h''⟩ | ⟨h', h''⟩
      · exact hcA c h'
      · rcases hz with rfl | rfl
        · exact hne c h'
        · exact hzA h''.symm
      · rcases hz with rfl | rfl
        · exact hzA h''.symm
        · exact hne c h'
    · rcases hfib _ _ h with h' | ⟨h', h''⟩ | ⟨h', h''⟩
      · exact hcB c h'
      · rcases hz with rfl | rfl
        · exact hne c h'
        · exact hzB h''.symm
      · rcases hz with rfl | rfl
        · exact hzB h''.symm
        · exact hne c h'
    · rcases hfib _ _ h with h' | ⟨h', h''⟩ | ⟨h', h''⟩
      · exact Option.some.inj (hinj (a₁ := some c) (a₂ := some c') h')
      · rcases hz with rfl | rfl
        · exact absurd h' (hne c)
        · exact absurd h'' (hne c')
      · rcases hz with rfl | rfl
        · exact absurd h'' (hne c')
        · exact absurd h' (hne c)
    · obtain ⟨k, hk, hkz⟩ : ∃ k : Option Q, k.getD F = f ∧ k ≠ z := by
        by_cases h : some f = z
        · refine ⟨none, ?_, fun h' => ?_⟩
          · rcases hz with rfl | rfl
            · simp at h
            · exact (Option.some.inj h).symm
          · simp [← h] at h'
        · exact ⟨some f, rfl, h⟩
      rcases hcov k with rfl | rfl | ⟨o, rfl⟩
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · cases o with
        | none => exact absurd rfl hkz
        | some c => exact Or.inr (Or.inr ⟨c, hk⟩)
  refine ⟨⟨fun h => ?_, fun h => h.elim (hback none (Or.inl rfl))
    (hback (some F) (Or.inr rfl))⟩, ?_⟩
  · have hne := hAB h
    obtain ⟨hav, hinj, hcov⟩ := h
    -- the half of `F` that is taken
    obtain ⟨k₀, hk₀F, hk₀⟩ : ∃ k₀ : Option Q, k₀.getD F = F ∧
        (k₀ = A ∨ k₀ = B ∨ ∃ c, g c = k₀) := by
      rcases hcov F with h | h | ⟨c, h⟩
      · exact ⟨A, h.symm, Or.inl rfl⟩
      · exact ⟨B, h.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨g c, h, Or.inr (Or.inr ⟨c, rfl⟩)⟩
    have huniq : ∀ k : Option Q, (k = A ∨ k = B ∨ ∃ c, g c = k) → k.getD F = F → k = k₀ := by
      intro k hk hkF
      rcases hk with rfl | rfl | ⟨c, rfl⟩ <;> rcases hk₀ with rfl | rfl | ⟨c', rfl⟩
      · rfl
      · exact absurd (hkF.trans hk₀F.symm) hne
      · exact absurd (hk₀F.trans hkF.symm) (hav c').1
      · exact absurd (hk₀F.trans hkF.symm) hne
      · rfl
      · exact absurd (hk₀F.trans hkF.symm) (hav c').2
      · exact absurd (hkF.trans hk₀F.symm) (hav c).1
      · exact absurd (hkF.trans hk₀F.symm) (hav c).2
      · exact congrArg g (hinj (hkF.trans hk₀F.symm))
    have key : ∀ z, z.getD F = F → z ≠ k₀ → IsMatching (fun o : Option C => o.elim z g) A B := by
      intro z hzF hz
      refine ⟨fun o => ?_, fun o o' h => ?_, fun k => ?_⟩
      · cases o with
        | none =>
          exact ⟨fun h => hz (huniq z (Or.inl h) hzF),
            fun h => hz (huniq z (Or.inr (Or.inl h)) hzF)⟩
        | some c =>
          exact ⟨fun h => (hav c).1 (congrArg (Option.getD · F) h),
            fun h => (hav c).2 (congrArg (Option.getD · F) h)⟩
      · cases o with
        | none => cases o' with
          | none => rfl
          | some c => exact absurd (huniq z (Or.inr (Or.inr ⟨c, h.symm⟩)) hzF) hz
        | some c => cases o' with
          | none => exact absurd (huniq z (Or.inr (Or.inr ⟨c, h⟩)) hzF) hz
          | some c' => exact congrArg some (hinj (congrArg (Option.getD · F) h))
      · by_cases hkF : k.getD F = F
        · by_cases hkz : k = z
          · exact Or.inr (Or.inr ⟨none, hkz.symm⟩)
          · have hk : k = k₀ := by
              have hF2 : ∀ j : Option Q, j.getD F = F → j = none ∨ j = some F := by
                intro j hj
                cases j with
                | none => exact Or.inl rfl
                | some q => exact Or.inr (congrArg some hj)
              rcases hF2 k hkF with rfl | rfl <;> rcases hF2 z hzF with rfl | rfl <;>
                rcases hF2 k₀ hk₀F with rfl | rfl <;>
                first | rfl | exact absurd rfl hkz | exact absurd rfl hz
            rcases hk₀ with h | h | ⟨c, h⟩
            · exact Or.inl (hk.trans h)
            · exact Or.inr (Or.inl (hk.trans h))
            · exact Or.inr (Or.inr ⟨some c, h.trans hk.symm⟩)
        · obtain ⟨k', hk', hkk'⟩ : ∃ k', (k' = A ∨ k' = B ∨ ∃ c, g c = k') ∧
              k'.getD F = k.getD F := by
            rcases hcov (k.getD F) with h | h | ⟨c, h⟩
            · exact ⟨A, Or.inl rfl, h.symm⟩
            · exact ⟨B, Or.inr (Or.inl rfl), h.symm⟩
            · exact ⟨g c, Or.inr (Or.inr ⟨c, rfl⟩), h⟩
          rcases hfib k' k hkk' with rfl | ⟨-, h⟩ | ⟨-, h⟩
          · rcases hk' with h | h | ⟨c, h⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr ⟨some c, h⟩)
          all_goals simp [h] at hkF
    by_cases hk : k₀ = none
    · exact Or.inr (key (some F) rfl (by simp [hk]))
    · exact Or.inl (key none rfl (Ne.symm hk))
  · rintro ⟨⟨hav, hinj, -⟩, -, -, hcov⟩
    rcases hcov none with h | h | ⟨o, h⟩
    · exact (hav none).1 h
    · exact (hav none).2 h
    · cases o with
      | none => simp at h
      | some c => exact absurd (hinj (a₁ := some c) (a₂ := none) h) (by simp)

/-- The matchings of the faces of a diagram with a face with two sides, `none`, and two crossings
sent to `z₁` and `z₂`: one of the two covers `none`, and the other one is the extra point of a
matching of the remaining faces. -/
theorem isMatching_bigon (g : C → Option Q) (A B : Option Q) (z₁ z₂ : Option (Option Q)) :
    IsMatching (fun o : Option (Option C) => o.elim z₁ fun o' => o'.elim z₂ fun c => some (g c))
        (some A) (some B) ↔
      (z₁ = none ∧ ∃ z, z₂ = some z ∧ IsMatching (fun o : Option C => o.elim z g) A B) ∨
        (z₂ = none ∧ ∃ z, z₁ = some z ∧ IsMatching (fun o : Option C => o.elim z g) A B) := by
  constructor
  · rintro ⟨hav, hinj, hcov⟩
    rcases hcov none with h | h | ⟨o, ho⟩
    · simp at h
    · simp at h
    rcases o with _ | _ | c
    · obtain ⟨z, hz⟩ : ∃ z, z₂ = some z := by
        cases z₂ with
        | none => simpa using hinj (a₁ := none) (a₂ := some none) ho
        | some z => exact ⟨z, rfl⟩
      refine Or.inl ⟨ho, z, hz, fun o => ?_, fun o o' h => ?_, fun k => ?_⟩
      · have := hav (some o)
        cases o <;> simp_all
      · have := hinj (a₁ := some o) (a₂ := some o')
        cases o <;> cases o' <;> simp_all
      · rcases hcov (some k) with h | h | ⟨o, h⟩
        · exact Or.inl (Option.some.inj h)
        · exact Or.inr (Or.inl (Option.some.inj h))
        · subst ho hz
          rcases o with _ | _ | c
          · simp at h
          · exact Or.inr (Or.inr ⟨none, Option.some.inj h⟩)
          · exact Or.inr (Or.inr ⟨some c, Option.some.inj h⟩)
    · obtain ⟨z, hz⟩ : ∃ z, z₁ = some z := by
        cases z₁ with
        | none => simpa using hinj (a₁ := some none) (a₂ := none) ho
        | some z => exact ⟨z, rfl⟩
      refine Or.inr ⟨ho, z, hz, fun o => ?_, fun o o' h => ?_, fun k => ?_⟩
      · cases o with
        | none =>
          have := hav none
          simp_all
        | some c =>
          have := hav (some (some c))
          simp_all
      · have h' := hinj (a₁ := o.elim none fun c => some (some c))
          (a₂ := o'.elim none fun c => some (some c))
        cases o <;> cases o' <;> simp_all
      · rcases hcov (some k) with h | h | ⟨o, h⟩
        · exact Or.inl (Option.some.inj h)
        · exact Or.inr (Or.inl (Option.some.inj h))
        · subst ho hz
          rcases o with _ | _ | c
          · exact Or.inr (Or.inr ⟨none, Option.some.inj h⟩)
          · simp at h
          · exact Or.inr (Or.inr ⟨some c, Option.some.inj h⟩)
    · simp at ho
  · rintro (⟨rfl, z, rfl, hav, hinj, hcov⟩ | ⟨rfl, z, rfl, hav, hinj, hcov⟩)
    · refine ⟨fun o => ?_, fun o o' h => ?_, fun k => ?_⟩
      · rcases o with _ | _ | c
        · simp
        · simpa using hav none
        · simpa using hav (some c)
      · rcases o with _ | o <;> rcases o' with _ | o'
        · rfl
        · cases o' <;> simp at h
        · cases o <;> simp at h
        · refine congrArg some (hinj ?_)
          cases o <;> cases o' <;> simp_all
      · cases k with
        | none => exact Or.inr (Or.inr ⟨none, rfl⟩)
        | some k =>
          rcases hcov k with h | h | ⟨o, h⟩
          · exact Or.inl (congrArg some h)
          · exact Or.inr (Or.inl (congrArg some h))
          · exact Or.inr (Or.inr ⟨some o, by cases o <;> simp_all⟩)
    · refine ⟨fun o => ?_, fun o o' h => ?_, fun k => ?_⟩
      · rcases o with _ | _ | c
        · simpa using hav none
        · simp
        · simpa using hav (some c)
      · have e : ∀ (o o' : Option C), o.elim z g = o'.elim z g → o = o' := fun _ _ h => hinj h
        rcases o with _ | _ | c <;> rcases o' with _ | _ | c'
        · rfl
        · simp at h
        · simpa using e none (some c') (by simpa using h)
        · simp at h
        · rfl
        · simp at h
        · simpa using e (some c) none (by simpa using h)
        · simp at h
        · simpa using e (some c) (some c') (by simpa using h)
      · cases k with
        | none => exact Or.inr (Or.inr ⟨some none, rfl⟩)
        | some k =>
          rcases hcov k with h | h | ⟨o, h⟩
          · exact Or.inl (congrArg some h)
          · exact Or.inr (Or.inl (congrArg some h))
          · cases o with
            | none => exact Or.inr (Or.inr ⟨none, congrArg some h⟩)
            | some c => exact Or.inr (Or.inr ⟨some (some c), congrArg some h⟩)

end Lescop
