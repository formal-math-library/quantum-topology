/-
The link relations for numbered Jacobi diagrams and for diagrams with lists of legs.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.Stu

/-!
# Attaching a leg at another leg

The operation of the link relations, which attaches one leg at the edge of another one, is the same
for the numbered Jacobi diagrams of the proofs and for the official diagrams, with lists of legs, up
to the cyclic order at the new vertex.

## Main statements

* `Published2.Links.Jacobi.Matching.graft`: attaching a leg at another one.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {X : Skeleton} {C : Type} {T : TangleDiagram (X.Component ⊕ C)} {D : JacobiDiagram X C}
  {p q : T.L}

/-- The legs that are not attached keep their colours. -/
theorem colour_graft (D : JacobiDiagram X C) {a b : Fin D.numLegs} (hab : b ≠ a)
    {c : Fin D.numLegs} (hc : c ≠ a) (h : (if a < c then (c : ℕ) - 1 else c) < D.numLegs - 1) :
    (D.graft a b hab).colour ⟨if a < c then c - 1 else c, h⟩ = D.colour c := by
  refine congrArg D.colour (Fin.ext ?_)
  have := Fin.val_ne_of_ne hc
  simp only [Fin.lt_def]
  split_ifs <;> omega

/-- Merging two legs is attaching the second one at the first one, with the other cyclic order at
the new vertex. -/
theorem Matching.graft (m : Matching T D) (hpq : p ≠ q) {a b : Fin D.numLegs}
    (ha : m.leg q = .inr a) (hb : m.leg p = .inr b) (hab : b ≠ a) :
    Nonempty (Matching ((T.fuse p q hpq).swapSlots none 0 1) (D.graft a b hab)) := by
  let D' := D.graft a b hab
  let f : D.Ends ⊕ Fin 2 → D'.Ends := D.graftEnd a b hab
  obtain ⟨E, hE, hv, h₀, h₁, h₂, hp, hl⟩ := m.exists_equiv_fuse (D' := D') hpq (f := f)
    (D.graftEnd_bijective a b hab) (D.mate_graft a b hab)
  let s : Equiv.Perm (HalfEdge (Option T.V) {l : T.L // l ≠ q}) :=
    Equiv.swap (.inl (none, 0)) (.inl (none, 1))
  have hs : ∀ x, s (s x) = x := Equiv.swap_apply_self _ _
  have hsl : ∀ l, s (.inr l) = .inr l := fun l =>
    Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
  have hs₂ : s (.inl (none, 2)) = .inl (none, 2) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hsv : ∀ v i, s (.inl (some v, i)) = .inl (some v, i) := fun v i =>
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  refine nonempty_of_equiv (T := (T.fuse p q hpq).swapSlots none 0 1) (D := D') (s.trans E)
    ((Equiv.optionCongr m.vertex).trans finSuccEquivLast.symm) (fun v i => ?_) (fun x => ?_)
    (fun y => ?_) fun c l h => ?_
  · rcases v with _ | v
    · fin_cases i
      · refine (congrArg E (Equiv.swap_apply_left _ _)).trans (h₁.trans ?_)
        rw [ha]
        exact dif_pos rfl
      · exact (congrArg E (Equiv.swap_apply_right _ _)).trans h₀
      · refine (congrArg E hs₂).trans (h₂.trans ?_)
        rw [hb]
        exact (dif_neg hab).trans (if_pos rfl)
    · exact (congrArg E (hsv v i)).trans ((hv v i).trans (congrArg (fun w => Sum.inl (w, i))
          (finSuccEquivLast_symm_some (m.vertex v)).symm))
  · exact (hE (s x)).trans (congrArg E (hs _).symm)
  · have hy : ∀ l j, m.leg l = .inr j → l ∉ T.legs (.inl y) := fun l j hj h => by
      have := m.mem_legs.1 h
      rw [hj] at this
      cases this
    refine (List.map_congr_left fun l _ => congrArg E (hsl l)).trans
      ((map_filterMap_ne hl (hy p b hb) (hy q a ha)).trans ?_)
    refine List.ext_getElem (by simp [m.length_legs]; rfl) fun i h h' => ?_
    simp only [List.getElem_map, List.getElem_ofFn, m.leg_getElem]
    rfl
  · obtain ⟨l', h', e⟩ := List.mem_filterMap.1 h
    have hq : l' ≠ q := fun hq => by simp [hq] at e
    rw [dif_pos hq] at e
    cases e
    obtain ⟨j, hj, rfl⟩ := m.exists_leg_eq_inr h'
    have hja : j ≠ a := fun e => hq (m.leg.injective (by rw [hj, ha, e]))
    have hlt : (if a < j then (j : ℕ) - 1 else j) < D.numLegs - 1 := by
      have := j.2; have := a.2; have := Fin.val_ne_of_ne hja
      simp only [Fin.lt_def]
      split_ifs <;> omega
    refine ⟨⟨if a < j then j - 1 else j, hlt⟩, (congrArg E (hsl _)).trans ?_,
      colour_graft D hab hja hlt⟩
    by_cases hl' : l' = p
    · subst hl'
      obtain rfl : b = j := Sum.inr_injective (hb.symm.trans hj)
      exact hp
    · refine (hl l' hq hl').trans ?_
      rw [hj]
      exact (dif_neg hja).trans (if_neg fun e => hl' (m.leg.injective (by rw [hj, hb, e])))

end Published2.Links.Jacobi
