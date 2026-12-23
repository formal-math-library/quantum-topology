/-
Cyclic lattices on classes pass through slides and lifts of brick webs.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.BrickTransfer
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSlideFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebLift

/-!
# Slides and lifts

Both join each family with exactly one, by steps in which no pair of pigments changes its
characteristic.

## Main results

* `FloerLinks.ClassCyclic.hasGeneratorOn_slid_iff`,
  `FloerLinks.ClassCyclic.hasGeneratorOn_lift_iff`.
-/

open GlFoam GlFoam.FoamBetween GlFoam.Brick LinkPoly.FoamEvaluation MvPolynomial

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {a b : Fin N} {𝓐 : FunctionRing N} {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} {m m' : ℕ}

/-- A step that is a bijection of families, of characteristic zero at `a` and `b`, and that sets
the heights at the brick to those at a brick plus a constant, passes generators. -/
theorem hasGeneratorOn_of_equiv [IsClassRing a b 𝓐] (hab : a ≠ b)
    {W : ℕ → FoamBetween (web H') (web H)} {W' : ℕ → FoamBetween (web H) (web H')}
    (hW : IsStepFoams N p m W)
    (hW' : IsStepFoams N p m' W')
    (hf : (∀ g : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H g.1)) ∨
      ∀ g : HeightFamily H' N, IsFillable (Γ := web H') (familyColouring H' g.1))
    (e : HeightFamily H N ≃ HeightFamily H' N) (r : ℤ × ℤ) (c : ℤ)
    (he : ∀ h x, (∀ q, q ≠ p → (e h).1 x q = h.1 x q) ∧ (e h).1 x p = h.1 x r + c)
    (hs : ∀ h, IsStep p (e h).1 h.1 ∨ IsStep p h.1 (e h).1)
    (huniq : ∀ h h', (IsStep p h'.1 h.1 ∨ IsStep p h.1 h'.1) → h' = e h)
    (heuler : ∀ h, stepEuler p (e h).1 h.1 a b = 0)
    (hH : ∀ h', HasGeneratorOn 𝓐 a b (brickClass a b (h' : HeightFamily H' N)))
    (h₀ : HeightFamily H N) : HasGeneratorOn 𝓐 a b (brickClass a b h₀) := by
  refine (hH (e h₀)).of_step hab hW hW' hf (π := fun γ => e (classFamily γ))
    (fun γ x hxa hxb => Finsupp.ext fun q => ?_) (fun γ => hs _) ?_
    (fun γ h' _ hs' => huniq _ _ hs') (fun γ γ' hs' => ?_) fun γ => heuler _
  · rcases eq_or_ne q p with rfl | hq
    · rw [(he h₀ x).2, (he _ x).2, classFamily_eq γ hxa hxb]
    · rw [(he h₀ x).1 q hq, (he _ x).1 q hq, classFamily_eq γ hxa hxb]
  · exact ((isCoordinate_height r).add (IsCoordinate.const c)).congr fun γ => (he _ a).2
  · exact (e.injective (huniq _ _ hs')).symm

variable {i j : ℤ}

/-- **A slide keeps generators.** -/
theorem hasGeneratorOn_slid_iff [IsClassRing a b 𝓐] (hS : HasStepFoams N)
    (hc : CanSlide H i j) (hab : a ≠ b) (hd : ¬ H (i, j) = H (i, j + 1))
    (fz : (∀ g : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H g.1)) ∨
      ∀ g : HeightFamily (slid H i j) N,
        IsFillable (Γ := web (slid H i j)) (familyColouring (slid H i j) g.1)) :
    (∀ h : HeightFamily H N, HasGeneratorOn 𝓐 a b (brickClass a b h)) ↔
      ∀ h : HeightFamily (slid H i j) N, HasGeneratorOn 𝓐 a b (brickClass a b h) := by
  set m := (H (i, j) - H (i, j + 1)).natAbs
  have hm : 0 < m := by omega
  have hH : slid H i j = H + Finsupp.single (i, j + 1) (m : ℤ) ∨
      H = slid H i j + Finsupp.single (i, j + 1) (m : ℤ) := by
    rcases Int.natAbs_eq (H (i, j) - H (i, j + 1)) with e | e
    · exact Or.inl (congrArg (fun z => H + Finsupp.single (i, j + 1) z) e)
    · refine Or.inr ?_
      rw [slid, copyValue, show H (i, j) - H (i, j + 1) = -(m : ℤ) from e, add_assoc,
        ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, add_zero]
  obtain ⟨W, hW⟩ := hS H (slid H i j) (i, j + 1) m hm hH
  obtain ⟨W', hW'⟩ := hS (slid H i j) H (i, j + 1) m hm hH.symm
  constructor <;> intro h
  · refine hasGeneratorOn_of_equiv hab hW hW' fz.symm (slideEquiv hc).symm (i, j + 2) 0
      (fun g x => ⟨fun q hq => ?_, ?_⟩) (fun g => ?_) (fun g g' hs => ?_) (fun g => ?_) h
    · show copyValue (g.1 x) (i, j + 1) (i, j + 2) q = _
      rw [copyValue_apply, if_neg hq]
    · show copyValue (g.1 x) (i, j + 1) (i, j + 2) (i, j + 1) = _
      rw [copyValue_apply, if_pos rfl, add_zero]
    · obtain ⟨g, rfl⟩ := (slideEquiv hc).surjective g
      rw [Equiv.symm_apply_apply]
      exact isStep_slideEquiv hc g
    · rw [Equiv.eq_symm_apply]
      exact (eq_slideEquiv_of_isStep hc hs).symm
    · obtain ⟨g, rfl⟩ := (slideEquiv hc).surjective g
      rw [Equiv.symm_apply_apply]
      exact stepEuler_slide hc g a b
  · refine hasGeneratorOn_of_equiv hab hW' hW fz (slideEquiv hc) (i, j) 0
      (fun g x => ⟨fun q hq => ?_, ?_⟩) (fun g => (isStep_slideEquiv hc g).symm)
      (fun g g' hs => eq_slideEquiv_of_isStep hc hs.symm) (fun g => ?_) h
    · rw [slideEquiv_apply, copyValue_apply, if_neg hq]
    · rw [slideEquiv_apply, copyValue_apply, if_pos rfl, add_zero]
    · rw [stepEuler_comm fun x q hq => by rw [slideEquiv_apply, copyValue_apply, if_neg hq]]
      exact stepEuler_slide hc g a b

/-- A step of `N` units raises every pigment. -/
theorem eq_add_one_of_isStep {g : HeightFamily H N}
    {g' : HeightFamily (H + Finsupp.single p (N : ℤ)) N}
    (hs : IsStep p g.1 g'.1) (x : Fin N) : g'.1 x p = g.1 x p + 1 := by
  have hcard := Finset.eq_univ_of_card _
    ((card_moved_raise g g' hs).trans (Fintype.card_fin N).symm)
  have := (Finset.eq_univ_iff_forall.1 hcard) x
  exact ((hs x).2).resolve_left (by simpa using this)

/-- **A lift keeps generators.** -/
theorem hasGeneratorOn_lift_iff [IsClassRing a b 𝓐] (hS : HasStepFoams N)
    (hb : IsBounded N H) (hp : IsLow H p) (hab : a ≠ b)
    (fz : (∀ g : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H g.1)) ∨
      ∀ g : HeightFamily (H + Finsupp.single p (N : ℤ)) N,
        IsFillable (Γ := web (H + Finsupp.single p (N : ℤ)))
          (familyColouring (H + Finsupp.single p (N : ℤ)) g.1)) :
    (∀ h : HeightFamily H N, HasGeneratorOn 𝓐 a b (brickClass a b h)) ↔
      ∀ h : HeightFamily (H + Finsupp.single p (N : ℤ)) N,
        HasGeneratorOn 𝓐 a b (brickClass a b h) := by
  have hN : 0 < N := a.pos
  obtain ⟨W, hW⟩ := hS H (H + Finsupp.single p (N : ℤ)) p N hN (Or.inl rfl)
  obtain ⟨W', hW'⟩ := hS (H + Finsupp.single p (N : ℤ)) H p N hN (Or.inr rfl)
  set L := liftEquiv (N := N) hp hb
  have hoff : ∀ g x, ∀ q, q ≠ p → (L g).1 x q = g.1 x q := fun g x q hq => by
    simp [L, liftEquiv, Finsupp.single_eq_of_ne hq]
  have hstep : ∀ g, IsStep p g.1 (L g).1 := fun g x =>
    ⟨hoff g x, Or.inr (by simp [L, liftEquiv])⟩
  have huniq : ∀ g g', (IsStep p g.1 g'.1 ∨ IsStep p g'.1 g.1) → g' = L g := fun g g' hs => by
    have hs := isStep_of_or hN rfl g g' hs
    refine Subtype.ext (funext fun x => Finsupp.ext fun q => ?_)
    rcases eq_or_ne q p with rfl | hq
    · rw [eq_add_one_of_isStep hs]
      simp [L, liftEquiv]
    · rw [(hs x).1 q hq, hoff g x q hq]
  have heuler : ∀ g, stepEuler p g.1 (L g).1 a b = 0 := fun g =>
    stepEuler_eq_zero_of_card (card_moved_raise g (L g) (hstep g)) a b
  constructor <;> intro h
  · refine hasGeneratorOn_of_equiv hab hW hW' fz.symm L.symm p (-1)
      (fun g x => ⟨fun q hq => ?_, ?_⟩) (fun g => ?_) (fun g g' hs => ?_) (fun g => ?_) h
    · simp [L, liftEquiv, Finsupp.single_eq_of_ne hq]
    · simp [L, liftEquiv]
    · obtain ⟨g, rfl⟩ := L.surjective g
      rw [Equiv.symm_apply_apply]
      exact Or.inl (hstep g)
    · rw [Equiv.eq_symm_apply]
      exact (huniq _ _ hs).symm
    · obtain ⟨g, rfl⟩ := L.surjective g
      rw [Equiv.symm_apply_apply]
      exact heuler g
  · refine hasGeneratorOn_of_equiv hab hW' hW fz L p 1 (fun g x => ⟨hoff g x, ?_⟩)
      (fun g => Or.inr (hstep g)) (fun g g' hs => huniq g g' hs.symm) (fun g => ?_) h
    · simp [L, liftEquiv]
    · rw [stepEuler_comm (hoff g)]
      exact heuler g

end FloerLinks.ClassCyclic
