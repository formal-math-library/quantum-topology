/-
The splitting of a smoothing into empty smoothings and the delooping isomorphism.
-/
import Canon.Lemmas.StatementNotions.Mutation.Delooping
import Canon.Published3.Khovanov.Delooping

/-!
# Two ways to replace the loops of a smoothing

The delooping isomorphism replaces every loop of a smoothing by two shifted empty smoothings, with
disks for its components.  The splitting that keeps the matrices with entries in `𝔽₂` is the
delooping isomorphism followed by a change of basis, whose entries are powers of the sphere with
three dots.  For a smoothing with at most one loop nothing is changed.

## Main results

* `Published3.Links.DeloopingSplit.sum_evenCoeff_comp`: the change of basis is its own inverse.
* `Published3.Links.DeloopingSplit.splitDown_eq`, `Published3.Links.DeloopingSplit.splitUp_eq`: the
  splitting is the delooping isomorphism followed by this change of basis.
* `Published3.Links.DeloopingSplit.split_eq_of_card_le_one`: for at most one loop they agree.
-/

open CategoryTheory BarNatan KhovanovB.Wehrli

namespace Published3.Links.DeloopingSplit

variable (O : Smoothing 0) (m : ℤ)

/-- A smoothing without boundary points has no arcs. -/
theorem arcsOf_eq : Delooping.arcsOf O = Smoothing.circles 0 := by
  have h : O.pair = (Smoothing.circles 0).pair := funext fun i => i.elim0
  obtain ⟨pair, _, _, _, _⟩ := O
  obtain rfl : pair = (Smoothing.circles 0).pair := h
  rfl

/-- The change of basis is its own inverse. -/
theorem sum_evenCoeff_comp (P R : Finset O.Loop) :
    ∑ Q, evenCoeff P Q ≫ evenCoeff Q R = if P = R then 𝟙 _ else 0 := by
  refine evalMatrix_injective (Matrix.ext fun x y => ?_)
  have h := congrFun (congrFun (evenMatrix_mul_self O rootVar) P) R
  rw [Matrix.mul_apply] at h
  rw [evalMatrix_sum, Matrix.sum_apply]
  refine (Finset.sum_congr rfl fun Q _ => ?_).trans (h.trans ?_)
  · rw [evalMatrix_comp, Matrix.mul_apply, sum_states_empty, evalMatrix_evenCoeff,
      evalMatrix_evenCoeff]
  · obtain rfl : x = y := Subsingleton.elim _ _
    split_ifs with hPR
    · rw [hPR, Matrix.one_apply_eq, evalMatrix_id, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hPR, evalMatrix_zero, Matrix.zero_apply]

variable {O}

/-- The disks on the loops, with values in the empty smoothing. -/
theorem homMk_disksDown (O₀ : Smoothing 0) [IsEmpty O₀.Loop] (h : O₀ = Smoothing.circles 0)
    (S : Finset O.Loop) : CobEll.homMk (Delooping.loopCaps O O₀ S) ≫
      eqToHom (congrArg CobEll.of h) = CobEll.homMk (disksDown O S) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  have hd : ∀ x : Port O (Smoothing.circles 0), (Delooping.loopCaps O _ S).dots x =
      (disksDown O S).dots x := by
    rintro (i | l | l)
    exacts [i.elim0, rfl, isEmptyElim l]
  exact congrArg CobEll.homMk (DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) hd rfl)

/-- The disks under the loops, starting from the empty smoothing. -/
theorem homMk_disksUp (O₀ : Smoothing 0) [IsEmpty O₀.Loop] (h : O₀ = Smoothing.circles 0)
    (S : Finset O.Loop) : eqToHom (congrArg CobEll.of h.symm) ≫
      CobEll.homMk (Delooping.loopCups O O₀ S) = CobEll.homMk (disksUp O S) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  have hd : ∀ x : Port (Smoothing.circles 0) O, (Delooping.loopCups O _ S).dots x =
      (disksUp O S).dots x := by
    rintro (i | l | l)
    exacts [i.elim0, isEmptyElim l, rfl]
  exact congrArg CobEll.homMk (DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) hd rfl)

/-- The components of the delooping isomorphism at the smoothing `O{m}`. -/
theorem delooping_apply (Q : Finset O.Loop) :
    (delooping (⟨Unit, fun _ => (O, m)⟩ : Mat_ (ShiftedEll 0))).hom () ⟨(), Q⟩ =
        Delooping.projection (O, m) Q ∧
      (delooping (⟨Unit, fun _ => (O, m)⟩ : Mat_ (ShiftedEll 0))).inv ⟨(), Q⟩ () =
        Delooping.inclusion (O, m) Q :=
  ⟨(dif_pos rfl).trans (Category.id_comp _), (dif_pos rfl).trans (Category.comp_id _)⟩

/-- **The projections of the splitting** are those of the delooping isomorphism, at the smoothing
`O{m}`, followed by the change of basis. -/
theorem splitDown_eq (P : Finset O.Loop) :
    splitDown O P = ∑ Q : Finset O.Loop,
      ((delooping (⟨Unit, fun _ => (O, m)⟩ : Mat_ (ShiftedEll 0))).hom () ⟨(), Q⟩).1 ≫
        eqToHom (congrArg CobEll.of (arcsOf_eq O)) ≫ evenCoeff Q P := by
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [← homMk_disksDown _ (arcsOf_eq O), Category.assoc, (delooping_apply m Q).1]
  rfl

/-- **The inclusions of the splitting** are those of the delooping isomorphism, at the smoothing
`O{m}`, preceded by the change of basis. -/
theorem splitUp_eq (P : Finset O.Loop) :
    splitUp O P = ∑ Q : Finset O.Loop, evenCoeff P Q ≫
      eqToHom (congrArg CobEll.of (arcsOf_eq O).symm) ≫
        ((delooping (⟨Unit, fun _ => (O, m)⟩ : Mat_ (ShiftedEll 0))).inv ⟨(), Q⟩ ()).1 := by
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [← homMk_disksUp _ (arcsOf_eq O), (delooping_apply m Q).2]
  rfl

/-- For at most one loop the change of basis is the identity. -/
theorem evenCoeff_of_card_le_one (h : Fintype.card O.Loop ≤ 1) (P Q : Finset O.Loop) :
    evenCoeff P Q = if P = Q then 𝟙 _ else 0 := by
  have hPQ : Q ⊆ P ∧ Even (P \ Q).card ↔ P = Q := by
    refine ⟨fun ⟨h1, h2⟩ => (h1.antisymm (Finset.sdiff_eq_empty_iff_subset.1 ?_)).symm, ?_⟩
    · have h3 := Finset.card_le_univ (P \ Q)
      rw [← Finset.card_eq_zero]
      obtain ⟨k, hk⟩ := h2
      omega
    · rintro rfl
      simp
  rw [evenCoeff, if_congr hPQ rfl rfl]
  split_ifs with hP
  · rw [hP, Finset.sdiff_self, Finset.card_empty]
    exact CobEll.scalar_zero
  · rfl

/-- **For at most one loop** the splitting is the delooping isomorphism. -/
theorem split_eq_of_card_le_one (h : Fintype.card O.Loop ≤ 1) (P : Finset O.Loop) :
    splitDown O P =
        ((delooping (⟨Unit, fun _ => (O, m)⟩ : Mat_ (ShiftedEll 0))).hom () ⟨(), P⟩).1 ≫
          eqToHom (congrArg CobEll.of (arcsOf_eq O)) ∧
      splitUp O P = eqToHom (congrArg CobEll.of (arcsOf_eq O).symm) ≫
        ((delooping (⟨Unit, fun _ => (O, m)⟩ : Mat_ (ShiftedEll 0))).inv ⟨(), P⟩ ()).1 := by
  constructor
  · rw [splitDown_eq m, Fintype.sum_eq_single P fun Q hQ => by
      rw [evenCoeff_of_card_le_one h, if_neg hQ, Limits.comp_zero, Limits.comp_zero],
      evenCoeff_of_card_le_one h, if_pos rfl, Category.comp_id]
  · rw [splitUp_eq m, Fintype.sum_eq_single P fun Q hQ => by
      rw [evenCoeff_of_card_le_one h, if_neg hQ.symm, Limits.zero_comp],
      evenCoeff_of_card_le_one h, if_pos rfl, Category.id_comp]

end Published3.Links.DeloopingSplit
