/-
The three-dimensional representation of `sl₂` on the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.Bicategory.PresentedStateTraceSubst
import Canon.Lemmas.KacMoody.FixedPoint.Torsion
import Canon.Lemmas.KacMoody.RankOneThree

/-!
# The three-dimensional representation of `sl₂` on the 2-category of Khovanov and Lauda

The state model of the three-dimensional representation of `sl₂` on Rouquier's 2-category
(`Canon.Lemmas.KacMoody.RankOneThree`) is carried to the 2-category `KacMoody.U` of Khovanov
and Lauda of `sl₂` (one index, weights `ℤ`, simple root `2`, simple coroot the identity,
`Q = 0`, all bubble parameters `1`) along the substitution `KacMoody.imgUA` of Brundan's
theorem, which sends the relations of `U` to relations of Rouquier's 2-category and keeps the
degrees. So the numbers of the states of a given degree are additive invariants of the classes
in the graded split Grothendieck category of `U` as well.

* `KacMoody.RankOne.exists_stateCount_U`: for every integer `c` there is an additive map that
  sends the class `[f{t}]` of a 1-morphism `f` of `U` to the number of the states of degree
  `c - t` of `f`.
* `KacMoody.RankOne.U_classOfShiftedIdem_E_E_shift_injective`: the class of `E E 1_{-2}{t}` is
  the class of `E E 1_{-2}` only if `t = 0`.
* `KacMoody.RankOne.U_classOfShiftedIdem_E_shift_injective`: the class of `E 1_{-2}{t}` is the
  class of `E 1_{-2}` only if `t = 0`; the same holds in Rouquier's 2-category
  (`KacMoody.RankOne.A_classOfShiftedIdem_E_shift_injective`).
-/

namespace KacMoody.RankOne

open CategoryTheory Bicategory PresentedBicategory

variable {k : Type*} [CommRing k]

section Count

/-- The graded dimensions of the three-dimensional representation of `sl₂` on the 2-category
of Khovanov and Lauda of `sl₂` (one index, weights `ℤ`, simple root `2`, simple coroot the
identity, `Q = 0`, all bubble parameters `1`, any symmetrizer): for every integer `c` there is
an additive map from the morphisms from `a` to `b` of the split Grothendieck category of the
shifted 1-morphisms to `k` that sends the class `[f{t}]` to the number of the states of degree
`c - t` of the word `f`. -/
theorem exists_stateCount_U (C : QuantumGroup.CartanDatum Unit)
    (hα : ∀ i j, coroot i (root j) = C.cartan i j)
    (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![C.pairing i i, C.pairing j j] (0 : MvPolynomial (Fin 2) k) (-(2 * C.pairing i j)))
    (a b c : ℤ) :
    letI := U.grading k root coroot (fun _ _ => 0) (fun _ _ => 1) C hα (fun _ => rfl) hQ
    ∃ χ : ((SplitGrothendieck.mk
            (Shifted.mk (U.obj k root coroot (fun _ _ => 0) (fun _ _ => 1) a)) :
          SplitGrothendieck (Shifted (U k root coroot (fun _ _ => 0) (fun _ _ => 1)))) ⟶
        SplitGrothendieck.mk
          (Shifted.mk (U.obj k root coroot (fun _ _ => 0) (fun _ _ => 1) b))) →+ k,
      ∀ (f : U.obj k root coroot (fun _ _ => 0) (fun _ _ => 1) a ⟶
          U.obj k root coroot (fun _ _ => 0) (fun _ _ => 1) b) (t : ℤ),
        χ (SplitGrothendieck.classOfShiftedIdem f t (𝟙 f) (Category.id_comp _)
            (Grading.id_mem _)) =
          ((statesOfDeg (act root) okLabel (ldeg C) a f.1 (c - t)).card : k) := by
  exact exists_stateCount_subst (imgUA k root coroot (fun _ _ => 1))
    (imgUA_mem_cells k root coroot (fun _ _ => 1))
    (subst_imgUA_mem_rel_of_cartanDatum C root coroot hα k (fun _ _ => 0)
      (fun _ => rfl) (fun _ _ => by simp) hQ (fun _ _ => 1)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => rfl) (fun _ _ => 1)
      (fun _ _ _ => by simp))
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C coroot) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) (fun _ => rfl) lam x y)
      (extendedRel_homogeneous hα (fun _ _ => 1) lam x y))
    (imgUA_mem_homogeneousPart (C := C)) loc_mem_states loc_exch stateOp_rel (loc_mem_deg C)
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (invDeg C coroot) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) (fun _ => rfl) lam x y)
      (invRel_homogeneous hα lam x y)) a b c

end Count

section Shift

variable [Nontrivial k]

/-- A word whose states have the degrees `-d` and `d`, one state in each of them, has as many
states of degree `c - t` as of degree `c` for every `c` only if `t = 0`. -/
theorem eq_zero_of_card_statesOfDeg_eq (C : QuantumGroup.CartanDatum Unit) {a : ℤ}
    {x : List (Letter Unit)} {t : ℤ}
    (hdeg : ∀ s, IsState (act root) okLabel a x s →
      labelsDeg (ldeg C) s = -(C.d () : ℤ) ∨ labelsDeg (ldeg C) s = (C.d () : ℤ))
    (h1 : (statesOfDeg (act root) okLabel (ldeg C) a x (C.d () : ℤ)).card = 1)
    (h2 : (statesOfDeg (act root) okLabel (ldeg C) a x (-(C.d () : ℤ))).card = 1)
    (hc : ∀ c : ℤ, ((statesOfDeg (act root) okLabel (ldeg C) a x (c - t)).card : k) =
      ((statesOfDeg (act root) okLabel (ldeg C) a x c).card : k)) : t = 0 := by
  have hd : (0 : ℤ) < (C.d () : ℤ) := by exact_mod_cast C.d_pos ()
  have key : ∀ c : ℤ, (statesOfDeg (act root) okLabel (ldeg C) a x c).card = 1 →
      c - t = -(C.d () : ℤ) ∨ c - t = (C.d () : ℤ) := by
    intro c hcard
    have h3 : (statesOfDeg (act root) okLabel (ldeg C) a x (c - t)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have h4 := hc c
      rw [h0, Finset.card_empty, Nat.cast_zero, hcard, Nat.cast_one] at h4
      exact zero_ne_one h4
    obtain ⟨s, hs⟩ := h3
    obtain ⟨hs1, hs2⟩ := mem_statesOfDeg.1 hs
    rw [← hs2]
    exact hdeg s hs1
  have k1 := key _ h1
  have k2 := key _ h2
  omega

/-- The states of the word `E` at the weight `-2` have the degrees `-d` and `d`. -/
theorem labelsDeg_of_isState_E (C : QuantumGroup.CartanDatum Unit) (s : List (Option Bool))
    (hs : IsState (act root) okLabel (-2 : ℤ) [(1, ())] s) :
    labelsDeg (ldeg C) s = -(C.d () : ℤ) ∨ labelsDeg (ldeg C) s = (C.d () : ℤ) := by
  rcases isState_E_iff.1 hs with ⟨-, c, rfl⟩ | ⟨h0, -⟩
  · cases c <;> simp [labelsDeg, ldeg]
  · omega

/-- The word `E` at the weight `-2` has exactly one state of degree `d`. -/
theorem card_statesOfDeg_E (C : QuantumGroup.CartanDatum Unit) :
    (statesOfDeg (act root) okLabel (ldeg C) (-2 : ℤ) [(1, ())] (C.d () : ℤ)).card = 1 := by
  have hd : (0 : ℤ) < (C.d () : ℤ) := by exact_mod_cast C.d_pos ()
  refine Finset.card_eq_one.2 ⟨[some true, none], ?_⟩
  ext s
  rw [mem_statesOfDeg, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hdeg⟩
    rcases isState_E_iff.1 hs with ⟨-, c, rfl⟩ | ⟨h0, -⟩
    · cases c
      · simp [labelsDeg, ldeg] at hdeg
        omega
      · rfl
    · omega
  · rintro rfl
    exact ⟨isState_E_iff.2 (Or.inl ⟨rfl, true, rfl⟩), by simp [labelsDeg, ldeg]⟩

/-- The word `E` at the weight `-2` has exactly one state of degree `-d`. -/
theorem card_statesOfDeg_E_neg (C : QuantumGroup.CartanDatum Unit) :
    (statesOfDeg (act root) okLabel (ldeg C) (-2 : ℤ) [(1, ())] (-(C.d () : ℤ))).card = 1 := by
  have hd : (0 : ℤ) < (C.d () : ℤ) := by exact_mod_cast C.d_pos ()
  refine Finset.card_eq_one.2 ⟨[some false, none], ?_⟩
  ext s
  rw [mem_statesOfDeg, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hdeg⟩
    rcases isState_E_iff.1 hs with ⟨-, c, rfl⟩ | ⟨h0, -⟩
    · cases c
      · rfl
      · simp [labelsDeg, ldeg] at hdeg
        omega
    · omega
  · rintro rfl
    exact ⟨isState_E_iff.2 (Or.inl ⟨rfl, false, rfl⟩), by simp [labelsDeg, ldeg]⟩

variable (k)

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a nontrivial commutative ring, for
instance a field, with `Q = 0` and all bubble parameters `1`, the 1-morphism `E E 1_{-2}` has
not the class of one of its shifts in the graded split Grothendieck category:
`[E E 1_{-2}{t}] = [E E 1_{-2}]` only if `t = 0`. -/
theorem U_classOfShiftedIdem_E_E_shift_injective (C : QuantumGroup.CartanDatum Unit)
    (hα : ∀ i j, coroot i (root j) = C.cartan i j)
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![C.pairing i i, C.pairing j j] (Q i j) (-(2 * C.pairing i j)))
    (t : ℤ) :
    letI := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
    SplitGrothendieck.classOfShiftedIdem
        (U.E k root coroot Q (fun _ _ => 1) () (-2) 0 rfl ≫
          U.E k root coroot Q (fun _ _ => 1) () 0 2 rfl) t (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) =
      SplitGrothendieck.classOfShiftedIdem
        (U.E k root coroot Q (fun _ _ => 1) () (-2) 0 rfl ≫
          U.E k root coroot Q (fun _ _ => 1) () 0 2 rfl) 0 (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) → t = 0 := by
  obtain rfl : Q = fun _ _ => 0 := funext fun i => funext fun j => hQ0 ()
  intro h
  refine eq_zero_of_card_statesOfDeg_eq (k := k) C (fun s hs => labelsDeg_of_isState_EE C hs)
    (card_statesOfDeg_EE C) (card_statesOfDeg_EE_neg C) (fun c => ?_)
  obtain ⟨χ, hχ⟩ := exists_stateCount_U (k := k) C hα hQ (-2) 2 c
  have h1 := congrArg χ h
  rw [hχ, hχ, sub_zero] at h1
  exact h1

/-- In the 2-category of Khovanov and Lauda of `sl₂` over a nontrivial commutative ring, with
`Q = 0` and all bubble parameters `1`, the 1-morphism `E 1_{-2}` has not the class of one of
its shifts in the graded split Grothendieck category: `[E 1_{-2}{t}] = [E 1_{-2}]` only if
`t = 0`. -/
theorem U_classOfShiftedIdem_E_shift_injective (C : QuantumGroup.CartanDatum Unit)
    (hα : ∀ i j, coroot i (root j) = C.cartan i j)
    (Q : Unit → Unit → MvPolynomial (Fin 2) k) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![C.pairing i i, C.pairing j j] (Q i j) (-(2 * C.pairing i j)))
    (t : ℤ) :
    letI := U.grading k root coroot Q (fun _ _ => 1) C hα hQ0 hQ
    SplitGrothendieck.classOfShiftedIdem
        (U.E k root coroot Q (fun _ _ => 1) () (-2) 0 rfl) t (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) =
      SplitGrothendieck.classOfShiftedIdem
        (U.E k root coroot Q (fun _ _ => 1) () (-2) 0 rfl) 0 (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) → t = 0 := by
  obtain rfl : Q = fun _ _ => 0 := funext fun i => funext fun j => hQ0 ()
  intro h
  refine eq_zero_of_card_statesOfDeg_eq (k := k) C (labelsDeg_of_isState_E C)
    (card_statesOfDeg_E C) (card_statesOfDeg_E_neg C) (fun c => ?_)
  obtain ⟨χ, hχ⟩ := exists_stateCount_U (k := k) C hα hQ (-2) 0 c
  have h1 := congrArg χ h
  rw [hχ, hχ, sub_zero] at h1
  exact h1

/-- In Rouquier's 2-category of `sl₂` over a nontrivial commutative ring, the 1-morphism
`E 1_{-2}` has not the class of one of its shifts in the graded split Grothendieck category:
`[E 1_{-2}{t}] = [E 1_{-2}]` only if `t = 0`. -/
theorem A_classOfShiftedIdem_E_shift_injective (C : QuantumGroup.CartanDatum Unit)
    (hα : ∀ i j, coroot i (root j) = C.cartan i j)
    (hQ : ∀ i j : Unit, i ≠ j → MvPolynomial.IsWeightedHomogeneous
      ![C.pairing i i, C.pairing j j] (0 : MvPolynomial (Fin 2) k) (-(2 * C.pairing i j)))
    (t : ℤ) :
    letI := A.grading k root coroot (fun _ _ => 0) C hα (fun _ => rfl) hQ
    SplitGrothendieck.classOfShiftedIdem
        (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl) t (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) =
      SplitGrothendieck.classOfShiftedIdem
        (A.E k root coroot (fun _ _ => 0) () (-2) 0 rfl) 0 (𝟙 _)
        (Category.id_comp _) (Grading.id_mem _) → t = 0 := by
  intro h
  refine eq_zero_of_card_statesOfDeg_eq (k := k) C (labelsDeg_of_isState_E C)
    (card_statesOfDeg_E C) (card_statesOfDeg_E_neg C) (fun c => ?_)
  obtain ⟨χ, hχ⟩ := exists_stateCount_A (k := k) C hα hQ (-2) 0 c
  have h1 := congrArg χ h
  rw [hχ, hχ, sub_zero] at h1
  exact h1

end Shift

end KacMoody.RankOne
