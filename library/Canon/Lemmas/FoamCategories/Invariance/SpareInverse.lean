/-
Rickard complexes are invertible where a label n stands to the right.
-/
import Canon.Lemmas.FoamCategories.Invariance.Inverse
import Canon.Lemmas.FoamCategories.Complexes.Conjugation

/-!
# Invertible Rickard complexes

If opposite Rickard complexes commute along the raising thin letters right of their node, they are
inverse at every weight with a label `n` further right, as at unbounded weights everything is
killed.

## Main results

* `FoamCat.nonempty_killedCrossingPair_of_spare`: the composite of opposite complexes.
* `FoamCat.exists_inverse_killedRickard`: a Rickard complex is invertible.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

variable (k n m) in
/-- Opposite Rickard complexes commute along the raising thin letters right of their node. -/
abbrev CrossingPairsCommute : Prop :=
  ∀ (i j : Fin (m - 1)) (inverse : Bool), (i : ℕ) < j →
    ∀ (nu nu' : Fin m → ℤ) (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] nu = nu'),
      CommutesAlong (killedCrossingPair k n i inverse nu) (killedCrossingPair k n i inverse nu')
        (killedWord n [((1 : ℤˣ), j)] nu nu' hl 0)

/-- The identity of an unbounded weight is killed. -/
theorem not_unitSurvives_of_not_isBounded {lam : Fin m → ℤ} (h : ¬ IsBounded n lam) :
    ¬ UnitSurvives k n lam := fun h0 =>
  h0 0 (id_objectQuotient_eq_zero ⟨_, 0, ⟨[], [], rfl, h⟩, rfl⟩)

/-- **Opposite Rickard complexes are inverse** where a label `n` stands to the right. -/
theorem nonempty_killedCrossingPair_of_spare (hcomm : CrossingPairsCommute k n m)
    (i : Fin (m - 1)) (inverse : Bool) (lam : Fin m → ℤ) (r : Fin m) (hr : (i : ℕ) + 1 < r)
    (hlam : lam r = n) :
    Nonempty (HomotopyEquiv (killedCrossingPair k n i inverse lam).1
      (identityComplex (killedWeight n lam)).1) := by
  by_cases hb : IsBounded n lam
  swap
  · exact nonempty_homotopyEquiv_of_not_unitSurvives lam (not_unitSurvives_of_not_isBounded hb) _ _
  let l : List ℕ := List.ofFn fun x => (lam x).toNat
  have hll : l.length = m := by simp [l]
  let A := l.take i
  let cs := (l.drop ((i : ℕ) + 2)).take ((r : ℕ) - ((i : ℕ) + 2))
  let B := l.drop ((r : ℕ) + 1)
  have hi : (i : ℕ) + 1 < m := by omega
  have hA : A.length = i := by simp [A, hll]; omega
  have hsplit : A ++ l[(i : ℕ)] :: l[(i : ℕ) + 1] :: cs ++ n :: B = l := by
    have hn : l[(r : ℕ)] = n := by simp [l, hlam]
    refine Eq.trans ?_ (List.take_append_drop i l)
    rw [List.drop_eq_getElem_cons (by omega : (i : ℕ) < l.length),
      List.drop_eq_getElem_cons (by omega : (i : ℕ) + 1 < l.length)]
    have hd : cs ++ n :: B = l.drop ((i : ℕ) + 2) := by
      refine Eq.trans ?_ (List.take_append_drop ((r : ℕ) - ((i : ℕ) + 2)) _)
      rw [List.drop_drop, show (i : ℕ) + 2 + ((r : ℕ) - ((i : ℕ) + 2)) = r by omega,
        List.drop_eq_getElem_cons (by omega : (r : ℕ) < l.length), hn]
    simp [A, hd]
  have hw : lam = fun x : Fin m => (((A ++ l[(i : ℕ)] :: l[(i : ℕ) + 1] :: cs ++ n :: B).getD x 0 :
      ℕ) : ℤ) := by
    funext x
    rw [hsplit]
    simp [l, List.getD_eq_getElem?_getD, (hb x).1]
  rw [hw]
  refine nonempty_killedCrossingPair_identity i inverse A cs B _ _ hA (by rw [hsplit, hll]) ?_
    fun j hj => hcomm i j inverse hj
  rw [hsplit]
  intro c hc
  obtain ⟨x, rfl⟩ := List.mem_ofFn.1 hc
  have := (hb x).2
  omega

/-- **A Rickard complex is invertible** where a label `n` stands to the right. -/
theorem nonempty_killedRickard_inverse (hcomm : CrossingPairsCommute k n m)
    (i : Fin (m - 1)) (inverse : Bool) {lam mu : Fin m → ℤ} (h : glReflect i lam = mu)
    (h' : glReflect i mu = lam) (r : Fin m) (hr : (i : ℕ) + 1 < r) (hlam : lam r = n) :
    Nonempty (HomotopyEquiv
      (hcompComplex (killedRickard (k := k) n i lam mu h inverse)
        (killedRickard n i mu lam h' (!inverse))).1 (identityComplex (killedWeight n lam)).1) := by
  subst h
  exact nonempty_killedCrossingPair_of_spare hcomm i inverse lam r hr hlam

/-- The label of a reflected weight further right is unchanged. -/
theorem glReflect_apply_of_gt (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : Fin m)
    (hr : (i : ℕ) + 1 < r) : glReflect i lam r = lam r := by
  have h₁ : r ≠ (⟨i, by omega⟩ : Fin m) := Fin.ne_of_val_ne (by simp; omega)
  have h₂ : r ≠ (⟨i + 1, by omega⟩ : Fin m) := Fin.ne_of_val_ne (by simp; omega)
  simp [glRoot, ReductiveDatum.gl, Pi.single_eq_of_ne h₁, Pi.single_eq_of_ne h₂]

/-- A Rickard complex has a two-sided inverse where a label `n` stands to the right. -/
theorem exists_inverse_killedRickard (hcomm : CrossingPairsCommute k n m)
    (i : Fin (m - 1)) (inverse : Bool) {lam mu : Fin m → ℤ} (h : glReflect i lam = mu)
    (r : Fin m) (hr : (i : ℕ) + 1 < r) (hlam : lam r = n) :
    ∃ T : BoundedHomComplex (killedWeight (k := k) n mu) (killedWeight n lam),
      Nonempty (HomotopyEquiv (hcompComplex (killedRickard n i lam mu h inverse) T).1
        (identityComplex _).1) ∧
      Nonempty (HomotopyEquiv (hcompComplex T (killedRickard n i lam mu h inverse)).1
        (identityComplex _).1) := by
  have h' : glReflect i mu = lam := by rw [← h, glReflect_glReflect]
  refine ⟨killedRickard n i mu lam h' (!inverse),
    nonempty_killedRickard_inverse hcomm i inverse h h' r hr hlam, ?_⟩
  have := nonempty_killedRickard_inverse hcomm i (!inverse) h' h r hr
    (by rw [← h, glReflect_apply_of_gt i lam r hr]; exact hlam)
  rwa [Bool.not_not] at this

end FoamCat

end
