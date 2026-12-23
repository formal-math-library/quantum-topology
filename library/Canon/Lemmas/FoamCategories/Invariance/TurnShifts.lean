/-
A shifted crossing next to a turn.
-/
import Canon.Lemmas.FoamCategories.Invariance.CrossingLayer
import Canon.Lemmas.FoamCategories.Invariance.TurnCollapse
import Canon.Lemmas.FoamCategories.Invariance.WordsIso

/-!
# A shifted crossing next to a turn

Products of divided powers alone in one homological and quantum degree compose with added
degrees.  A crossing of either kind at a node with labels `l`, `l'` of sum `n`, shifted as in the
complex of a link, followed by a merger is a merger in one degree.

## Main results

* `FoamCat.nonempty_hcompComplex_single_single`: composites of complexes with one term.
* `FoamCat.killedMember`: a product of divided powers in one degree.
* `FoamCat.nonempty_killedShifted_turn`: the shifted crossing next to a turn.
-/

universe u w v

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex QuantumGroup KacMoody

noncomputable section

namespace FoamCat

section Single

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [∀ a b : B, HasZeroObject (a ⟶ b)]
  [LocallyPreadditive B]

/-- Complexes alone in degrees `i`, `j` compose to the composite alone in degree `i + j`. -/
theorem nonempty_hcompComplex_single_single {a b c : B} (X : a ⟶ b) (Y : b ⟶ c) (i j : ℤ) :
    Nonempty (HomotopyEquiv (hcompComplex ⟨_, isBounded_single X i⟩ ⟨_, isBounded_single Y j⟩).1
      ((single (a ⟶ c) (ComplexShape.up ℤ) (i + j)).obj (X ≫ Y))) := by
  have := precomposing_additive a b c
  have : ∀ g : a ⟶ b, ((precomposing a b c).obj g).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c)
    (isBounded_single X 0) (isBounded_single Y j)
  have := hasMapBifunctor_of_isBounded (precomposing a b c)
    (isBounded_single X i) (isBounded_single Y j)
  have hshift : CochainComplex.HasMapBifunctor
      (((CochainComplex.singleFunctor (a ⟶ b) 0).obj X)⟦-i⟧)
          ((single (b ⟶ c) (ComplexShape.up ℤ) j).obj Y)
      (precomposing a b c) :=
    hasMapBifunctor_of_isBounded _ (shiftHomComplex ⟨_, isBounded_single X 0⟩ (-i)).2
      (isBounded_single Y j)
  let e₁ : ((CochainComplex.singleFunctor (a ⟶ b) 0).obj X)⟦-i⟧ ≅
      (single (a ⟶ b) (ComplexShape.up ℤ) i).obj X :=
    ((CochainComplex.singleFunctors (a ⟶ b)).shiftIso (-i) i 0 (neg_add_cancel i)).app X
  obtain ⟨f⟩ : Nonempty
      ((hcompComplex (shiftHomComplex ⟨_, isBounded_single X 0⟩ (-i))
        ⟨_, isBounded_single Y j⟩).1 ≅
        ((CochainComplex.singleFunctor (a ⟶ c) (i + j + -i)).obj (X ≫ Y))⟦-i⟧) :=
    ⟨CochainComplex.mapBifunctorShift₁Iso _ _ (precomposing a b c) (-i) ≪≫
      (shiftFunctor _ (-i)).mapIso ((mapBifunctorSingleIso (precomposing a b c) X
        ((single (b ⟶ c) (ComplexShape.up ℤ) j).obj Y)).symm ≪≫
        (singleMapHomologicalComplex ((precomposing a b c).obj X) (ComplexShape.up ℤ) j).app Y ≪≫
        eqToIso (by rw [show i + j + -i = j by omega]; rfl))⟩
  exact ⟨(hcompComplexHomotopyEquiv (K := ⟨_, isBounded_single X i⟩)
    (K' := shiftHomComplex ⟨_, isBounded_single X 0⟩ (-i)) (HomotopyEquiv.ofIso e₁.symm)
    (HomotopyEquiv.refl _)).trans (.ofIso (f ≪≫
      ((CochainComplex.singleFunctors (a ⟶ c)).shiftIso (-i) (i + j) (i + j + -i)
          (by omega)).app _))⟩

end Single

variable {k : Type u} [Field k] {n m : ℕ}

/-- A product of divided powers without unbounded weights, shifted by `t`, alone in degree
`e`. -/
def killedMember (k : Type u) [Field k] (n : ℕ) (w : List (ℤˣ × Fin (m - 1) × ℕ))
    (lam mu : Fin m → ℤ) (hw : lam + Udot.wtDiv (glRoot m) w = mu) (e t : ℤ) :
    BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu) :=
  haveI : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n mu) :=
    hasZeroObject_of_hasFiniteBiproducts _
  ⟨(single _ (ComplexShape.up ℤ) e).obj ((toKilled n lam mu).obj (glDivPowObj w lam mu hw t)),
    isBounded_single _ _⟩

/-- A product of divided powers in degree `0` is the unshifted member. -/
theorem singleComplex_killedDividedPower (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + Udot.wtDiv (glRoot m) w = mu) :
    singleComplex (killedDividedPower k n w lam mu hw) = killedMember k n w lam mu hw 0 0 := by
  have h : glDividedPower (k := k) w lam mu hw = glDivPowObj (k := k) w lam mu hw 0 := by
    have ht : (w.map fun t =>
        ((glCartan m).d t.2.1 : ℤ) * ((t.2.2 : ℤ) * (1 - (t.2.2 : ℤ)) / 2)).sum =
        divShift (glCartan m) w + 0 := by rw [divShift_eq_sum, add_zero]
    simp only [glDivPowObj, U.divPowObj, glDividedPower, U.dividedPower, ← ht]
    rfl
  unfold killedMember killedDividedPower
  rw [h]
  rfl

/-- Members compose to the member of the concatenated word with added degrees. -/
theorem nonempty_hcompComplex_killedMember (w v : List (ℤˣ × Fin (m - 1) × ℕ))
    {lam mu nu : Fin m → ℤ} (hw : lam + Udot.wtDiv (glRoot m) w = mu)
    (hv : mu + Udot.wtDiv (glRoot m) v = nu) (hvw : lam + Udot.wtDiv (glRoot m) (v ++ w) = nu)
    (e e' t t' : ℤ) :
    Nonempty (HomotopyEquiv (hcompComplex (killedMember k n w lam mu hw e t)
        (killedMember k n v mu nu hv e' t')).1
      (killedMember k n (v ++ w) lam nu hvw (e + e') (t + t')).1) := by
  have : ∀ a b : KilledGl k n m, HasZeroObject (a ⟶ b) :=
    fun _ _ => hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨f⟩ := nonempty_hcompComplex_single_single
    ((toKilled (k := k) n lam mu).obj (glDivPowObj (k := k) w lam mu hw t))
    ((toKilled (k := k) n mu nu).obj (glDivPowObj (k := k) v mu nu hv t')) e e'
  obtain ⟨g⟩ := nonempty_toKilled_divPow_comp (k := k) (n := n) w v lam mu nu hw hv hvw t t'
  exact ⟨f.trans (.ofIso ((single _ (ComplexShape.up ℤ) (e + e')).mapIso g))⟩

/-- A shifted member. -/
theorem nonempty_killedShifted_member (w : List (ℤˣ × Fin (m - 1) × ℕ)) {lam mu : Fin m → ℤ}
    (hw : lam + Udot.wtDiv (glRoot m) w = mu) (e t c : ℤ) :
    Nonempty ((killedShifted (killedMember k n w lam mu hw e t) c).1 ≅
      (killedMember k n w lam mu hw (e - c) (c + t)).1) := by
  have : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n mu) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨g⟩ := nonempty_killedShift_divPow (k := k) (n := n) w lam mu hw t c
  exact ⟨(shiftFunctor _ c).mapIso
      ((singleMapHomologicalComplex (killedShiftFunctor (k := k) n lam mu c) (ComplexShape.up ℤ)
        e).app _ ≪≫ (single _ (ComplexShape.up ℤ) e).mapIso g) ≪≫
    ((CochainComplex.singleFunctors _).shiftIso c (e - c) e (by omega)).app _⟩

/-- A shift on the left of a member moves onto it. -/
theorem nonempty_hcompComplex_shifted_member (w : List (ℤˣ × Fin (m - 1) × ℕ))
    {lam mu nu : Fin m → ℤ} (K : BoundedHomComplex (killedWeight (k := k) n lam)
        (killedWeight n mu))
    (hw : mu + Udot.wtDiv (glRoot m) w = nu) (c : ℤ) :
    Nonempty (HomotopyEquiv (hcompComplex (killedShifted K c) (killedMember k n w mu nu hw 0 0)).1
      (hcompComplex K (killedMember k n w mu nu hw (-c) c)).1) := by
  obtain ⟨f⟩ := nonempty_killedShifted_member (k := k) (n := n) w hw (-c) c (-c)
  obtain ⟨g⟩ := nonempty_hcompComplex_killedShifted K (killedMember k n w mu nu hw (-c) c)
    (add_neg_cancel c)
  exact ⟨(hcompComplexHomotopyEquiv (.refl _)
    (.ofIso ((f ≪≫ eqToIso (by simp)).symm))).trans (.ofIso g)⟩

/-- Further shifts of a member pass through a composite that is a member. -/
theorem nonempty_hcompComplex_member_add (v w : List (ℤˣ × Fin (m - 1) × ℕ))
    {lam mu nu : Fin m → ℤ} (K : BoundedHomComplex (killedWeight (k := k) n lam)
        (killedWeight n mu))
    (hv : mu + Udot.wtDiv (glRoot m) v = nu) (hw : lam + Udot.wtDiv (glRoot m) w = nu)
    {i a j b : ℤ}
    (h : Nonempty (HomotopyEquiv (hcompComplex K (killedMember k n v mu nu hv i a)).1
      (killedMember k n w lam nu hw j b).1))
    (e t : ℤ) :
    Nonempty (HomotopyEquiv (hcompComplex K (killedMember k n v mu nu hv (i + e) (a + t))).1
      (killedMember k n w lam nu hw (j + e) (b + t)).1) := by
  obtain ⟨h⟩ := h
  have hnil : nu + Udot.wtDiv (glRoot m) [] = nu := by simp [Udot.wtDiv]
  obtain ⟨f⟩ := nonempty_hcompComplex_killedMember (k := k) (n := n) v [] hv hnil hv i e a t
  obtain ⟨g⟩ := nonempty_hcompComplex_killedMember (k := k) (n := n) w [] hw hnil hw j e b t
  exact ⟨(((hcompComplexHomotopyEquiv (.refl _) f.symm).trans
    (.ofIso (hcompComplexAssociator _ _ _).symm)).trans
      (hcompComplexHomotopyEquiv h (.refl _))).trans g⟩

/-- The sign of the degrees of a turn next to a crossing. -/
abbrev turnSign (over : Bool) : ℤ := bif over then -1 else 1

/-- **A shifted crossing next to a turn.**  With labels `l`, `l'` of sum `n` at the node and
crossings that undo each other there, the crossing shifted by `c` followed by `v` after the
merger of the exchanged labels is `v` after the merger, in the degree `± min l l' - c` and
shifted by `∓ (l l' + min l l') + c`. -/
theorem nonempty_killedShifted_turn {i : Fin (m - 1)} {lam lam' mu nu : Fin m → ℤ} {l l' : ℕ}
    (hl : lam (⟨i, by omega⟩ : Fin m) = l) (hl' : lam (⟨i + 1, by omega⟩ : Fin m) = l')
    (hn : l + l' = n) (h : glReflect i lam = lam')
    (hmu : lam' + Udot.wtDiv (glRoot m) [((1 : ℤˣ), i, l)] = mu)
    (hmu' : lam + Udot.wtDiv (glRoot m) [((1 : ℤˣ), i, l')] = mu)
    (v : List (ℤˣ × Fin (m - 1) × ℕ)) (hv : mu + Udot.wtDiv (glRoot m) v = nu)
    (hcap : lam' + Udot.wtDiv (glRoot m) (v ++ [((1 : ℤˣ), i, l)]) = nu)
    (hcap' : lam + Udot.wtDiv (glRoot m) (v ++ [((1 : ℤˣ), i, l')]) = nu)
    (hid : ∀ inverse, Nonempty (HomotopyEquiv (killedCrossingPair k n i inverse lam).1
      (identityComplex (killedWeight n lam)).1))
    (hid' : ∀ inverse, Nonempty (HomotopyEquiv (killedCrossingPair k n i inverse lam').1
      (identityComplex (killedWeight n lam')).1)) (over : Bool) (c : ℤ) :
    Nonempty (HomotopyEquiv
      (hcompComplex (killedShifted (killedRickard (k := k) n i lam lam' h over) c)
        (killedMember k n (v ++ [((1 : ℤˣ), i, l)]) lam' nu hcap 0 0)).1
      (killedMember k n (v ++ [((1 : ℤˣ), i, l')]) lam nu hcap'
        (turnSign over * (min l l' : ℕ) - c)
        (turnSign over * (-(((min l l' : ℕ) : ℤ) * (max l l' : ℕ)) - (min l l' : ℕ)) + c)).1) := by
  have pair : ∀ (x y : Fin m → ℤ) (hxy : glReflect i x = y) (hyx : glReflect i y = x)
      (inverse : Bool), Nonempty (HomotopyEquiv (killedCrossingPair k n i inverse x).1
        (identityComplex (killedWeight n x)).1) →
      Nonempty (HomotopyEquiv (hcompComplex (killedRickard (k := k) n i x y hxy inverse)
        (killedRickard n i y x hyx (!inverse))).1 (identityComplex (killedWeight n x)).1) :=
    fun x y hxy hyx inverse => by subst hxy; exact id
  -- a positive crossing
  have pos : ∀ (x y : Fin m → ℤ) (a a' : ℕ) (hxy : glReflect i x = y) (hyx : glReflect i y = x),
      x (⟨i, by omega⟩ : Fin m) = a → x (⟨i + 1, by omega⟩ : Fin m) = a' → a + a' = n →
      ∀ (hy : y + Udot.wtDiv (glRoot m) [((1 : ℤˣ), i, a)] = mu)
        (hx : x + Udot.wtDiv (glRoot m) [((1 : ℤˣ), i, a')] = mu),
      (∀ inverse, Nonempty (HomotopyEquiv (killedCrossingPair k n i inverse x).1
        (identityComplex (killedWeight n x)).1)) →
      (∀ inverse, Nonempty (HomotopyEquiv (killedCrossingPair k n i inverse y).1
        (identityComplex (killedWeight n y)).1)) →
      Nonempty (HomotopyEquiv (hcompComplex (killedRickard (k := k) n i x y hxy false)
        (killedMember k n [((1 : ℤˣ), i, a)] y mu hy 0 0)).1
        (killedMember k n [((1 : ℤˣ), i, a')] x mu hx (min a a' : ℕ)
          (-(((min a a' : ℕ) : ℤ) * (max a a' : ℕ)) - (min a a' : ℕ))).1) := by
    intro x y a a' hxy hyx ha ha' han hy hx hp hp'
    subst hxy
    have : HasZeroObject (killedWeight (k := k) n x ⟶ killedWeight n mu) :=
      hasZeroObject_of_hasFiniteBiproducts _
    exact nonempty_killedTurn_member ha ha' han hy hx (pair _ _ rfl _ false (hp false))
      (pair _ _ _ rfl true (hp' true))
  have hh : glReflect i lam' = lam := by rw [← h, glReflect_glReflect]
  obtain ⟨f⟩ := nonempty_hcompComplex_shifted_member (k := k) (n := n) (v ++ [((1 : ℤˣ), i, l)])
    (killedRickard (k := k) n i lam lam' h over) hcap c
  -- the turn of the one letter
  obtain ⟨core⟩ : Nonempty (HomotopyEquiv
      (hcompComplex (killedRickard (k := k) n i lam lam' h over)
        (killedMember k n [((1 : ℤˣ), i, l)] lam' mu hmu (-c) c)).1
      (killedMember k n [((1 : ℤˣ), i, l')] lam mu hmu'
        (turnSign over * (min l l' : ℕ) - c)
        (turnSign over * (-(((min l l' : ℕ) : ℤ) * (max l l' : ℕ)) - (min l l' : ℕ)) + c)).1) := by
    cases over with
    | false =>
      simpa [turnSign, sub_eq_add_neg] using nonempty_hcompComplex_member_add _ _ _ hmu hmu'
        (pos lam lam' l l' h hh hl hl' hn hmu hmu' hid hid') (-c) c
    | true =>
      obtain ⟨e⟩ := pos lam' lam l' l hh h
        (by rw [← h, glReflect_apply_left, hl']) (by rw [← h, glReflect_apply_right, hl])
        (by omega) hmu' hmu hid' hid
      obtain ⟨p⟩ := pair lam lam' h hh true (hid true)
      have step : Nonempty (HomotopyEquiv
          (hcompComplex (killedRickard (k := k) n i lam lam' h true)
            (killedMember k n [((1 : ℤˣ), i, l)] lam' mu hmu ((min l' l : ℕ) : ℤ)
              (-(((min l' l : ℕ) : ℤ) * (max l' l : ℕ)) - (min l' l : ℕ)))).1
          (killedMember k n [((1 : ℤˣ), i, l')] lam mu hmu' 0 0).1) :=
        ⟨((hcompComplexHomotopyEquiv (.refl _) e.symm).trans
          (.ofIso (hcompComplexAssociator _ _ _).symm)).trans
            ((hcompComplexHomotopyEquiv p (.refl _)).trans
              (.ofIso (hcompComplexLeftUnitor _)))⟩
      obtain ⟨r⟩ := nonempty_hcompComplex_member_add _ _ _ hmu hmu' step
        (-((min l' l : ℕ) : ℤ) - c) (((min l' l : ℕ) : ℤ) * (max l' l : ℕ) + (min l' l : ℕ) + c)
      refine ⟨(hcompComplexHomotopyEquiv (.refl _) (.ofIso (eqToIso ?_))).trans
        (r.trans (.ofIso (eqToIso ?_)))⟩
      · congr 2 <;> ring
      · simp only [turnSign, cond_true, min_comm l' l, max_comm l' l]
        congr 2 <;> ring
  obtain ⟨g⟩ := nonempty_hcompComplex_killedMember (k := k) (n := n) [((1 : ℤˣ), i, l)] v hmu hv
    hcap (-c) 0 c 0
  obtain ⟨g'⟩ := nonempty_hcompComplex_killedMember (k := k) (n := n) [((1 : ℤˣ), i, l')] v hmu'
    hv hcap' (turnSign over * (min l l' : ℕ) - c) 0
    (turnSign over * (-(((min l l' : ℕ) : ℤ) * (max l l' : ℕ)) - (min l l' : ℕ)) + c) 0
  refine ⟨f.trans ?_⟩
  refine ((hcompComplexHomotopyEquiv (.refl _) ((HomotopyEquiv.ofIso (eqToIso ?_)).trans
      g.symm)).trans
    ((HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans
      ((hcompComplexHomotopyEquiv core (.refl _)).trans (g'.trans (.ofIso (eqToIso ?_))))))
  · simp
  · simp

end FoamCat

end
