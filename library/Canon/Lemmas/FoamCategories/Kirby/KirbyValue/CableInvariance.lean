/-
What cable cocones do not see: permutations of parallels and the place of a dotted cup.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.DottedPositions
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.QuotientForm

/-!
# Invariance of cable cocones

A cocone on the cables absorbs the symmetrisers, so two morphisms of cables that agree after the
symmetrisers have the same composite with it.  In particular it absorbs the action of all
permutations of the parallels of each component and dotted cups born at any place.  So the braid
relators and the dotted annulus relators of cabled homology lie in the span of the cable
relators.

## Main results

* `FoamCat.KirbyColour.IsCableCocone.comp_congr`: agreement after symmetrisers suffices.
* `FoamCat.KirbyColour.IsCableCocone.dottedCup_comp`: dotted cups at any place.
* `FoamCat.KirbyColour.sub_mem_span_cableRelators`: the differences are relators.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
/-- The action of a permutation of parallel strands disappears before the symmetriser. -/
theorem permHom_comp_dottedSymmetrizer (t : ℤ) (N : ℕ) (w : Equiv.Perm (Fin (N + 1))) :
    (ShiftedDottedTL.tlTwo_turnback (k := k) t (n := N)).permHom w ≫
      dottedSymmetrizer k t (N + 1) = dottedSymmetrizer k t (N + 1) :=
  (ShiftedDottedTL.tlTwo_turnback (k := k) t (n := N)).symmetrizer_mul_permHom k w

namespace KirbyColour

variable {n : ℕ} {Φ : MultilinearFunctor k n} {p : ℤ × ℤ} {m : Fin n → ℕ} {Z : ModuleCat.{0} k}
  {g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z}

/-- **Morphisms of cables that agree after the symmetrisers have one composite with a cocone.** -/
theorem IsCableCocone.comp_congr (hg : IsCableCocone Φ p m g) {r r' : Fin n → ℕ}
    {f f' : cablePowers k m r ⟶ cablePowers k m r'}
    (h : ∀ l, f l ≫ dottedSymmetrizer k _ _ = f' l ≫ dottedSymmetrizer k _ _) :
    Φ.toFunctor.map f p ≫ g r' = Φ.toFunctor.map f' p ≫ g r' := by
  let S : cablePowers k m r' ⟶ cablePowers k m r' :=
    symmetrizers (fun l => -((m l + 2 * r' l : ℕ) : ℤ)) fun l => m l + 2 * r' l
  have key : ∀ f₀ : cablePowers k m r ⟶ cablePowers k m r',
      Φ.toFunctor.map f₀ p ≫ g r' = Φ.toFunctor.map (f₀ ≫ S) p ≫ g r' := fun f₀ =>
    (congrArg (CategoryStruct.comp _) (hg.symmetrizers_comp r').symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (CategoryStruct.comp · (g r'))
        (congrFun (Φ.toFunctor.map_comp f₀ S) p).symm))
  rw [key f, key f']
  exact congrArg (fun F : cablePowers k m r ⟶ cablePowers k m r' =>
    Φ.toFunctor.map F p ≫ g r') (funext h)

/-- **A cocone absorbs what disappears before the symmetrisers**, permutations for example. -/
theorem IsCableCocone.comp_eq_self (hg : IsCableCocone Φ p m g) {r : Fin n → ℕ}
    {f : cablePowers k m r ⟶ cablePowers k m r}
    (h : ∀ l, f l ≫ dottedSymmetrizer k _ _ = dottedSymmetrizer k _ _) :
    Φ.toFunctor.map f p ≫ g r = g r :=
  (hg.comp_congr (f' := 𝟙 _) fun l => (h l).trans (Category.id_comp _).symm).trans
    ((congrArg (CategoryStruct.comp · (g r))
      (congrFun (Φ.toFunctor.map_id (cablePowers k m r)) p)).trans (Category.id_comp _))

/-- A dotted cup at one component with `a` of its strands on the left. -/
def dottedCupInto (m r : Fin n → ℕ) (l : Fin n) (a b : ℕ) (h : a + b = m l + 2 * r l) :
    cablePowers k m r ⟶ cablePowers k m (Function.update r l (r l + 1)) :=
  fun i => if hi : i = l then
      eqToHom (by subst hi; rfl) ≫
        dottedCupAt (t := -((m l + 2 * r l : ℕ) : ℤ))
          (s := -((m l + 2 * (r l + 1) : ℕ) : ℤ)) (M := m l + 2 * (r l + 1)) a b
          (by push_cast; ring) h (by omega) ≫
        eqToHom (by subst hi; simp [cablePowers, powers])
    else eqToHom (by simp [cablePowers, powers, hi])

/-- A renamed dotted cup at a place, before the symmetriser. -/
theorem cast_dottedCupAt_comp_dottedSymmetrizer {M j j' a b : ℕ} (hj : j + 1 = j')
    (hN : a + b = M + 2 * j) (hM : a + 2 + b = M + 2 * (j + 1))
    (e₁ : ShiftedDottedTL.obj k (-((M + 2 * j : ℕ) : ℤ)) (M + 2 * j) =
      ShiftedDottedTL.obj k (-((M + 2 * j : ℕ) : ℤ)) (M + 2 * j))
    (e₂ e₂' : ShiftedDottedTL.obj k (-((M + 2 * (j + 1) : ℕ) : ℤ)) (M + 2 * (j + 1)) =
      ShiftedDottedTL.obj k (-((M + 2 * j' : ℕ) : ℤ)) (M + 2 * j')) :
    (eqToHom e₁ ≫ dottedCupAt (t := -((M + 2 * j : ℕ) : ℤ))
        (s := -((M + 2 * (j + 1) : ℕ) : ℤ)) a b (by push_cast; ring) hN hM ≫ eqToHom e₂) ≫
        dottedSymmetrizer k _ _ =
      (eqToHom e₁ ≫ ShiftedDottedTL.dottedCup (t := -((M + 2 * j : ℕ) : ℤ))
        (s := -((M + 2 * (j + 1) : ℕ) : ℤ)) (M + 2 * j) (by push_cast; ring) ≫ eqToHom e₂') ≫
        dottedSymmetrizer k _ _ := by
  subst hj
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact dottedCupAt_comp_dottedSymmetrizer _ (M + 2 * j) b a hN hM

/-- **A cocone absorbs a dotted cup born at any place.** -/
theorem IsCableCocone.dottedCup_comp (hg : IsCableCocone Φ p m g) (r : Fin n → ℕ) (l : Fin n)
    (a b : ℕ) (h : a + b = m l + 2 * r l) :
    Φ.toFunctor.map (dottedCupInto m r l a b h) p ≫ g (Function.update r l (r l + 1)) = g r := by
  refine (hg.comp_congr (f' := raiseAt m r _ l rfl) fun i => ?_).trans (hg.raise r _ l rfl)
  rcases eq_or_ne i l with rfl | hi
  · rw [dottedCupInto, dif_pos rfl, raiseAt, dif_pos rfl]
    exact cast_dottedCupAt_comp_dottedSymmetrizer (M := m i) (j := r i)
      (j' := Function.update r i (r i + 1) i) (Function.update_self i (r i + 1) r).symm h
      (by omega) _ _ _
  · rw [dottedCupInto, dif_neg hi, raiseAt, dif_neg hi]

/-- A difference that every cocone kills lies in the span of the cable relators. -/
theorem sub_mem_span_cableRelators {r r' : Fin n → ℕ}
    (f : cablePowers k m r ⟶ cablePowers k m r')
    (h : ∀ (Z : ModuleCat.{0} k) (g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z),
      IsCableCocone Φ p m g → Φ.toFunctor.map f p ≫ g r' = g r)
    (y : ↥(cableValue Φ p m r)) :
    cableClass Φ p m r' ((Φ.toFunctor.map f p).hom y) - cableClass Φ p m r y ∈
      Submodule.span k (cableRelators Φ p m) := by
  let q := (Submodule.span k (cableRelators Φ p m)).mkQ
  let c : ∀ r, Φ.toFunctor.obj (cablePowers k m r) p ⟶
      ModuleCat.of k (CableValueSum Φ p m ⧸ Submodule.span k (cableRelators Φ p m)) :=
    fun r => ModuleCat.ofHom (q.comp (cableClass Φ p m r))
  refine (Submodule.Quotient.mk_eq_zero _).1 ?_
  refine (map_sub q _ _).trans (sub_eq_zero.2 ?_)
  exact ConcreteCategory.congr_hom (h _ c (isCableCocone_quotient Φ p m)) y

end KirbyColour

end FoamCat

end
