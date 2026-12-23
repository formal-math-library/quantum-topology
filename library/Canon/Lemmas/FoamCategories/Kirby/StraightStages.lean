/-
Maps extended by straight stages, and the sign of a stacked differential.
-/
import Canon.Lemmas.FoamCategories.Kirby.StackCalculus
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.StackUnits

/-!
# Straight stages lose nothing, and the sign of the lower factor

Stacking a map on straight strands is conjugate to the map, so extending it by a straight stage
below is injective: a map that is neither zero nor the identity stays so.  In a stacked complex
the differential of the lower factor carries the sign of the degree of the upper summand, so the
square of two crossings anticommutes.

## Main results

* `FoamCat.stackHom_straight_injective`: stacking on straight strands is injective.
* `FoamCat.whiskerBelow_straight_injective`: extending by a straight stage is injective.
* `FoamCat.stack_d_lower`: the entry of the lower differential with its sign.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k]

/-- **Stacking a map on straight strands is injective.** -/
theorem stackHom_straight_injective [Nontrivial k] {b c : ℕ} {X X' : TangleKom k (b + c)} :
    Function.Injective fun f : X.1 ⟶ X'.1 =>
      stackHom (Y := TangleKom.single (Smoothing.ofDiagram (Diagram.id b)) 0 0) f (𝟙 _) := by
  intro f f' hff
  refine HomologicalComplex.hom_ext _ _ fun p => funext fun i => funext fun j => ?_
  by_cases hp : IsZero (X.1.X p)
  · exact congrFun₂ (hp.eq_of_src (f.f p) (f'.f p)) i j
  by_cases hp' : IsZero (X'.1.X p)
  · exact congrFun₂ (hp'.eq_of_tgt (f.f p) (f'.f p)) i j
  let Y : TangleKom k (b + b) := TangleKom.single (Smoothing.ofDiagram (Diagram.id b)) 0 0
  let u : (Y.1.X 0).ι := (⟨rfl⟩ : PLift ((0 : ℤ) = 0))
  let y : ComplexSummand Y.1 := ⟨⟨0, not_isZero_of_summand u⟩, u⟩
  let z : AboveIndex (stackFamily X.1 Y.1) p :=
    ⟨pairSummand ⟨⟨p, hp⟩, i⟩ y, (Fin.sum_univ_two _).trans (add_zero p)⟩
  let w : AboveIndex (stackFamily X'.1 Y.1) p :=
    ⟨pairSummand ⟨⟨p, hp'⟩, j⟩ y, (Fin.sum_univ_two _).trans (add_zero p)⟩
  have hyy : slotEntry (slotHom (𝟙 Y.1)) y y = 𝟙 _ :=
    (congrFun₂ (slotHom_self (𝟙 Y.1) 0) u u).trans (Mat_.id_apply_self _ u)
  have he : ∀ g : X.1 ⟶ X'.1,
      (stackHom (Y := Y) g (𝟙 Y.1)).f p z w ≫ (stackSummandIso w.1).hom =
        (stackSummandIso z.1).hom ≫ (stackBot c ((Y.1.X 0).X u)).map (g.f p i j) := fun g => by
    refine (stackHom_summand g (𝟙 Y.1) z w).trans (congrArg ((stackSummandIso z.1).hom ≫ ·) ?_)
    exact congrArg₂ stackMap (congrFun₂ (slotHom_self g p) i j) hyy
  have hmap : (stackBot c ((Y.1.X 0).X u)).map (f.f p i j) =
      (stackBot c ((Y.1.X 0).X u)).map (f'.f p i j) :=
    (cancel_epi (stackSummandIso z.1).hom).1 ((he f).symm.trans ((congrArg
      (fun g : (X.stack Y).1 ⟶ (X'.stack Y).1 => g.f p z w ≫ (stackSummandIso w.1).hom) hff).trans
        (he f')))
  exact (Functor.Faithful.of_iso (stackBotIdIso (R := k) (a := b) (b := c)).symm).map_injective hmap

/-- Carrying a map to isomorphic complexes is injective. -/
theorem transportHom_injective {a b₁ b₂ c₁ c₂ : ℕ} (e : b₁ = c₁) (e' : b₂ = c₂) (q : b₂ = b₁)
    (p : c₂ = c₁) {A : TangleKom k (a + c₁)} {A' : TangleKom k (a + c₂)}
    {X : TangleKom k (a + b₁)} {X' : TangleKom k (a + b₂)} (α : A.1 ≅ (castTop e X).1)
    (α' : A'.1 ≅ (castTop e' X').1) :
    Function.Injective fun f : X.1 ⟶ (castTop q X').1 => transportHom e e' q p α α' f := by
  subst e e' q
  intro f g h
  exact (cancel_mono α'.inv).1 ((cancel_epi α.hom).1 h)

/-- **Extending a map by a straight stage below is injective.** -/
theorem whiskerBelow_straight_injective [Nontrivial k] {n : ℕ} {M M' : List TowerStage}
    (hM : M ≠ []) (hM' : M' ≠ []) (h : towerAfter n M' = towerAfter n M)
    (p : towerAfter n ([((0 : ℤ), (0 : ℤ), [])] ++ M') =
      towerAfter n ([((0 : ℤ), (0 : ℤ), [])] ++ M)) :
    Function.Injective fun g : (towerComplex k n M).1 ⟶ (castTop h (towerComplex k n M')).1 =>
      whiskerBelow [((0 : ℤ), (0 : ℤ), [])] hM hM' h p g := by
  have key : ∀ {b c c' : ℕ} (e : c' = c) (X : TangleKom k (b + c)) (X' : TangleKom k (b + c')),
      Function.Injective fun g : X.1 ⟶ (castTop e X').1 =>
        stackAboveHom (TangleKom.single (Smoothing.ofDiagram (Diagram.id b)) 0 0) e g := by
    intro b c c' e X X'
    subst e
    exact stackHom_straight_injective
  intro g g' hg
  exact key h _ _ (transportHom_injective _ _ h p _ _ hg)

/-- **The differential of the lower factor carries the sign of the degree of the upper
summand.** -/
theorem stack_d_lower {a b c : ℕ} (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) {r s : ℤ}
    (z : AboveIndex (stackFamily X.1 Y.1) r) (w : AboveIndex (stackFamily X.1 Y.1) s)
    (h : upperSummand z.1 = upperSummand w.1) :
    (X.stack Y).1.d r s z w ≫ (stackSummandIso w.1).hom =
      (stackSummandIso z.1).hom ≫ (((((upperSummand z.1).1 : ℤ)).negOnePow : ℤ) •
        stackMap (summandId X.1 (upperSummand z.1) (upperSummand w.1))
          (summandD Y.1 (lowerSummand z.1) (lowerSummand w.1))) := by
  refine (stackComplex_d_apply (hc := Or.inl rfl) (hX := X.2) (hY := Y.2) z w).trans
    (congrArg ((stackSummandIso z.1).hom ≫ ·) ?_)
  have h0 : summandD X.1 (upperSummand z.1) (upperSummand w.1) = 0 :=
    congrFun₂ (X.1.shape _ _ (by
      rw [← congrArg (fun u : ComplexSummand X.1 => (u.1 : ℤ)) h]
      simp)) _ _
  rw [stackEntry, h0, stackMap_zero_left, zero_add]

end FoamCat

end
