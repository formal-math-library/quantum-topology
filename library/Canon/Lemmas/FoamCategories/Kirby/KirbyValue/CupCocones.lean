/-
Cable cocones are the maps that kill undotted cups and do not change under dotted ones.
-/
import Canon.Lemmas.FoamCategories.Kirby.CablingTuples
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Colimit

/-!
# Cable cocones by cups

Maps from all cables are unchanged by a crossing `1 - cup ∘ cap` if they kill the undotted cup.
As the circle is `2`, they are also killed by it.  So the value at halves of the Kirby colour is
universal among the maps that kill undotted cups and absorb dotted ones, which are the relations
of the cabled homology of Manolescu and Neithalath for `N = 2`.

## Main results

* `FoamCat.KirbyColour.IsCableCocone.cupAt_comp`: cable cocones kill undotted cups.
* `FoamCat.KirbyColour.isCableCocone_of_cupAt_comp`: this suffices for crossings.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [Field k]

/-- A cap and its cup through any name of the smaller object are the crossing's correction. -/
theorem gen_cap_cup_eq (t : ℤ) {a b c N : ℕ} (hc : c = a + b) (h : a + 2 + b = N)
    (p₁ : a + DottedTLGen.cap.dom + b = N) (p₂ : a + DottedTLGen.cap.cod + b = c)
    (p₃ : DottedTLGen.cap.degree = t - t) (p₄ : a + DottedTLGen.cup.dom + b = c)
    (p₅ : a + DottedTLGen.cup.cod + b = N) (p₆ : DottedTLGen.cup.degree = t - t) :
    (ShiftedDottedTL.gen (k := k) .cap a b p₁ p₂ p₃ ≫
        ShiftedDottedTL.gen (t := t) (s := t) .cup a b p₄ p₅ p₆) =
      𝟙 _ - strandCrossing t a b h := by
  subst hc
  rw [strandCrossing, sub_sub_cancel]

/-- The cap and the cup at the same strands, as a crossing's correction term. -/
theorem capAt_comp_cupAt (t : Fin n → ℤ) (m₀ : Fin n → ℕ) (l : Fin n) (a b : ℕ) (ha : a ≤ m₀ l)
    (hb : a + 2 + b = addPair m₀ l l) :
    (capAt (k := k) t m₀ l a ha ≫ cupAt t m₀ l a ha : powers k t (addPair m₀ l) ⟶ _) =
      Function.update
        (𝟙 (powers k t (addPair m₀ l)) :
          ∀ i, powers k t (addPair m₀ l) i ⟶ powers k t (addPair m₀ l) i) l
        (𝟙 _ - strandCrossing (t l) a b hb) := by
  funext i
  change capAt t m₀ l a ha i ≫ cupAt t m₀ l a ha i = _
  rcases eq_or_ne i l with rfl | hi
  · have e : addPair m₀ i i = m₀ i + 2 := by simp [addPair]
    obtain rfl : b = m₀ i - a := by omega
    simp only [capAt, cupAt, dif_pos, Function.update_self]
    exact gen_cap_cup_eq (t i) (by omega) hb _ _ _ _ _ _
  · rw [Function.update_of_ne hi]
    simp only [capAt, cupAt, dif_neg hi, eqToHom_trans, eqToHom_refl]
    rfl

variable [CharZero k] {Φ : MultilinearFunctor k n} {p : ℤ × ℤ} {m : Fin n → ℕ} {Z : ModuleCat.{0} k}
  {g : ∀ r : Fin n → ℕ, Φ.toFunctor.obj (cablePowers k m r) p ⟶ Z}

variable (k) in
omit [CharZero k] in
/-- An undotted cup into a tuple of tensor powers. -/
abbrev cupInto (m r m₀ : Fin n → ℕ) (l : Fin n) (j : ℕ) (hj : j ≤ m₀ l)
    (h : addPair m₀ l = fun i => m i + 2 * r i) :
    powers k (fun i => -((m i + 2 * r i : ℕ) : ℤ)) m₀ ⟶ cablePowers k m r :=
  cupAt _ m₀ l j hj ≫ eqToHom (congrArg (powers k _) h)

omit [CharZero k] in
/-- In a variable, a crossing into a map is the map less its composite with a cap and a cup. -/
theorem crossing_comp_eq_sub {t : Fin n → ℤ} {N m₀ : Fin n → ℕ} {l : Fin n}
    (h : addPair m₀ l = N) (a b : ℕ) (hab : a + 2 + b = N l) (ha : a ≤ m₀ l)
    (g : Φ.toFunctor.obj (powers k t N) p ⟶ Z) :
    Φ.toFunctor.map (Function.update
        (𝟙 (powers k t N) : ∀ i, powers k t N i ⟶ powers k t N i) l
        (strandCrossing (t l) a b hab) : powers k t N ⟶ powers k t N) p ≫ g =
      g - Φ.toFunctor.map (eqToHom (congrArg (powers k t) h.symm) ≫ capAt t m₀ l a ha) p ≫
        Φ.toFunctor.map (cupAt t m₀ l a ha ≫ eqToHom (congrArg (powers k t) h)) p ≫ g := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ (congrArg (g - ·) ((congrArg (CategoryStruct.comp · g)
    (congrFun (Φ.toFunctor.map_comp _ _) p)).trans (Category.assoc _ _ _)))
  rw [capAt_comp_cupAt t m₀ l a b ha hab]
  let F := variableHom (Φ := Φ) (P := powers k t (addPair m₀ l)) g l
  have h1 : F (𝟙 _) = g :=
    (congrArg (fun f => (Φ.toFunctor ⋙ GradedObject.eval p).map f ≫ g) (update_id l)).trans
      ((congrArg (CategoryStruct.comp · g) ((Φ.toFunctor ⋙ GradedObject.eval p).map_id _)).trans
        (Category.id_comp _))
  change F (strandCrossing (t l) a b hab) = g - F (𝟙 _ - strandCrossing (t l) a b hab)
  rw [map_sub, h1, sub_sub_cancel]

omit [CharZero k] in
/-- A cup before a cap, both renamed, goes to twice the identity. -/
theorem map_cup_cap_renamed {t : Fin n → ℤ} {N m₀ : Fin n → ℕ} {l : Fin n}
    (h : addPair m₀ l = N) (a : ℕ) (ha : a ≤ m₀ l) :
    Φ.toFunctor.map (cupAt t m₀ l a ha ≫ eqToHom (congrArg (powers k t) h)) p ≫
        Φ.toFunctor.map (eqToHom (congrArg (powers k t) h.symm) ≫ capAt t m₀ l a ha) p =
      (2 : k) • 𝟙 (Φ.toFunctor.obj (powers k t m₀) p) := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (congrFun (Φ.toFunctor.map_comp _ _) p).symm.trans
    (MultilinearFunctor.map_cupAt_capAt t m₀ l a ha p)

/-- **Cable cocones kill undotted cups.** -/
theorem IsCableCocone.cupAt_comp (hg : IsCableCocone Φ p m g) (r m₀ : Fin n → ℕ) (l : Fin n)
    (j : ℕ) (hj : j ≤ m₀ l) (h : addPair m₀ l = fun i => m i + 2 * r i) :
    Φ.toFunctor.map (cupInto k m r m₀ l j hj h) p ≫ g r = 0 := by
  have hb : j + 2 + (m₀ l - j) = m l + 2 * r l := by
    have := congrFun h l
    simp [addPair] at this
    omega
  have hc := congrArg (CategoryStruct.comp (Φ.toFunctor.map (cupInto k m r m₀ l j hj h) p))
    ((crossing_comp_eq_sub h j (m₀ l - j) hb hj (g r)).symm.trans (hg.crossing r l j _ hb))
  rw [Preadditive.comp_sub, ← Category.assoc, map_cup_cap_renamed h j hj, Linear.smul_comp,
    Category.id_comp, sub_eq_self] at hc
  exact (smul_eq_zero.1 hc).resolve_left two_ne_zero

omit [CharZero k] in
/-- **Maps that kill undotted cups do not change under crossings.** -/
theorem crossingAt_comp_of_cupAt_comp (r : Fin n → ℕ) (l : Fin n) (a b : ℕ)
    (hab : a + 2 + b = m l + 2 * r l) (m₀ : Fin n → ℕ)
    (h : addPair m₀ l = fun i => m i + 2 * r i) (ha : a ≤ m₀ l)
    (h0 : Φ.toFunctor.map (cupInto k m r m₀ l a ha h) p ≫ g r = 0) :
    Φ.toFunctor.map (crossingAt m r l a b hab) p ≫ g r = g r := by
  refine (crossing_comp_eq_sub h a b hab ha (g r)).trans ?_
  rw [h0, comp_zero, sub_zero]

omit [CharZero k] in
/-- **Cable cocones by cups.** -/
theorem isCableCocone_of_cupAt_comp
    (hcup : ∀ r m₀ l j hj h, Φ.toFunctor.map (cupInto k m r m₀ l j hj h) p ≫ g r = 0)
    (hraise : ∀ r r' l h, Φ.toFunctor.map (raiseAt m r r' l h) p ≫ g r' = g r) :
    IsCableCocone Φ p m g where
  crossing r l a b hab :=
    crossingAt_comp_of_cupAt_comp r l a b hab
      (Function.update (fun i => m i + 2 * r i) l (a + b))
      (funext fun i => by
        rcases eq_or_ne i l with rfl | hi
        · simp [addPair]; omega
        · simp [addPair, hi])
      (by simp) (hcup _ _ _ _ _ _)
  raise := hraise

end FoamCat.KirbyColour

end
