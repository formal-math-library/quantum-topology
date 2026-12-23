/-
Two turnbacks commute up to a unit.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.Splitting

/-!
# Two turnbacks

A cup is a birth into a split object and a saddle, a cap a saddle and a death.  When saddles pass
the other births and deaths up to units, two turnbacks commute up to a unit as soon as their
births and deaths do.  Of these only two births need a geometric proof: the splitting gives the
others, as it knows a map out of the split object by its composites with the two births.

## Main results

* `FoamCat.eqUpToUnit_cup_cup`, `FoamCat.eqUpToUnit_cup_cap`, `FoamCat.eqUpToUnit_cap_cap`.
* `FoamCat.IsSplitting.eqUpToUnit_past_death`: a birth or a death past a death.
-/

open CategoryTheory

namespace FoamCat

variable {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  {X Y Y' V K L K' L' W : C}

/-- **Two cups.**  `A`, `B` are the births, `s`, `t` the saddles, `P`, `Q` the births past the
other turnback and `S`, `T` the saddles past it. -/
theorem eqUpToUnit_cup_cup {A : X ⟶ K} {B : X ⟶ L} {s : K ⟶ Y} {t : L ⟶ Y'} {B' : Y ⟶ L'}
    {A' : Y' ⟶ K'} {t' : L' ⟶ V} {s' : K' ⟶ V} {Q : K ⟶ W} {P : L ⟶ W} {S : W ⟶ L'}
    {T : W ⟶ K'} (hs : EqUpToUnit k (s ≫ B') (Q ≫ S)) (ht : EqUpToUnit k (t ≫ A') (P ≫ T))
    (hAB : EqUpToUnit k (A ≫ Q) (B ≫ P)) (hST : EqUpToUnit k (S ≫ t') (T ≫ s')) :
    EqUpToUnit k ((A ≫ s) ≫ B' ≫ t') ((B ≫ t) ≫ A' ≫ s') := by
  have h₁ := (hs.comp_left A).comp_right t'
  have h₂ := hAB.comp hST
  have h₃ := (ht.symm.comp_left B).comp_right s'
  simp only [Category.assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- **A cup past a cap.**  `A` is the birth on `X`, `D` the death onto it, `s`, `u` their saddles,
`A'`, `D'`, `s'`, `u'` the same past the other turnback, `P`, `Q` the birth and the death between
the split objects and `U`, `S` the saddles there. -/
theorem eqUpToUnit_cup_cap {A : X ⟶ K} {s : K ⟶ Y} {u : Y' ⟶ L} {D : L ⟶ X} {A' : Y' ⟶ K'}
    {s' : K' ⟶ V} {u' : V ⟶ L'} {D' : L' ⟶ Y} {P : L ⟶ W} {Q : W ⟶ K} {U : K' ⟶ W} {S : W ⟶ L'}
    (hsu : EqUpToUnit k (s' ≫ u') (U ≫ S)) (hA : EqUpToUnit k (A' ≫ U) (u ≫ P))
    (hD : EqUpToUnit k (S ≫ D') (Q ≫ s)) (hPQ : EqUpToUnit k (P ≫ Q) (D ≫ A)) :
    EqUpToUnit k ((A' ≫ s') ≫ u' ≫ D') ((u ≫ D) ≫ A ≫ s) := by
  have h₁ := (hsu.comp_left A').comp_right D'
  have h₂ := hA.comp hD
  have h₃ := (hPQ.comp_left u).comp_right s
  simp only [Category.assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- **Two caps.** -/
theorem eqUpToUnit_cap_cap {u : Y ⟶ K} {D : K ⟶ X} {v : Y' ⟶ L} {E : L ⟶ X} {v' : V ⟶ L'}
    {E' : L' ⟶ Y} {u' : V ⟶ K'} {D' : K' ⟶ Y'} {P : W ⟶ K} {Q : W ⟶ L} {U : L' ⟶ W}
    {S : K' ⟶ W} (hu : EqUpToUnit k (E' ≫ u) (U ≫ P)) (hv : EqUpToUnit k (D' ≫ v) (S ≫ Q))
    (hUS : EqUpToUnit k (v' ≫ U) (u' ≫ S)) (hPQ : EqUpToUnit k (P ≫ D) (Q ≫ E)) :
    EqUpToUnit k ((v' ≫ E') ≫ u ≫ D) ((u' ≫ D') ≫ v ≫ E) := by
  have h₁ := (hu.comp_left v').comp_right D
  have h₂ := hUS.comp hPQ
  have h₃ := (hv.symm.comp_left u').comp_right E
  simp only [Category.assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- **A birth or a death past a death.**  `A`, `A₁ ≫ d` are the births of the split object `L`,
`P` the move out of it and `Q` the death after it.  If `P` passes the births and the dot `d` up to
units, and `Q` kills one birth there and gives the unit `θ'` with the other, then `P ≫ Q`
is the death of `L` followed by the move `g` before it, up to a unit. -/
theorem IsSplitting.eqUpToUnit_past_death {X₀ L₁ W₁ : C} {θ θ' : k} {A : X ⟶ L} {A₁ : X₀ ⟶ L₁}
    {d : L₁ ⟶ L} {E : L ⟶ X} {B : L ⟶ X₀} (h : IsSplitting θ A (A₁ ≫ d) E B) {P : L ⟶ W}
    {Q : W ⟶ Y} {P₁ : L₁ ⟶ W₁} {d' : W₁ ⟶ W} {a' : X ⟶ Y'} {P' : Y' ⟶ W} {g : X₀ ⟶ Y}
    {R : Y ⟶ W₁} (hd : EqUpToUnit k (d ≫ P) (P₁ ≫ d'))
    (hA : EqUpToUnit k (A ≫ P) (a' ≫ P')) (h0 : P' ≫ Q = 0)
    (hA₁ : EqUpToUnit k (A₁ ≫ P₁) (g ≫ R)) (hR : R ≫ d' ≫ Q = θ' • 𝟙 Y) (hθ' : θ' ≠ 0) :
    EqUpToUnit k (P ≫ Q) (B ≫ g) := by
  refine h.eqUpToUnit_death_comp ?_ ?_
  · obtain ⟨c, hc⟩ := hA
    rw [reassoc_of% hc]
    simp [h0]
  · obtain ⟨c, hc⟩ := hA₁
    obtain ⟨x, hx⟩ := hd
    refine ⟨x * (c * Units.mk0 θ' hθ'), ?_⟩
    rw [Category.assoc, ← Category.assoc d, hx, Linear.smul_comp, Category.assoc,
      Linear.comp_smul, reassoc_of% hc]
    simp [hR, smul_smul]

end FoamCat
