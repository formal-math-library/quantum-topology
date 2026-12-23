/-
The window of a circle born in one segment is split by the births and the deaths.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleBlock
import Canon.Lemmas.FoamCategories.Kirby.Windows.FreeWindow
import Canon.Lemmas.FoamCategories.Kirby.Windows.Slide
import Canon.Lemmas.FoamCategories.Kirby.Windows.SplittingLift

/-!
# The splitting of a born circle

A change of one segment that puts one circle into it gives a window with the circle and one
without.  With a dot of the window that squares to zero, births and deaths with the circle value
`θ` split the window, and the tower.

## Main results

* `FoamCat.exists_eq_smul_id_configBlock`: a window without circles has scalar endomorphisms.
* `FoamCat.IsWindowChange.isSplitting_birthBlock`, `FoamCat.IsWindowChange.isSplitting_birth`:
  the splitting of the window and of the tower.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {k : Type} [Field k]

variable {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
  {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece} {q₀ q q₁ qd qu : ℕ → ℤ}
  (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b))) {j t : ℕ} {l : TangleLayer r} {σ : Segment r} {m c : ℕ}

include hp

/-- **A window without circles has scalar endomorphisms.** -/
theorem exists_eq_smul_id_configBlock
    (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q₀ q) (hl : ls[j]? = some l)
    (hm : (belowMultiplicities u ls base ν j).sum = m)
    (hb : towerAfter m (configBlock u ls base ν W q₀ l j) = c)
    (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
      (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2)
    (f : towerArrow k m (configBlock u ls base ν W q₀ l j) hb ⟶
      towerArrow k m (configBlock u ls base ν W q₀ l j) hb) : ∃ a : k, f = a • 𝟙 _ := by
  have h' : IsWindowChange u ls base (j, t) σ ν ν W W q₀ q₀ :=
    ⟨h.config, h.config, h.segment, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  exact ((hasFreeHom_slide hp h' hl (k := k) hm hb hb (.refl _ _) rfl hfree).1.spanned_by_iso
    (Iso.refl _)).1 f

variable (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q₀ q) (hl : ls[j]? = some l)
  (hm : (belowMultiplicities u ls base ν j).sum = m)
  {w' : List PlanarPiece} (hmove : WordMove (startMultiplicity j
    (belowMultiplicities u ls base ν j) (aboveMultiplicities u ls base ν (j + 1)) σ)
    (W' σ.tail ++ W' σ.head) w')
  (hcirc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) w' 1)
  (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
    (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2)
  (hq₀ : q₀ j + q₀ (j + 1) = q j + q (j + 1) + 1) (hq₁ : q₁ j + q₁ (j + 1) + 1 = q j + q (j + 1))
  {hb₀ : towerAfter m (configBlock u ls base ν W q₀ l j) = c}
  {hb₁ : towerAfter m (configBlock u ls base ν W q₁ l j) = c}
  {hb : towerAfter m (configBlock u ls base ν' W' q l j) = c}
  {hbd : towerAfter m (configBlock u ls base ν' W' qd l j) = c}
  {hbu : towerAfter m (configBlock u ls base ν' W' qu l j) = c} {θ : k} (hθ : θ ≠ 0)

include h hl hm hmove hcirc hfree hq₀ hq₁ hθ

/-- **The window of a born circle is split** by births and deaths with a dot that squares to
zero and the circle value `θ`. -/
theorem IsWindowChange.isSplitting_birthBlock
    {a : towerArrow k m (configBlock u ls base ν W q₀ l j) hb₀ ⟶
      towerArrow k m (configBlock u ls base ν' W' q l j) hb}
    {a₁ : towerArrow k m (configBlock u ls base ν W q₁ l j) hb₁ ⟶
      towerArrow k m (configBlock u ls base ν' W' qd l j) hbd}
    {g : towerArrow k m (configBlock u ls base ν' W' qd l j) hbd ⟶
      towerArrow k m (configBlock u ls base ν' W' q l j) hb}
    {g' : towerArrow k m (configBlock u ls base ν' W' q l j) hb ⟶
      towerArrow k m (configBlock u ls base ν' W' qu l j) hbu}
    {e₁ : towerArrow k m (configBlock u ls base ν' W' qu l j) hbu ⟶
      towerArrow k m (configBlock u ls base ν W q₀ l j) hb₀}
    {d : towerArrow k m (configBlock u ls base ν' W' q l j) hb ⟶
      towerArrow k m (configBlock u ls base ν W q₁ l j) hb₁}
    (hgg : g ≫ g' = 0) (hae : a ≫ g' ≫ e₁ = θ • 𝟙 _) (had : a₁ ≫ g ≫ d = θ • 𝟙 _) :
    IsSplitting θ a (a₁ ≫ g) (g' ≫ e₁) d := by
  have had' : (a₁ ≫ g) ≫ d = θ • 𝟙 _ := (Category.assoc _ _ _).trans had
  have hde : (a₁ ≫ g) ≫ (g' ≫ e₁) = 0 := by
    rw [Category.assoc, reassoc_of% hgg, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨b, U, U', C, D, -, hC, m₁, m₂, hU, hU'⟩ :=
    exists_circles_birth hp h hl (k := k) hm hmove hcirc hfree
  simp only [stagesWord, configBlock, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ← List.append_assoc] at m₁ m₂
  obtain ⟨sh, sq⟩ := shift_stateBlock (ls := ls) (base := base) (q := q)
    (h.config'.isState.layerSides hj)
  obtain ⟨sh₀, sq₀⟩ := shift_stateBlock (ls := ls) (base := base) (q := q₀)
    (h.config.isState.layerSides hj)
  obtain ⟨sh₁, sq₁⟩ := shift_stateBlock (ls := ls) (base := base) (q := q₁)
    (h.config.isState.layerSides hj)
  have hc := (towerAfter_three _ _ _ _).symm.trans hb
  have hc₀ := (towerAfter_three _ _ _ _).symm.trans hb₀
  have hc₁ := (towerAfter_three _ _ _ _).symm.trans hb₁
  let P := configPieces u ls base ν W
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := isSplitting_circleBlock (x₁ := stateStage ls base P q₀ j)
    (z₁ := stateStage ls base P q₀ (j + 1)) (x₂ := stateStage ls base P q₁ j)
    (z₂ := stateStage ls base P q₁ (j + 1)) hC m₂ m₁ m₁ hU' hU hb hb₀ hb₁ hc hc₀ hc₁
    (sh₀.trans sh.symm) (sh₁.trans sh.symm) (by rw [sq₀, sq]; omega) (by rw [sq₁, sq]; omega)
    hθ hae had' hde
  exact ⟨f₁, f₂, f₃, f₄, f₅⟩

variable {n' b pos : ℕ} {T₀ T₁ T Td Tu : List TowerStage} {hT₀ : towerAfter n' T₀ = b}
  {hT₁ : towerAfter n' T₁ = b} {hT : towerAfter n' T = b} {hTd : towerAfter n' Td = b}
  {hTu : towerAfter n' Tu = b}

/-- **The tower of a born circle is split** by the lifts. -/
theorem IsWindowChange.isSplitting_birth
    {a : towerArrow k m (configBlock u ls base ν W q₀ l j) hb₀ ⟶
      towerArrow k m (configBlock u ls base ν' W' q l j) hb}
    {a₁ : towerArrow k m (configBlock u ls base ν W q₁ l j) hb₁ ⟶
      towerArrow k m (configBlock u ls base ν' W' qd l j) hbd}
    {g : towerArrow k m (configBlock u ls base ν' W' qd l j) hbd ⟶
      towerArrow k m (configBlock u ls base ν' W' q l j) hb}
    {g' : towerArrow k m (configBlock u ls base ν' W' q l j) hb ⟶
      towerArrow k m (configBlock u ls base ν' W' qu l j) hbu}
    {e₁ : towerArrow k m (configBlock u ls base ν' W' qu l j) hbu ⟶
      towerArrow k m (configBlock u ls base ν W q₀ l j) hb₀}
    {d : towerArrow k m (configBlock u ls base ν' W' q l j) hb ⟶
      towerArrow k m (configBlock u ls base ν W q₁ l j) hb₁}
    {A : towerArrow k n' T₀ hT₀ ⟶ towerArrow k n' T hT}
    {A₁ : towerArrow k n' T₁ hT₁ ⟶ towerArrow k n' Td hTd}
    {G : towerArrow k n' Td hTd ⟶ towerArrow k n' T hT}
    {G' : towerArrow k n' T hT ⟶ towerArrow k n' Tu hTu}
    {E₁ : towerArrow k n' Tu hTu ⟶ towerArrow k n' T₀ hT₀}
    {B : towerArrow k n' T hT ⟶ towerArrow k n' T₁ hT₁}
    (hA : IsLift pos a A) (hA₁ : IsLift pos a₁ A₁) (hG : IsLift pos g G) (hG' : IsLift pos g' G')
    (hE : IsLift pos e₁ E₁) (hB : IsLift pos d B)
    (hgg : g ≫ g' = 0) (hae : a ≫ g' ≫ e₁ = θ • 𝟙 _) (had : a₁ ≫ g ≫ d = θ • 𝟙 _) :
    IsSplitting θ A (A₁ ≫ G) (G' ≫ E₁) B :=
  IsLift.isSplitting hA (hA₁.comp hG) (hG'.comp hE) hB
    (h.isSplitting_birthBlock hp hl hm hmove hcirc hfree hq₀ hq₁ hθ hgg hae had)

end FoamCat

end
