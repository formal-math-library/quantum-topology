/-
A shift carried from one level of a configuration to another.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkAway
import Canon.Lemmas.FoamCategories.Kirby.Windows.ShiftBumps

/-!
# Shifts carried between levels

The raises of a configuration give one isomorphism between any two of its raised towers, and they
compose.  Between the two levels around a layer it is an isomorphism in the window of the layer,
and local moves at windows without circles commute with these isomorphisms up to units, also
where the raised level changes inside the window.

## Main definitions

* `FoamCat.IsShiftRaise.carryIso`: the isomorphism.

## Main results

* `FoamCat.IsShiftRaise.isWindowIso_carryIso`: next to one layer.
* `FoamCat.IsWindowChange.eqUpToUnit_carry`: local moves pass it.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {b : ℕ} {z : ℤ} {ν ν' : ℕ × ℕ → ℕ}
  {W W' : ℕ × ℕ → List PlanarPiece} {q : ℕ → ℤ}
  {hS : ∀ p, towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) p) = b}
  {hS' : ∀ p, towerAfter u.length
    (stateTower ls base ν' (configPieces u ls base ν' W') p) = b}
  {e : ∀ i, towerArrow k u.length
      (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q i)) (hS _) ⟶
    towerArrow k u.length
      (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q (i + 1))) (hS _)}
  {e' : ∀ i, towerArrow k u.length
      (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q i)) (hS' _) ⟶
    towerArrow k u.length
      (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q (i + 1))) (hS' _)}

/-- **The shift carried** from the level `l` to the level `l'`. -/
def IsShiftRaise.carryIso (he : IsShiftRaise k z ν (configPieces u ls base ν W) q hS e) {l l' : ℕ}
    (hl : l ≤ ls.length) (hl' : l' ≤ ls.length) :
    towerArrow k u.length
        (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q l)) (hS _) ≅
      towerArrow k u.length
        (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q l')) (hS _) :=
  haveI := he.isIso hl
  haveI := he.isIso hl'
  (asIso (seqComp e l)).symm ≪≫ asIso (seqComp e l')

/-- Carried to the same level. -/
theorem IsShiftRaise.carryIso_self (he : IsShiftRaise k z ν (configPieces u ls base ν W) q hS e)
    {l : ℕ} (hl : l ≤ ls.length) : (he.carryIso hl hl).hom = 𝟙 _ := by
  simp [IsShiftRaise.carryIso]

/-- Carried twice. -/
theorem IsShiftRaise.carryIso_trans (he : IsShiftRaise k z ν (configPieces u ls base ν W) q hS e)
    {l l' l'' : ℕ} (hl : l ≤ ls.length) (hl' : l' ≤ ls.length) (hl'' : l'' ≤ ls.length) :
    (he.carryIso hl hl').hom ≫ (he.carryIso hl' hl'').hom = (he.carryIso hl hl'').hom := by
  simp [IsShiftRaise.carryIso]

/-- **Between the levels around a layer** it is an isomorphism in the window of the layer. -/
theorem IsShiftRaise.isWindowIso_carryIso
    (he : IsShiftRaise k z ν (configPieces u ls base ν W) q hS e) {j l l' : ℕ} (hj : j < ls.length)
    (hl : l = j ∨ l = j + 1) (hl' : l' = j ∨ l' = j + 1) :
    IsWindowIso (2 * j) 3 3 (he.carryIso (show l ≤ ls.length by omega)
      (show l' ≤ ls.length by omega)).hom := by
  have hw := (he j hj).isWindowIso
  have := hw.isIso
  have := he.isIso hj.le
  rcases hl with rfl | rfl <;> rcases hl' with rfl | rfl <;>
    simp only [IsShiftRaise.carryIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, seqComp,
      IsIso.inv_hom_id, IsIso.inv_comp, Category.assoc, IsIso.inv_hom_id_assoc, Category.comp_id]
  · simpa using hw.comp hw.inv
  · exact hw
  · exact hw.inv
  · simpa using hw.inv.comp hw

variable {j t : ℕ} {σ : Segment r} {l : TangleLayer r}

/-- **Local moves pass carried shifts** up to units, at a window without circle whose change is a
move of words, also where the carried level changes inside the window. -/
theorem IsWindowChange.eqUpToUnit_carry
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) (hbase : base none = 1)
    (h : ∀ p p' : ℕ → ℤ, (∀ i, i ≠ j → i ≠ j + 1 → p i = p' i) →
      IsWindowChange u ls base (j, t) σ ν ν' W W' p p')
    (hl : ls[j]? = some l) {x : List PlanarPiece}
    (hx : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W' σ.tail ++ W' σ.head) x)
    (hc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) x 0)
    (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
      (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2)
    (he : IsShiftRaise k z ν (configPieces u ls base ν W) q hS e)
    (he' : IsShiftRaise k z ν' (configPieces u ls base ν' W') q hS' e') {l₁ l₂ l₀ : ℕ}
    (hlev : l₁ = l₂ ∨ (l₁ = j ∨ l₁ = j + 1) ∧ (l₂ = j ∨ l₂ = j + 1)) (h₁ : l₁ ≤ ls.length)
    (h₂ : l₂ ≤ ls.length) (h₀ : l₀ ≤ ls.length)
    {g : towerArrow k u.length
        (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q l₁)) (hS _) ⟶
      towerArrow k u.length
        (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q l₂)) (hS' _)}
    (hg : IsStageMove (2 * j) _ _ (hS _) (hS' _) g)
    {g' : towerArrow k u.length
        (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q l₀)) (hS _) ⟶
      towerArrow k u.length
        (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q l₀)) (hS' _)}
    (hg' : IsStageMove (2 * j) _ _ (hS _) (hS' _) g') :
    EqUpToUnit k (g ≫ (he'.carryIso h₂ h₀).hom) ((he.carryIso h₁ h₀).hom ≫ g') := by
  obtain ⟨F, hF⟩ := (h (shiftBump z q 0) (shiftBump z q 0) fun _ _ _ => rfl).exists_isSplitMove
    (k := k) hp hl hbase hx hc (by simp) (Nat.zero_le 1) (hS := hS _) (hS' := hS' _)
  have hg₀ := (h (shiftBump z q 0) (shiftBump z q 0) fun _ _ _ => rfl).isStageMove hp hl hbase hx
    hc (by simp) hfree hF
  have E₁ := IsWindowChange.eqUpToUnit_raise hp hbase h hl hx hc hfree he he' hlev h₁ hg₀ hg
  have E₀ := IsWindowChange.eqUpToUnit_raise hp hbase h hl hx hc hfree he he' (Or.inl rfl) h₀ hg₀
    hg'
  have := he.isIso h₁
  have := he.isIso h₀
  have := he'.isIso h₂
  have := he'.isIso h₀
  obtain ⟨c₁, hc₁⟩ := E₁
  obtain ⟨c₀, hc₀⟩ := E₀
  have eg : g = (c₁ : k) • (inv (seqComp e l₁) ≫ F ≫ seqComp e' l₂) := by
    rw [← cancel_epi (seqComp e l₁), hc₁]
    simp
  have eg' : g' = (c₀ : k) • (inv (seqComp e l₀) ≫ F ≫ seqComp e' l₀) := by
    rw [← cancel_epi (seqComp e l₀), hc₀]
    simp
  refine ⟨c₁ * c₀⁻¹, ?_⟩
  simp [IsShiftRaise.carryIso, eg, eg', smul_smul, Units.val_mul]

end FoamCat

end
