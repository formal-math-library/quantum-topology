/-
The maps of annuli may be scaled by units.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.MoveLifts

/-!
# Unit multiples of the maps of annuli

The isotopies in the movie of an annulus have any homotopy equivalences as their maps, so one of
them can be scaled by a unit, and with it the map of the annulus.

## Main results

* `FoamCat.isAnnulusBirth_smul`, `FoamCat.isAnnulusDeath_smul`.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- Unit multiples of isotopies are isotopies. -/
theorem isIsotopyMove_smul {n b pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerObj k n S hS ⟶ towerObj k n S' hS'}
    (h : IsIsotopyMove pos f) (c : kˣ) : IsIsotopyMove pos ((c : k) • f) := by
  obtain ⟨⟨m, d, B, B', hB, hB', g, hl, hl', hg, H⟩, hw⟩ := isIsotopyMove_iff.1 h
  exact isIsotopyMove_iff.2 ⟨⟨m, d, B, B', hB, hB', (c : k) • g, hl, hl',
    ⟨((c⁻¹ : kˣ) : k) • inv g, by simp [smul_smul], by simp [smul_smul]⟩, H.smul (c : k)⟩, hw⟩

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} {i : Fin r} {a : ℕ}

/-- A stretching scaled by a unit from the first step on. -/
theorem exists_isStretching_smul {δ : ℤ}
    {h : ∀ p, towerAfter u.length (M.movieTower t m i a δ p) = v.length}
    {φ : ∀ p, towerObj k u.length _ (h 0) ≅ towerObj k u.length _ (h p)}
    (hφ : IsStretching (M.path i) h φ) (c : kˣ) :
    ∃ φ' : ∀ p, towerObj k u.length _ (h 0) ≅ towerObj k u.length _ (h p),
      IsStretching (M.path i) h φ' ∧ ∀ p, 0 < p → (φ' p).hom = (c : k) • (φ p).hom ∧
        (φ' p).inv = ((c⁻¹ : kˣ) : k) • (φ p).inv := by
  let ψ : ∀ p, towerObj k u.length _ (h 0) ≅ towerObj k u.length _ (h p) := fun p =>
    ⟨(c : k) • (φ p).hom, ((c⁻¹ : kˣ) : k) • (φ p).inv, by simp [smul_smul], by simp [smul_smul]⟩
  refine ⟨fun p => match p with
    | 0 => φ 0
    | p + 1 => ψ (p + 1), ⟨hφ.1, fun p hp => ?_⟩, fun p hp => ?_⟩
  · have := hφ.2 p hp
    cases p with
    | zero =>
      convert isIsotopyMove_smul this c using 1
      exact Linear.comp_smul _ _ _ _ _ _
    | succ p =>
      convert this using 1
      simp [ψ, smul_smul]
  · cases p with
    | zero => exact absurd hp (lt_irrefl 0)
    | succ p => exact ⟨rfl, rfl⟩

/-- **A unit multiple of the map of an annulus born** is one. -/
theorem isAnnulusBirth_smul {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {f : towerObj k u.length (M.colourTower t m) hX ⟶
      towerObj k u.length (M.colourTower t' m') hY}
    (hf : IsAnnulusBirth M t t' m m' i a hX hY f) (c : kˣ) :
    IsAnnulusBirth M t t' m m' i a hX hY ((c : k) • f) := by
  obtain ⟨ha, ht, hm, h, φ, b, s, hb, hφ, hs, rfl⟩ := hf
  obtain ⟨φ', hφ', e⟩ := exists_isStretching_smul hφ c
  refine ⟨ha, ht, hm, h, φ', b, s, hb, hφ', hs, ?_⟩
  rw [(e _ (zero_lt_one.trans (M.one_lt_length_path i))).1, Linear.smul_comp, Linear.comp_smul]

/-- **A unit multiple of the map of an annulus dying** is one. -/
theorem isAnnulusDeath_smul {hY : towerAfter u.length (M.colourTower t' m') = v.length}
    {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {f : towerObj k u.length (M.colourTower t' m') hY ⟶
      towerObj k u.length (M.colourTower t m) hX}
    (hf : IsAnnulusDeath M t' t m' m i a hY hX f) (c : kˣ) :
    IsAnnulusDeath M t' t m' m i a hY hX ((c : k) • f) := by
  obtain ⟨ha, ht, hm, h, φ, s, d, hs, hφ, hd, rfl⟩ := hf
  obtain ⟨φ', hφ', e⟩ := exists_isStretching_smul hφ c⁻¹
  refine ⟨ha, ht, hm, h, φ', s, d, hs, hφ', hd, ?_⟩
  rw [(e _ (zero_lt_one.trans (M.one_lt_length_path i))).2, inv_inv, Linear.smul_comp,
    Linear.comp_smul]

end FoamCat

end
