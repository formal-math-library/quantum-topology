/-
Annuli do not see the direction of their component.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkAgree
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloExistence
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedDeaths

/-!
# Annuli of a component run the other way

The annulus born at the place `a` of `m` parallels of a component is, in the diagram with the
component run the other way, that born at the place `m - a`, up to a unit; so are the annuli
dying.  The scalar is a unit as annuli are essential.

## Main results

* `FoamCat.TangleMarking.eqUpToUnit_annulusBirth_reverseComponent`,
  `FoamCat.TangleMarking.eqUpToUnit_annulusDeath_reverseComponent`: the annuli.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- Maps of complexes that agree up to a unit agree up to a unit as maps of arrows. -/
theorem EqUpToUnit.of_complexes {k : Type} [CommRing k] {n b : ℕ}
    {X Y : (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩}
    {f g : (tangleClass k (n + b)).obj X.1 ⟶ (tangleClass k (n + b)).obj Y.1}
    (h : ∃ c : kˣ, f = (c : k) • g) : EqUpToUnit k (X := X) (Y := Y) f g :=
  h

/-- A map of complexes that vanishes only if one of its ends does, as a map of arrows. -/
theorem eq_zero_imp_of_complexes {k : Type} [CommRing k] {n b : ℕ}
    {X Y : (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩} {f : X ⟶ Y}
    (h : (show (tangleClass k (n + b)).obj X.1 ⟶ (tangleClass k (n + b)).obj Y.1 from f) = 0 →
      𝟙 ((tangleClass k (n + b)).obj X.1) = 0 ∨ 𝟙 ((tangleClass k (n + b)).obj Y.1) = 0) :
    f = 0 → 𝟙 X = 0 ∨ 𝟙 Y = 0 :=
  h

/-- Maps between objects given by other names agree up to a unit if they are multiples and the
first does not vanish without reason. -/
theorem eqUpToUnit_of_exists_smul {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X Y X' Y' : C} {a : X = X'} {b : Y = Y'} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : f = 0 → 𝟙 X = 0 ∨ 𝟙 Y = 0) (h : ∃ c : k, f ≫ eqToHom b = c • (eqToHom a ≫ f')) :
    EqUpToUnit k (f ≫ eqToHom b) (eqToHom a ≫ f') :=
  exists_unit_of_exists_smul (i := eqToIso a) (j := eqToIso b) hf h

namespace TangleMarking

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  (M : TangleMarking T) {i : Fin r} {a a' : ℕ} {t t' : Fin r → ℤ} {mX mY : Fin r → ℕ}

/-- **An annulus born is, up to a unit, the annulus born on the component run the other way**, at
the place counted from the other side. -/
theorem eqUpToUnit_annulusBirth_reverseComponent (ha' : a' = mX i - a)
    {hX : towerAfter u.length (M.colourTower t mX) = v.length}
    {hY : towerAfter u.length (M.colourTower t' mY) = v.length}
    {hX' : towerAfter u.length ((M.reverseComponent i).colourTower t mX) = v.length}
    {hY' : towerAfter u.length ((M.reverseComponent i).colourTower t' mY) = v.length}
    {f : towerArrow k u.length _ hX ⟶ towerArrow k u.length _ hY}
    {f' : towerArrow k u.length _ hX' ⟶ towerArrow k u.length _ hY'}
    (hf : IsBirthMovie M t t' mX mY i a hX hY f)
    (hf' : IsBirthMovie (M.reverseComponent i) t t' mX mY i a' hX' hY' f') :
    EqUpToUnit k
      (f ≫ eqToHom (towerArrow_congr (colourTower_reverseComponent i M t' mY).symm hY hY'))
      (eqToHom (towerArrow_congr (colourTower_reverseComponent i M t mX).symm hX hX') ≫ f') := by
  obtain ⟨ha, htt, hmm, -⟩ := id hf
  obtain rfl : t' = t := htt
  obtain rfl : mY = addTwo mX i := hmm.trans (funext fun l => by
    rcases eq_or_ne l i with rfl | hl <;> simp [addTwo, *])
  obtain ⟨τ, rfl⟩ : ∃ τ, t' = τ - Pi.single i 1 :=
    ⟨t' + Pi.single i 1, (add_sub_cancel_right _ _).symm⟩
  have hi2 : addTwo mX i i = mX i + 2 := by simp [addTwo]
  obtain ⟨S⟩ := M.nonempty_soloMoves k (m := mX) ha
  obtain ⟨S'⟩ := (M.reverseComponent i).nonempty_soloMoves k (m := mX)
    (show a' ≤ mX i by omega)
  have h₁ : EqUpToUnit k f (S.cupMap τ) := .of_complexes <|
    M.exists_unit_of_isBirthMovie i ha hi2 rfl (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩)
      hf (S.isBirthMovie_cupMap τ)
  have h₂ : EqUpToUnit k f' (S'.cupMap τ) := .of_complexes <|
    (M.reverseComponent i).exists_unit_of_isBirthMovie i (show a' ≤ mX i by omega) hi2 rfl
      (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩) hf' (S'.isBirthMovie_cupMap τ)
  have h := exists_smul_of_units h₁ h₂ (M.exists_smul_cupMap_reverseComponent ha ha' S S' τ)
  have hz : f = 0 → 𝟙 (towerArrow k u.length _ hX) = 0 ∨ 𝟙 (towerArrow k u.length _ hY) = 0 :=
    eq_zero_imp_of_complexes <| M.hasEssentialAnnuli k .cup i a (mX i - a) _ _ mX _ nofun
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod, addTwo]; omega)
      (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩) f hf
  exact eqUpToUnit_of_exists_smul hz h

/-- **An annulus dying is, up to a unit, the annulus dying on the component run the other way**, at
the place counted from the other side. -/
theorem eqUpToUnit_annulusDeath_reverseComponent (ha' : a' = mX i - a)
    {hY : towerAfter u.length (M.colourTower t' mY) = v.length}
    {hX : towerAfter u.length (M.colourTower t mX) = v.length}
    {hY' : towerAfter u.length ((M.reverseComponent i).colourTower t' mY) = v.length}
    {hX' : towerAfter u.length ((M.reverseComponent i).colourTower t mX) = v.length}
    {f : towerArrow k u.length _ hY ⟶ towerArrow k u.length _ hX}
    {f' : towerArrow k u.length _ hY' ⟶ towerArrow k u.length _ hX'}
    (hf : IsDeathMovie M t' t mY mX i a hY hX f)
    (hf' : IsDeathMovie (M.reverseComponent i) t' t mY mX i a' hY' hX' f') :
    EqUpToUnit k
      (f ≫ eqToHom (towerArrow_congr (colourTower_reverseComponent i M t mX).symm hX hX'))
      (eqToHom (towerArrow_congr (colourTower_reverseComponent i M t' mY).symm hY hY') ≫ f') := by
  obtain ⟨ha, htt, hmm, -⟩ := id hf
  obtain rfl : t' = t := htt.symm ▸ rfl
  obtain rfl : mY = addTwo mX i := hmm.trans (funext fun l => by
    rcases eq_or_ne l i with rfl | hl <;> simp [addTwo, *])
  obtain ⟨τ, rfl⟩ : ∃ τ, t' = τ + Pi.single i 1 :=
    ⟨t' - Pi.single i 1, (sub_add_cancel _ _).symm⟩
  have hi2 : addTwo mX i i = mX i + 2 := by simp [addTwo]
  obtain ⟨S⟩ := M.nonempty_soloMoves k (m := mX) ha
  obtain ⟨S'⟩ := (M.reverseComponent i).nonempty_soloMoves k (m := mX)
    (show a' ≤ mX i by omega)
  have h₁ : EqUpToUnit k f (S.capMap τ) := .of_complexes <|
    M.exists_unit_of_isDeathMovie i ha hi2 rfl (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩)
      hf (S.isDeathMovie_capMap τ)
  have h₂ : EqUpToUnit k f' (S'.capMap τ) := .of_complexes <|
    (M.reverseComponent i).exists_unit_of_isDeathMovie i (show a' ≤ mX i by omega) hi2 rfl
      (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩) hf' (S'.isDeathMovie_capMap τ)
  have h := exists_smul_of_units h₁ h₂ (M.exists_smul_capMap_reverseComponent ha ha' S S' τ)
  have hz : f = 0 → 𝟙 (towerArrow k u.length _ hY) = 0 ∨ 𝟙 (towerArrow k u.length _ hX) = 0 :=
    eq_zero_imp_of_complexes <| M.hasEssentialAnnuli k .cap i a (mX i - a) _ _ _ mX nofun
      (by simp [DottedTLGen.dom, addTwo]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩) f hf
  exact eqUpToUnit_of_exists_smul hz h

end TangleMarking

end FoamCat

end
