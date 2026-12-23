/-
The maps of annuli between parallels, in every normalisation.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.AnnulusMovies
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Moves

/-!
# The maps of annuli in every normalisation

Over a field an annulus between two parallels of a cable has a map, and its maps are the unit
multiples of this one, whatever degrees the cables have.

## Main results

* `FoamCat.exists_isAnnulusBirth_iff_smul`, `FoamCat.exists_isAnnulusDeath_iff_smul`.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {K : Type} [Field K] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  (M : TangleMarking T) (t : Fin r → ℤ) {m m' : Fin r → ℕ} {i : Fin r} {a : ℕ}
  {ν : Option (ℤ → ℤ × ℤ)}

/-- Two more parallels leave the writhe of the cable as it is. -/
theorem cableWrithe_update (ls : List (TangleLayer r)) (hm : m' = Function.update m i (m i + 2)) :
    cableWrithe ls m' = cableWrithe ls m :=
  cableWrithe_congr _ fun j => by
    rcases eq_or_ne j i with rfl | h <;> simp [*, Nat.odd_add]

/-- **The maps of an annulus born** between two parallels are the unit multiples of one map, in
every normalisation. -/
theorem exists_isAnnulusBirth_iff_smul (ha : a ≤ m i) (hm : m' = Function.update m i (m i + 2))
    (hX : towerAfter u.length (M.colourTower t m ν) = v.length)
    (hY : towerAfter u.length (M.colourTower t m' ν) = v.length) :
    ∃ f : towerObj K u.length (M.colourTower t m ν) hX ⟶
        towerObj K u.length (M.colourTower t m' ν) hY,
      ∀ g, IsAnnulusBirth M t t m m' i a hX hY g ↔ ∃ c : Kˣ, g = (c : K) • f := by
  have hw := cableWrithe_update T.layers hm
  have H := M.isHeadShift_colourTower none ν t (m := m) rfl
  have H' := M.isHeadShift_colourTower none ν t hw
  have hX₀ := H.towerAfter_eq.symm.trans hX
  have hY₀ := H'.towerAfter_eq.symm.trans hY
  subst hm
  obtain ⟨f, hf⟩ := exists_isAnnulusBirth M t m i K ha hX₀ hY₀
  refine ⟨headHom H H' f, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hg.headHom (hX' := hX₀) (hY' := hY₀) rfl hw).exists_unit
      ((hf.headHom (hX' := hX) (hY' := hY) rfl hw).headHom rfl hw)
    exact ⟨c, (headHom _ _).injective (hc.trans (headHom_smul ..).symm)⟩
  · rintro ⟨c, rfl⟩
    exact (headHom_smul H H' (c : K) f) ▸ (isAnnulusBirth_smul hf c).headHom rfl hw

/-- **The maps of an annulus dying** between two parallels are the unit multiples of one map, in
every normalisation. -/
theorem exists_isAnnulusDeath_iff_smul (ha : a ≤ m i) (hm : m' = Function.update m i (m i + 2))
    (hY : towerAfter u.length (M.colourTower t m' ν) = v.length)
    (hX : towerAfter u.length (M.colourTower t m ν) = v.length) :
    ∃ f : towerObj K u.length (M.colourTower t m' ν) hY ⟶
        towerObj K u.length (M.colourTower t m ν) hX,
      ∀ g, IsAnnulusDeath M t t m' m i a hY hX g ↔ ∃ c : Kˣ, g = (c : K) • f := by
  have hw := cableWrithe_update T.layers hm
  have H := M.isHeadShift_colourTower none ν t (m := m) rfl
  have H' := M.isHeadShift_colourTower none ν t hw
  have hX₀ := H.towerAfter_eq.symm.trans hX
  have hY₀ := H'.towerAfter_eq.symm.trans hY
  subst hm
  obtain ⟨f, hf⟩ := exists_isAnnulusDeath M t m i K ha hY₀ hX₀
  refine ⟨headHom H' H f, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hg.headHom (hX' := hX₀) (hY' := hY₀) rfl hw).exists_unit
      ((hf.headHom (hX' := hX) (hY' := hY) rfl hw).headHom rfl hw)
    exact ⟨c, (headHom _ _).injective (hc.trans (headHom_smul ..).symm)⟩
  · rintro ⟨c, rfl⟩
    exact (headHom_smul H' H (c : K) f) ▸ (isAnnulusDeath_smul hf c).headHom rfl hw

end FoamCat

end
