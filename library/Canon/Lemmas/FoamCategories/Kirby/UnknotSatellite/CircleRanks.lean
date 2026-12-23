/-
Dimensions of the homology of nested circles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.GradedRank
import Canon.Lemmas.FoamCategories.Kirby.UnknotCabling
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.NestedRuns

/-!
# The homology of nested circles

The tower of `n` nested circles is `n` circles in degree zero.  The maps to it from the shifted
empty collection have the subsets of the circles of one degree as a basis.

## Main results

* `FoamCat.exists_nestedTower_iso`: the tower of nested circles.
* `FoamCat.nonempty_emptyHom_equiv`: the maps from the empty collection.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- **The tower of nested circles** is a collection of circles in degree zero. -/
theorem exists_nestedTower_iso [Nontrivial k] (n : ℕ) (q : ℤ) {S : List TowerStage}
    (e : S = nestedTower n q) (h : towerAfter 0 S = 0) :
    ∃ O : Smoothing (0 + 0), O.loopCount = n ∧ Nonempty (towerObj k 0 S h ≅
      (tangleClass k (0 + 0)).obj (summandKom 0 (ShiftedDotted.of k O q)).1) := by
  subst e
  have hword : stagesWord (nestedTower n q) = nestedCups n ++ nestedCaps n := by
    simp [nestedTower, stagesWord, TowerStage.word]
  have hh : stagesHShift (nestedTower n q) = 0 := by
    simp [nestedTower, stagesHShift, TowerStage.hShift]
  have hq : stagesQShift (nestedTower n q) = q := by
    simp [nestedTower, stagesQShift, TowerStage.qShift]
  have hw : wordAfter 0 (stagesWord (nestedTower n q)) = 0 := (wordAfter_stagesWord _ _).trans h
  have hs := (circlesIn_nested n).hasSmoothing (k := k) trivial (HasSmoothing.nil 0)
  obtain ⟨O, -, hl, G⟩ := (hword ▸ hs : HasSmoothing k 0 (stagesWord (nestedTower n q)) _
    _).nonempty_shifted hw
  obtain ⟨F⟩ := nonempty_stagesIso (k := k) 0 (nestedTower n q) h hw
  obtain ⟨G⟩ := G (stagesHShift (nestedTower n q)) (stagesQShift (nestedTower n q))
  refine ⟨O, by omega, ⟨HomotopyCategory.isoOfHomotopyEquiv F ≪≫ G ≪≫ eqToIso ?_⟩⟩
  rw [hh, hq]

/-- **The maps from the empty collection** to shifted circles. -/
theorem nonempty_emptyHom_equiv {O : Smoothing 0} {n : ℕ} (hO : O.loopCount = n) (t q : ℤ) :
    Nonempty (((tangleClass k 0).obj (summandKom 0 (ShiftedDotted.emptyShifted k (-q))).1 ⟶
      (tangleClass k 0).obj (summandKom 0 (ShiftedDotted.of k O (-t))).1) ≃ₗ[k]
        ({x : Fin n → Bool // KirbyColour.monomialDegree t x = q} → k)) := by
  let L : (ShiftedDotted.emptyShifted k (-q) ⟶ ShiftedDotted.of k O (-t)) →ₗ[k]
      ((tangleClass k 0).obj (summandKom 0 (ShiftedDotted.emptyShifted k (-q))).1 ⟶
        (tangleClass k 0).obj (summandKom 0 (ShiftedDotted.of k O (-t))).1) :=
    { toFun := fun φ => (tangleClass k 0).map (oneSummandHom 0 φ)
      map_add' := fun f g => (congrArg (tangleClass k 0).map (HomologicalComplex.hom_ext
        (oneSummandHom 0 (f + g)) (oneSummandHom 0 f + oneSummandHom 0 g) fun _ => rfl)).trans
          ((tangleClass k 0).map_add)
      map_smul' := fun c f => (congrArg (tangleClass k 0).map (HomologicalComplex.hom_ext
        (oneSummandHom 0 (c • f)) (c • oneSummandHom 0 f) fun _ => rfl)).trans
          ((tangleClass k 0).map_smul c _) }
  let ε : O.Loop ≃ Fin n := Fintype.equivFinOfCardEq hO
  have hdeg : ∀ x : Fin n → Bool, O.stateDegree (Finset.univ.filter fun l => x (ε l) = true) =
      -q - -t ↔ KirbyColour.monomialDegree t x = q := fun x => by
    have hx : (Finset.univ.filter fun l => x (ε l) = true).card = Kirby.Pol.weight x :=
      (Finset.card_filter _ _).trans (ε.sum_comp fun j => if x j = true then 1 else 0)
    change (Fintype.card O.Loop : ℤ) - 2 * (Finset.univ.filter fun l => x (ε l) = true).card = _ ↔ _
    rw [hx, show Fintype.card O.Loop = n from hO, KirbyColour.monomialDegree]
    omega
  let σ : {x : Fin n → Bool // KirbyColour.monomialDegree t x = q} ≃ O.StatesOfDegree (-q - -t) :=
    { toFun := fun x => ⟨Finset.univ.filter fun l => x.1 (ε l) = true, (hdeg x.1).2 x.2⟩
      invFun := fun T => ⟨fun i => decide (ε.symm i ∈ T.1),
        (hdeg _).1 (Eq.trans (congrArg O.stateDegree (Finset.ext fun l => by simp)) T.2)⟩
      left_inv := fun x => Subtype.ext (funext fun i => by simp)
      right_inv := fun T => Subtype.ext (Finset.ext fun l => by simp) }
  exact ⟨(LinearEquiv.ofBijective L (map_oneSummandHom_bijective 0)).symm ≪≫ₗ
    (ShiftedDotted.closedHomBasis k (-q) (ShiftedDotted.of k O (-t))).equivFun ≪≫ₗ
      LinearEquiv.funCongrLeft k k σ⟩

end FoamCat

end
