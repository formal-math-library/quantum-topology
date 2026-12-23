/-
Crossings and dotted cups in front of the stages of a half of the Kirby colour.
-/
import Canon.FoamCategories.Kirby.ColouredExtension
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StepCocones

/-!
# Stages of a half of the Kirby colour at the tensor powers

The map from `q^(-n) cⁿ` to a half of the Kirby colour of the parity of `n` is unchanged by a
crossing in front of it and turns a dotted cup into the map from two strands fewer.

## Main results

* `FoamCat.crossing_comp_colourStage`: crossings are absorbed.
* `FoamCat.dottedCup_comp_colourStage`: dotted cups are absorbed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k]

/-- The crossing `1 - cup ∘ cap` of two neighbouring strands. -/
def strandCrossing (t : ℤ) {n : ℕ} (a b : ℕ) (h : a + 2 + b = n) :
    ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k t n :=
  𝟙 _ - gen (t := t) (s := t) (m := a + b) .cap a b (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]) (sub_self t).symm ≫
    gen .cup a b (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod]; omega) (sub_self t).symm

variable [CharZero k]

/-- A crossing followed by the symmetriser is the symmetriser. -/
theorem crossing_comp_dottedSymmetrizer (t : ℤ) {n a b : ℕ} (h : a + 2 + b = n) :
    strandCrossing (k := k) t a b h ≫ dottedSymmetrizer k t n = dottedSymmetrizer k t n := by
  rw [strandCrossing, Preadditive.sub_comp, Category.id_comp, Category.assoc,
    cup_comp_dottedSymmetrizer, comp_zero, sub_zero]

/-- A dotted cup before the larger symmetriser may have the smaller one in front. -/
theorem symmetrizer_comp_dottedCup {t s : ℤ} (n : ℕ) (h : t - s = 2) :
    dottedSymmetrizer k t n ≫ dottedCup n h ≫ dottedSymmetrizer k s (n + 2) =
      dottedCup n h ≫ dottedSymmetrizer k s (n + 2) := by
  refine symmetrizer_comp_of_cup_comp (𝟭 (ShiftedDottedTL k)) t n
    (dottedCup n h ≫ dottedSymmetrizer k s (n + 2)) fun l a b hl hn => ?_
  have e₁ : a + b = l := by simpa [DottedTLGen.dom] using hl
  have e₂ : a + 2 + b = n := by simpa [DottedTLGen.cod] using hn
  have pass : gen (k := k) (t := t) (s := t) .cup a b hl hn (sub_self _).symm ≫ dottedCup n h =
      (gen (k := k) (t := t) (s := t) (n := l) (m := l + 2) .cup l 0 rfl rfl (sub_self _).symm ≫
          gen (m := l + 2) (s := s) .dot (l + 1) 0 rfl rfl h.symm) ≫
        gen (m := n + 2) .cup a (b + 2) (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) (sub_self _).symm :=
    Subtype.ext (DottedTL.cup_outer_cup_dot a b hl hn)
  change gen (k := k) (t := t) (s := t) .cup a b hl hn (sub_self _).symm ≫
    dottedCup n h ≫ dottedSymmetrizer k s (n + 2) = 0
  rw [← Category.assoc, pass, Category.assoc, cup_comp_dottedSymmetrizer, comp_zero]

/-- The map from `q^(-n) cⁿ`, for `n = m + 2 j`, to the half `ω_m`. -/
def colourStage (k : Type) [Field k] [CharZero k] (m j : ℕ) :
    (colourEmbedding k).obj (ShiftedDottedTL.obj k (-((m + 2 * j : ℕ) : ℤ)) (m + 2 * j)) ⟶
      kirbyColourPart k m :=
  Ind.yoneda.map ((kirbySystem k m).obj j).decompId_p ≫
    colimit.ι (kirbySystem k m ⋙ Ind.yoneda) j

/-- A map that the symmetrisers at both ends carry to another gives the same map into the half. -/
theorem colourEmbedding_map_comp_projection {t s : ℤ} {n n' : ℕ}
    (f : ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s n')
    (g : symPower k t n ⟶ symPower k s n')
    (h : (Mat_.embedding _).map (f ≫ dottedSymmetrizer k s n') = g.f) :
    (Mat_.embedding _ ⋙ toKaroubi _).map f ≫ (symPower k s n').decompId_p =
      (symPower k t n).decompId_p ≫ g := by
  refine Karoubi.Hom.ext ?_
  change (Mat_.embedding _).map f ≫ (symPower k s n').p = (symPower k t n).p ≫ g.f
  rw [Karoubi.p_comp, ← h, Functor.map_comp]
  rfl

/-- Crossings are absorbed by the stages. -/
theorem crossing_comp_colourStage (m j : ℕ) {a b : ℕ} (h : a + 2 + b = m + 2 * j) :
    (colourEmbedding k).map (strandCrossing _ a b h) ≫ colourStage k m j =
      colourStage k m j := by
  have e := colourEmbedding_map_comp_projection
    (strandCrossing (k := k) (-((m + 2 * j : ℕ) : ℤ)) a b h) (𝟙 _)
    (by rw [crossing_comp_dottedSymmetrizer]; rfl)
  rw [Category.comp_id] at e
  exact (Category.assoc _ _ _).symm.trans (congrArg (CategoryStruct.comp · _)
    ((Ind.yoneda.map_comp _ _).symm.trans (congrArg Ind.yoneda.map e)))

/-- Dotted cups are absorbed by the stages. -/
theorem dottedCup_comp_colourStage (m j : ℕ) :
    (colourEmbedding k).map (dottedCup (t := -((m + 2 * j : ℕ) : ℤ))
        (s := -((m + 2 * (j + 1) : ℕ) : ℤ)) (m + 2 * j) (by push_cast; ring)) ≫
        colourStage k m (j + 1) = colourStage k m j := by
  have e := colourEmbedding_map_comp_projection
    (dottedCup (k := k) (t := -((m + 2 * j : ℕ) : ℤ)) (s := -((m + 2 * (j + 1) : ℕ) : ℤ))
      (m + 2 * j) (by push_cast; ring))
    (symPowerStep (m + 2 * j) (by push_cast; ring))
    (congrArg (Mat_.embedding _).map (symmetrizer_comp_dottedCup _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (CategoryStruct.comp · _)
    ((Ind.yoneda.map_comp _ _).symm.trans ((congrArg Ind.yoneda.map e).trans
      (Ind.yoneda.map_comp _ _)))).trans ((Category.assoc _ _ _).trans ?_)
  refine congrArg (Ind.yoneda.map _ ≫ ·) ?_
  have hw := colimit.w (kirbySystem k m ⋙ Ind.yoneda) (homOfLE (Nat.le_succ j))
  rw [Functor.comp_map, kirbySystem_map_succ m j (by push_cast; ring)] at hw
  exact hw

end FoamCat

end
