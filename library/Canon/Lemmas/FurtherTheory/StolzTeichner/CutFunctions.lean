import Canon.Lemmas.FurtherTheory.StolzTeichner.Summand
import Canon.Lemmas.FurtherTheory.StolzTeichner.UnitFamily

/-!
# Functions that vanish outside an open and closed set

## Main definitions

* `FurtherTheory.cutFunctions K`: the family of these functions, with their products `cutProduct`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open ModuleSheaf

variable {S : CSManifold.{u}} {K K' L : Clopens S.space} {U : Opens S.space}

/-- The functions that vanish outside an open and closed set. -/
abbrev cutFunctions (K : Clopens S.space) : ModuleSheaf S :=
  (functionsSheaf S).cut K

/-- The product of functions that vanish outside open and closed sets. -/
abbrev cutProduct (K K' L : Clopens S.space) :
    Bilinear (cutFunctions K) (cutFunctions K') (cutFunctions L) :=
  (mulBilinear S).cut K K' L

theorem cutProduct_val (h : K ⊓ K' ≤ L) (x : (cutFunctions K).sections U)
    (y : (cutFunctions K').sections U) :
    ((cutProduct K K' L).app U x y).1 = (mulBilinear S).app U x.1 y.1 := by
  let b := (mulBilinear S).precomp ((functionsSheaf S).cutIn K) ((functionsSheaf S).cutIn K')
  have hz : indicator (K ⊓ K') U • b.app U x y = b.app U x y := by
    rw [← indicator_mul, mul_smul, indicator_smul_right, indicator_smul_left]
  change indicator L U • b.app U x y = b.app U x y
  rw [← hz, smul_smul, indicator_mul, inf_eq_right.2 h]

theorem indicator_mul_val (h : K ≤ L) (x : (cutFunctions K).sections U) :
    (mulBilinear S).app U (indicator L U) x.1 = x.1 := by
  have hx : indicator K U • x.1 = x.1 := x.2
  change indicator L U • x.1 = x.1
  rw [← hx, smul_smul, indicator_mul, inf_eq_right.2 h]

theorem mul_indicator_val (h : K ≤ L) (x : (cutFunctions K).sections U) :
    (mulBilinear S).app U x.1 (indicator L U) = x.1 :=
  ((S.functions U).even_comm _ x.1 (parity_indicator L U)).symm.trans (indicator_mul_val h x)

theorem bijective_cutOut (hK : K = ⊤) (U : Opens S.space) :
    Function.Bijective (((functionsSheaf S).cutOut (K := K) le_rfl).app U) := by
  have e : ∀ a : S.functions U, indicator K U • a = a := fun a => by
    rw [indicator_of_le (hK ▸ le_top), one_smul]
  exact ⟨fun a b h => (e a).symm.trans ((congrArg Subtype.val h).trans (e b)),
    fun x => ⟨x.1, Subtype.ext (e x.1)⟩⟩

theorem subsingleton_cutFunctions (hK : K = ⊥) (U : Opens S.space) :
    Subsingleton ((cutFunctions K).sections U) := by
  have e : ∀ x : (cutFunctions K).sections U, x.1 = (0 : S.functions U) := fun x => by
    have hx : indicator K U • x.1 = x.1 := x.2
    rw [← hx, indicator_of_le_compl (by rw [hK]; exact fun _ _ h => h)]
    exact zero_smul _ _
  exact ⟨fun x y => Subtype.ext ((e x).trans (e y).symm)⟩

/-- The function that is one on an open and closed set and zero elsewhere. -/
def cutOne (K : Clopens S.space) : (cutFunctions K).sections ⊤ :=
  ⟨indicator K ⊤, (indicator_mul K K ⊤).trans (by rw [inf_idem])⟩

end FurtherTheory
