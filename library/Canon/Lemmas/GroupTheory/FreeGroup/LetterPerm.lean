import Canon.Lemmas.GroupTheory.FreeGroup.CyclicLength
import Canon.Lemmas.GroupTheory.FreeGroup.Letter
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Automorphisms of a free group that permute the letters

## Main definitions

* `FreeGroup.letterPerms`: the permutations of the letters that commute with inversion.
* `FreeGroup.permAut`: the automorphisms they give.

## Main results

* `FreeGroup.cyclicLength_permAut`
-/

namespace FreeGroup

variable {α : Type*}

/-- The permutations of the letters that commute with inversion. -/
def letterPerms (α : Type*) : Subgroup (Equiv.Perm (α × Bool)) where
  carrier := {π | ∀ l, π (flipLetter l) = flipLetter (π l)}
  one_mem' _ := rfl
  mul_mem' {π ρ} hπ hρ l := by simp only [Equiv.Perm.mul_apply]; rw [hρ, hπ]
  inv_mem' {π} hπ l := π.injective (by rw [hπ]; simp)

/-- A permutation in `letterPerms` commutes with inversion. -/
theorem letterPerms_apply_flipLetter (π : letterPerms α) (l : α × Bool) :
    (π : Equiv.Perm (α × Bool)) (flipLetter l) =
      flipLetter ((π : Equiv.Perm (α × Bool)) l) :=
  π.2 l

/-- The extension of a permutation of letters has its values on letters. -/
theorem liftLetters_perm (π : letterPerms α) (l : α × Bool) :
    liftLetters (fun k => letterVal ((π : Equiv.Perm (α × Bool)) k)) (letterVal l) =
      letterVal ((π : Equiv.Perm (α × Bool)) l) :=
  liftLetters_letterVal
    (fun k => by rw [letterPerms_apply_flipLetter, letterVal_flipLetter]) l

/-- The automorphism of a permutation of the letters. -/
def permAut : letterPerms α →* MulAut (FreeGroup α) :=
  MonoidHom.mk' (fun π => autOfLetters (fun l => letterVal ((π : Equiv.Perm (α × Bool)) l))
    (fun l => letterVal (((π⁻¹ : letterPerms α) : Equiv.Perm (α × Bool)) l))
    (fun x => by rw [liftLetters_perm]; simp [show of x = letterVal (x, true) from rfl])
    (fun x => by rw [liftLetters_perm]; simp [show of x = letterVal (x, true) from rfl]))
    fun π ρ => mulAut_ext_letters fun l => by
      rw [MulAut.mul_apply, autOfLetters_apply, autOfLetters_apply, autOfLetters_apply,
        liftLetters_perm (π * ρ) l, liftLetters_perm ρ l, liftLetters_perm π]
      rfl

/-- The automorphism of a permutation of letters moves each letter by it. -/
@[simp] theorem permAut_letterVal (π : letterPerms α) (l : α × Bool) :
    permAut π (letterVal l) = letterVal ((π : Equiv.Perm (α × Bool)) l) :=
  liftLetters_perm π l

/-- The automorphism of a permutation acts on a word letter by letter. -/
theorem permAut_mk (π : letterPerms α) (w : List (α × Bool)) :
    permAut π (mk w) = mk (w.map (π : Equiv.Perm (α × Bool))) := by
  rw [← MulEquiv.coe_toMonoidHom, map_mk_eq_prod, mk_eq_prod_letterVal, List.map_map]
  simp [Function.comp_def]

/-- A permutation of letters keeps a word cyclically reduced. -/
theorem isCyclicallyReduced_map_perm (π : letterPerms α) {w : List (α × Bool)}
    (hw : IsCyclicallyReduced w) :
    IsCyclicallyReduced (w.map (π : Equiv.Perm (α × Bool))) := by
  have key : ∀ a b : α × Bool, (a.1 = b.1 → a.2 = b.2) →
      ((π : Equiv.Perm (α × Bool)) a).1 = ((π : Equiv.Perm (α × Bool)) b).1 →
      ((π : Equiv.Perm (α × Bool)) a).2 = ((π : Equiv.Perm (α × Bool)) b).2 := by
    intro a b hab h
    rcases fst_eq_fst_iff.1 h with h' | h'
    · rw [h']
    · rw [← letterPerms_apply_flipLetter] at h'
      obtain rfl := (π : Equiv.Perm (α × Bool)).injective h'
      simp [flipLetter] at hab
  refine ⟨List.isChain_map_of_isChain _ (fun a b hab => key a b hab) hw.1, fun p hp q hq => ?_⟩
  simp only [List.getLast?_map, List.head?_map, Option.mem_map] at hp hq
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  exact key a b (hw.2 a ha b hb)

variable [DecidableEq α]

/-- An automorphism permuting the letters keeps cyclic lengths. -/
@[simp] theorem cyclicLength_permAut (π : letterPerms α) (g : FreeGroup α) :
    cyclicLength (permAut π g) = cyclicLength g := by
  rw [cyclicLength_eq_length (isCyclicallyReduced_map_perm π (isCyclicallyReduced_cyclicWord g)),
    List.length_map]
  · rfl
  · rw [← permAut_mk, ← MulEquiv.coe_toMonoidHom]
    exact MonoidHom.map_isConj _ (isConj_mk_cyclicWord g)

end FreeGroup
