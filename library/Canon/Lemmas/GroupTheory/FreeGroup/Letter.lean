import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Letters of a free group and automorphisms given on letters

A letter is a generator with an exponent `±1`. A map of the letters into a group that sends
inverse letters to inverse elements extends to a homomorphism, and the value at a word is the
product of the values at its letters.

## Main definitions

* `FreeGroup.flipLetter`, `FreeGroup.letterVal`
* `FreeGroup.liftLetters`
-/

namespace FreeGroup

variable {α : Type*} {G : Type*} [Group G]

/-- The inverse of a letter. -/
def flipLetter (l : α × Bool) : α × Bool := (l.1, !l.2)

/-- Inverting a letter twice gives it back. -/
@[simp] theorem flipLetter_flipLetter (l : α × Bool) : flipLetter (flipLetter l) = l := by
  simp [flipLetter]

/-- Inversion of letters is injective. -/
theorem flipLetter_injective : Function.Injective (flipLetter (α := α)) :=
  Function.Involutive.injective flipLetter_flipLetter

/-- The inverse of a letter is another letter. -/
@[simp] theorem flipLetter_ne (l : α × Bool) : flipLetter l ≠ l := by
  rcases l with ⟨x, b⟩
  simp [flipLetter]

/-- A letter differs from its inverse. -/
theorem ne_flipLetter (l : α × Bool) : l ≠ flipLetter l := (flipLetter_ne l).symm

/-- One letter is the inverse of another exactly when the second is that of the first. -/
theorem flipLetter_eq_iff {l m : α × Bool} : flipLetter l = m ↔ l = flipLetter m :=
  ⟨fun h => by rw [← h, flipLetter_flipLetter], fun h => by rw [h, flipLetter_flipLetter]⟩

/-- Two letters have the same generator exactly when they are equal or inverse. -/
theorem fst_eq_fst_iff {l m : α × Bool} : l.1 = m.1 ↔ l = m ∨ l = flipLetter m := by
  rcases l with ⟨x, b⟩
  rcases m with ⟨y, c⟩
  cases b <;> cases c <;> simp [flipLetter]

/-- The element of a letter. -/
def letterVal (l : α × Bool) : FreeGroup α := mk [l]

/-- The inverse letter has the inverse value. -/
@[simp] theorem letterVal_flipLetter (l : α × Bool) :
    letterVal (flipLetter l) = (letterVal l)⁻¹ :=
  rfl

/-- Different letters have different values. -/
theorem letterVal_injective : Function.Injective (letterVal (α := α)) := by
  classical
  intro l m h
  have := congrArg toWord h
  simpa [letterVal, toWord_mk, reduce_singleton] using this

/-- No letter has trivial value. -/
@[simp] theorem letterVal_ne_one (l : α × Bool) : letterVal l ≠ 1 := by
  classical
  intro h
  have := congrArg toWord h
  simp [letterVal, toWord_mk] at this

/-- The element of a word is the product of the values of its letters. -/
theorem mk_eq_prod_letterVal (L : List (α × Bool)) : mk L = (L.map letterVal).prod := by
  induction L with
  | nil => simp [← one_eq_mk]
  | cons l L ih => rw [List.map_cons, List.prod_cons, ← ih, letterVal, mul_mk]; rfl

/-- The image of a word is the product of the images of its letters. -/
theorem map_mk_eq_prod (f : FreeGroup α →* G) (L : List (α × Bool)) :
    f (mk L) = (L.map fun l => f (letterVal l)).prod := by
  rw [mk_eq_prod_letterVal, map_list_prod, List.map_map]
  rfl

/-- A homomorphism sends the inverse letter to the inverse image. -/
theorem map_letterVal_flipLetter (f : FreeGroup α →* G) (l : α × Bool) :
    f (letterVal (flipLetter l)) = (f (letterVal l))⁻¹ := by
  rw [letterVal_flipLetter, _root_.map_inv]

/-- Two homomorphisms that agree on all letters are equal. -/
theorem ext_letters {f g : FreeGroup α →* G} (h : ∀ l, f (letterVal l) = g (letterVal l)) :
    f = g :=
  ext_hom _ _ fun x => h (x, true)

/-- Automorphisms that agree on all letters are equal. -/
theorem mulAut_ext_letters {f g : MulAut (FreeGroup α)}
    (h : ∀ l, f (letterVal l) = g (letterVal l)) : f = g :=
  MulEquiv.ext fun x => DFunLike.congr_fun
    (ext_letters (f := f.toMonoidHom) (g := g.toMonoidHom) h) x

/-- The homomorphism with the given values on the letters, read off the positive ones. -/
def liftLetters (f : α × Bool → G) : FreeGroup α →* G := lift fun x => f (x, true)

/-- The extension of a map of letters that respects inversion has the given values on letters. -/
theorem liftLetters_letterVal {f : α × Bool → G} (hf : ∀ l, f (flipLetter l) = (f l)⁻¹)
    (l : α × Bool) : liftLetters f (letterVal l) = f l := by
  rcases l with ⟨x, b | b⟩
  · rw [show ((x, false) : α × Bool) = flipLetter (x, true) from rfl, map_letterVal_flipLetter,
      hf]
    exact congrArg _ lift_apply_of
  · exact lift_apply_of

/-- The automorphism with the given values on the letters and the given values of its inverse. -/
def autOfLetters (f g : α × Bool → FreeGroup α)
    (hgf : ∀ x : α, liftLetters g (f (x, true)) = of x)
    (hfg : ∀ x : α, liftLetters f (g (x, true)) = of x) : MulAut (FreeGroup α) :=
  (liftLetters f).toMulEquiv (liftLetters g)
    (ext_hom _ _ fun x => by simpa [liftLetters] using hgf x)
    (ext_hom _ _ fun x => by simpa [liftLetters] using hfg x)

/-- An automorphism given on letters acts as the extension of its map of letters. -/
theorem autOfLetters_apply (f g : α × Bool → FreeGroup α) (hgf hfg) (x : FreeGroup α) :
    autOfLetters f g hgf hfg x = liftLetters f x :=
  rfl

end FreeGroup
