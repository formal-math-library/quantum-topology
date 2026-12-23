import Canon.Lemmas.LanglandsSatake.Window.Representative

/-!
# Closed realisations from lifts that fill the windows at zero

When every object of a window starting at zero is the lift of an object of that level, the
realisation is closed under products.

## Main definitions

* `LanglandsSatake.Window.Realisation.closureOfSurjective`
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window.Realisation

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] {W : Product S} {C : Type u'}
  [Category.{v'} C] (R : Realisation W C)
  (h : ∀ n, 0 < n → ∀ Y : S 0 n, ∃ (A : C) (hA : R.lev A ≤ n - 0), Nonempty (R.obj 0 n A hA ≅ Y))

/-- **A realisation whose lifts fill the windows at zero is closed.** -/
def closureOfSurjective : R.Closure where
  obj A B := (h (R.lev A + R.lev B + 2) (Nat.succ_pos _)
    (W.prod (R.obj (R.lev B + 1) _ A (by omega)) (R.obj 0 (R.lev B + 1) B (by omega)))).choose
  lev_obj_le A B :=
    (h (R.lev A + R.lev B + 2) (Nat.succ_pos _) _).choose_spec.choose.trans (Nat.sub_le _ _)
  isoBase A B := (h (R.lev A + R.lev B + 2) (Nat.succ_pos _) _).choose_spec.choose_spec.some

end LanglandsSatake.Window.Realisation

end
