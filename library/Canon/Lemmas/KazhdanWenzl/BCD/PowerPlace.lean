import Canon.Lemmas.KazhdanWenzl.BCD.SelfDualCrossing
import Canon.Lemmas.KazhdanWenzl.PowerHecke
import Canon.Lemmas.KazhdanWenzl.PowerTower

/-!
# Placing endomorphisms on neighbouring factors of a tensor power, as algebra maps

* `KazhdanWenzl.ePlaceAlgHom`: `e ↦ ePlace e m i` as an algebra homomorphism, for `i + 2 ≤ m`.
* `KazhdanWenzl.exists_ePlaceTriple`: an algebra homomorphism from `End ((X ⊗ X) ⊗ X)` that
  takes the two copies of an endomorphism of `X ⊗ X` to the placed endomorphisms at `i` and
  `i + 1`.
* `KazhdanWenzl.ePlace_comm`: placed endomorphisms with distant places commute.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- Endomorphisms placed on two disjoint pairs of neighbouring factors commute. -/
theorem ePlace_comm {X : C} (f g : X ⊗ X ⟶ X ⊗ X) {m i j : ℕ} (hij : i + 2 ≤ j)
    (hj : j + 2 ≤ m) :
    ePlace f m i ≫ ePlace g m j = ePlace g m j ≫ ePlace f m i := by
  induction m, hj using Nat.le_induction with
  | base =>
    rw [ePlace_last g j, ePlace_succ f (m := j + 1) (by omega), ePlace_succ f hij]
    exact lastTwo_comm g (ePlace f j i)
  | succ m hm ih =>
    rw [ePlace_succ f (show i + 2 ≤ m by omega), ePlace_succ g hm, ← comp_whiskerRight, ih,
      comp_whiskerRight]

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Placing an endomorphism of `X ⊗ X` on the factors `i + 1`, `i + 2` of `lpow X m`, as an
algebra homomorphism. -/
def ePlaceAlgHom (X : C) : ∀ {m i : ℕ}, i + 2 ≤ m → End (X ⊗ X) →ₐ[k] End (lpow X m)
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | m + 2, i, h =>
    if hi : i = m then lastTwoAlgHom k X (lpow X m)
    else (whiskerRightAlgHom k (lpow X (m + 1)) X).comp
      (ePlaceAlgHom X (show i + 2 ≤ m + 1 by omega))

/-- The value of `ePlaceAlgHom`. -/
theorem ePlaceAlgHom_apply (X : C) {m i : ℕ} (h : i + 2 ≤ m) (f : End (X ⊗ X)) :
    ePlaceAlgHom k X h f = ePlace f m i := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [ePlace_last]
    simp [ePlaceAlgHom]
  | succ m hm ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [ePlace_succ f hm, ← ih, ePlaceAlgHom, dif_neg (show i ≠ m by omega)]
    rfl

/-- For `i + 3 ≤ m` some algebra homomorphism from `End ((X ⊗ X) ⊗ X)` to `End (lpow X m)`
takes an endomorphism of the first two factors to that endomorphism placed at `i`, and of the
last two factors to it placed at `i + 1`. -/
theorem exists_ePlaceTriple (X : C) {m i : ℕ} (h : i + 3 ≤ m) :
    ∃ F : End ((X ⊗ X) ⊗ X) →ₐ[k] End (lpow X m), ∀ f : X ⊗ X ⟶ X ⊗ X,
      F (End.of (SelfDual.onFirst f)) = ePlace f m i ∧
        F (End.of (SelfDual.onLast f)) = ePlace f m (i + 1) := by
  induction m, h using Nat.le_induction with
  | base =>
    refine ⟨lastThreeAlgHom k X (lpow X i), fun f => ⟨?_, ?_⟩⟩
    · rw [ePlace_succ f (m := i + 2) le_rfl, ePlace_last]
      exact lastThree_whiskerRight f (lpow X i)
    · rw [ePlace_last f (i + 1)]
      exact lastThree_lastTwo f (lpow X i)
  | succ m hm ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨(whiskerRightAlgHom k (lpow X m) X).comp F, fun f => ⟨?_, ?_⟩⟩
    · rw [ePlace_succ f (by omega), ← (hF f).1]
      rfl
    · rw [ePlace_succ f (by omega), ← (hF f).2]
      rfl

end KazhdanWenzl
