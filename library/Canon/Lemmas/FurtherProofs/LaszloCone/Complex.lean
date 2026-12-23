/-
Complex velocities at a tuple in SU(n) and their cup product.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Pairing
import Canon.Lemmas.FurtherProofs.LaszloCone.Basic
import Canon.Lemmas.FurtherProofs.LaszloCone.Stable

/-!
# Complex velocities

The velocities of a tuple `a` in `SU(n)` are extended to tuples of complex matrices.  Those that
keep the relator to first order are the cocycles.  Their cup product gives a Hermitian form.

## Main definitions

* `LaszloCone.matAd`, `LaszloCone.wordAd`: the conjugations of complex matrices.
* `LaszloCone.freeCocycle`: the cocycle of the free group with given values at the generators.
* `LaszloCone.cocycles`: the complex cocycles.
* `LaszloCone.cup`: the cup product on the relator.
* `LaszloCone.letters`: the matrices of a tuple and their adjoints.
-/

open Matrix FlatConnection FurtherTheory.Faithful Goldman

noncomputable section

namespace LaszloCone

variable {g n : ℕ}

variable (n) in
/-- The conjugations of complex matrices by `SU(n)`. -/
def matAd : Representation ℂ (specialUnitaryGroup (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) where
  toFun k :=
    { toFun := fun X => k.1 * X * star k.1
      map_add' := fun X Y => by rw [mul_add, add_mul]
      map_smul' := fun c X => by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  map_one' := LinearMap.ext fun X => by simp
  map_mul' k l := LinearMap.ext fun X => by simp [mul_assoc]

/-- The conjugation of a matrix. -/
theorem matAd_apply (k : specialUnitaryGroup (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    matAd n k X = k.1 * X * star k.1 := rfl

/-- The conjugations by the values of a tuple at the words. -/
def wordAd (a : Tuple g n) :
    Representation ℂ (FreeGroup (Fin g × Fin 2)) (Matrix (Fin n) (Fin n) ℂ) :=
  (matAd n).comp (FreeGroup.lift a)

variable {a : Tuple g n}

/-- The conjugation by the value at a word. -/
theorem wordAd_apply (w : FreeGroup (Fin g × Fin 2)) (X : Matrix (Fin n) (Fin n) ℂ) :
    wordAd a w X = (FreeGroup.lift a w).1 * X * star (FreeGroup.lift a w).1 := rfl

/-- A cocycle of the free group is determined by its values at the generators. -/
theorem cocycle_ext {u v : FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ x y, u (x * y) = u x + wordAd a x (u y))
    (hv : ∀ x y, v (x * y) = v x + wordAd a x (v y))
    (h : ∀ s, u (FreeGroup.of s) = v (FreeGroup.of s)) : u = v := funext fun w => by
  induction w using FreeGroup.induction_on with
  | C1 => rw [cocycle_one hu, cocycle_one hv]
  | of s => exact h s
  | inv_of s _ => rw [cocycle_inv hu, cocycle_inv hv, h]
  | mul x y hx hy => rw [hu, hv, hx, hy]

variable (a) in
/-- The cocycle of the free group with given values at the generators. -/
def freeCocycle : (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ]
    FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ where
  toFun u := (exists_freeCocycle (wordAd a) u).choose
  map_add' u v := by
    have hu := (exists_freeCocycle (wordAd a) u).choose_spec
    have hv := (exists_freeCocycle (wordAd a) v).choose_spec
    have h := (exists_freeCocycle (wordAd a) (u + v)).choose_spec
    refine cocycle_ext h.1 (fun x y => ?_) fun s => ?_
    · simp only [Pi.add_apply, hu.1, hv.1, map_add]
      abel
    · rw [h.2, Pi.add_apply, Pi.add_apply, hu.2, hv.2]
  map_smul' c u := by
    have hu := (exists_freeCocycle (wordAd a) u).choose_spec
    have h := (exists_freeCocycle (wordAd a) (c • u)).choose_spec
    refine cocycle_ext h.1 (fun x y => ?_) fun s => ?_
    · simp only [Pi.smul_apply, hu.1, map_smul, smul_add, RingHom.id_apply]
    · rw [h.2, Pi.smul_apply, RingHom.id_apply, Pi.smul_apply, hu.2]

/-- The cocycle identity. -/
theorem freeCocycle_mul (u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    (x y : FreeGroup (Fin g × Fin 2)) :
    freeCocycle a u (x * y) = freeCocycle a u x + wordAd a x (freeCocycle a u y) :=
  (exists_freeCocycle (wordAd a) u).choose_spec.1 x y

/-- The values at the generators. -/
@[simp] theorem freeCocycle_of (u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) (s : Fin g × Fin 2) :
    freeCocycle a u (FreeGroup.of s) = u s :=
  (exists_freeCocycle (wordAd a) u).choose_spec.2 s

/-- The cocycle with given values at the generators is unique. -/
theorem eq_freeCocycle {u : FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ x y, u (x * y) = u x + wordAd a x (u y)) :
    u = freeCocycle a fun s => u (FreeGroup.of s) :=
  cocycle_ext hu (freeCocycle_mul _) fun s => by rw [freeCocycle_of]

variable (a) in
/-- The complex velocities that keep the relator to first order. -/
def cocycles : Submodule ℂ (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.ker (LinearMap.proj (FreeGroup.mk (surfaceWord g)) ∘ₗ freeCocycle a)

/-- Membership in the space of cocycles. -/
theorem mem_cocycles {u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} :
    u ∈ cocycles a ↔ freeCocycle a u (FreeGroup.mk (surfaceWord g)) = 0 := Iff.rfl

variable (n) in
/-- The trace form of complex matrices. -/
def traceForm : LinearMap.BilinForm ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.compr₂ (LinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ)) (traceLinearMap (Fin n) ℂ ℂ)

/-- The trace form is the trace of the product. -/
theorem traceForm_apply (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n X Y = Matrix.trace (X * Y) := rfl

variable (a) in
/-- The cup product of two complex velocities on the relator. -/
def cup : LinearMap.BilinForm ℂ (Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.mk₂ ℂ (fun u v => handleSum handleA handleB fun x y =>
    traceForm n (freeCocycle a u x) (wordAd a x (freeCocycle a v y)))
    (fun u u' v => by
      simp only [handleSum, map_add, Pi.add_apply, LinearMap.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c u v => by
      simp only [handleSum, map_smul, Pi.smul_apply, LinearMap.smul_apply, Finset.smul_sum,
        smul_add, smul_sub])
    (fun u v v' => by
      simp only [handleSum, map_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    fun c u v => by
      simp only [handleSum, map_smul, Pi.smul_apply, Finset.smul_sum, smul_add, smul_sub]

/-- The cup product as a sum over the handles. -/
theorem cup_apply (u v : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) :
    cup a u v = handleSum handleA handleB fun x y =>
      traceForm n (freeCocycle a u x) (wordAd a x (freeCocycle a v y)) := rfl

variable (a) in
/-- The matrices of a tuple and their adjoints. -/
def letters : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {s | ∃ x, s = (a x).1 ∨ s = star (a x).1}

end LaszloCone

end
