import Mathlib.LinearAlgebra.Pi

/-!
# Functions on a part of a type

Let `ι ≃ κ` and let `P` be a part of `ι`.  The functions on `P`, with values in a ring, are the
functions on `κ` that vanish away from the image of `P`.  A chain complex whose chain groups are
given by parts of a basis is compared in this way with one given on the whole basis.

## Main results

* `Published3.Links.partIncl`: the inclusion, with its range in `mem_range_partIncl`.
* `Published3.Links.map_partIncl`: comparison of two linear maps by their matrix entries.
-/

noncomputable section

namespace Published3.Links

variable {R : Type*} [CommRing R] {ι κ : Type*} (e : ι ≃ κ) (P Q : ι → Prop)

/-- The functions on the part `P` of `ι` as functions on `κ`, by the correspondence `e` and by zero
away from `P`. -/
def partIncl : ({x // P x} → R) →ₗ[R] (κ → R) :=
  Function.ExtendByZero.linearMap R fun x : {x // P x} => e x.1

/-- The value at an element of the part. -/
theorem partIncl_apply_of_pos (v : {x // P x} → R) {x : ι} (hx : P x) :
    partIncl e P v (e x) = v ⟨x, hx⟩ :=
  (e.injective.comp Subtype.val_injective).extend_apply v _ ⟨x, hx⟩

/-- The value away from the part. -/
theorem partIncl_apply_of_neg (v : {x // P x} → R) {x : ι} (hx : ¬ P x) :
    partIncl e P v (e x) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hx (e.injective hy ▸ y.2)

/-- Different functions on the part stay different. -/
theorem injective_partIncl : Function.Injective (partIncl (R := R) e P) := fun v w h =>
  funext fun x => by
    rw [← partIncl_apply_of_pos e P v x.2, h, partIncl_apply_of_pos e P w x.2]

/-- The functions that come from the part are those that vanish away from it. -/
theorem mem_range_partIncl (w : κ → R) :
    w ∈ LinearMap.range (partIncl (R := R) e P) ↔ ∀ x, ¬ P x → w (e x) = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ x hx
    exact partIncl_apply_of_neg e P v hx
  · intro hw
    refine ⟨fun x => w (e x.1), funext fun k => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective k
    by_cases hx : P x
    · exact partIncl_apply_of_pos e P _ hx
    · exact (partIncl_apply_of_neg e P _ hx).trans (hw x hx).symm

/-- A basis vector goes to a basis vector. -/
theorem partIncl_single [DecidableEq ι] [DecidableEq κ] (x : {x // P x}) (a : R) :
    partIncl e P (Pi.single x a) = Pi.single (e x.1) a := by
  ext k
  obtain ⟨y, rfl⟩ := e.surjective k
  by_cases hy : P y
  · rw [partIncl_apply_of_pos e P _ hy]
    simp [Pi.single_apply, Subtype.ext_iff]
  · rw [partIncl_apply_of_neg e P _ hy, Pi.single_eq_of_ne]
    exact fun h => hy (e.injective h ▸ x.2)

variable {e P Q}

/-- **Comparison by matrix entries.**  If the entries of `T` between basis vectors of `P` and of `Q`
are those of `S`, up to a factor `ε`, and those that lead out of `Q` vanish, then `T` is `ε S` on
the functions on `P`. -/
theorem map_partIncl [Finite ι] [DecidableEq ι] [DecidableEq κ] {T : (κ → R) →ₗ[R] (κ → R)}
    {S : ({x // P x} → R) →ₗ[R] ({y // Q y} → R)} {ε : R}
    (hT : ∀ (x : {x // P x}) (y : ι) (hy : Q y),
      T (Pi.single (e x.1) 1) (e y) = ε * S (Pi.single x 1) ⟨y, hy⟩)
    (hT' : ∀ (x : {x // P x}) (y : ι), ¬ Q y → T (Pi.single (e x.1) 1) (e y) = 0)
    (v : {x // P x} → R) : T (partIncl e P v) = ε • partIncl e Q (S v) := by
  have key : T ∘ₗ partIncl e P = ε • partIncl e Q ∘ₗ S := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun k => ?_)
    obtain ⟨y, rfl⟩ := e.surjective k
    change T (partIncl e P (Pi.single x 1)) (e y) = ε * partIncl e Q (S (Pi.single x 1)) (e y)
    rw [partIncl_single]
    by_cases hy : Q y
    · rw [hT x y hy, partIncl_apply_of_pos e Q _ hy]
    · rw [hT' x y hy, partIncl_apply_of_neg e Q _ hy, mul_zero]
  exact LinearMap.congr_fun key v

end Published3.Links
