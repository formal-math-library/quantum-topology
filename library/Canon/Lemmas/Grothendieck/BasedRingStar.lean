/-
A ring isomorphism onto the Grothendieck ring that matches the basis of a based ring with the
classes of simple objects carries the involution to duality.
-/
import Canon.Lemmas.Grothendieck.BasedRing

/-!
# An isomorphism of based rings onto a Grothendieck ring respects duals

Let `k` be an algebraically closed field, `C` a semisimple multitensor category over `k`, and
`e` a ring isomorphism from a ring `R` with a `ℤ`-basis `b` onto the Grothendieck ring of `C`
that maps the basis onto the set of classes of simple objects. If `star` is a map of the index
set with `τ (b i * b j) = 0` for `i ≠ star j`, as the involution of a based ring is, then `e`
sends `b (star i)` to the class of a right dual of the simple object whose class is `e (b i)`
(`TensorCat.GrothendieckRing.ringEquiv_basis_star`). So nothing about duals has to be asked of
an isomorphism of based rings onto a Grothendieck ring: matching the bases is enough.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

namespace GrothendieckRing

open ZPlusRingB

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]
  {R : Type*} [Ring R] {ι : Type*} (b : Basis ι ℤ R) {star : ι → ι}

include k

/-- A ring isomorphism `e` from a ring with basis `b` onto the Grothendieck ring of a semisimple
multitensor category over an algebraically closed field, mapping the basis onto the classes of
simple objects, respects duals: if `star` is an involution of the index set with
`τ (b i * b j) = 0` for `i ≠ star j`, and `e (b i)` is the class of the simple object `X` with
right dual `D`, then `e (b (star i))` is the class of `D`. -/
theorem ringEquiv_basis_star (hinv : Function.Involutive star)
    (h0 : ∀ i j, i ≠ star j → tau b (b i * b j) = 0)
    (e : R ≃+* GrothendieckRing C) (he : e '' Set.range b = simpleClasses C)
    (i : ι) (X D : C) [Simple X] [ExactPairing X D] (hi : e (b i) = mk X) :
    e (b (star i)) = mk D := by
  classical
  let := IsLocallyFinite.toAbelian k C
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  let b' : Basis ι ℤ (GrothendieckRing C) := b.map e.toAddEquiv.toIntLinearEquiv
  have hmap : ∀ j, b' j = e (b j) := fun j => Basis.map_apply _ _ _
  have hr : Set.range b' = simpleClasses C := by
    rw [← he, ← Set.range_comp]
    rfl
  have hex : ∀ j, ∃ Y : C, Simple Y ∧ b' j = mk Y := fun j => by
    have : b' j ∈ simpleClasses C := hr ▸ Set.mem_range_self j
    exact this
  choose Y hY hbY using hex
  have hD : Simple D := IsMultitensor.simple_of_exactPairing k X D
  obtain ⟨j, hj⟩ : ∃ j, b' j = mk D := by
    have : (mk D : GrothendieckRing C) ∈ Set.range b' := hr ▸ ⟨D, hD, rfl⟩
    exact this
  obtain ⟨eX⟩ := nonempty_iso_of_eq_mk k b' hY hbY i X ((hmap i).trans hi)
  obtain ⟨eD⟩ := nonempty_iso_of_eq_mk k b' hY hbY j D hj
  let p : ExactPairing (Y i) D := exactPairingCongrLeft eX
  have hτ : tau b' (b' i * b' j) = 1 := by
    rw [tau_basis_mul_basis_eq_finrank k b' hY hbY i j D,
      (Linear.homCongr k (Iso.refl D) eD).finrank_eq,
      finrank_endomorphism_simple_eq_one k D, Nat.cast_one]
  have htau : tau b (b i * b j) = 1 := by
    rw [← ZPlusRingB.tau_ringEquiv b b' e (Equiv.refl ι) (fun l => (hmap l).symm), map_mul,
      ← hmap, ← hmap]
    exact hτ
  have hij : i = star j := by
    by_contra hne
    rw [h0 i j hne] at htau
    exact zero_ne_one htau
  rw [hij, hinv j, ← hmap, hj]

end GrothendieckRing

end TensorCat
