import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Restricting a connection to an open

A connection along a derivation `δ` of `R` extends uniquely to `S ⊗[R] M` along a derivation `ε`
of an `R`-algebra `S` that extends `δ`. For a localisation `S` this is the restriction of a
connection with a pole of order one to a smaller open; it is how the lifts on the members of a
cover are compared on their overlap.

* `Derivation.existsUnique_connection_baseChange`: existence and uniqueness.
-/

open TensorProduct

namespace Derivation

variable {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Algebra R S] (δ : Derivation k R R) (ε : Derivation k S S)
  {M : Type*} [AddCommGroup M] [Module R M]

/-- A connection along `δ` extends uniquely to the base change along any extension `ε` of
`δ`. -/
theorem existsUnique_connection_baseChange
    (h : ∀ r, ε (algebraMap R S r) = algebraMap R S (δ r)) {L : M →+ M}
    (hL : ∀ (r : R) (m : M), L (r • m) = δ r • m + r • L m) :
    ∃! L' : S ⊗[R] M →+ S ⊗[R] M,
      (∀ (s : S) (x : S ⊗[R] M), L' (s • x) = ε s • x + s • L' x) ∧
        ∀ m, L' (1 ⊗ₜ m) = 1 ⊗ₜ L m := by
  have hsmul : ∀ (r : R) (s : S), ε (r • s) = δ r • s + r • ε s := fun r s => by
    rw [Algebra.smul_def r s, Algebra.smul_def r (ε s), Algebra.smul_def (δ r) s, ε.leibniz, h,
      smul_eq_mul, smul_eq_mul]
    ring
  let f : S →+ M →+ S ⊗[R] M := AddMonoidHom.mk' (fun s =>
      AddMonoidHom.mk' (fun m => ε s ⊗ₜ m + s ⊗ₜ L m) fun m n => by
        simp only [map_add, tmul_add]; abel)
    fun s t => AddMonoidHom.ext fun m => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_tmul]; abel
  let L' := liftAddHom f fun (r : R) (s : S) (m : M) => by
    change ε (r • s) ⊗ₜ m + (r • s) ⊗ₜ L m = ε s ⊗ₜ (r • m) + s ⊗ₜ L (r • m)
    rw [hsmul, hL, add_tmul, tmul_add, smul_tmul, smul_tmul, smul_tmul]
    abel
  have happly : ∀ s m, L' (s ⊗ₜ m) = ε s ⊗ₜ m + s ⊗ₜ L m := fun _ _ => rfl
  refine ⟨L', ⟨fun s x => ?_, fun m => by simp [happly]⟩, ?_⟩
  · induction x with
    | zero => simp
    | tmul t m =>
      rw [smul_tmul', smul_eq_mul, happly, happly, ε.leibniz, smul_eq_mul, smul_eq_mul, smul_add,
        smul_tmul', smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, smul_eq_mul, add_tmul,
        mul_comm t (ε s)]
      abel
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
  · rintro L₂ ⟨h₂, h₂'⟩
    refine AddMonoidHom.ext fun x => ?_
    induction x with
    | zero => simp
    | tmul s m =>
      rw [happly, show s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) by simp [smul_tmul'], h₂, h₂',
        smul_tmul', smul_tmul']
      simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]

end Derivation
