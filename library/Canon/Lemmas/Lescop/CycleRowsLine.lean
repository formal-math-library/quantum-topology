/-
The principal cofactor of the Artin relators along a line of colours.
-/
import Canon.Lemmas.Lescop.CycleRowsClosed

/-!
# The minor of a closed braid with all parallels killed, along a line

Free differentials commute with a change of the exponents.  So, for a homomorphism `ψ : H →+ ℤ`
with one value `e = ± 1` at all generators, the order of the Alexander module over `ℤ[H]` of a
closed braid with all loop words killed gives the principal cofactor of the relators with all
colours `t ^ e`.

## Main results

* `Alexander.map_multiMatrix_mapDomain`: free differentials and a change of exponents.
* `Lescop.associated_line_order_mul_eq_adjugate`.
-/

open AddMonoidAlgebra Alexander
open scoped BigOperators

noncomputable section

namespace Alexander

variable {α : Type*} [DecidableEq α] {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The free differential of a word after a change of exponents. -/
theorem map_multiRow_mapDomain (ψ : A →+ B) (χ : FreeGroup α →* Multiplicative A)
    (w : FreeGroup α) (j : α) :
    mapDomainRingHom ℤ ψ (multiRow χ w j) =
      multiRow ((AddMonoidHom.toMultiplicative ψ).comp χ) w j := by
  induction w using FreeGroup.induction_on generalizing j with
  | C1 => simp [multiRow_one]
  | of a =>
    rw [multiRow_of, multiRow_of, Pi.single_apply, Pi.single_apply,
      apply_ite (mapDomainRingHom ℤ ψ), map_one, map_zero]
  | inv_of a ih =>
    simp only [multiRow_inv, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, map_neg, map_mul, ih,
      mapDomainRingHom_apply, mapDomain_single]
    rfl
  | mul x y ihx ihy =>
    simp only [multiRow_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, ihx, ihy,
      mapDomainRingHom_apply, mapDomain_single]
    rfl

/-- The matrix of the free differentials after a change of exponents. -/
theorem map_multiMatrix_mapDomain {ι : Type*} (ψ : A →+ B) (r : ι → FreeGroup α)
    (χ : FreeGroup α →* Multiplicative A) :
    (multiMatrix r χ).map (mapDomainRingHom ℤ ψ) =
      multiMatrix r ((AddMonoidHom.toMultiplicative ψ).comp χ) :=
  Matrix.ext fun i j => map_multiRow_mapDomain ψ χ (r i) j

end Alexander

namespace Lescop

variable {H : Type*} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H] {N m : ℕ}
  {w : List (Fin (N + 1 - 1) × Bool)} {f : Fin m → Fin (N + 1)}
  {G : Type*} [Group G] {π : FreeGroup (Fin (N + 1)) →* G} {pr : G →* Multiplicative H}

/-- **The specialised order.**  With all loop words of a closed braid killed, over a free group of
rank at least two, the order read along `ψ` times `(t - 1) ^ (m + 2)`, for `m` cycles, is `t - 1`
times the principal cofactor of the relators with all colours `t ^ e`. -/
theorem associated_line_order_mul_eq_adjugate (hH : 2 ≤ Module.finrank ℤ H)
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hall : ∀ p, ∃ i, (Braid.strandPerm w).SameCycle (f i) p) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure
      (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))))
    (hpr : Function.Surjective pr) (ψ : H →+ ℤ) {e : ℤ} (he : IsUnit e)
    (hψ : ∀ p, ψ (pr (π (FreeGroup.of p))).toAdd = e) {Δ : AddMonoidAlgebra ℤ H}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ H) (MultiModule pr hpr) Δ) :
    Associated ((single 1 1 - 1) ^ (m + 2) * mapDomainRingHom ℤ ψ Δ)
      ((single 1 1 - 1) * (multiMatrix (Braid.artinRelator w)
        (FreeGroup.lift fun _ => Multiplicative.ofAdd e)).adjugate (Fin.last N) (Fin.last N)) := by
  have h := (associated_order_mul_eq_adjugate_of_two_le_finrank hH hf hall hπ hker hpr hΔ).map
    (mapDomainRingHom ℤ ψ)
  have hχ : (AddMonoidHom.toMultiplicative ψ).comp (pr.comp π) =
      FreeGroup.lift fun _ => Multiplicative.ofAdd e :=
    FreeGroup.ext_hom _ _ fun p => by
      rw [FreeGroup.lift_apply_of]
      exact congrArg Multiplicative.ofAdd (hψ p)
  have hadj : mapDomainRingHom ℤ ψ ((multiMatrix (Braid.artinRelator w) (pr.comp π)).adjugate
      (Fin.last N) (Fin.last N)) = (multiMatrix (Braid.artinRelator w)
        (FreeGroup.lift fun _ => Multiplicative.ofAdd e)).adjugate (Fin.last N) (Fin.last N) := by
    rw [← hχ, ← map_multiMatrix_mapDomain]
    exact congrFun (congrFun ((mapDomainRingHom ℤ ψ).map_adjugate _) _) _
  have hs : ∀ p, mapDomainRingHom ℤ ψ (single (pr (π (FreeGroup.of p))).toAdd (1 : ℤ)) =
      single e 1 := fun p => by
    rw [mapDomainRingHom_apply, mapDomain_single, hψ]
  rw [hadj, map_mul, map_mul, map_prod] at h
  simp only [map_sub, map_one, hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have ht : Associated (single 1 1 - 1 : AddMonoidAlgebra ℤ ℤ) (single e 1 - 1) := by
    rcases Int.isUnit_iff.1 he with rfl | rfl
    · exact Associated.refl _
    · refine ⟨-(Burau.monomialUnit (Multiplicative.ofAdd (-1 : ℤ))), ?_⟩
      rw [Units.val_neg, Burau.monomialUnit_val, toAdd_ofAdd, sub_mul, one_mul, mul_neg,
        single_mul_single, mul_one, add_neg_cancel, ← one_def]
      abel
  have ht' : Associated (single 1 1 - 1 : AddMonoidAlgebra ℤ ℤ) (1 - single e 1) := by
    rw [← neg_sub (single e 1)]
    exact ht.neg_right
  have hexp : ((single 1 1 - 1 : AddMonoidAlgebra ℤ ℤ)) ^ (m + 2) * mapDomainRingHom ℤ ψ Δ =
      (single 1 1 - 1) * ((single 1 1 - 1) ^ m * mapDomainRingHom ℤ ψ Δ * (single 1 1 - 1)) := by
    ring
  rw [hexp]
  exact ((((ht'.pow_pow).mul_right _).mul_mul ht).trans h).mul_left _

end Lescop

end
