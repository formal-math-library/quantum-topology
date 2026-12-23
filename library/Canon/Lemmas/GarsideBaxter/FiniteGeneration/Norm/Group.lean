/-
Finite cohomology of finite groups.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.CyclicGroup
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Finite
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.NormClass
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.GroupSmash
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.GroupTrace
import Mathlib.Algebra.CharP.Basic
import Mathlib.GroupTheory.RegularWreathProduct

/-!
# Finite cohomology of group algebras

Finite cohomology passes to smash products of group algebras by the norms of classes, so it holds
for every finite group: a `p`-group embeds in an iterated wreath product of groups of order `p`,
and for any group the transfer from a Sylow subgroup, or from the trivial one, finishes.

## Main results

* `GarsideBaxter.FiniteGeneration.hasFiniteCohomology_monoidAlgebra`.
-/

noncomputable section

universe u

namespace GarsideBaxter.FiniteGeneration

variable (k : Type u) [Field k]

/-- Finite cohomology passes to smash products of group algebras. -/
theorem hasFiniteCohomology_monoidAlgebra_of_smashData {N G Q : Type u} [Group N] [Group G]
    [Group Q] [Finite N] [Finite G] [Fintype Q]
    (D : SmashData k (MonoidAlgebra k N) (MonoidAlgebra k G) Q)
    (hN : HasFiniteCohomology k (MonoidAlgebra k N))
    (hQ : HasFiniteCohomology k (MonoidAlgebra k Q)) :
    HasFiniteCohomology k (MonoidAlgebra k G) :=
  D.hasFiniteCohomology_of_norm hQ hN
    (SmashData.exists_norm (k := k) (K := MonoidAlgebra k N) (A := MonoidAlgebra k G) (Γ := Q) D)

/-- The trivial group has finite cohomology. -/
theorem hasFiniteCohomology_monoidAlgebra_of_subsingleton (G : Type u) [Group G] [Subsingleton G] :
    HasFiniteCohomology k (MonoidAlgebra k G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine HasFiniteCohomology.monoidAlgebra_of_injective (k := k)
    (G' := Multiplicative (ULift.{u} (ZMod 2))) 1 (Function.injective_of_subsingleton _)
    (hasFiniteCohomology_monoidAlgebra_of_prime_card (p := 2) ?_)
  simp

variable {k}

/-- Powers of a group with finite cohomology have it. -/
theorem hasFiniteCohomology_monoidAlgebra_pi {D : Type u} [Group D] [Finite D]
    (hD : HasFiniteCohomology k (MonoidAlgebra k D)) (Q : Type u) [Finite Q] :
    HasFiniteCohomology k (MonoidAlgebra k (Q → D)) := by
  suffices h : ∀ m : ℕ, HasFiniteCohomology k (MonoidAlgebra k (Fin m → D)) from
    HasFiniteCohomology.monoidAlgebra_of_mulEquiv (k := k)
      (MulEquiv.arrowCongr (Finite.equivFin Q) (MulEquiv.refl D)) (h _)
  intro m
  induction m with
  | zero => exact hasFiniteCohomology_monoidAlgebra_of_subsingleton k _
  | succ m ih =>
    have := Fintype.ofFinite D
    let e : (Fin (m + 1) → D) ≃* (Fin m → D) × D := MulEquiv.symm
      { toFun := fun x => Fin.cons x.2 x.1
        invFun := fun x => (Fin.tail x, x 0)
        left_inv := fun x => by simp
        right_inv := fun x => Fin.cons_self_tail x
        map_mul' := fun x y => by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i => rfl }
    exact HasFiniteCohomology.monoidAlgebra_of_mulEquiv (k := k) e
      (hasFiniteCohomology_monoidAlgebra_of_smashData k (SmashData.prod k (Fin m → D) D) ih hD)

/-- Iterated wreath products of a group of prime order have finite cohomology. -/
theorem hasFiniteCohomology_monoidAlgebra_iterated {C : Type u} [Group C] [Finite C] (p : ℕ)
    [Fact p.Prime] (hC : Nat.card C = p) :
    ∀ n, HasFiniteCohomology k (MonoidAlgebra k (IteratedWreathProduct C n))
  | 0 => hasFiniteCohomology_monoidAlgebra_of_subsingleton k PUnit
  | n + 1 => by
    let := Fintype.ofFinite C
    exact hasFiniteCohomology_monoidAlgebra_of_smashData k
      (SmashData.wreath k (IteratedWreathProduct C n) C)
      (hasFiniteCohomology_monoidAlgebra_pi
        (hasFiniteCohomology_monoidAlgebra_iterated p hC n) C)
      (hasFiniteCohomology_monoidAlgebra_of_prime_card hC)

/-- `p`-groups have finite cohomology. -/
theorem hasFiniteCohomology_monoidAlgebra_of_isPGroup {G : Type u} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hG : IsPGroup p G) : HasFiniteCohomology k (MonoidAlgebra k G) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  let φ : G →* Equiv.Perm G := MulAction.toPermHom G G
  have hφ : Function.Injective φ := MulAction.toPerm_injective
  obtain ⟨S, hS⟩ := ((hG.to_subgroup ⊤).map φ).exists_le_sylow
  have hC : Nat.card (Multiplicative (ULift.{u} (ZMod p))) = p := by simp
  let e : S ≃* IteratedWreathProduct (Multiplicative (ULift.{u} (ZMod p))) n :=
    Sylow.mulEquivIteratedWreathProduct p n G hn _ hC S
  let g : G →* S := φ.codRestrict (S : Subgroup (Equiv.Perm G)) fun g => hS ⟨g, trivial, rfl⟩
  refine HasFiniteCohomology.monoidAlgebra_of_injective (k := k) (e.toMonoidHom.comp g)
    (e.injective.comp fun a b h => hφ ?_)
    (hasFiniteCohomology_monoidAlgebra_iterated p hC n)
  exact congrArg (fun x : S => (x : Equiv.Perm G)) h

variable (k) in
/-- **Finite groups have finite cohomology.** -/
theorem hasFiniteCohomology_monoidAlgebra (G : Type u) [Group G] [Finite G] :
    HasFiniteCohomology k (MonoidAlgebra k G) := by
  by_cases hG : (Nat.card G : k) = 0
  · obtain ⟨p, hp⟩ := CharP.exists k
    rcases CharP.char_is_prime_or_zero k p with hprime | rfl
    · have : Fact p.Prime := ⟨hprime⟩
      let S : Sylow p G := default
      refine hasFiniteCohomology_monoidAlgebra_of_index (S : Subgroup G) (fun h => ?_)
        (hasFiniteCohomology_monoidAlgebra_of_isPGroup S.isPGroup')
      exact S.not_dvd_index ((CharP.cast_eq_zero_iff k p _).1 h)
    · have := CharP.charP_to_charZero k
      exact absurd hG (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  · refine hasFiniteCohomology_monoidAlgebra_of_index (⊥ : Subgroup G) ?_
      (hasFiniteCohomology_monoidAlgebra_of_subsingleton k _)
    rwa [Subgroup.index_bot]

end GarsideBaxter.FiniteGeneration
