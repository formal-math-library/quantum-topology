/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.PushAdjunction
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.StrandPushForward
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.BlockWhole
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.NoStrands

/-!
# The inclusion functor as a push-forward

The inclusion functor takes a factorization for some consecutive strands to the push-forward of its
product with straight strands on both sides, from the parabolic subgroup of the three blocks.  It is
also the push-forward of the pullback of the factorization, from the points where `g` is upper
triangular but for the block of these strands.

## Main results

* `FurtherTheory.nonempty_inclusionFunctor_iso`: the isomorphism of functors.
* `FurtherTheory.nonempty_inclusion_all`: the inclusion of all strands.
* `FurtherTheory.nonempty_inclusion_noStrands`: the value for no strands.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open EquivariantFactorization (IsConstantMap ofPotentialEqObj)

namespace FurtherTheory

/-- **The inclusion functor is the push-forward `j_* Π^*`** from the points where `g` is upper
triangular but for the block of the strands, of the pullback along the projection to this block. -/
theorem nonempty_inclusionFunctor_iso {a r n : ℕ} (h : a + r ≤ n) :
    Nonempty (inclusionFunctor h ≅ blockPullback h ⋙
      parabolicPushForward neg_reducedPotential_mem_span (monotone_blockLabel a r)) :=
  nonempty_strandProduct_iso h
    (pushForwardAdjunction neg_reducedPotential_mem_span (monotone_threeBlocks a r))
    (pushForwardAdjunction neg_reducedPotential_mem_span (monotone_blockLabel a r))

/-- The inclusion of all strands changes nothing. -/
theorem nonempty_inclusion_all {n : ℕ} (h : 0 + n ≤ n) : Nonempty (inclusionFunctor h ≅ 𝟭 _) := by
  obtain ⟨e⟩ := nonempty_inclusionFunctor_iso h
  obtain ⟨f⟩ := nonempty_wholeBlock h (pushForwardAdjunction neg_reducedPotential_mem_span _)
  exact ⟨e ≪≫ f⟩

/-! ### No strands -/

theorem inflateForm_zero {a r n ℓ : ℕ} (h : a + r ≤ n) {Z W : Type*} [AddCommGroup W] :
    inflateForm (Z := Z) (W := W) (ℓ := ℓ) h 0 = 0 :=
  map_zero (AddMonoidHom.mk' (inflateForm h) (inflateForm_add h))

theorem diff_blockPullbackObj_eq_zero {a r n : ℕ} (h : a + r ≤ n)
    {X : MixedFactorization (reducedSpace r) fun z => -reducedPotential r z} (hX : X.diff = 0) :
    (blockPullbackObj h X).diff = 0 := by
  show (blockProjection h).comap (inflateForm h X.diff) = 0
  rw [hX, inflateForm_zero, Morphism.comap_zero]

/-- The push-forward of the trivial line, when the labels are those of the Borel subgroup. -/
theorem nonempty_push_line {n : ℕ} {b : Fin n → ℕ} (hb : Monotone b) (e : b = Fin.val)
    (M : MixedFactorization (parabolicSpace b hb) fun z => -reducedPotential n z.1)
    (h₀ : ∀ z : (parabolicSpace b hb).Point, (0 : (parabolicSpace b hb).Point → ℂ) z =
      -reducedPotential n z.1)
    (u : ConstantIso M (ofPotentialEqObj
      (F' := fun z : (parabolicSpace b hb).Point => -reducedPotential n z.1) h₀
      (EquivariantTensor.trivialLine _))) :
    Nonempty ((parabolicPushForward neg_reducedPotential_mem_span hb).obj
      ((Quotient.functor _).obj M) ≅ (Quotient.functor _).obj (reducedStrands n)) := by
  subst e
  exact ⟨(parabolicPushForward neg_reducedPotential_mem_span hb).mapIso
    ((Quotient.functor _).mapIso u.iso)⟩

/-- The value for no strands is the factorization of the straight strands. -/
theorem nonempty_inclusion_noStrands (n : ℕ) :
    Nonempty ((inclusionFunctor (a := 0) n.zero_le).obj ((Quotient.functor _).obj noStrands) ≅
      (Quotient.functor _).obj (reducedStrands n)) := by
  have h₀ (z : (blockSpace 0 0 n).Point) : (0 : (blockSpace 0 0 n).Point → ℂ) z =
      -reducedPotential n z.1 :=
    (neg_eq_zero.2 ((reducedPotential_blockPoint n.zero_le z).trans (Matrix.trace_fin_zero _))).symm
  let X := blockPullbackObj (n := n) (a := 0) n.zero_le noStrands
  let Y := ofPotentialEqObj (F' := fun z : (blockSpace 0 0 n).Point => -reducedPotential n z.1) h₀
    (EquivariantTensor.trivialLine (blockSpace 0 0 n))
  have hX : X.diff = 0 := diff_blockPullbackObj_eq_zero (n := n) (a := 0) n.zero_le
    (X := noStrands) (EquivariantTensor.diff_trivialLine _)
  have hY : Y.diff = 0 := EquivariantTensor.diff_trivialLine (blockSpace 0 0 n)
  let L : X.carrier →ₗ[ℂ] Y.carrier := (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  have h : IsConstantMap X Y L :=
    isConstantMap_of_diff (fun _ _ => rfl) (fun _ => rfl) fun T z v => by
      rw [hX, hY]
      exact map_zero L
  obtain ⟨e⟩ := nonempty_inclusionFunctor_iso (a := 0) (r := 0) n.zero_le
  obtain ⟨f⟩ := nonempty_push_line (monotone_blockLabel 0 0) (funext fun k => if_neg (by omega)) X
    h₀ ⟨LinearEquiv.refl ℂ ℂ, h⟩
  exact ⟨e.app _ ≪≫ f⟩

end FurtherTheory
