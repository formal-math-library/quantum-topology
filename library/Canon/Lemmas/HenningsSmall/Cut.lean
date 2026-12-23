/-
The element at which a closed tangle is cut is twisted central.
-/
import Canon.Lemmas.HenningsSmall.CoproductList
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Cutting a closed tangle

A tangle with top indices `tl ++ [p]` and bottom indices `bl ++ [s]` is closed on all positions but
the last by a map `L` that lets beads move round the closed positions. If the tangle intertwines
the coproducts along its top and its bottom, its value `L Θ` intertwines the action on the open
position.

## Main results

* `HenningsSmall.cut_intertwines`: the element at the cut.
-/

noncomputable section

open scoped TensorProduct
open WithConv Coalgebra

namespace HenningsSmall

variable {k A : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] {ι : Type*} [DecidableEq ι]
  {M : Type*} [Semiring M] [Algebra k M]

/-- The coproduct of a conjugate by a group-like element. -/
theorem comul_conj {g g' : A} (hg : comul (R := k) g = g ⊗ₜ g)
    (hg' : comul (R := k) g' = g' ⊗ₜ g') (a : A) :
    comul (R := k) (g' * a * g) = ∑ i ∈ (ℛ k a).index,
      (g' * (ℛ k a).left i * g) ⊗ₜ[k] (g' * (ℛ k a).right i * g) := by
  rw [Bialgebra.comul_mul, Bialgebra.comul_mul, hg, hg', ← (ℛ k a).eq, Finset.mul_sum,
    Finset.sum_mul]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

variable {g g' : A} (ψ : (⨂[k] _ : ι, A) →ₐ[k] ⨂[k] _ : ι, A)
  (L : (⨂[k] _ : ι, A) →ₗ[k] M)

/-- Beads below the closed positions move round to beads above them. -/
theorem map_mul_coprodList (hg : comul (R := k) g = g ⊗ₜ g) (hg' : comul (R := k) g' = g' ⊗ₜ g')
    (hgg' : g * g' = 1) (hg'g : g' * g = 1)
    (hcounit : counit (R := k) g = 1) (hcounit' : counit (R := k) g' = 1) :
    ∀ {tl bl : List ι}, tl.length = bl.length → tl.Nodup → bl.Nodup →
      (∀ sp ∈ bl.zip tl, ∀ (a : A) Y, L (bead k sp.1 a * Y) =
        L (Y * ψ (bead k sp.2 (g' * a * g)))) →
      ∀ (a : A) Y, L (Y * ψ (coprodList k A tl (g' * a * g))) = L (coprodList k A bl a * Y)
  | [], [], _, _, _, _, a, Y => by
    rw [coprodList_nil, coprodList_nil, AlgHom.commutes, Bialgebra.counit_mul,
      Bialgebra.counit_mul, hcounit, hcounit', one_mul, mul_one]
    exact congrArg L (Algebra.commutes _ Y).symm
  | p :: tl, s :: bl, hl, ht, hb, hmove, a, Y => by
    obtain ⟨hp, ht⟩ := List.nodup_cons.1 ht
    obtain ⟨hs, hb⟩ := List.nodup_cons.1 hb
    rw [coprodList_cons_eq (g' * a * g), comul_conj hg hg', coprodList_cons a]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(commute_bead_coprodList hp _ _).eq, map_mul ψ, ← mul_assoc,
      ← hmove (s, p) (by simp) ((ℛ k a).left i), ← mul_assoc,
      map_mul_coprodList hg hg' hgg' hg'g hcounit hcounit' (by simpa using hl) ht hb
        (fun sp h => hmove sp (by simp [h])), ← mul_assoc,
      (commute_bead_coprodList hs _ _).eq]

variable {ψ L} in
/-- The element at the cut intertwines `f` with the conjugation by the group-like element. -/
theorem cut_intertwines (hg : comul (R := k) g = g ⊗ₜ g)
    (hg' : comul (R := k) g' = g' ⊗ₜ g') (hgg' : g * g' = 1) (hg'g : g' * g = 1)
    (hcounit : counit (R := k) g = 1) (hcounit' : counit (R := k) g' = 1)
    (hS : ∀ a : A, ∑ i ∈ (ℛ k a).index,
      (ℛ k a).right i * (g' * HopfAlgebra.antipode k ((ℛ k a).left i) * g) =
        algebraMap k A (counit (R := k) a))
    {tl bl : List ι} {p s : ι} (hlen : tl.length = bl.length) (ht : (tl ++ [p]).Nodup)
    (hb : (bl ++ [s]).Nodup) {f : A → M} {c : A → M}
    (hhead : ∀ a Y, L (bead k s a * Y) = c a * L Y)
    (hmove : ∀ sp ∈ bl.zip tl, ∀ (a : A) Y, L (bead k sp.1 a * Y) =
      L (Y * ψ (bead k sp.2 (g' * a * g))))
    (htail : ∀ a Y, L (Y * ψ (bead k p a)) = L Y * f a) {Θ : ⨂[k] _ : ι, A}
    (hΘ : ∀ a, Θ * ψ (coprodList k A (tl ++ [p]) a) = coprodList k A (bl ++ [s]) a * Θ)
    (x : A) : L Θ * f x = c x * L Θ := by
  have hbl := (List.nodup_append.1 hb).1
  have htl := (List.nodup_append.1 ht).1
  have hp : p ∉ tl := fun h => (List.nodup_append.1 ht).2.2 p h p (by simp) rfl
  set T : A →ₗ[k] A :=
    LinearMap.mulRight k g ∘ₗ LinearMap.mulLeft k g' ∘ₗ HopfAlgebra.antipode k with hT
  let op : (⨂[k] _ : ι, A) →ₗ[k] (⨂[k] _ : ι, A)ᵐᵒᵖ :=
    (MulOpposite.opLinearEquiv k).toLinearMap
  -- a bead at the cut through the coproduct along the top
  have htop : bead k p x = ∑ i ∈ (ℛ k x).index,
      coprodList k A (tl ++ [p]) ((ℛ k x).right i) * coprodList k A tl (T ((ℛ k x).left i)) := by
    have e₁ : toConv (op ∘ₗ coprodList k A (tl ++ [p])) =
        toConv (op ∘ₗ coprodList k A tl) * toConv (op ∘ₗ (bead k p).toLinearMap) := by
      ext a
      rw [(ℛ k a).convMul_apply]
      simp only [op, LinearMap.comp_apply, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv,
        coprodList_append a, coprodList_singleton, Finset.op_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← MulOpposite.op_mul]
        exact congrArg _ (commute_bead_coprodList hp _ _).eq.symm
    have e₂ : toConv (op ∘ₗ coprodList k A tl ∘ₗ T) * toConv (op ∘ₗ coprodList k A tl) = 1 := by
      ext a
      rw [(ℛ k a).convMul_apply, LinearMap.convOne_apply]
      simp only [op, LinearMap.comp_apply, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv,
        ← MulOpposite.op_mul, ← coprodList_mul htl, ← Finset.op_sum, ← map_sum]
      rw [show ∑ i ∈ (ℛ k a).index, (ℛ k a).right i * T ((ℛ k a).left i) =
        algebraMap k A (counit (R := k) a) from by simpa [hT, mul_assoc] using hS a,
        Algebra.algebraMap_eq_smul_one, map_smul, coprodList_one htl, MulOpposite.op_smul,
        Algebra.algebraMap_eq_smul_one]
      rfl
    have e : toConv (op ∘ₗ (bead k p).toLinearMap) =
        toConv (op ∘ₗ coprodList k A tl ∘ₗ T) * toConv (op ∘ₗ coprodList k A (tl ++ [p])) := by
      rw [e₁, ← mul_assoc, e₂, one_mul]
    have h := congrArg (fun F => MulOpposite.unop (F.ofConv x)) e
    simpa [op, (ℛ k x).convMul_apply, Finset.unop_sum] using h
  have hbot : toConv (bead k s).toLinearMap =
      toConv (coprodList k A bl ∘ₗ HopfAlgebra.antipode k) * coprodConv k A (bl ++ [s]) := by
    have e : toConv (coprodList k A bl ∘ₗ HopfAlgebra.antipode k) * coprodConv k A bl = 1 := by
      ext a
      rw [(ℛ k a).convMul_apply, LinearMap.convOne_apply]
      simp only [LinearMap.comp_apply, ← coprodList.eq_def]
      rw [Finset.sum_congr rfl fun i _ => (coprodList_mul (k := k) hbl _ ((ℛ k a).right i)).symm,
        ← map_sum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit,
        Algebra.algebraMap_eq_smul_one, map_smul, coprodList_one hbl,
        Algebra.algebraMap_eq_smul_one]
    rw [coprodConv_append, ← mul_assoc, e, one_mul, coprodConv_cons, coprodConv_nil, mul_one]
  calc L Θ * f x = L (Θ * ψ (bead k p x)) := (htail x Θ).symm
    _ = ∑ i ∈ (ℛ k x).index, L (coprodList k A (bl ++ [s]) ((ℛ k x).right i) * Θ *
          ψ (coprodList k A tl (T ((ℛ k x).left i)))) := by
      rw [htop, map_sum, Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul ψ, ← mul_assoc, hΘ]
    _ = L (bead k s x * Θ) := by
      rw [show bead k s x = ∑ i ∈ (ℛ k x).index,
          coprodList k A bl (HopfAlgebra.antipode k ((ℛ k x).left i)) *
            coprodList k A (bl ++ [s]) ((ℛ k x).right i) from
        (congrArg (fun F => F.ofConv x) hbot).trans ((ℛ k x).convMul_apply _ _),
        Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc (coprodList k A bl _), show T ((ℛ k x).left i) =
          g' * HopfAlgebra.antipode k ((ℛ k x).left i) * g from by simp [hT, mul_assoc]]
      exact map_mul_coprodList ψ L hg hg' hgg' hg'g hcounit hcounit' hlen htl hbl hmove _ _
    _ = c x * L Θ := hhead x Θ

end HenningsSmall
