/-
Closed curves turned about a surface, and their doubled chains.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Tracks

/-!
# Turns

A homotopy of a map to itself is a turn for a twist if all its tracks have the unit `-1`, as the
turn of a curve about a surface for the signs that count crossings with it.  The torus of a turn of
a closed curve is then a chain whose boundary is minus two times the curve.  So two times a chain
with this boundary and the torus form a cycle.  In a larger space in which the turned curve bounds
in a part that is turned as well, this cycle is twice another one.

## Main definitions

* `Canon.EdgeTwist.IsTurn`: the turns.

## Main results

* `Canon.EdgeTwist.IsTurn.boundary_double`: the cycle of a turned curve.
* `Canon.EdgeTwist.IsTurn.double_sub_half`: the cycle is twice another one.
-/

open Finsupp HandleCalculus.Gompf

noncomputable section

namespace Canon.EdgeTwist

variable {X U W Q : Type} [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace W]
  [TopologicalSpace Q] {R : Type} [CommRing R] {k : ℕ}

/-- A homotopy from a map to itself whose tracks have the unit `-1`. -/
structure IsTurn (θ : EdgeTwist W R) (f : C(X, W)) (K : C(unitInterval × X, W)) : Prop where
  apply_zero : ∀ x, K (0, x) = f x
  apply_one : ∀ x, K (1, x) = f x
  val_track : ∀ x, θ.val (trackSimplex K x) = -1

variable {θ : EdgeTwist W R} {f : C(X, W)} {K : C(unitInterval × X, W)}

/-- The boundary of the chain homotopy of a turn. -/
theorem IsTurn.boundary_prism (h : θ.IsTurn f K) (c : TwistedChains X R (k + 1)) :
    θ.boundary (k + 1) (θ.prism K (k + 1) c) + θ.prism K k ((θ.comap f).boundary k c) =
      -(2 : R) • pushTwisted R f (k + 1) c := by
  have h₀ : K.curry 0 = f := ContinuousMap.ext h.apply_zero
  have h₁ : K.curry 1 = f := ContinuousMap.ext h.apply_one
  have := θ.boundary_prism K c
  rw [θ.pushEnd_eq_smul K h.val_track, h₀, h₁] at this
  refine this.trans ?_
  rw [Units.val_neg, Units.val_one, neg_smul, one_smul, neg_smul, two_smul]
  abel

/-- **The cycle of a turned curve.** -/
theorem IsTurn.boundary_double (h : θ.IsTurn f K) {c : TwistedChains X R (k + 1)}
    (hc : (θ.comap f).boundary k c = 0) {y : TwistedChains W R (k + 2)}
    (hy : θ.boundary (k + 1) y = pushTwisted R f (k + 1) c) :
    θ.boundary (k + 1) ((2 : R) • y + θ.prism K (k + 1) c) = 0 := by
  have h' := h.boundary_prism c
  rw [hc, map_zero, add_zero] at h'
  rw [map_add, map_smul, hy, h', neg_smul, add_neg_cancel]

section Comparison

variable {θ : EdgeTwist Q R} {i : C(W, Q)} {b : C(U, Q)} {j : C(X, W)} {l : C(X, U)}
  {K : C(unitInterval × X, W)} {L : C(unitInterval × U, U)}

/-- A homotopy that is seen as part of a turn is one. -/
theorem IsTurn.of_comp (hL : (θ.comap b).IsTurn (ContinuousMap.id U) L)
    (hK : i.comp K = b.comp (L.comp ((ContinuousMap.id _).prodMap l)))
    (h₀ : ∀ x, K (0, x) = j x) (h₁ : ∀ x, K (1, x) = j x) : (θ.comap i).IsTurn j K := by
  refine ⟨h₀, h₁, fun x => ?_⟩
  rw [← hL.val_track (l x)]
  exact congrArg θ.val (ContinuousMap.ext fun t => DFunLike.congr_fun hK _)

/-- Two chains with the same boundary in two parts form a cycle. -/
theorem boundary_half (hl : i.comp j = b.comp l) {c : TwistedChains X R (k + 1)}
    {y : TwistedChains W R (k + 2)} {z : TwistedChains U R (k + 2)}
    (hy : (θ.comap i).boundary (k + 1) y = pushTwisted R j (k + 1) c)
    (hz : (θ.comap b).boundary (k + 1) z = pushTwisted R l (k + 1) c) :
    θ.boundary (k + 1) (pushTwisted R i (k + 2) y - pushTwisted R b (k + 2) z) = 0 := by
  rw [map_sub, ← boundary_pushTwisted, ← boundary_pushTwisted, hy, hz, ← pushTwisted_comp,
    ← pushTwisted_comp, hl, sub_self]

/-- **The cycle of a turned curve is twice another one** if the curve bounds in a part that is
turned as well. -/
theorem IsTurn.double_sub_half (hL : (θ.comap b).IsTurn (ContinuousMap.id U) L)
    (hK : i.comp K = b.comp (L.comp ((ContinuousMap.id _).prodMap l)))
    {c : TwistedChains X R (k + 1)} {y : TwistedChains W R (k + 2)}
    {z : TwistedChains U R (k + 2)}
    (hz : (θ.comap b).boundary (k + 1) z = pushTwisted R l (k + 1) c) :
    pushTwisted R i (k + 2) ((2 : R) • y + (θ.comap i).prism K (k + 1) c) -
        (2 : R) • (pushTwisted R i (k + 2) y - pushTwisted R b (k + 2) z) =
      θ.boundary (k + 2) (-pushTwisted R b (k + 3) ((θ.comap b).prism L (k + 2) z)) := by
  have h₁ : pushTwisted R i (k + 2) ((θ.comap i).prism K (k + 1) c) =
      pushTwisted R b (k + 2) ((θ.comap b).prism L (k + 1) (pushTwisted R l (k + 1) c)) := by
    rw [pushTwisted_prism, hK, prism_pushTwisted, pushTwisted_prism]
  have hid : pushTwisted R (ContinuousMap.id U) (k + 2) z = z := Finsupp.mapDomain_id
  have h₂ : pushTwisted R b (k + 2) ((θ.comap b).boundary (k + 2) ((θ.comap b).prism L (k + 2) z) +
      (θ.comap b).prism L (k + 1) ((θ.comap b).boundary (k + 1) z)) =
        pushTwisted R b (k + 2) (-(2 : R) • z) :=
    congrArg _ ((hL.boundary_prism z).trans (congrArg _ hid))
  rw [hz, map_add, boundary_pushTwisted, map_smul, neg_smul] at h₂
  rw [map_add, h₁, map_smul, map_neg, eq_sub_of_add_eq h₂, smul_sub]
  abel

end Comparison

end Canon.EdgeTwist

end
