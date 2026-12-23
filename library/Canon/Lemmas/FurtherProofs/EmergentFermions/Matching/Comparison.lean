import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Datum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonCochain

/-!
# Comparison of the data of two cocycles on one group

Functions of tuples of elements of a group, which right translations keep, compare the data of two
cocycles if they satisfy the laws of a monoidal homomorphism on all tuples.

## Main definitions

* `FurtherProofs.EmergentFermions.datumTwist`, `FurtherProofs.EmergentFermions.datumCharge`,
  `FurtherProofs.EmergentFermions.datumRoot`: the data of a cocycle as functions of tuples.
* `FurtherProofs.EmergentFermions.AreComparable`: given cochains compare two data.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {ι : Type}

/-- The twist of the data of a cocycle. -/
def datumTwist (z : Supersimplex ι) (a b c : ι) : ZMod 2 := twist z.parity a b c + z.majorana a b c

/-- The charge of the data of a cocycle. -/
def datumCharge (z : Supersimplex ι) (i : ι → ι → ZMod 2) : ι → ι → ι → ι → ZMod 2 :=
  closedFermion i (twist z.parity) z.majorana z.fermion

/-- The exponent of the correction of the phases of a cocycle. -/
def datumRoot (z : Supersimplex ι) (i : ι → ι → ZMod 2) : ι → ι → ι → ι → ι → ZMod 8 :=
  trivialisationRoot i (twist z.parity) z.majorana z.fermion

variable {K : Type} [Group K] {c : CentralInvolution K}

/-- The twists `t`, the charges `a` and the scalars `S` compare two data over one group. -/
def AreComparable (x : AssociatorCochain c) (L : K → K → K → K → ℂˣ) (x' : AssociatorCochain c)
    (L' : K → K → K → K → ℂˣ) (t : K → ZMod 2) (a : K → K → ZMod 2) (S : K → K → K → ℂˣ) : Prop :=
  ∃ r : ComparisonCochain c, r.twist = t ∧ r.charge = a ∧ r.Compares x x' ∧
    FermionDelooping.IsAssocScalar x x' r S ∧ FermionDelooping.IsHomomorphismScalar x x' r L L' S

variable {z z' : Supersimplex K} {i i' : K → ZMod 2} {x x' : AssociatorCochain c}
  {L L' : K → K → K → K → ℂˣ}

namespace IsDatum

variable (h : IsDatum z i x L)
include h

theorem twist_eq (k l g : K) : x.twist k l = datumTwist z (k * (l * g)) (l * g) g := h.twist k l g

theorem charge_eq (k l m g : K) : x.charge k l m =
    datumCharge z (stepBit i) (k * (l * (m * g))) (l * (m * g)) (m * g) g := h.charge k l m g

theorem phase_eq (k l m n g : K) : L k l m n =
    z.phase (k * (l * (m * (n * g)))) (l * (m * (n * g))) (m * (n * g)) (n * g) g *
      root (datumRoot z (stepBit i) (k * (l * (m * (n * g)))) (l * (m * (n * g))) (m * (n * g))
        (n * g) g) := h.phase k l m n g

end IsDatum

theorem areComparable_of_isDatum (h : IsDatum z i x L) (h' : IsDatum z' i' x' L')
    {r : K → K → ZMod 2} {q : K → K → K → ZMod 2} {S : K → K → K → K → ℂˣ}
    (hr : ∀ e₀ e₁ a₀ a₁ g, r (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g)) = r a₀ a₁)
    (hq : ∀ e₀ e₁ e₂ a₀ a₁ a₂ g, q (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g))
      (c.shift e₂ (a₂ * g)) = q a₀ a₁ a₂ + r a₀ a₁ * (e₁ + e₂))
    (ht : ∀ a₀ a₁ a₂, datumTwist z a₀ a₁ a₂ + r a₀ a₂ =
      datumTwist z' a₀ a₁ a₂ + (r a₁ a₂ + r a₀ a₁))
    (hA : ∀ a₀ a₁ a₂ a₃, q a₀ a₁ a₂ + (q a₀ a₂ a₃ + datumCharge z (stepBit i) a₀ a₁ a₂ a₃) =
      datumCharge z' (stepBit i') a₀ a₁ a₂ a₃ + (q a₁ a₂ a₃ + q a₀ a₁ a₃))
    (hp : ∀ a₀ a₁ a₂ a₃ a₄, z'.phase a₀ a₁ a₂ a₃ a₄ *
        root (datumRoot z' (stepBit i') a₀ a₁ a₂ a₃ a₄) *
          (S a₀ a₁ a₂ a₃ * S a₀ a₁ a₃ a₄ * S a₁ a₂ a₃ a₄) =
      root (2 * (2 * lift (homomorphismSign r q (datumTwist z') (datumCharge z (stepBit i))
        (datumCharge z' (stepBit i')) a₀ a₁ a₂ a₃ a₄))) * (z.phase a₀ a₁ a₂ a₃ a₄ *
          root (datumRoot z (stepBit i) a₀ a₁ a₂ a₃ a₄) * (S a₀ a₂ a₃ a₄ * S a₀ a₁ a₂ a₄)))
    (hs : ∀ e₀ e₁ e₂ e₃ a₀ a₁ a₂ a₃ g, S (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g))
        (c.shift e₂ (a₂ * g)) (c.shift e₃ (a₃ * g)) *
          root (sourceRoot r q (datumTwist z) (e₁ + e₂) (e₂ + e₃) a₀ a₁ a₂ a₃) =
      S a₀ a₁ a₂ a₃ * root (targetRoot r q (datumTwist z') (datumCharge z' (stepBit i'))
        (e₁ + e₂) (e₂ + e₃) a₀ a₁ a₂ a₃)) :
    AreComparable x L x' L' (fun k => r k 1) (fun k l => q (k * l) l 1)
      fun k l m => S (k * (l * m)) (l * m) m 1 := by
  have hr1 (k l g : K) : r (k * (l * g)) (l * g) = r k 1 := by
    have h := hr 0 0 k 1 (l * g)
    rwa [c.shift_zero, c.shift_zero, one_mul] at h
  have hq1 (k l g : K) : q (k * (l * g)) (l * g) g = q (k * l) l 1 := by
    have h := hq 0 0 0 (k * l) l 1 g
    rwa [c.shift_zero, c.shift_zero, c.shift_zero, one_mul, mul_assoc, add_zero, mul_zero,
      add_zero] at h
  have hS (k l m g : K) : S (k * (l * (m * g))) (l * (m * g)) (m * g) g =
      S (k * (l * m)) (l * m) m 1 := by
    have h := hs 0 0 0 0 (k * (l * m)) (l * m) m 1 g
    simpa [sourceRoot, targetRoot, pairRoot, mul_assoc, lift] using h
  let r' : ComparisonCochain c :=
    { twist := fun k => r k 1
      charge := fun k l => q (k * l) l 1
      twist_shift := fun e k => by
        have h := hr e 0 k 1 1
        rwa [mul_one, c.shift_zero, mul_one] at h
      charge_shift := fun e e' k l => by
        have h := hq (e + e') e' 0 (k * l) l 1 1
        have h1 := hr1 k l 1
        rw [mul_one] at h1
        rwa [mul_one, mul_one, c.shift_zero, mul_one, add_zero, ← c.shift_mul_shift, h1] at h }
  refine ⟨r', rfl, rfl, ⟨fun k l => ?_, fun k l m => ?_⟩,
    fun e₁ e₂ e₃ k l m => ?_, fun k l m p => ?_⟩
  · have h1 := ht (k * l) l 1
    have h2 := h.twist_eq k l 1
    have h3 := h'.twist_eq k l 1
    have h4 := hr1 k l 1
    rw [mul_one] at h2 h3 h4
    rw [h4] at h1
    rw [h2, h3]
    exact h1
  · have h1 := hA (k * (l * m)) (l * m) m 1
    have h2 := h.charge_eq k l m 1
    have h3 := h'.charge_eq k l m 1
    have h4 := hq1 k l m
    rw [mul_one] at h2 h3
    rw [h4] at h1
    rw [h2, h3]
    change _ + (q (k * l * m) m 1 + _) = _
    rw [mul_assoc]
    exact h1
  · have h1 := hs (e₁ + (e₂ + e₃)) (e₂ + e₃) e₃ 0 (k * (l * m)) (l * m) m 1 1
    have b1 := h.twist_eq k l m
    have b2 := h'.twist_eq k l m
    have a1 := h'.charge_eq k l m 1
    have r1 := hr1 k l m
    have r2 := hr1 (k * l) m 1
    have r3 := hr1 l m 1
    have q1 := hq1 k l m
    simp only [mul_assoc, mul_one] at a1 r2 r3
    rw [CharTwo.add_cancel_right, add_zero, mul_one, mul_one, mul_one, mul_one, c.shift_zero] at h1
    have h5 := congrArg Units.val h1
    simp only [root_add, Units.val_mul, sourceRoot, targetRoot, q1, r1, r2, r3, ← b1, ← b2,
      ← a1] at h5
    change (S (c.shift e₁ k * (c.shift e₂ l * c.shift e₃ m)) (c.shift e₂ l * c.shift e₃ m)
      (c.shift e₃ m) 1 : ℂ) * _ = S (k * (l * m)) (l * m) m 1 * _
    rw [c.shift_mul_shift, c.shift_mul_shift, sign_eq_root, sign_eq_root, sign_eq_root,
      pairScalar_eq_root, pairScalar_eq_root, pairScalar_eq_root]
    dsimp only [r']
    simp only [mul_assoc] at h5 ⊢
    exact h5
  · have h1 := hp (k * (l * (m * p))) (l * (m * p)) (m * p) p 1
    have p1 := h.phase_eq k l m p 1
    have p2 := h'.phase_eq k l m p 1
    have a1 := h.charge_eq k l m p
    have a2 := h'.charge_eq k (l * m) p 1
    have a3 := h.charge_eq l m p 1
    have a4 := h'.charge_eq (k * l) m p 1
    have a5 := h'.twist_eq k l (m * p)
    have a6 := h'.charge_eq k l (m * p) 1
    have q1 := hq1 l m p
    have q2 := hq1 k l (m * p)
    have r1 := hr1 k l (m * p)
    have s1 := hS k l m p
    simp only [mul_assoc, mul_one] at p1 p2 a1 a2 a3 a4 a5 a6 q2
    simp only [homomorphismSign, q1, q2, r1, s1, ← p1, ← p2, ← a1, ← a2, ← a3, ← a4, ← a5,
      ← a6] at h1
    have h5 := congrArg Units.val h1
    simp only [Units.val_mul, ← sign_eq_root] at h5
    simp only [r', mul_assoc] at h5 ⊢
    exact h5

end FurtherProofs.EmergentFermions
