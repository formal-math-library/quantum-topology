/-
The Heisenberg representations of a closed surface group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Pairing
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Diagonal
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Torus
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Heisenberg representations

A Heisenberg representation of a closed surface group in `SU(n)` sends the two generators of one
handle to the clock matrix and the shift matrix, up to constants, and the other generators to scalar
matrices.  It permutes the coordinate lines by rotations.

## Main definitions

* `FurtherTheory.Faithful.exponentSum`: the exponent sum of a generator modulo `n`.
* `FurtherTheory.Faithful.rotationHom`: the rotations of the coordinate lines.
* `FurtherTheory.Faithful.IsHeisenberg`: the Heisenberg representations.

## Main results

* `FurtherTheory.Faithful.IsHeisenberg.isMonomial`: they permute the coordinate lines.
* `FurtherTheory.Faithful.IsHeisenberg.holonomy_mul_conj`: their adjoint action on the entries.
-/

open Complex FlatConnection Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The exponent sum of the generator `x` modulo `n`. -/
def exponentSum (n : ℕ) (x : Fin g × Fin 2) : RelatorGroup g →* Multiplicative (ZMod n) :=
  PresentedGroup.toGroup (f := fun y => if y = x then Multiplicative.ofAdd 1 else 1) (by
    rintro _ rfl
    exact Relator.map_surfaceWord_eq_one _)

/-- The exponent sum of a generator. -/
theorem exponentSum_of (x y : Fin g × Fin 2) : exponentSum n x (PresentedGroup.of y) =
    if y = x then Multiplicative.ofAdd 1 else 1 :=
  PresentedGroup.toGroup.of _

variable [NeZero n]

/-- The surface group rotates the coordinate lines by the exponent sum of the generator `x`. -/
def rotationHom (n : ℕ) [NeZero n] (x : Fin g × Fin 2) : RelatorGroup g →* Equiv.Perm (Fin n) where
  toFun γ := (ZMod.finEquiv n).toEquiv.trans
    ((Equiv.addRight (exponentSum n x γ).toAdd).trans (ZMod.finEquiv n).toEquiv.symm)
  map_one' := by ext; simp
  map_mul' γ δ := by ext; simp [add_comm, add_left_comm]

/-- The exponent sum is the distance of the rotation. -/
theorem finEquiv_rotationHom (x : Fin g × Fin 2) (γ : RelatorGroup g) (j : Fin n) :
    ZMod.finEquiv n (rotationHom n x γ j) = ZMod.finEquiv n j + (exponentSum n x γ).toAdd := by
  simp [rotationHom]

/-- The rotations that fix a line are trivial. -/
theorem mem_ker_rotationHom (x : Fin g × Fin 2) (γ : RelatorGroup g) (i : Fin n) :
    γ ∈ (rotationHom n x).ker ↔ rotationHom n x γ i = i := by
  refine ⟨fun h => by rw [MonoidHom.mem_ker.1 h, Equiv.Perm.one_apply], fun h => Equiv.ext fun j =>
    (ZMod.finEquiv n).injective ?_⟩
  rw [← (ZMod.finEquiv n).injective.eq_iff, finEquiv_rotationHom, add_eq_left] at h
  rw [finEquiv_rotationHom, h, add_zero, Equiv.Perm.one_apply]

/-- The rotations permute the lines transitively. -/
theorem exists_rotationHom_eq (x : Fin g × Fin 2) (i j : Fin n) : ∃ γ, rotationHom n x γ i = j := by
  refine ⟨PresentedGroup.of x ^ (ZMod.finEquiv n j - ZMod.finEquiv n i).val,
    (ZMod.finEquiv n).injective ?_⟩
  rw [finEquiv_rotationHom, map_pow, exponentSum_of, if_pos rfl, toAdd_pow, toAdd_ofAdd,
    nsmul_one, ZMod.natCast_val, ZMod.cast_id, add_sub_cancel]

/-- The Heisenberg representations: one handle has the clock matrix and the shift matrix as values,
up to constants, and the other generators have scalar values. -/
structure IsHeisenberg (k : Fin g) (ρ : IrreducibleRep g n d) : Prop where
  exists_clock : ∃ c : ℂ, ρ.holonomy (FreeGroup.of (k, 0)) =
    c • diagonal fun j => (ZMod.toCircle (d * ZMod.finEquiv n j) : ℂ)
  exists_shift : ∃ c : ℂ, ρ.holonomy (FreeGroup.of (k, 1)) =
    c • Matrix.of fun i j => if ZMod.finEquiv n i = ZMod.finEquiv n j + 1 then 1 else 0
  exists_scalar : ∀ x, x ≠ (k, 0) → x ≠ (k, 1) → ∃ c : ℂ, ρ.holonomy (FreeGroup.of x) = c • 1

/-- The entries of the values of a Heisenberg representation. -/
theorem IsHeisenberg.exists_holonomy_eq {k : Fin g} {ρ : IrreducibleRep g n d}
    (h : IsHeisenberg k ρ) (w : FreeGroup (Fin g × Fin 2)) :
    ∃ c : ℂ, ∀ i j, ρ.holonomy w i j =
      if i = rotationHom n (k, 1) (PresentedGroup.mk _ w) j then
        c * ZMod.toCircle (d * (exponentSum n (k, 0) (PresentedGroup.mk _ w)).toAdd *
          ZMod.finEquiv n j) else 0 := by
  have e : ∀ γ : RelatorGroup g, ∀ i j, i = rotationHom n (k, 1) γ j ↔
      ZMod.finEquiv n i = ZMod.finEquiv n j + (exponentSum n (k, 1) γ).toAdd := fun γ i j => by
    rw [← finEquiv_rotationHom, (ZMod.finEquiv n).injective.eq_iff]
  simp only [e]
  set E : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2) → ZMod n := fun y w =>
    (exponentSum n y (PresentedGroup.mk _ w)).toAdd with hE
  change ∃ c : ℂ, ∀ i j, ρ.holonomy w i j = if ZMod.finEquiv n i = ZMod.finEquiv n j + E (k, 1) w
    then c * ZMod.toCircle (d * E (k, 0) w * ZMod.finEquiv n j) else 0
  have hEm : ∀ y v w, E y (v * w) = E y v + E y w := fun y v w => by simp [hE]
  have hEi : ∀ y w, E y w⁻¹ = -E y w := fun y w => by simp [hE]
  have hE1 : ∀ x y, E x (FreeGroup.of y) = if y = x then 1 else 0 := fun x y => by
    simp only [hE]
    rw [show PresentedGroup.mk _ (FreeGroup.of y) = PresentedGroup.of y from rfl, exponentSum_of]
    split_ifs <;> rfl
  have hs : ∀ a : ZMod n, conj (ZMod.toCircle a : ℂ) = ZMod.toCircle (-a) := fun a => by
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  clear_value E
  induction w using FreeGroup.induction_on with
  | C1 =>
    have h1 : ∀ y, E y 1 = 0 := fun y => by simpa using hEm y 1 1
    refine ⟨1, fun i j => ?_⟩
    simp [IrreducibleRep.holonomy, Matrix.one_apply, h1]
  | of x =>
    by_cases h0 : x = (k, 0)
    · obtain ⟨c, hc⟩ := h.exists_clock
      refine ⟨c, fun i j => ?_⟩
      rw [h0, hc, hE1, hE1]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    by_cases h1 : x = (k, 1)
    · obtain ⟨c, hc⟩ := h.exists_shift
      refine ⟨c, fun i j => ?_⟩
      rw [h1, hc, hE1, hE1]
      simp
    · obtain ⟨c, hc⟩ := h.exists_scalar x h0 h1
      refine ⟨c, fun i j => ?_⟩
      rw [hc, hE1, hE1, if_neg h0, if_neg h1]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
  | inv_of x hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨conj c * ZMod.toCircle (d * E (k, 0) (FreeGroup.of x) * E (k, 1) (FreeGroup.of x)),
      fun i j => ?_⟩
    rw [holonomy_inv, star_apply, hc, hEi, hEi]
    by_cases hij : ZMod.finEquiv n j = ZMod.finEquiv n i + E (k, 1) (FreeGroup.of x)
    · rw [if_pos hij, if_pos (by rw [hij, add_neg_cancel_right]), star_mul', Complex.star_def,
        hs, mul_assoc (conj c), ← Circle.coe_mul, ← AddChar.map_add_eq_mul, hij]
      congr 3
      ring
    · rw [if_neg hij, if_neg fun h => hij (by rw [h, neg_add_cancel_right]), star_zero]
  | mul v w hv hw =>
    obtain ⟨a, ha⟩ := hv
    obtain ⟨b, hb⟩ := hw
    refine ⟨a * b * ZMod.toCircle (d * E (k, 0) v * E (k, 1) w), fun i j => ?_⟩
    rw [ρ.holonomy_mul, Matrix.mul_apply,
      Finset.sum_eq_single ((ZMod.finEquiv n).symm (ZMod.finEquiv n j + E (k, 1) w))]
    · simp only [ha, hb, RingEquiv.apply_symm_apply, if_true, hEm]
      by_cases hij : ZMod.finEquiv n i = ZMod.finEquiv n j + (E (k, 1) v + E (k, 1) w)
      · rw [if_pos hij, if_pos (by rw [hij]; ring), mul_mul_mul_comm, mul_assoc (a * b),
          ← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 3
        ring
      · rw [if_neg hij, if_neg fun h => hij (by rw [h]; ring), zero_mul]
    · intro m _ hm
      rw [hb, if_neg fun h => hm ((ZMod.finEquiv n).symm_apply_eq.2 h.symm).symm, mul_zero]
    · simp

variable {k : Fin g} {ρ : IrreducibleRep g n d}

/-- A Heisenberg representation permutes the coordinate lines. -/
theorem IsHeisenberg.isMonomial (h : IsHeisenberg k ρ) : IsMonomial ρ (rotationHom n (k, 1)) :=
  fun w i j hij => by
    obtain ⟨c, hc⟩ := h.exists_holonomy_eq w
    rw [hc, if_neg hij]

/-- The adjoint action of a Heisenberg representation on the matrix entries. -/
theorem IsHeisenberg.holonomy_mul_conj (h : IsHeisenberg k ρ) {w : FreeGroup (Fin g × Fin 2)}
    (hw : exponentSum n (k, 1) (PresentedGroup.mk _ w) = 1) (i j : Fin n) :
    ρ.holonomy w i i * conj (ρ.holonomy w j j) =
      ZMod.toCircle (d * (exponentSum n (k, 0) (PresentedGroup.mk _ w)).toAdd *
        (ZMod.finEquiv n i - ZMod.finEquiv n j)) := by
  obtain ⟨c, hc⟩ := h.exists_holonomy_eq w
  have hσ : ∀ j, rotationHom n (k, 1) (PresentedGroup.mk _ w) j = j := fun j =>
    (ZMod.finEquiv n).injective (by rw [finEquiv_rotationHom, hw, toAdd_one, add_zero])
  simp only [hσ] at hc
  have h1 : c * conj c = 1 := by
    have h2 := congrFun (congrFun (ρ.holonomy_mul_star w) i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun b _ hb => by
      rw [hc, if_neg hb.symm, zero_mul]) (by simp), star_apply, hc, if_pos rfl, one_apply_eq,
      star_mul', mul_mul_mul_comm, Complex.star_def, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one] at h2
    exact h2
  rw [hc, hc, if_pos rfl, if_pos rfl, map_mul (starRingEnd ℂ), mul_mul_mul_comm, h1, one_mul,
    mul_sub, AddChar.map_sub_eq_div, Circle.coe_div, div_eq_mul_inv, ← Circle.coe_inv,
    Circle.coe_inv_eq_conj]

end FurtherTheory.Faithful
