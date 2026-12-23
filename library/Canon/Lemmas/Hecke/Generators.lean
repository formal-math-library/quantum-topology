import Canon.Hecke.Tower

/-!
# Generators of the Hecke algebra with a natural-number index

To avoid dependent indices, the generators of `HeckeAlgebraB R a b (m + 1)` (the algebra with `m`
generators) are packaged as a function `HeckeAlgebraB.Induced.gen m : ℕ → HeckeAlgebraB R a b (m + 1)`
that vanishes out of range.  The file restates the relations for it, gives induction principles
and the one-step tower map `HeckeAlgebraB.Induced.up`.
-/

namespace HeckeAlgebraB

namespace Induced

variable {R : Type*} [CommRing R] {a b : R}

/-- The generators of the Hecke algebra with `m` generators, indexed by natural numbers; the
value is `0` for an index `i ≥ m`. -/
def gen (m i : ℕ) : HeckeAlgebraB R a b (m + 1) :=
  if h : i < m then T a b (n := m + 1) ⟨i, h⟩ else 0

/-- In range, `gen` is the generator `T`. -/
theorem gen_of_lt {m i : ℕ} (h : i < m) :
    (gen m i : HeckeAlgebraB R a b (m + 1)) = T a b (n := m + 1) ⟨i, h⟩ := by
  simp [gen, h]

/-- The quadratic relation for `gen`. -/
theorem gen_sq {m i : ℕ} (h : i < m) :
    (gen m i : HeckeAlgebraB R a b (m + 1)) * gen m i = a • gen m i + b • 1 := by
  rw [gen_of_lt h, T_mul_self, Algebra.algebraMap_eq_smul_one]

/-- The braid relation for `gen`. -/
theorem gen_braid {m i : ℕ} (h : i + 1 < m) :
    (gen m i : HeckeAlgebraB R a b (m + 1)) * gen m (i + 1) * gen m i =
      gen m (i + 1) * gen m i * gen m (i + 1) := by
  rw [gen_of_lt h, gen_of_lt (by omega : i < m)]
  exact T_braid a b (n := m + 1) ⟨i, by omega⟩ ⟨i + 1, h⟩ rfl

/-- Far commutation for `gen`. -/
theorem gen_comm {m i j : ℕ} (hij : i + 2 ≤ j) (h : j < m) :
    (gen m i : HeckeAlgebraB R a b (m + 1)) * gen m j = gen m j * gen m i := by
  rw [gen_of_lt h, gen_of_lt (by omega : i < m)]
  exact T_comm a b (n := m + 1) ⟨i, by omega⟩ ⟨j, h⟩ hij

/-- Induction principle: a property of elements of the Hecke algebra that holds for `1` and is
closed under addition, scalar multiplication and left multiplication by generators holds
everywhere. -/
theorem induction_left {n : ℕ} {P : HeckeAlgebraB R a b n → Prop} (h1 : P 1)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hmul : ∀ i x, P x → P (T a b i * x)) (x : HeckeAlgebraB R a b n) : P x := by
  let π : FreeAlgebra R (Fin (n - 1)) →ₐ[R] HeckeAlgebraB R a b n :=
    RingQuot.mkAlgHom R (Rel R a b n)
  obtain ⟨y, rfl⟩ : ∃ y, π y = x := RingQuot.mkAlgHom_surjective R (Rel R a b n) x
  suffices h : ∀ z : HeckeAlgebraB R a b n, P z → P (π y * z) by
    have := h 1 h1
    rwa [mul_one] at this
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    intro z hz
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact hsmul r z hz
  | grade1 i => intro z hz; exact hmul i z hz
  | mul x y hx hy => intro z hz; rw [map_mul, mul_assoc]; exact hx _ (hy _ hz)
  | add x y hx hy => intro z hz; rw [map_add, add_mul]; exact hadd _ _ (hx _ hz) (hy _ hz)

/-- Induction principle in terms of `gen`, for the algebra with `m` generators. -/
theorem induction_gen {m : ℕ} {P : HeckeAlgebraB R a b (m + 1) → Prop} (h1 : P 1)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : R) x, P x → P (r • x))
    (hmul : ∀ i, i < m → ∀ x, P x → P (gen m i * x)) (x : HeckeAlgebraB R a b (m + 1)) : P x := by
  refine induction_left h1 hadd hsmul (fun i x hx => ?_) x
  have hi : (i : ℕ) < m := i.2
  have := hmul i hi x hx
  rwa [gen_of_lt hi] at this

/-- The Hecke algebra on one strand consists of scalars. -/
theorem eq_algebraMap_of_one_strand (x : HeckeAlgebraB R a b 1) :
    ∃ r : R, x = algebraMap R _ r := by
  induction x using induction_left with
  | h1 => exact ⟨1, (map_one _).symm⟩
  | hadd x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, (map_add _ r s).symm⟩
  | hsmul r x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact ⟨r * s, by rw [map_mul, Algebra.smul_def]⟩
  | hmul i x hx => exact i.elim0

/-- The one-step tower map from the algebra with `m` generators to the one with `m + 1`. -/
def up (m : ℕ) : HeckeAlgebraB R a b (m + 1) →ₐ[R] HeckeAlgebraB R a b (m + 1 + 1) :=
  incl a b (Nat.le_succ (m + 1))

/-- The tower map sends a generator to the generator with the same index. -/
theorem up_gen {m i : ℕ} (h : i < m) :
    up m (gen m i : HeckeAlgebraB R a b (m + 1)) = gen (m + 1) i := by
  rw [gen_of_lt h, gen_of_lt (by omega : i < m + 1)]
  simp only [up, incl, lift_T]
  rfl

end Induced

end HeckeAlgebraB
