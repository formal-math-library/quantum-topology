/-
The universal property of the algebra `S[[h]]` of formal series for complete algebras.
-/
import Canon.Hadic.TensorSquare
import Canon.Lemmas.Hadic.TensorLiftBijective

/-!
# Homomorphisms out of `S[[h]]`

For an algebra `S` over a commutative ring `k`, the algebra `S[[h]]` of formal series is the
free complete algebra over `k⟦X⟧` on the `k`-algebra `S`: a ring homomorphism from `S` to a
complete algebra `B` over `k⟦X⟧` that is compatible with the scalars extends to an algebra
homomorphism `S[[h]] → B` (`Hadic.FormalSeries.liftHom`), and two algebra homomorphisms from
`S[[h]]` to a separated algebra that agree on the constant series are equal
(`Hadic.FormalSeries.algHom_ext`).

The file also has a vanishing criterion in separated algebras: an element `y` with
`[h a, y] = u y` for a unit `u` of the ring of scalars is zero
(`Hadic.eq_zero_of_smul_mul_sub_eq_smul`).
-/

open PowerSeries

namespace Hadic

section Vanishing

variable {R : Type*} [CommRing R] (h : R) {B : Type*} [Ring B] [Algebra R B]

/-- In an algebra that is separated for the ideal `(h)`, an element `y` such that
`(h a) y - y (h a) = u y`, with `u` a unit of the ring of scalars, is zero: it is divisible by
every power of `h`. -/
theorem eq_zero_of_smul_mul_sub_eq_smul [IsHausdorff (Ideal.span {h}) B] {u : R} (hu : IsUnit u)
    {a y : B} (hy : h • a * y - y * (h • a) = u • y) : y = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine (isHausdorff_span_iff h).1 inferInstance y fun n => ?_
  induction n with
  | zero => exact ⟨y, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨v • (a * z - z * a), ?_⟩
    have h1 : y = v • (u • y) := by rw [smul_smul, hv, one_smul]
    have h2 : u • y = h ^ (n + 1) • (a * z - z * a) := by
      rw [← hy, hz, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub,
        ← smul_sub, smul_smul, pow_succ, mul_comm]
    rw [h1, h2, smul_comm]

end Vanishing

namespace FormalSeries

variable {k : Type*} [CommRing k] {S : Type*} [Ring S] [Algebra k S] {B : Type*} [Ring B]
  [Algebra k⟦X⟧ B]

/-- The variable of `S[[h]]` is the multiple `X • 1` of the unit. -/
theorem toPowerSeries_symm_X_eq_smul :
    toPowerSeries.symm (X : PowerSeries S) = (X : k⟦X⟧) • (1 : FormalSeries S) := by
  apply toPowerSeries.injective
  rw [RingEquiv.apply_symm_apply, toPowerSeries_smul, map_X, map_one, mul_one]

/-- Two homomorphisms of algebras over `k⟦X⟧` from `S[[h]]` to a separated algebra that agree
on the constant series are equal. -/
theorem algHom_ext [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] {φ ψ : FormalSeries S →ₐ[k⟦X⟧] B}
    (h : ∀ s : S, φ (const s) = ψ (const s)) : φ = ψ := by
  have hX : ∀ χ : FormalSeries S →ₐ[k⟦X⟧] B,
      ((χ : FormalSeries S →+* B).comp (toPowerSeries (S := S)).symm.toRingHom) X =
        (X : k⟦X⟧) • (1 : B) := fun χ => by
    change χ (toPowerSeries.symm (X : PowerSeries S)) = _
    rw [toPowerSeries_symm_X_eq_smul (k := k), map_smul, map_one]
  have key := ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧)
    ((φ : FormalSeries S →+* B).comp (toPowerSeries (S := S)).symm.toRingHom)
    ((ψ : FormalSeries S →+* B).comp (toPowerSeries (S := S)).symm.toRingHom) (hX φ) (hX ψ) h
  refine AlgHom.ext fun x => ?_
  exact congrArg (fun g : PowerSeries S →+* B => g (toPowerSeries x)) key

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- The homomorphism of algebras over `k⟦X⟧` from `S[[h]]` to a complete algebra `B` that
extends a ring homomorphism `φ : S → B` compatible with the scalars: the series `∑ sₙ hⁿ` goes
to the sum of the series `∑ Xⁿ • φ(sₙ)`. -/
noncomputable def liftHom (φ : S →+* B)
    (hφ : ∀ c : k, φ (algebraMap k S c) = algebraMap k⟦X⟧ B (C c)) :
    FormalSeries S →ₐ[k⟦X⟧] B where
  toRingHom := (seriesEval (X : k⟦X⟧) φ).comp (toPowerSeries (S := S)).toRingHom
  commutes' r := seriesEval_map_algebraMap φ hφ r

/-- The extension of `φ` to `S[[h]]` has the value `φ s` at the constant series `s`. -/
@[simp]
theorem liftHom_const (φ : S →+* B)
    (hφ : ∀ c : k, φ (algebraMap k S c) = algebraMap k⟦X⟧ B (C c)) (s : S) :
    liftHom φ hφ (const s) = φ s :=
  seriesEval_C _ φ s

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] in
/-- The coefficientwise map of an algebra map carries constant series to constant series. -/
@[simp]
theorem map_const {T : Type*} [Ring T] [Algebra k T] (f : S →ₐ[k] T) (s : S) :
    map f (const s) = const (f s) := by
  apply toPowerSeries.injective
  rw [toPowerSeries_map, toPowerSeries_const, toPowerSeries_const, PowerSeries.map_C]
  rfl

omit [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] in
/-- The coefficientwise maps of two algebra maps with commuting values have commuting
values. -/
theorem commute_map_map {S' T : Type*} [Ring S'] [Algebra k S'] [Ring T] [Algebra k T]
    (f : S →ₐ[k] T) (g : S' →ₐ[k] T) (hfg : ∀ a b, Commute (f a) (g b)) (x : FormalSeries S)
    (y : FormalSeries S') : Commute (map f x) (map g y) := by
  apply toPowerSeries.injective
  rw [map_mul, map_mul, toPowerSeries_map, toPowerSeries_map]
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [coeff_map, Prod.fst_swap, Prod.snd_swap]
  exact (hfg _ _).eq

omit [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] in
/-- A series whose constant coefficient is zero is a multiple of `X`. -/
theorem exists_eq_smul_of_constantCoeff_eq_zero {a : FormalSeries S}
    (ha : constantCoeff (toPowerSeries a) = 0) : ∃ a' : FormalSeries S, a = (X : k⟦X⟧) • a' := by
  obtain ⟨a', ha'⟩ := exists_eq_const_add_smul (k := k) a
  refine ⟨a', ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, ha, map_zero, zero_add] at ha'
  exact ha'

end FormalSeries

end Hadic
