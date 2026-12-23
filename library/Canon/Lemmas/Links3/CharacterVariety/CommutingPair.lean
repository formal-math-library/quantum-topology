import Canon.CharacterVariety.CharRing
import Canon.Lemmas.Links3.CharacterVariety.RankOneMatrix
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-!
# Representations of a free abelian group of rank two

The universal `SL₂` representation ring of a free abelian group of rank two is the ring of functions
on the pairs of commuting matrices of determinant one. Over a field of characteristic other than two
it is a domain: it embeds in a field, by a pair of commuting matrices whose traceless parts are
proportional and otherwise have independent entries.

## Main results

* `Published3.Links.CommutingPair.isDomain_repRing`
-/

universe u

open MvPolynomial

open scoped MatrixGroups

namespace Published3.Links.CommutingPair

section Fields

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A square root of an element that is no square is linearly independent of `1`. -/
theorem eq_zero_of_add_mul_sqrt {d v w : K} {α : L} (hα : α ^ 2 = algebraMap K L d)
    (hd : ∀ c : K, c ^ 2 ≠ d) (h : algebraMap K L v + algebraMap K L w * α = 0) :
    v = 0 ∧ w = 0 := by
  have hw : w = 0 := by
    by_contra hw
    refine hd (v / w) ((algebraMap K L).injective ?_)
    have hw' : algebraMap K L w ≠ 0 := by simpa using hw
    rw [← hα, map_pow, map_div₀, div_pow, div_eq_iff (pow_ne_zero 2 hw')]
    linear_combination (algebraMap K L v - algebraMap K L w * α) * h
  subst hw
  simpa using h

/-- Let `d₁`, `d₂` and `d₁ d₂` be no squares. Then `1`, the square roots of `d₁` and `d₂` and their
product are linearly independent. -/
theorem eq_zero_of_add_mul_sqrt_add (h2 : (2 : K) ≠ 0) {d₁ d₂ : K} {α β : L}
    (hα : α ^ 2 = algebraMap K L d₁) (hβ : β ^ 2 = algebraMap K L d₂) (h₁ : ∀ c : K, c ^ 2 ≠ d₁)
    (h₂ : ∀ c : K, c ^ 2 ≠ d₂) (h₁₂ : ∀ c : K, c ^ 2 ≠ d₁ * d₂) {u₀ u₁ u₂ u₃ : K}
    (h : algebraMap K L u₀ + algebraMap K L u₁ * α +
      (algebraMap K L u₂ + algebraMap K L u₃ * α) * β = 0) :
    u₀ = 0 ∧ u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 := by
  set f := algebraMap K L
  have hd₂ : d₂ ≠ 0 := fun h0 => h₂ 0 (by rw [h0, zero_pow two_ne_zero])
  -- the norm of the coefficient of `β`
  set n := u₂ ^ 2 - u₃ ^ 2 * d₁ with hn
  set v := -(u₀ * u₂ - u₁ * u₃ * d₁) with hv
  set w := -(u₁ * u₂ - u₀ * u₃) with hw
  have e1 : f n * β = f v + f w * α := by
    simp only [hn, hv, hw, map_sub, map_mul, map_neg, map_pow, ← hα]
    linear_combination (f u₂ - f u₃ * α) * h
  have e2 : f (v ^ 2 + w ^ 2 * d₁ - n ^ 2 * d₂) + f (2 * v * w) * α = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, ← hα, ← hβ]
    linear_combination -(f n * β + f v + f w * α) * e1
  obtain ⟨e3, e4⟩ := eq_zero_of_add_mul_sqrt hα h₁ e2
  have hn0 : n = 0 := by
    by_contra hn0
    rcases mul_eq_zero.1 e4 with h' | h'
    · have hv0 : v = 0 := (mul_eq_zero.1 h').resolve_left h2
      by_cases hw0 : w = 0
      · rw [hv0, hw0] at e3
        exact mul_ne_zero (pow_ne_zero 2 hn0) hd₂ (by linear_combination -e3)
      · refine h₁₂ (d₂ * n / w) ?_
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hw0)]
        rw [hv0] at e3
        linear_combination -d₂ * e3
    · refine h₂ (v / n) ?_
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hn0)]
      rw [h'] at e3
      linear_combination e3
  have h3 : u₃ = 0 := by
    by_contra h3
    refine h₁ (u₂ / u₃) ?_
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h3)]
    linear_combination hn0
  have h4 : u₂ = 0 := by
    rw [hn, h3] at hn0
    simpa using hn0
  rw [h3, h4] at h
  obtain ⟨h5, h6⟩ := eq_zero_of_add_mul_sqrt hα h₁ (v := u₀) (w := u₁) (by simpa using h)
  exact ⟨h5, h6, h4, h3⟩

end Fields

section Squares

variable {k : Type*} [Field k]

/-- A polynomial that becomes `1 + X` under a specialisation is no square in the field of
fractions. -/
theorem sq_ne_algebraMap_of_eval {σ : Type*} {d : MvPolynomial σ k} (s : σ → Polynomial k)
    (hs : aeval s d = 1 + Polynomial.X) (c : FractionRing (MvPolynomial σ k)) :
    c ^ 2 ≠ algebraMap _ _ d := by
  intro h
  obtain ⟨f, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := MvPolynomial σ k) two_pos (h ▸ isIntegral_algebraMap)
  rw [← map_pow] at h
  have h1 := congrArg (aeval s) (IsFractionRing.injective _ _ h)
  rw [hs, map_pow] at h1
  have h2 := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_pow, add_comm, ← Polynomial.C_1, Polynomial.natDegree_X_add_C] at h2
  omega

end Squares

/-- Let `a²` and `b²` be polynomials in the elements `z x`. Then every element of the algebra that
these elements generate is a combination of `1`, `a`, `b` and `a b` with polynomials in the `z x` as
coefficients. -/
theorem exists_eq_add_mul_add {k R σ : Type*} [CommRing k] [CommRing R] [Algebra k R] {a b : R}
    {z : σ → R} {p q : MvPolynomial σ k} (ha : a ^ 2 = aeval z p) (hb : b ^ 2 = aeval z q) {r : R}
    (hr : r ∈ Algebra.adjoin k ({a, b} ∪ Set.range z)) :
    ∃ f₀ f₁ f₂ f₃ : MvPolynomial σ k,
      r = aeval z f₀ + aeval z f₁ * a + (aeval z f₂ + aeval z f₃ * a) * b := by
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    rcases hr with (rfl | rfl) | ⟨x, rfl⟩
    · exact ⟨0, 1, 0, 0, by simp⟩
    · exact ⟨0, 0, 1, 0, by simp⟩
    · exact ⟨X x, 0, 0, 0, by simp⟩
  | algebraMap c => exact ⟨C c, 0, 0, 0, by simp⟩
  | add r s _ _ hr hs =>
    obtain ⟨f₀, f₁, f₂, f₃, rfl⟩ := hr
    obtain ⟨g₀, g₁, g₂, g₃, rfl⟩ := hs
    refine ⟨f₀ + g₀, f₁ + g₁, f₂ + g₂, f₃ + g₃, ?_⟩
    simp only [map_add]
    ring
  | mul r s _ _ hr hs =>
    obtain ⟨f₀, f₁, f₂, f₃, rfl⟩ := hr
    obtain ⟨g₀, g₁, g₂, g₃, rfl⟩ := hs
    refine ⟨f₀ * g₀ + f₁ * g₁ * p + f₂ * g₂ * q + f₃ * g₃ * p * q,
      f₀ * g₁ + f₁ * g₀ + (f₂ * g₃ + f₃ * g₂) * q, f₀ * g₂ + f₂ * g₀ + (f₁ * g₃ + f₃ * g₁) * p,
      f₀ * g₃ + f₃ * g₀ + f₁ * g₂ + f₂ * g₁, ?_⟩
    simp only [map_add, map_mul, ← ha, ← hb]
    ring

/-- The quadratic form `z₀² + z₁ z₂`: minus the determinant of the matrix of trace zero with the
rows `z₀`, `z₁` and `z₂`, `-z₀`. -/
def tracelessForm {R : Type*} [CommRing R] (z : Fin 3 → R) : R := z 0 ^ 2 + z 1 * z 2

/-- Let an algebra be generated by `a`, `b` and the entries of a matrix `z` with vanishing `2 × 2`
minors, where `a²` and `b²` are one more than the values of the form at the rows of `z`. Then an
algebra map to a field is injective if it sends the entries of `z` to the products of five
indeterminates. -/
theorem injective_of_map_eq {k R L : Type*} [Field k] (h2 : (2 : k) ≠ 0) [CommRing R] [Algebra k R]
    [Field L] [Algebra (FractionRing (MvPolynomial (Fin 2 ⊕ Fin 3) k)) L] [Algebra k L]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin 2 ⊕ Fin 3) k)) L] {a b : R}
    {z : Fin 2 → Fin 3 → R} (hz : ∀ i i' j j', z i j * z i' j' = z i j' * z i' j)
    (ha : a ^ 2 = 1 + tracelessForm (z 0)) (hb : b ^ 2 = 1 + tracelessForm (z 1))
    (hR : Algebra.adjoin k ({a, b} ∪ Set.range fun x : Fin 2 × Fin 3 => z x.1 x.2) = ⊤)
    (φ : R →ₐ[k] L) (hφ : ∀ i j, φ (z i j) =
      algebraMap (FractionRing (MvPolynomial (Fin 2 ⊕ Fin 3) k)) L
        (algebraMap (MvPolynomial (Fin 2 ⊕ Fin 3) k) _ (X (Sum.inl i) * X (Sum.inr j)))) :
    Function.Injective φ := by
  set K := FractionRing (MvPolynomial (Fin 2 ⊕ Fin 3) k)
  let T (i : Fin 2) (j : Fin 3) : MvPolynomial (Fin 2 ⊕ Fin 3) k := X (Sum.inl i) * X (Sum.inr j)
  let p (i : Fin 2) : MvPolynomial (Fin 2 × Fin 3) k := 1 + tracelessForm fun j => X (i, j)
  have hp (i : Fin 2) : aeval (fun x : Fin 2 × Fin 3 => z x.1 x.2) (p i) =
      1 + tracelessForm (z i) := by
    simp [p, tracelessForm]
  have hφT (f : MvPolynomial (Fin 2 × Fin 3) k) :
      φ (aeval (fun x : Fin 2 × Fin 3 => z x.1 x.2) f) =
        algebraMap K L (algebraMap _ K (aeval (fun x : Fin 2 × Fin 3 => T x.1 x.2) f)) := by
    rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply, ← AlgHom.comp_apply, comp_aeval]
    exact congrArg (fun t => aeval t f) (funext fun x => hφ x.1 x.2)
  have hd (i : Fin 2) : aeval (fun x : Fin 2 × Fin 3 => T x.1 x.2) (p i) =
      1 + tracelessForm (T i) := by
    simp [p, tracelessForm]
  have hs (c : Fin 2 → ℕ) (i : Fin 2) :
      aeval (Sum.elim (fun i => (c i : Polynomial k)) ![0, 1, Polynomial.X])
        (1 + tracelessForm (T i)) = 1 + (c i : Polynomial k) ^ 2 * Polynomial.X := by
    simp [T, tracelessForm]
    ring
  refine (injective_iff_map_eq_zero φ).2 fun r hr => ?_
  obtain ⟨f₀, f₁, f₂, f₃, rfl⟩ := exists_eq_add_mul_add (ha.trans (hp 0).symm)
    (hb.trans (hp 1).symm) (hR ▸ Algebra.mem_top : r ∈ _)
  simp only [map_add, map_mul, hφT] at hr
  have h2K : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap k K) 2]
    simpa using h2
  obtain ⟨h3, h4, h5, h6⟩ := eq_zero_of_add_mul_sqrt_add h2K
    (by rw [← map_pow, ha, ← hp, hφT, hd]) (by rw [← map_pow, hb, ← hp, hφT, hd])
    (sq_ne_algebraMap_of_eval _ ((hs ![1, 0] 0).trans (by simp)))
    (sq_ne_algebraMap_of_eval _ ((hs ![0, 1] 1).trans (by simp)))
    (fun c => by
      rw [← map_mul]
      exact sq_ne_algebraMap_of_eval _ (by rw [map_mul, hs ![1, 0], hs ![1, 0]]; simp) c) hr
  have hf (f : MvPolynomial (Fin 2 × Fin 3) k)
      (h : algebraMap _ K (aeval (fun x : Fin 2 × Fin 3 => T x.1 x.2) f) = 0) :
      aeval (fun x : Fin 2 × Fin 3 => z x.1 x.2) f = 0 :=
    aeval_eq_zero_of_minors hz ((IsFractionRing.injective _ K) (by rw [h, map_zero]))
  rw [hf _ h3, hf _ h4, hf _ h5, hf _ h6]
  ring

open _root_.CharacterVariety (RepRing) in
/-- A subalgebra of the universal representation ring is everything if it contains the entries of
the universal matrices of generators of the group. -/
theorem eq_top_of_univMatrix_mem {k Γ : Type*} [CommRing k] [Group Γ] {s : Set Γ}
    (hs : Subgroup.closure s = ⊤) (S : Subalgebra k (RepRing k Γ))
    (hS : ∀ g ∈ s, ∀ i j, RepRing.univMatrix k Γ g i j ∈ S) : S = ⊤ := by
  let H : Subgroup Γ := (Matrix.SpecialLinearGroup.map (S.val : S →+* RepRing k Γ)).range.comap
    (RepRing.univRep k Γ)
  have h1 : H = ⊤ := by
    refine top_le_iff.1 (hs ▸ (Subgroup.closure_le H).2 fun g hg => ?_)
    let M : Matrix (Fin 2) (Fin 2) S := Matrix.of fun i j => ⟨_, hS g hg i j⟩
    have hM : (S.val : S →+* RepRing k Γ) M.det = (S.val : S →+* RepRing k Γ) 1 :=
      (RingHom.map_det _ M).trans ((RepRing.det_univMatrix k Γ g).trans (map_one _).symm)
    exact ⟨⟨M, Subtype.val_injective hM⟩, rfl⟩
  refine top_le_iff.1 fun r _ => ?_
  obtain ⟨f, rfl⟩ := RepRing.mk_surjective k Γ r
  induction f using MvPolynomial.induction_on with
  | C c => exact S.algebraMap_mem c
  | add p q hp hq =>
    rw [map_add]
    exact S.add_mem (hp trivial) (hq trivial)
  | mul_X p x hp =>
    rw [map_mul]
    refine S.mul_mem (hp trivial) ?_
    obtain ⟨M, hM⟩ : x.1 ∈ H := h1 ▸ Subgroup.mem_top _
    have h2 : (M.1 x.2.1 x.2.2 : RepRing k Γ) = RepRing.mk k Γ (X x) :=
      congrFun (congrFun (congrArg Subtype.val hM) x.2.1) x.2.2
    exact h2 ▸ (M.1 x.2.1 x.2.2).2

/-- The matrix with half the trace `a` and the traceless part given by `z`. -/
def ofTraceless {R : Type*} [CommRing R] (a : R) (z : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![a + z 0, z 1; z 2, a - z 0]

/-- The determinant of a matrix in terms of its trace and its traceless part. -/
theorem det_ofTraceless {R : Type*} [CommRing R] (a : R) (z : Fin 3 → R) :
    (ofTraceless a z).det = a ^ 2 - tracelessForm z := by
  rw [ofTraceless, Matrix.det_fin_two_of, tracelessForm]
  ring

/-- If two is a unit, two matrices commute exactly when their traceless parts are proportional. -/
theorem ofTraceless_mul_comm_iff {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) (a : Fin 2 → R)
    (z : Fin 2 → Fin 3 → R) : ofTraceless (a 0) (z 0) * ofTraceless (a 1) (z 1) =
      ofTraceless (a 1) (z 1) * ofTraceless (a 0) (z 0) ↔
        ∀ i i' j j', z i j * z i' j' = z i j' * z i' j := by
  simp only [ofTraceless, Matrix.mul_fin_two, ← Matrix.ext_iff, Fin.forall_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨⟨h1, h3⟩, h4, h5⟩
    have e1 : z 0 0 * z 1 1 = z 0 1 * z 1 0 := h2.mul_left_cancel (by linear_combination h3)
    have e2 : z 0 2 * z 1 0 = z 0 0 * z 1 2 := h2.mul_left_cancel (by linear_combination h4)
    have e3 : z 0 1 * z 1 2 = z 0 2 * z 1 1 := by linear_combination h1
    have h : ∀ j j', z 0 j * z 1 j' = z 0 j' * z 1 j := by
      intro j j'
      fin_cases j <;> fin_cases j' <;> first | rfl | assumption | exact Eq.symm ‹_›
    exact ⟨⟨fun _ _ => mul_comm _ _, h⟩, fun _ _ => by rw [mul_comm, ← h, mul_comm],
      fun _ _ => mul_comm _ _⟩
  · rintro ⟨⟨-, h⟩, -⟩
    exact ⟨⟨by linear_combination h 1 2, by linear_combination 2 * h 0 1⟩,
      by linear_combination 2 * h 2 0, by linear_combination h 2 1⟩

open _root_.CharacterVariety (RepRing) in
/-- **Commuting pairs.**  Let a group be generated by two commuting elements, and let every pair of
commuting matrices of determinant one be the values of a representation at them, as for a free
abelian group of rank two.  Over a field of characteristic other than two the universal
representation ring of the group is a domain. -/
theorem isDomain_repRing {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) {Γ : Type*} [Group Γ]
    {g : Fin 2 → Γ} (hg : Subgroup.closure (Set.range g) = ⊤) (hg' : g 0 * g 1 = g 1 * g 0)
    (hrep : ∀ (L : Type u) [Field L] (M : Fin 2 → SL(2, L)), M 0 * M 1 = M 1 * M 0 →
      ∃ ρ : Γ →* SL(2, L), ∀ i, ρ (g i) = M i) : IsDomain (RepRing k Γ) := by
  -- the universal matrices of the two generators
  let U (i : Fin 2) := RepRing.univMatrix k Γ (g i)
  let c : RepRing k Γ := algebraMap k _ 2⁻¹
  have hc : c * 2 = 1 := by
    rw [← map_ofNat (algebraMap k (RepRing k Γ)) 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
  let a (i : Fin 2) := c * (U i 0 0 + U i 1 1)
  let z (i : Fin 2) : Fin 3 → RepRing k Γ := ![c * (U i 0 0 - U i 1 1), U i 0 1, U i 1 0]
  have hU (i : Fin 2) : U i = ofTraceless (a i) (z i) := by
    have h0 : a i + z i 0 = U i 0 0 := by
      simp only [a, z, Matrix.cons_val_zero]
      linear_combination U i 0 0 * hc
    have h1 : a i - z i 0 = U i 1 1 := by
      simp only [a, z, Matrix.cons_val_zero]
      linear_combination U i 1 1 * hc
    rw [ofTraceless, h0, h1]
    exact Matrix.eta_fin_two _
  have ha (i : Fin 2) : a i ^ 2 = 1 + tracelessForm (z i) := by
    have h := det_ofTraceless (a i) (z i)
    rw [← hU, RepRing.det_univMatrix] at h
    linear_combination -h
  have hz := (ofTraceless_mul_comm_iff (IsUnit.of_mul_eq_one c (by rw [mul_comm, hc])) a z).1 (by
    rw [← hU, ← hU, ← RepRing.univMatrix_mul, ← RepRing.univMatrix_mul, hg'])
  have hR : Algebra.adjoin k ({a 0, a 1} ∪ Set.range fun x : Fin 2 × Fin 3 => z x.1 x.2) = ⊤ := by
    refine eq_top_of_univMatrix_mem hg _ ?_
    rintro _ ⟨i, rfl⟩
    have h0 : a i ∈ Algebra.adjoin k ({a 0, a 1} ∪ Set.range fun x : Fin 2 × Fin 3 => z x.1 x.2) :=
      Algebra.subset_adjoin (Or.inl (by fin_cases i <;> simp))
    have h1 (j) : z i j ∈ Algebra.adjoin k ({a 0, a 1} ∪
        Set.range fun x : Fin 2 × Fin 3 => z x.1 x.2) :=
      Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)
    change ∀ j j', U i j j' ∈ _
    rw [hU, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    exact ⟨⟨add_mem h0 (h1 0), h1 1⟩, h1 2, sub_mem h0 (h1 0)⟩
  -- a pair of commuting matrices with independent entries
  let P := MvPolynomial (Fin 2 ⊕ Fin 3) k
  let K := FractionRing P
  let L := AlgebraicClosure K
  let t (i : Fin 2) (j : Fin 3) : L :=
    algebraMap K L (algebraMap P K (X (Sum.inl i) * X (Sum.inr j)))
  have ht (i i' : Fin 2) (j j' : Fin 3) : t i j * t i' j' = t i j' * t i' j := by
    simp only [t, map_mul]
    ring
  choose α hα using fun i : Fin 2 =>
    IsAlgClosed.exists_pow_nat_eq (1 + tracelessForm (t i)) two_pos
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap k L) 2]
    exact (map_ne_zero _).2 h2
  let M (i : Fin 2) : SL(2, L) :=
    ⟨ofTraceless (α i) (t i), by rw [det_ofTraceless, hα, add_sub_cancel_right]⟩
  obtain ⟨ρ, hρ⟩ := hrep L M (Subtype.ext ((ofTraceless_mul_comm_iff h2L.isUnit α t).2 ht))
  let φ : RepRing k Γ →ₐ[k] L := RepRing.liftHom ρ
  have hφ (i j j' : Fin 2) : φ (U i j j') = ofTraceless (α i) (t i) j j' :=
    congrFun (congrFun ((RepRing.map_liftHom_univMatrix ρ _).trans (congrArg Subtype.val (hρ i))) j)
      j'
  have hφc : φ c * 2 = 1 := by rw [← map_ofNat φ 2, ← map_mul, hc, map_one]
  refine (injective_of_map_eq h2 hz (ha 0) (ha 1) hR φ fun i j => ?_).isDomain φ.toRingHom
  fin_cases j
  · change φ (c * (U i 0 0 - U i 1 1)) = t i 0
    rw [map_mul, map_sub, hφ, hφ]
    change _ * (α i + t i 0 - (α i - t i 0)) = _
    linear_combination t i 0 * hφc
  · exact hφ i 0 1
  · exact hφ i 1 0

end Published3.Links.CommutingPair
