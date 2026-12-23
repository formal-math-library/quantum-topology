/-
The two-colour models of the Kac–Moody 2-categories: the tensor product of the two-dimensional
representations of the two factors of `sl₂ × sl₂`.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.KLR.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin

/-!
# The two-colour model of the Kac–Moody 2-categories

For `sl₂ × sl₂` (two indices, weights `ℤ × ℤ`, simple roots `(2, 0)` and `(0, 2)`, simple coroots
the two coordinates) the tensor product of the two-dimensional representations of the factors
has the four weights `(±1, ±1)`, each of multiplicity one. It categorifies to an assignment of
scalars to the generating 2-morphisms between the words whose intermediate weights all lie among
these four: a dot of colour `i` is an arbitrary scalar `ξ i`, a crossing `τ_ij` of two strands of
different colours is a scalar `s i j`, the unit and counit of the first duality are one, and the
unit and counit of colour `i` of the second duality in the region `μ` are `c μ i` and its
inverse.

The matrix `Q` has the unit `t` off the diagonal and `0` on it. This file checks that the scalars
satisfy the defining relations `KacMoody.coreRel`, `KacMoody.extendedRel` and `KacMoody.invRel` when
`s false true * s true false = t` and the bubble parameters are compatible with `t`, that is
`c (μ + α_j) i = t * c μ i` for `i ≠ j` and `c (μ + α_i) i = c μ i`; then
`PresentedBicategory.character` applies to both 2-categories. Unlike the rank-one model, this
one sees the crossings of different colours, their cyclicity and the mixed relations.
-/

namespace KacMoody.TwoColour

open PresentedBicategory

/-- The simple roots of `sl₂ × sl₂` in the weight lattice `ℤ × ℤ`. -/
def root : Bool → ℤ × ℤ
  | false => (2, 0)
  | true => (0, 2)

/-- The simple coroots of `sl₂ × sl₂`: the two coordinates of `ℤ × ℤ`. -/
def coroot : Bool → ℤ × ℤ →+ ℤ
  | false => AddMonoidHom.fst ℤ ℤ
  | true => AddMonoidHom.snd ℤ ℤ

/-- The weights of the tensor product of the two-dimensional representations of the two
factors. -/
def support : Set (ℤ × ℤ) := {(-1, -1), (-1, 1), (1, -1), (1, 1)}

variable {k : Type*} [Field k] {Ex : Type*}

/-- The matrix `Q` of `sl₂ × sl₂` with the scalar `t` off the diagonal. -/
noncomputable def Q (t : k) : Bool → Bool → MvPolynomial (Fin 2) k :=
  fun i j => if i = j then 0 else MvPolynomial.C t

/-- The scalars of the common generators in the two-colour model: a dot of colour `i` is `ξ i`,
a crossing `τ_ij` is `s i j`, units and counits are one. -/
def val (ξ : Bool → k) (s : Bool → Bool → k) (valEx : Ex → k) : Gen Bool (ℤ × ℤ) Ex → k :=
  Sum.elim (fun p => ξ p.1)
    (Sum.elim (fun p => s p.1 p.2.1) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) valEx)))

/-- The base weight of a supported word is one of the four weights of the model. -/
theorem base_eq {b : ℤ × ℤ} {x : List (Letter Bool)} (hx : Supported (act root) support b x) :
    b = (-1, -1) ∨ b = (-1, 1) ∨ b = (1, -1) ∨ b = (1, 1) := by
  simpa [support] using hx.base_mem

/-- The value of a constant polynomial is the constant times the element standing for `1`. -/
theorem evalTwo_C {A : Type*} [Semiring A] [Algebra k A] (t : k) (e x y : A) :
    KLRAlgebra.evalTwo (MvPolynomial.C t : MvPolynomial (Fin 2) k) e x y = t • e := by
  have := KLRAlgebra.evalTwo_monomial (k := k) 0 t e x y
  simpa using this

/-- The scalars of the two-colour model satisfy the common relations between supported
words. -/
theorem charHom_coreRel (ξ : Bool → k) (s : Bool → Bool → k) (t : k)
    (hs : s false true * s true false = t) (valEx : Ex → k)
    (domEx codEx : Ex → List (Letter Bool)) (b : ℤ × ℤ) (x y : List (Letter Bool))
    {ρ : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) Ex)} (hρ : ρ ∈ coreRel k root (Q t) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom domEx) (Gen.cod codEx) support (val ξ s valEx) b ρ = 0 := by
  have hb := base_eq hx
  have hs' : s true false * s false true = t := by rw [mul_comm]; exact hs
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, -, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.cross, Gen.dot, act, root, support, val, Q,
      evalTwo_C, hs, hs'] at hx hy ⊢
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.cross, Gen.dot, act, root, support, val,
      mul_comm] at hx hy ⊢
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.cross, Gen.dot, act, root, support, val,
      mul_comm] at hx hy ⊢
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [act, root, support] at hx
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [act, root, support] at hx
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;> cases l <;>
    simp [act, root, support] at hx
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [act, root, support] at hx
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, act, root, support, val]
      at hx hy ⊢
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, act, root, support, val]
      at hx hy ⊢


/-- The scalars of the units and counits of the second duality in the two-colour model: the
unit of colour `i` in the region `μ` is `c μ i` and the counit is the inverse of `c μ i`. -/
def valLeft (c : ℤ × ℤ → Bool → kˣ) : LeftGen Bool (ℤ × ℤ) → k :=
  Sum.elim (fun p => (c p.2 p.1 : k)) (fun p => (((c p.2 p.1)⁻¹ : kˣ) : k))

section Compatible

variable {t : k} {c : ℤ × ℤ → Bool → kˣ}
  (hc : ∀ lam i j, (c (lam + root j) i : k) = (if i = j then 1 else t) * c lam i)

include hc

/-- Compatible bubble parameters exist only for an invertible scalar `t`. -/
theorem t_ne_zero : t ≠ 0 := by
  intro ht
  have h := hc (-1, -1) false true
  simp [ht] at h

/-- Compatible bubble parameters of colour `false` agree at `(1, -1)` and `(-1, -1)`. -/
theorem c_false_one_neg : (c (1, -1) false : k) = c (-1, -1) false := by
  simpa [root] using hc (-1, -1) false false

/-- A compatible bubble parameter of colour `false` at `(-1, 1)` is `t` times that at
`(-1, -1)`. -/
theorem c_false_neg_one : (c (-1, 1) false : k) = t * c (-1, -1) false := by
  simpa [root] using hc (-1, -1) false true

/-- A compatible bubble parameter of colour `false` at `(1, 1)` is `t` times that at
`(-1, -1)`. -/
theorem c_false_one_one : (c (1, 1) false : k) = t * c (-1, -1) false := by
  have := hc (-1, 1) false false
  simp [root] at this
  rw [this, c_false_neg_one hc]

/-- Compatible bubble parameters of colour `true` agree at `(-1, 1)` and `(-1, -1)`. -/
theorem c_true_neg_one : (c (-1, 1) true : k) = c (-1, -1) true := by
  simpa [root] using hc (-1, -1) true true

/-- A compatible bubble parameter of colour `true` at `(1, -1)` is `t` times that at
`(-1, -1)`. -/
theorem c_true_one_neg : (c (1, -1) true : k) = t * c (-1, -1) true := by
  simpa [root] using hc (-1, -1) true false

/-- A compatible bubble parameter of colour `true` at `(1, 1)` is `t` times that at
`(-1, -1)`. -/
theorem c_true_one_one : (c (1, 1) true : k) = t * c (-1, -1) true := by
  have := hc (1, -1) true true
  simp [root] at this
  rw [this, c_true_one_neg hc]

/-- Bubble parameters that are compatible with `t` are compatible with the matrix `Q t`. -/
theorem isBubbleCompatible : IsBubbleCompatible root coroot (Q t) c := by
  refine ⟨fun mu i => Units.ext ?_, fun mu i j hij => ?_⟩
  · rw [hc mu i i, if_pos rfl, one_mul]
  · have hQ : (Q t i j).coeff (Finsupp.single 0 (-coroot i (root j)).toNat) = t := by
      revert hij
      cases i <;> cases j <;> simp [Q, coroot, root]
    rw [hQ, hc mu i j, if_neg hij]

end Compatible

/-- The bubble parameters one are compatible with `Q 1`. -/
instance instFactQOne {k : Type*} [Field k] :
    Fact (IsBubbleCompatible root coroot (Q (1 : k)) fun _ _ => 1) :=
  ⟨isBubbleCompatible (by simp)⟩

/-- The scalars of the two-colour model satisfy the relations of the 2-category of Khovanov and
Lauda between supported words. -/
theorem charHom_extendedRel (ξ : Bool → k) (s : Bool → Bool → k) (t : k)
    (hs : s false true * s true false = t) (c : ℤ × ℤ → Bool → kˣ)
    (hc : ∀ lam i j, (c (lam + root j) i : k) = (if i = j then 1 else t) * c lam i)
    (b : ℤ × ℤ) (x y : List (Letter Bool))
    {ρ : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (LeftGen Bool (ℤ × ℤ)))}
    (hρ : ρ ∈ extendedRel k root coroot c b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ s (valLeft c)) b ρ =
      0 := by
  have hb := base_eq hx
  have ht := t_ne_zero hc
  have h1 := c_false_one_neg hc
  have h2 := c_false_neg_one hc
  have h3 := c_false_one_one hc
  have h4 := c_true_neg_one hc
  have h5 := c_true_one_neg hc
  have h6 := c_true_one_one hc
  rcases hρ with ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod,
      act, root, support, val, valLeft, h1, h2, h3, h4, h5, h6] at hx hy ⊢ <;>
    field_simp <;> ring
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod,
      act, root, support, val, valLeft, h1, h2, h3, h4, h5, h6] at hx hy ⊢ <;>
    field_simp <;> ring
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.lunit, Gen.lcounit,
      Gen.extra, leftDom, leftCod, act, root, support, val, valLeft, h1, h2, h3, h4, h5, h6]
      at hx hy ⊢ <;>
    field_simp <;> ring
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.cross, Gen.lunit,
      Gen.lcounit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft, h1, h2, h3, h4,
      h5, h6] at hx hy ⊢ <;>
    field_simp <;> ring
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> simp [coroot] at hm <;> omega
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> simp [coroot] at hm <;>
    first
    | omega
    | (obtain rfl : m = 0 := by omega
       simp [bubbleCW, gen, layerVal, Gen.dom, Gen.cod, Gen.counit, Gen.dot, Gen.lunit,
         Gen.extra, leftDom, leftCod, act, root, support, val, valLeft])
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> simp [coroot] at hm <;> omega
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> simp [coroot] at hm <;>
    first
    | omega
    | (obtain rfl : m = 0 := by omega
       simp [bubbleCCW, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.dot,
         Gen.lcounit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft])
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [sigma, sigma', gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.cross,
      Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft, h1,
      h2, h4, h5] at hij hx hy ⊢ <;>
    field_simp <;> linear_combination hs
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [sigma, sigma', gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.cross,
      Gen.lunit, Gen.lcounit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft, h1,
      h2, h4, h5] at hij hx hy ⊢ <;>
    field_simp <;> linear_combination hs
  · have hf : ∀ z : ℤ × ℤ, coroot false z = z.1 := fun _ => rfl
    have ht : ∀ z : ℤ × ℤ, coroot true z = z.2 := fun _ => rfl
    rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [hf, ht, cwBubble, bubbleCCW, invSeries, Finset.sum_range_succ, whisk_ι, gen, layerVal,
        Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.cross, Gen.lunit, Gen.lcounit,
        Gen.extra, leftDom, leftCod, act, root, support, val, valLeft, h2, h5]
      at hx hy ⊢ <;>
    field_simp <;> ring
  · have hf : ∀ z : ℤ × ℤ, coroot false z = z.1 := fun _ => rfl
    have ht : ∀ z : ℤ × ℤ, coroot true z = z.2 := fun _ => rfl
    rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [hf, ht, ccwBubble, bubbleCW, invSeries, Finset.sum_range_succ, whisk_ι, gen, layerVal,
        Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.cross, Gen.lunit, Gen.lcounit,
        Gen.extra, leftDom, leftCod, act, root, support, val, valLeft, h1, h3, h4, h6]
      at hx hy ⊢ <;>
    field_simp <;> ring
  · have hf : ∀ z : ℤ × ℤ, coroot false z = z.1 := fun _ => rfl
    have ht : ∀ z : ℤ × ℤ, coroot true z = z.2 := fun _ => rfl
    rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [hf, ht, ccwBubble, bubbleCW, invSeries, gen, layerVal,
        sigma, sigma', Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.cross, Gen.lunit,
        Gen.lcounit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft, h1, h3,
        h4, h6] at hx hy ⊢ <;>
    field_simp <;> ring
  · have hf : ∀ z : ℤ × ℤ, coroot false z = z.1 := fun _ => rfl
    have ht : ∀ z : ℤ × ℤ, coroot true z = z.2 := fun _ => rfl
    rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [hf, ht, cwBubble, bubbleCCW, invSeries, gen, layerVal,
        sigma, sigma', Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot, Gen.cross, Gen.lunit,
        Gen.lcounit, Gen.extra, leftDom, leftCod, act, root, support, val, valLeft, h2, h5]
      at hx hy ⊢ <;>
    field_simp <;> ring

/-- The scalars of the further generators of Rouquier's 2-category in the two-colour model:
the inverse `ψ_ij` of the sideways crossing `σ_ij` is the inverse of `s j i` for `i ≠ j` and zero
for `i = j`, and the entries `φ`, `χ` are one. -/
def valInv (s : Bool → Bool → k) : InvGen coroot → k :=
  Sum.elim (fun p => if p.1 = p.2.1 then 0 else (s p.2.1 p.1)⁻¹)
    (Sum.elim (fun _ => 1) (fun _ => 1))

/-- A sum over the indices below `1` has one term. -/
theorem sum_toNat_one {M : Type*} [AddCommMonoid M] (z : ℤ) (hz : z = 1)
    (f : Fin z.toNat → M) : ∑ n, f n = f ⟨0, by rw [hz]; exact Nat.one_pos⟩ := by
  subst hz
  exact Fin.sum_univ_one f

/-- The only index below `1` is zero. -/
theorem eq_zero_toNat_one (z : ℤ) (hz : z = 1) (n : Fin z.toNat) :
    n = ⟨0, by rw [hz]; exact Nat.one_pos⟩ := by
  subst hz
  exact Subsingleton.elim (α := Fin 1) _ _

/-- A sum over the indices below `⟨h_i, λ⟩ = 1` has one term. -/
theorem sum_coroot_one {M : Type*} [AddCommMonoid M] (i : Bool) (lam : ℤ × ℤ)
    (hd : coroot i lam = 1) (f : Fin (coroot i lam).toNat → M) :
    ∑ n, f n = f ⟨0, by rw [hd]; exact Nat.one_pos⟩ :=
  sum_toNat_one _ hd f

/-- A sum over the indices below `-⟨h_i, λ⟩ = 1` has one term. -/
theorem sum_neg_coroot_one {M : Type*} [AddCommMonoid M] (i : Bool) (lam : ℤ × ℤ)
    (hd : -coroot i lam = 1) (f : Fin (-coroot i lam).toNat → M) :
    ∑ n, f n = f ⟨0, by rw [hd]; exact Nat.one_pos⟩ :=
  sum_toNat_one _ hd f

/-- The only index below `⟨h_i, λ⟩ = 1` is zero. -/
theorem eq_zero_coroot_one (i : Bool) (lam : ℤ × ℤ) (hd : coroot i lam = 1)
    (n : Fin (coroot i lam).toNat) : n = ⟨0, by rw [hd]; exact Nat.one_pos⟩ :=
  eq_zero_toNat_one _ hd n

/-- The only index below `-⟨h_i, λ⟩ = 1` is zero. -/
theorem eq_zero_neg_coroot_one (i : Bool) (lam : ℤ × ℤ) (hd : -coroot i lam = 1)
    (n : Fin (-coroot i lam).toNat) : n = ⟨0, by rw [hd]; exact Nat.one_pos⟩ :=
  eq_zero_toNat_one _ hd n

/-- The scalars of the two-colour model satisfy the relations that invert the maps `σ` and `ρ`
between supported words. -/
theorem charHom_invRel (ξ : Bool → k) (s : Bool → Bool → k) (t : k) (ht : t ≠ 0)
    (hs : s false true * s true false = t) (b : ℤ × ℤ) (x y : List (Letter Bool))
    {ρ : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (InvGen coroot))}
    (hρ : ρ ∈ invRel k root coroot b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
      (val ξ s (valInv s)) b ρ = 0 := by
  have hb := base_eq hx
  have hs1 : s false true ≠ 0 := fun h => ht (by rw [← hs, h, zero_mul])
  have hs2 : s true false ≠ 0 := fun h => ht (by rw [← hs, h, mul_zero])
  rcases hρ with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [sigma, psi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.cross,
      Gen.extra, invDom, invCod, act, root, support, val, valInv, hs1, hs2] at hij hx hy ⊢
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [sigma, psi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.cross,
      Gen.extra, invDom, invCod, act, root, support, val, valInv, hs1, hs2] at hij hx hy ⊢
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    first
    | simp [act, root, support] at hx; done
    | (first
        | rw [sum_coroot_one false (1, -1) rfl]
        | rw [sum_coroot_one false (1, 1) rfl]
        | rw [sum_coroot_one true (-1, 1) rfl]
        | rw [sum_coroot_one true (1, 1) rfl]
       simp [sigma, psi, phi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot,
         Gen.cross, Gen.extra, invDom, invCod, act, root, support, val, valInv])
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    first
    | simp [act, root, support] at hx; done
    | (first
        | rw [sum_neg_coroot_one false (-1, -1) rfl]
        | rw [sum_neg_coroot_one false (-1, 1) rfl]
        | rw [sum_neg_coroot_one true (-1, -1) rfl]
        | rw [sum_neg_coroot_one true (1, -1) rfl]
       simp [sigma, psi, chi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.counit, Gen.dot,
         Gen.cross, Gen.extra, invDom, invCod, act, root, support, val, valInv])
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | simp [act, root, support] at hx
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | simp [act, root, support] at hy
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | exact absurd ((eq_zero_coroot_one _ _ rfl m).trans (eq_zero_coroot_one _ _ rfl n).symm) hmn
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | (rw [eq_zero_coroot_one _ _ rfl n]
       simp [phi, gen, layerVal, Gen.dom, Gen.cod, Gen.counit, Gen.dot,
         Gen.extra, invDom, invCod, act, root, support, val, valInv])
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | simp [act, root, support] at hx
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | simp [act, root, support] at hy
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | exact absurd ((eq_zero_neg_coroot_one _ _ rfl m).trans
        (eq_zero_neg_coroot_one _ _ rfl n).symm) hmn
  · rcases hb with rfl | rfl | rfl | rfl <;> cases i <;>
    first
    | exact (Nat.not_lt_zero _ n.2).elim
    | (rw [eq_zero_neg_coroot_one _ _ rfl n]
       simp [chi, gen, layerVal, Gen.dom, Gen.cod, Gen.unit, Gen.dot,
         Gen.extra, invDom, invCod, act, root, support, val, valInv])

/-- The scalars of the two-colour model satisfy all the relations of the 2-category of Khovanov
and Lauda between supported words. -/
theorem charHom_U (ξ : Bool → k) (s : Bool → Bool → k) (t : k)
    (hs : s false true * s true false = t) (c : ℤ × ℤ → Bool → kˣ)
    (hc : ∀ lam i j, (c (lam + root j) i : k) = (if i = j then 1 else t) * c lam i)
    (b : ℤ × ℤ) (x y : List (Letter Bool))
    (ρ : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (LeftGen Bool (ℤ × ℤ))))
    (hρ : ρ ∈ coreRel k root (Q t) b x y ∪ extendedRel k root coroot c b x y)
    (_ : ρ ∈ cells k (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom leftDom) (Gen.cod leftCod) support (val ξ s (valLeft c)) b ρ =
      0 :=
  hρ.elim (fun h => charHom_coreRel ξ s t hs _ _ _ b x y h hx hy)
    (fun h => charHom_extendedRel ξ s t hs c hc b x y h hx hy)

/-- The scalars of the two-colour model satisfy all the relations of Rouquier's 2-category
between supported words. -/
theorem charHom_A (ξ : Bool → k) (s : Bool → Bool → k) (t : k) (ht : t ≠ 0)
    (hs : s false true * s true false = t) (b : ℤ × ℤ) (x y : List (Letter Bool))
    (ρ : PreCell k (Letter Bool) (Gen Bool (ℤ × ℤ) (InvGen coroot)))
    (hρ : ρ ∈ coreRel k root (Q t) b x y ∪ invRel k root coroot b x y)
    (_ : ρ ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
      (Gen.cod (invCod coroot)) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
      (val ξ s (valInv s)) b ρ = 0 :=
  hρ.elim (fun h => charHom_coreRel ξ s t hs _ _ _ b x y h hx hy)
    (fun h => charHom_invRel ξ s t ht hs b x y h hx hy)

/-- For `i ≠ j` the word `E_i E_j` is supported at the weight `(-1, -1)`. -/
theorem supported_EE (i j : Bool) (hij : i ≠ j) :
    Supported (act root) support (-1, -1) [(1, i), (1, j)] := by
  revert hij
  cases i <;> cases j <;> simp [wordAct, act, root, support]

section Character

open CategoryTheory

variable (ξ : Bool → k) (s : Bool → Bool → k) (t : k) (ht : t ≠ 0)
  (hs : s false true * s true false = t) (c : ℤ × ℤ → Bool → kˣ)
  (hc : ∀ lam i j, (c (lam + root j) i : k) = (if i = j then 1 else t) * c lam i)
  [Fact (IsBubbleCompatible root coroot (Q t) c)]

/-- The linear forms on the 2-morphisms of the 2-category of Khovanov and Lauda of `sl₂ × sl₂`
given by the tensor product of the two-dimensional representations. -/
noncomputable def characterU {a b : U k root coroot (Q t) c} (f g : a ⟶ b) :
    (f ⟶ g) →ₗ[k] k :=
  character (charHom_U ξ s t hs c hc) f g

/-- The forms `characterU` are multiplicative for vertical composition. -/
theorem characterU_comp {a b : U k root coroot (Q t) c} {f g h : a ⟶ b} (η : f ⟶ g)
    (θ : g ⟶ h) :
    characterU ξ s t hs c hc f h (η ≫ θ) =
      characterU ξ s t hs c hc f g η * characterU ξ s t hs c hc g h θ :=
  character_comp (charHom_U ξ s t hs c hc) η θ

/-- The form `characterU` sends the crossing `τ_ij` at `(-1, -1)` to `s i j`, for `i ≠ j`. -/
theorem characterU_cross (i j : Bool) (hij : i ≠ j) :
    characterU ξ s t hs c hc _ _ (U.cross k root coroot (Q t) c i j (-1, -1)) = s i j := by
  rw [U.cross_eq_cell]
  refine (character_cell (charHom_U ξ s t hs c hc) ?_ ?_ _).trans ?_
  · exact supported_EE i j hij
  · erw [PresentedBicategory.comp_val, PresentedBicategory.eqToHom_val]
    exact supported_EE j i hij.symm
  · revert hij; cases i <;> cases j <;>
    simp [U.obj, gen, layerVal, Gen.dom, Gen.cod, Gen.cross, act, root, support, val]

/-- The linear forms on the 2-morphisms of Rouquier's 2-category of `sl₂ × sl₂` given by the
tensor product of the two-dimensional representations. -/
noncomputable def characterA {a b : A k root coroot (Q t)} (f g : a ⟶ b) :
    (f ⟶ g) →ₗ[k] k :=
  character (charHom_A ξ s t ht hs) f g

/-- The forms `characterA` are multiplicative for vertical composition. -/
theorem characterA_comp {a b : A k root coroot (Q t)} {f g h : a ⟶ b} (η : f ⟶ g)
    (θ : g ⟶ h) :
    characterA ξ s t ht hs f h (η ≫ θ) =
      characterA ξ s t ht hs f g η * characterA ξ s t ht hs g h θ :=
  character_comp (charHom_A ξ s t ht hs) η θ

/-- The form `characterA` sends the crossing `τ_ij` at `(-1, -1)` to `s i j`, for `i ≠ j`. -/
theorem characterA_cross (i j : Bool) (hij : i ≠ j) :
    characterA ξ s t ht hs _ _ (A.cross k root coroot (Q t) i j (-1, -1)) = s i j := by
  rw [A.cross_eq_cell]
  refine (character_cell (charHom_A ξ s t ht hs) ?_ ?_ _).trans ?_
  · exact supported_EE i j hij
  · erw [PresentedBicategory.comp_val, PresentedBicategory.eqToHom_val]
    exact supported_EE j i hij.symm
  · revert hij; cases i <;> cases j <;>
    simp [A.obj, gen, layerVal, Gen.dom, Gen.cod, Gen.cross, act, root, support, val]

end Character

end KacMoody.TwoColour
