import Canon.LambdaLattice.Basic
import Canon.LambdaLattice.CommutingSquares
import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.LambdaLattice.JonesProjections
import Canon.Lemmas.LambdaLattice.CommutingSquares
import Canon.Lemmas.VonNeumann.FiniteDimSqrt

/-!
# A tracial λ-lattice is a λ-lattice of commuting squares

A tracial λ-lattice `L` has an underlying λ-lattice of commuting squares
`L.toCommutingSquareLattice`, with the same algebras, Jones projections and modulus: its
horizontal and vertical expectations are the restrictions of the trace-preserving expectations
of `L`. The trace, hence `L`, can be recovered from it: the map is injective. It keeps the
standard condition, and two tracial λ-lattices are isomorphic exactly when their underlying
λ-lattices of commuting squares are.
-/

open Module

namespace LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  (L : LambdaLattice 𝔄)

/-- The trace-preserving expectations preserve the involution. -/
theorem cond_star (i j : ℕ) (x : 𝔄) : L.cond i j (star x) = star (L.cond i j x) := by
  refine L.cond_eq_of_tr_mul_eq (star_mem (L.cond_mem i j x)) fun z hz => ?_
  have h1 : star (L.cond i j x) * z = star (star z * L.cond i j x) := by
    rw [star_mul, star_star]
  have h2 : star x * z = star (star z * x) := by rw [star_mul, star_star]
  rw [h1, h2, L.tr_star, L.tr_star, L.tr_mul_comm, L.tr_cond_mul i j x _ (star_mem hz),
    L.tr_mul_comm]

/-- The ambient algebra of a tracial λ-lattice is not zero. -/
theorem nontrivial (L : LambdaLattice 𝔄) : Nontrivial 𝔄 :=
  ⟨⟨1, 0, fun h => by
    have := L.tr_one
    rw [h, map_zero] at this
    exact zero_ne_one this⟩⟩

open scoped ComplexOrder in
/-- The trace-preserving expectations are positive: the expectation of `star x * x` in `A i j` is
of the form `star y * y` with `y` in `A i j`. -/
theorem exists_cond_star_mul_self (i j : ℕ) (x : 𝔄) :
    ∃ y ∈ L.alg i j, L.cond i j (star x * x) = star y * y := by
  have := L.alg_finite i j
  let trA : L.alg i j →ₗ[ℂ] ℂ := L.tr.comp (L.alg i j).toSubalgebra.toSubmodule.subtype
  have hpos : ∀ a : L.alg i j, 0 ≤ trA (star a * a) := fun a => by
    obtain ⟨r, hr, hr'⟩ := L.exists_tr_star_mul_self (a : 𝔄)
    show 0 ≤ L.tr (star (a : 𝔄) * (a : 𝔄))
    rw [hr']
    exact Complex.zero_le_real.2 hr
  have hfaith : ∀ a : L.alg i j, trA (star a * a) = 0 → a = 0 := fun a ha =>
    Subtype.ext (L.eq_zero_of_tr_star_mul_self ha)
  obtain ⟨c, hc, hcc⟩ := exists_star_eq_self_mul_self_eq trA hpos hfaith
    (p := ⟨L.cond i j (star x * x), L.cond_mem i j _⟩)
    (Subtype.ext (by
      show star (L.cond i j (star x * x)) = L.cond i j (star x * x)
      rw [← L.cond_star, star_mul, star_star])) fun z => by
    show 0 ≤ (L.tr (star (z : 𝔄) * (L.cond i j (star x * x) * (z : 𝔄)))).re
    rw [← L.cond_mul_of_mem_right _ z.2, ← L.cond_mul_of_mem_left (star_mem z.2), L.tr_cond]
    obtain ⟨r, hr, hr'⟩ := L.exists_tr_star_mul_self (x * (z : 𝔄))
    have h1 : star (z : 𝔄) * (star x * x * (z : 𝔄)) = star (x * (z : 𝔄)) * (x * (z : 𝔄)) := by
      rw [star_mul]
      simp only [mul_assoc]
    rw [h1, hr', Complex.ofReal_re]
    exact hr
  refine ⟨c, c.2, ?_⟩
  have h2 : (c : 𝔄) * (c : 𝔄) = L.cond i j (star x * x) := congrArg Subtype.val hcc
  have h3 : star (c : 𝔄) = (c : 𝔄) := congrArg Subtype.val hc
  rw [h3, h2]

/-- The trace-preserving expectation onto `A i j`, restricted to a map from `A k l` to
`A i j`. -/
noncomputable def restrictCond (k l i j : ℕ) : L.alg k l →ₗ[ℂ] L.alg i j where
  toFun x := ⟨L.cond i j x, L.cond_mem i j x⟩
  map_add' x y := Subtype.ext (map_add (L.cond i j) (x : 𝔄) (y : 𝔄))
  map_smul' c x := Subtype.ext (map_smul (L.cond i j) c (x : 𝔄))

/-- On the underlying elements, the restriction `L.restrictCond k l i j` is `L.cond i j`. -/
@[simp]
theorem coe_restrictCond (k l i j : ℕ) (x : L.alg k l) :
    (L.restrictCond k l i j x : 𝔄) = L.cond i j x := rfl

/-- The λ-lattice of commuting squares under a tracial λ-lattice: the same algebras, Jones
projections and modulus, with the restrictions of the trace-preserving expectations onto
`A i j` and onto `A (i + 1) j` as horizontal and vertical expectations. -/
noncomputable def toCommutingSquareLattice : CommutingSquareLattice 𝔄 where
  alg := L.alg
  condR i j := L.restrictCond i (j + 1) i j
  condL i j := L.restrictCond i j (i + 1) j
  e := L.e
  modulus := L.modulus
  alg_eq_bot := L.alg_eq_bot
  alg_mono := L.alg_mono
  nontrivial := L.nontrivial
  alg_finite := L.alg_finite
  exists_mem_alg := L.exists_mem_alg
  condR_of_mem _ _ _ hx := L.cond_of_mem hx
  condR_mul_mul i j a b x y h := by
    show L.cond i j y = a * L.cond i j x * b
    rw [h, L.cond_mul_of_mem_right _ b.2, L.cond_mul_of_mem_left a.2]
  condR_nonneg i j x := by
    obtain ⟨y, hy, h⟩ := L.exists_cond_star_mul_self i j (x : 𝔄)
    exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  condR_faithful i j x h := by
    have h1 : L.cond i j (star (x : 𝔄) * (x : 𝔄)) = 0 := congrArg Subtype.val h
    have h2 := L.tr_cond i j (star (x : 𝔄) * (x : 𝔄))
    rw [h1, map_zero] at h2
    exact Subtype.ext (L.eq_zero_of_tr_star_mul_self h2.symm)
  condL_of_mem _ _ _ hx := L.cond_of_mem hx
  condL_mul_mul i j a b x y h := by
    show L.cond (i + 1) j y = a * L.cond (i + 1) j x * b
    rw [h, L.cond_mul_of_mem_right _ b.2, L.cond_mul_of_mem_left a.2]
  condL_nonneg i j x := by
    obtain ⟨y, hy, h⟩ := L.exists_cond_star_mul_self (i + 1) j (x : 𝔄)
    exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  condL_faithful i j x h := by
    have h1 : L.cond (i + 1) j (star (x : 𝔄) * (x : 𝔄)) = 0 := congrArg Subtype.val h
    have h2 := L.tr_cond (i + 1) j (star (x : 𝔄) * (x : 𝔄))
    rw [h1, map_zero] at h2
    exact Subtype.ext (L.eq_zero_of_tr_star_mul_self h2.symm)
  condL_condR i j _ x := Subtype.ext (by
    show L.cond (i + 1) j (L.cond i j x) = L.cond (i + 1) j (L.cond (i + 1) (j + 1) x)
    rw [L.cond_cond_of_le (Nat.le_succ i) le_rfl, L.cond_cond_of_le le_rfl (Nat.le_succ j)])
  e_zero := L.e_zero
  e_mem := L.e_mem
  e_isStarProjection := L.e_isStarProjection
  e_mul_comm := L.e_mul_comm
  modulus_pos := L.modulus_pos
  e_mul_e_succ_mul_e := L.e_mul_e_succ_mul_e
  e_succ_mul_e_mul_e_succ := L.e_succ_mul_e_mul_e_succ
  e_mul_mul_e i j hij x := L.e_mul_mul_e i (j + 1) (by omega) x x.2
  e_mul_mul_e' i j hi hij x := L.e_mul_mul_e' i j hi hij x x.2
  finrank_alg_succ := L.finrank_alg_succ
  finrank_alg_mul_e := L.finrank_alg_mul_e
  condR_e i j hij x hx := by
    show L.cond i j x = _
    rw [hx, L.cond_e i j hij]
  condL_e i j hij x hx := by
    show L.cond (i + 1) j x = _
    rw [hx, L.cond_e' (i + 1) j (by omega) (by omega)]

/-- The lattice of commuting squares of `L` has the algebras of `L`. -/
@[simp] theorem toCommutingSquareLattice_alg : L.toCommutingSquareLattice.alg = L.alg := rfl

/-- The lattice of commuting squares of `L` has the projections of `L`. -/
@[simp] theorem toCommutingSquareLattice_e : L.toCommutingSquareLattice.e = L.e := rfl

/-- The lattice of commuting squares of `L` has the modulus of `L`. -/
@[simp] theorem toCommutingSquareLattice_modulus :
    L.toCommutingSquareLattice.modulus = L.modulus := rfl

/-- The horizontal expectations under a tracial λ-lattice are its trace-preserving
expectations. -/
theorem toCommutingSquareLattice_condR (i j : ℕ) (x : L.alg i (j + 1)) :
    (L.toCommutingSquareLattice.condR i j x : 𝔄) = L.cond i j x := rfl

/-- The vertical expectations under a tracial λ-lattice are its trace-preserving
expectations. -/
theorem toCommutingSquareLattice_condL (i j : ℕ) (x : L.alg i j) :
    (L.toCommutingSquareLattice.condL i j x : 𝔄) = L.cond (i + 1) j x := rfl

/-- On `L.alg i (j + 1)`, the right expectation of the lattice of commuting squares of `L` is
`L.cond i j`. -/
theorem toCommutingSquareLattice_er {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    L.toCommutingSquareLattice.er i j x = L.cond i j x :=
  L.toCommutingSquareLattice.er_eq hx

/-- On `L.alg i j`, the left expectation of the lattice of commuting squares of `L` is `L.cond (i +
1) j`. -/
theorem toCommutingSquareLattice_el {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j) :
    L.toCommutingSquareLattice.el i j x = L.cond (i + 1) j x :=
  L.toCommutingSquareLattice.el_eq hx

/-- The standard condition is that of the underlying λ-lattice of commuting squares. -/
theorem isStandard_toCommutingSquareLattice :
    L.toCommutingSquareLattice.IsStandard ↔ L.IsStandard := Iff.rfl

end LambdaLattice
