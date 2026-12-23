/-
The relations between the weighted label changes and the parts of a differential of Lee type.
-/
import Canon.Lemmas.Khovanov.CircleWeight

/-!
# Relations on a weighted cube of resolutions

Setting of `Canon.Lemmas.Khovanov.CircleWeight`, with the incidence matrix `L` of structure
constants of Lee type, whose square is zero.  By the degree and the annular degree `L` has four
parts: `(0, 0)`, the differential of the annular complex; `(0, -2)`, the rest of Khovanov's
differential; `(4, 0)` and `(4, 2)`, the two parts of Lee's deformation.  The parts of degree
`(0, -2)` and `(4, 2)` act as the odd generators `v₋₂` and `v₂`, and reading the identities
`L * L = 0` and `(f + e) * L = L * (f + e)` degree by degree gives the relations of the exterior
current algebra of `sl₂` on the chains of the annular complex, as in the work of Grigsby, Licata
and Wehrli.  Matrices act on rows, so the composite of `M` followed by `N` is `M * N`.

## Main results

* `KhovanovB.CircleWeight.IsLeeCube`: the hypotheses.
* `KhovanovB.CircleWeight.IsLeeCube.lower_comm_part`,
  `KhovanovB.CircleWeight.IsLeeCube.raise_comm_part`: `f` and `e` commute with the annular
  differential; `lower_comm_down`, `raise_comm_up`: with `v₋₂`, respectively `v₂`.
* `KhovanovB.CircleWeight.IsLeeCube.raise_down_add_lower_up`: `[e, v₋₂] = -[f, v₂]`.
* `KhovanovB.CircleWeight.IsLeeCube.part_sq`, `down_sq`, `up_sq`, `part_down`, `part_up`: the
  annular differential and the odd operators square to zero and anticommute.
* `KhovanovB.CircleWeight.IsLeeCube.down_up`: `[v₋₂, v₂]` is null-homotopic.
-/

namespace KhovanovB

namespace CircleWeight

open CubeCommutes CubeDegree HomogeneousPart Finset

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- A weighted cube of resolutions with a differential `L` of Lee type: every edge is a merge or
a split, every circle has weight `0`, `1` or `-1`, and `L` squares to zero. -/
structure IsLeeCube (circ : ∀ s, X → Circ s) (w : X → ℤ) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → ℤ)
    (L : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℤ) :
    Prop where
  /-- every circle passes through a point -/
  surj : ∀ s, Function.Surjective (circ s)
  /-- every edge is a merge or a split -/
  mergeOrSplit : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false →
    s' = Function.update s c true → MergeOrSplit (circ s) (circ s') (p c) (q c)
  /-- the weights of circles are bounded by one -/
  weight : ∀ s C, |circleWeight (circ s) w C| ≤ 1
  /-- the product adds labels modulo two -/
  m_support : ∀ a b c, m a b c ≠ 0 → c = xor a b
  /-- the coproduct adds labels modulo two, up to a shift by one -/
  Δ_support : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true
  /-- changing the first factor and the product -/
  m_left : ∀ a b c, m (!a) b (!c) = m a b c
  /-- changing the second factor and the product -/
  m_right : ∀ a b c, m a (!b) (!c) = m a b c
  /-- changing the first factor of the coproduct and the argument -/
  Δ_left : ∀ a b c, Δ (!a) (!b) c = Δ a b c
  /-- changing the second factor of the coproduct and the argument -/
  Δ_right : ∀ a b c, Δ (!a) b (!c) = Δ a b c
  /-- `L` is the incidence matrix -/
  incidence : ∀ x y, L x y = cubeIncidence circ p q m Δ x y
  /-- `L` squares to zero -/
  sq : L * L = 0

namespace IsLeeCube

variable {circ : ∀ s, X → Circ s} {w : X → ℤ} {p q : Fin n → X}
  {m Δ : Bool → Bool → Bool → ℤ}
  {L : Matrix (Σ s : Fin n → Bool, Circ s → Bool) (Σ s : Fin n → Bool, Circ s → Bool) ℤ}

/-- The degrees of the entries of `L`. -/
theorem degree_mem (h : IsLeeCube circ w p q m Δ L) (x y : Σ s : Fin n → Bool, Circ s → Bool)
    (hne : L x y ≠ 0) :
    biDeg circ w y - biDeg circ w x ∈
      ({(0, 0), (0, -2), (4, 0), (4, 2)} : Finset (ℤ × ℤ)) :=
  biDeg_of_cubeIncidence_ne_zero p q h.surj h.mergeOrSplit h.weight h.m_support h.Δ_support
    (by rwa [← h.incidence])

/-- `L` has no part outside its four degrees. -/
theorem part_eq_zero (h : IsLeeCube circ w p q m Δ L) {t : ℤ × ℤ}
    (ht : t ∉ ({(0, 0), (0, -2), (4, 0), (4, 2)} : Finset (ℤ × ℤ))) :
    part (biDeg circ w) t L = 0 :=
  part_eq_zero_of_support fun x y hxy heq => ht (by
    have := h.degree_mem x y hxy
    rwa [heq, add_sub_cancel_left] at this)

/-- `L` is the sum of its four parts. -/
theorem eq_parts (h : IsLeeCube circ w p q m Δ L) :
    L = part (biDeg circ w) (0, 0) L + part (biDeg circ w) (0, -2) L +
      part (biDeg circ w) (4, 0) L + part (biDeg circ w) (4, 2) L := by
  conv_lhs => rw [eq_sum_part (deg := biDeg circ w) _ h.degree_mem]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- The commutation of `f + e` with `L`, in one degree. -/
theorem comm_part (h : IsLeeCube circ w p q m Δ L) (s : ℤ × ℤ) :
    weightLower circ w * part (biDeg circ w) (s + (2, 2)) L +
        weightRaise circ w * part (biDeg circ w) (s - (2, 2)) L =
      part (biDeg circ w) (s + (2, 2)) L * weightLower circ w +
        part (biDeg circ w) (s - (2, 2)) L * weightRaise circ w := by
  have e := congrArg (part (biDeg circ w) s)
    (weightLower_add_weightRaise_comm (w := w) p q h.mergeOrSplit h.m_left h.m_right h.Δ_left
      h.Δ_right L h.incidence)
  have hl := homogeneous_weightLower (circ := circ) (w := w) h.weight
  have hr := homogeneous_weightRaise (circ := circ) (w := w) h.weight
  have e1 := mul_part_of_homogeneous hl (s + (2, 2)) L
  have e2 := mul_part_of_homogeneous hr (s - (2, 2)) L
  have e3 := part_mul_of_homogeneous hl (s + (2, 2)) L
  have e4 := part_mul_of_homogeneous hr (s - (2, 2)) L
  have n1 : ((-2, -2) : ℤ × ℤ) + (s + (2, 2)) = s := by
    ext <;> simp
  have n2 : ((2, 2) : ℤ × ℤ) + (s - (2, 2)) = s := add_sub_cancel _ _
  have n3 : s + (2, 2) + ((-2, -2) : ℤ × ℤ) = s := by
    rw [add_comm, n1]
  have n4 : s - (2, 2) + ((2, 2) : ℤ × ℤ) = s := sub_add_cancel _ _
  rw [Matrix.add_mul, Matrix.mul_add, part_add, part_add] at e
  rw [n1] at e1
  rw [n2] at e2
  rw [n3] at e3
  rw [n4] at e4
  rwa [e1, e2, e3, e4] at e

/-- `f` commutes with the annular differential. -/
theorem lower_comm_part (h : IsLeeCube circ w p q m Δ L) :
    weightLower circ w * part (biDeg circ w) (0, 0) L =
      part (biDeg circ w) (0, 0) L * weightLower circ w := by
  have e := h.comm_part (-2, -2)
  rw [h.part_eq_zero (t := (-2, -2) - (2, 2)) (by decide)] at e
  simpa using e

/-- `f` commutes with `v₋₂`, the part of Khovanov's differential that lowers the annular
degree. -/
theorem lower_comm_down (h : IsLeeCube circ w p q m Δ L) :
    weightLower circ w * part (biDeg circ w) (0, -2) L =
      part (biDeg circ w) (0, -2) L * weightLower circ w := by
  have e := h.comm_part (-2, -4)
  rw [h.part_eq_zero (t := (-2, -4) - (2, 2)) (by decide)] at e
  simpa using e

/-- `e` commutes with the annular differential. -/
theorem raise_comm_part (h : IsLeeCube circ w p q m Δ L) :
    weightRaise circ w * part (biDeg circ w) (0, 0) L =
      part (biDeg circ w) (0, 0) L * weightRaise circ w := by
  have e := h.comm_part (2, 2)
  rw [h.part_eq_zero (t := (2, 2) + (2, 2)) (by decide)] at e
  simpa [← Prod.zero_eq_mk] using e

/-- `e` commutes with `v₂`, the part of Lee's deformation that raises the annular degree. -/
theorem raise_comm_up (h : IsLeeCube circ w p q m Δ L) :
    weightRaise circ w * part (biDeg circ w) (4, 2) L =
      part (biDeg circ w) (4, 2) L * weightRaise circ w := by
  have e := h.comm_part (6, 4)
  rw [h.part_eq_zero (t := (6, 4) + (2, 2)) (by decide)] at e
  simpa using e

/-- **The relation `[e, v₋₂] = -[f, v₂]`.** -/
theorem raise_down_add_lower_up (h : IsLeeCube circ w p q m Δ L) :
    (weightRaise circ w * part (biDeg circ w) (0, -2) L -
        part (biDeg circ w) (0, -2) L * weightRaise circ w) +
      (weightLower circ w * part (biDeg circ w) (4, 2) L -
        part (biDeg circ w) (4, 2) L * weightLower circ w) = 0 := by
  have e := h.comm_part (2, 0)
  norm_num at e
  rw [sub_add_sub_comm, add_comm, sub_eq_zero, e, add_comm]

/-- The square of `L` in one degree. -/
theorem sq_part (h : IsLeeCube circ w p q m Δ L) (s : ℤ × ℤ) :
    part (biDeg circ w) (0, 0) L * part (biDeg circ w) s L +
      part (biDeg circ w) (0, -2) L * part (biDeg circ w) (s - (0, -2)) L +
      part (biDeg circ w) (4, 0) L * part (biDeg circ w) (s - (4, 0)) L +
      part (biDeg circ w) (4, 2) L * part (biDeg circ w) (s - (4, 2)) L = 0 := by
  have key : ∀ t : ℤ × ℤ, part (biDeg circ w) t L * part (biDeg circ w) (s - t) L =
      part (biDeg circ w) s (part (biDeg circ w) t L * L) := fun t => by
    rw [← mul_part_of_homogeneous (homogeneous_part _ _ L) (s - t) L, add_sub_cancel]
  have e0 : part (biDeg circ w) (0, 0) L * part (biDeg circ w) s L =
      part (biDeg circ w) s (part (biDeg circ w) (0, 0) L * L) := by
    rw [← key (0, 0)]
    congr 2
    exact (sub_zero s).symm
  rw [e0, key, key, key, ← part_add, ← part_add, ← part_add, ← Matrix.add_mul, ← Matrix.add_mul,
    ← Matrix.add_mul, ← h.eq_parts, h.sq, part_zero]

/-- The annular differential squares to zero. -/
theorem part_sq (h : IsLeeCube circ w p q m Δ L) :
    part (biDeg circ w) (0, 0) L * part (biDeg circ w) (0, 0) L = 0 := by
  have e := h.sq_part (0, 0)
  rw [h.part_eq_zero (t := (0, 0) - (0, -2)) (by decide),
    h.part_eq_zero (t := (0, 0) - (4, 0)) (by decide),
    h.part_eq_zero (t := (0, 0) - (4, 2)) (by decide)] at e
  simpa using e

/-- `v₋₂` anticommutes with the annular differential. -/
theorem part_down (h : IsLeeCube circ w p q m Δ L) :
    part (biDeg circ w) (0, 0) L * part (biDeg circ w) (0, -2) L +
      part (biDeg circ w) (0, -2) L * part (biDeg circ w) (0, 0) L = 0 := by
  have e := h.sq_part (0, -2)
  rw [h.part_eq_zero (t := (0, -2) - (4, 0)) (by decide),
    h.part_eq_zero (t := (0, -2) - (4, 2)) (by decide)] at e
  simpa [← Prod.zero_eq_mk] using e

/-- `v₋₂` squares to zero. -/
theorem down_sq (h : IsLeeCube circ w p q m Δ L) :
    part (biDeg circ w) (0, -2) L * part (biDeg circ w) (0, -2) L = 0 := by
  have e := h.sq_part (0, -4)
  rw [h.part_eq_zero (t := (0, -4)) (by decide),
    h.part_eq_zero (t := (0, -4) - (4, 0)) (by decide),
    h.part_eq_zero (t := (0, -4) - (4, 2)) (by decide)] at e
  simpa using e

/-- `v₂` anticommutes with the annular differential. -/
theorem part_up (h : IsLeeCube circ w p q m Δ L) :
    part (biDeg circ w) (0, 0) L * part (biDeg circ w) (4, 2) L +
      part (biDeg circ w) (4, 2) L * part (biDeg circ w) (0, 0) L = 0 := by
  have e := h.sq_part (4, 2)
  rw [h.part_eq_zero (t := (4, 2) - (0, -2)) (by decide),
    h.part_eq_zero (t := (4, 2) - (4, 0)) (by decide)] at e
  simpa [← Prod.zero_eq_mk] using e

/-- `v₂` squares to zero. -/
theorem up_sq (h : IsLeeCube circ w p q m Δ L) :
    part (biDeg circ w) (4, 2) L * part (biDeg circ w) (4, 2) L = 0 := by
  have e := h.sq_part (8, 4)
  rw [h.part_eq_zero (t := (8, 4)) (by decide),
    h.part_eq_zero (t := (8, 4) - (0, -2)) (by decide),
    h.part_eq_zero (t := (8, 4) - (4, 0)) (by decide)] at e
  simpa using e

/-- **`[v₋₂, v₂]` is null-homotopic**, by the part of Lee's deformation that keeps the annular
degree. -/
theorem down_up (h : IsLeeCube circ w p q m Δ L) :
    part (biDeg circ w) (0, -2) L * part (biDeg circ w) (4, 2) L +
        part (biDeg circ w) (4, 2) L * part (biDeg circ w) (0, -2) L =
      -(part (biDeg circ w) (0, 0) L * part (biDeg circ w) (4, 0) L +
        part (biDeg circ w) (4, 0) L * part (biDeg circ w) (0, 0) L) := by
  have e := h.sq_part (4, 0)
  norm_num at e
  rw [← eq_neg_iff_add_eq_zero] at e
  rw [eq_neg_iff_add_eq_zero]
  rw [eq_neg_iff_add_eq_zero] at e
  refine Eq.trans ?_ e
  abel

end IsLeeCube

end CircleWeight

end KhovanovB
