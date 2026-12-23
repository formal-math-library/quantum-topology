/-
Singular cochains of the realisation of a truncated semi-simplicial space, and of its levels.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Levels
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.Space

/-!
# Cochains of a truncated semi-simplicial space

The singular cochains of the levels of a truncated semi-simplicial space form a double complex.
The slant products with the simplices are a map of complexes from the singular cochains of the
realisation to the total complex.

## Main definitions

* `FurtherNotions.WeightFiltration.TruncatedSpace.cochains`: the cochains of the levels.
* `FurtherNotions.WeightFiltration.TruncatedSpace.comparison`: the map from the cochains of the
  realisation.

## Main results

* `FurtherNotions.WeightFiltration.TruncatedSpace.comparison_coboundary`: it is a map of complexes.
-/

open AlgebraicTopology

universe u v w

namespace FurtherNotions.WeightFiltration.TruncatedSpace

noncomputable section

variable {m r : ℕ} (D : TruncatedSpace.{u} m) (k : Type w) [CommRing k] (A : Type v)
  [AddCommGroup A] [Module k A]

/-- The **singular cochains of the levels**. -/
@[reducible] def cochains : CochainLevels.{w, max u v} k m where
  X p q := singularCochain (D.obj p) A q
  d p q := singularCoboundary k (D.obj p) A q
  face p hp i q := singularCochainMap k A q (D.face p hp i)
  d_d p q x := singularCoboundary_sq_apply k (D.obj p) A q x
  face_d p hp i q x := singularCochainMap_singularCoboundary k A q (D.face p hp i) x
  face_face p hp i j hij q x := by
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp, ← LinearMap.comp_apply,
      ← singularCochainMap_comp]
    congr 2
    exact ContinuousMap.ext fun y => D.face_face p hp i j hij y

variable {k A}

/-- The signs in `k` and in the integers. -/
theorem neg_one_pow_zsmul {M : Type*} [AddCommGroup M] [Module k M] (j : ℕ) (x : M) :
    (-1 : ℤ) ^ j • x = (-1 : k) ^ j • x := by
  rcases Nat.even_or_odd j with h | h <;> simp [h.neg_one_pow]

variable (k) in
/-- The **comparison map**: the slant products of a cochain of the realisation with the
simplices. -/
def comparison (n : ℕ) :
    singularCochain D.Realisation A n →ₗ[k] (D.cochains k A).doubleComplex.Total where
  toFun φ p q h := if p + q = n then slant k n p q (D.cell p h.down) φ else 0
  map_add' φ ψ := by
    funext p q h
    change (if p + q = n then _ else 0) =
      (if p + q = n then slant k n p q (D.cell p h.down) φ else 0) +
        if p + q = n then slant k n p q (D.cell p h.down) ψ else 0
    split_ifs <;> simp
  map_smul' c φ := by
    funext p q h
    change (if p + q = n then _ else 0) =
      c • if p + q = n then slant k n p q (D.cell p h.down) φ else 0
    split_ifs <;> simp

variable {D}

/-- The columns of the comparison map are slant products with simplices. -/
theorem comparison_apply {n p q : ℕ} (hpq : p + q = n) (φ : singularCochain D.Realisation A n)
    (h : PLift (p < m)) : D.comparison k n φ p q h = slant k n p q (D.cell p h.down) φ :=
  if_pos hpq

/-- The comparison map takes a cochain of degree `n` to a family of degree `n`. -/
theorem comparison_apply_of_ne {n p q : ℕ} (hpq : p + q ≠ n)
    (φ : singularCochain D.Realisation A n) : D.comparison k n φ p q = 0 :=
  funext fun _ => if_neg hpq

/-- The alternating sum of the faces of a slant product. -/
theorem faceSum_slant {n p q : ℕ} (hp : p + 1 < m) (φ : singularCochain D.Realisation A n) :
    (D.cochains k A).faceSum p hp q (slant k n p q (D.cell p (Nat.lt_of_succ_lt hp)) φ) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val • slant k n p q (faceMap (D.cell (p + 1) hp) j) φ := by
  rw [CochainLevels.faceSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_one_pow_zsmul (k := k), D.faceMap_cell, slant_comp]

/-- **The comparison map is a map of complexes.** -/
theorem comparison_coboundary (n : ℕ) (φ : singularCochain D.Realisation A n) :
    D.comparison k (n + 1) (singularCoboundary k _ A n φ) =
      (D.cochains k A).doubleComplex.totalD (D.comparison k n φ) := by
  funext p q h
  obtain ⟨h⟩ := h
  rcases p with _ | p <;> rcases q with _ | q
  · rw [comparison_apply_of_ne (by omega), DoubleComplex.totalD_zero_zero]
  · rw [DoubleComplex.totalD_zero_succ]
    by_cases hq : 0 + q = n
    · obtain rfl : q = n := by omega
      rw [comparison_apply (zero_add _), slant_coboundary_zero_left,
        ← comparison_apply (zero_add q) φ ⟨h⟩]
      rfl
    · rw [comparison_apply_of_ne (by omega), comparison_apply_of_ne hq, map_zero]
  · rw [DoubleComplex.totalD_succ_zero]
    by_cases hp : p + 0 = n
    · obtain rfl : p = n := by omega
      rw [comparison_apply (by omega), slant_coboundary_zero_right, ← faceSum_slant h,
        ← comparison_apply (add_zero p) φ ⟨Nat.lt_of_succ_lt h⟩]
      rfl
    · rw [comparison_apply_of_ne (by omega), comparison_apply_of_ne hp, map_zero]
  · rw [DoubleComplex.totalD_succ_succ]
    by_cases hpq : p + q + 1 = n
    · rw [comparison_apply (by omega), slant_coboundary k hpq, ← faceSum_slant h,
        ← comparison_apply (by omega) φ ⟨Nat.lt_of_succ_lt h⟩,
        ← comparison_apply (by omega) φ ⟨h⟩, neg_one_pow_zsmul (k := k)]
      exact add_comm _ _
    · rw [comparison_apply_of_ne (by omega), comparison_apply_of_ne (by omega),
        comparison_apply_of_ne (by omega), map_zero, map_zero, smul_zero, add_zero]

variable (k A) in
/-- The pull-back of the cochains of the levels along a map. -/
def Hom.cochains {h : r ≤ m} {D : TruncatedSpace.{u} r} {E : TruncatedSpace.{u} m} (f : Hom h D E) :
    CochainLevels.Hom h (E.cochains k A) (D.cochains k A) where
  f p hp q := singularCochainMap k A q (f.toFun p hp)
  f_d p hp q x := singularCochainMap_singularCoboundary k A q (f.toFun p hp) x
  f_face p hp i q x := by
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp, ← LinearMap.comp_apply,
      ← singularCochainMap_comp]
    congr 2
    exact ContinuousMap.ext fun y => f.face_toFun p hp i y

/-- **The comparison map is natural.** -/
theorem comparison_map {h : r ≤ m} {D : TruncatedSpace.{u} r} {E : TruncatedSpace.{u} m}
    (f : Hom h D E) (n : ℕ) (φ : singularCochain E.Realisation A n) :
    D.comparison k n (singularCochainMap k A n f.realisation φ) =
      (f.cochains k A).doubleHom.total (E.comparison k n φ) := by
  funext p q i
  by_cases hpq : p + q = n
  · rw [comparison_apply hpq, slant_singularCochainMap, f.realisation_comp_cell, slant_comp,
      ← comparison_apply hpq φ ⟨i.down.trans_le h⟩]
    rfl
  · rw [comparison_apply_of_ne hpq, DoubleComplex.Hom.total_apply, comparison_apply_of_ne hpq,
      map_zero]

/-- The comparison map takes cochains of degree `n` to families of degree `n`. -/
theorem comparison_mem_homogeneous (n : ℕ) (φ : singularCochain D.Realisation A n) :
    D.comparison k n φ ∈ (D.cochains k A).doubleComplex.homogeneous n :=
  fun _ _ h => comparison_apply_of_ne h φ

end

end FurtherNotions.WeightFiltration.TruncatedSpace
