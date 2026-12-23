/-
Double complexes with an augmentation, and exactness of the augmented complex.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.QuasiIso

/-!
# Augmented double complexes

Let the columns of a double complex `K` other than the first be those of a double complex `L`.  Then
the first column of `K` maps to the total complex of `L`.  If `K` is exact, this map is bijective on
cohomology.

## Main definitions

* `FurtherNotions.WeightFiltration.DoubleComplex.Shift K L`: the columns of `L` are those of `K` from
  the second one on.
* `FurtherNotions.WeightFiltration.DoubleComplex.Shift.augment`: the map from the first column of `K`.

## Main results

* `FurtherNotions.WeightFiltration.DoubleComplex.Shift.exists_augment_eq`: it is surjective on
  cohomology.
* `FurtherNotions.WeightFiltration.DoubleComplex.Shift.exists_columnD_eq`: it is injective on
  cohomology.
-/

namespace FurtherNotions.WeightFiltration.DoubleComplex

universe u v v'

variable {k : Type u} [CommRing k]

/-- The columns of `L` are those of `K` from the second one on. -/
structure Shift (K : DoubleComplex.{u, v} k) (L : DoubleComplex.{u, v'} k) where
  /-- The isomorphisms. -/
  f : ∀ p q, K.X (p + 1) q →ₗ[k] L.X p q
  bijective : ∀ p q, Function.Bijective (f p q)
  f_d : ∀ p q x, f p (q + 1) (K.d (p + 1) q x) = L.d p q (f p q x)
  f_δ : ∀ p q x, f (p + 1) q (K.δ (p + 1) q x) = L.δ p q (f p q x)

namespace Shift

variable {K : DoubleComplex.{u, v} k} {L : DoubleComplex.{u, v'} k} (S : Shift K L)

/-- The **augmentation**: the horizontal differential on the first column of `K`. -/
def augment : (∀ q, K.X 0 q) →ₗ[k] L.Total where
  toFun a p := match p with
    | 0 => fun q => S.f 0 q (K.δ 0 q (a q))
    | _ + 1 => 0
  map_add' a b := by
    funext p q
    cases p <;> simp
  map_smul' c a := by
    funext p q
    cases p <;> simp

/-- The augmentation is a map of complexes. -/
theorem totalD_augment (a : ∀ q, K.X 0 q) : L.totalD (S.augment a) = S.augment (K.columnD 0 a) := by
  funext p q
  rcases p with _ | _ | p <;> rcases q with _ | q <;>
    simp [augment, ← S.f_d, ← S.f_δ, K.δ_d, K.δ_δ]

/-- The augmentation keeps the degree. -/
theorem augment_mem_homogeneous {n : ℕ} {a : ∀ q, K.X 0 q} (ha : ∀ q ≠ n, a q = 0) :
    S.augment a ∈ L.homogeneous n := by
  intro p q hpq
  rcases p with _ | p
  · change S.f 0 q (K.δ 0 q (a q)) = 0
    rw [ha q (by omega), map_zero, map_zero]
  · rfl

/-- The columns of a family from the second one on, with signs. -/
def lower : K.Total →ₗ[k] L.Total where
  toFun x p q := (-1 : k) ^ q • S.f p q (x (p + 1) q)
  map_add' x y := by
    funext p q
    simp
  map_smul' c x := by
    funext p q
    simp [smul_comm c]

/-- The signs on a column. -/
def signs : (∀ q, K.X 0 q) →ₗ[k] ∀ q, K.X 0 q :=
  LinearMap.piMap fun q => (-1 : k) ^ q • LinearMap.id

/-- The lower columns with their signs. -/
theorem lower_apply (x : K.Total) (p q : ℕ) :
    S.lower x p q = (-1 : k) ^ q • S.f p q (x (p + 1) q) := rfl

/-- The differential of the lower columns. -/
theorem lower_totalD (x : K.Total) :
    S.lower (K.totalD x) = L.totalD (S.lower x) + S.augment (signs (x 0)) := by
  funext p q
  rcases p with _ | p <;> rcases q with _ | q
  · simp [lower_apply, augment, signs]
  · simp [lower_apply, augment, signs, S.f_d, pow_succ]
  · simp [lower_apply, augment, signs, S.f_δ]
  · simp [lower_apply, augment, signs, S.f_d, S.f_δ, pow_succ]
    exact smul_comm _ _ _

/-- The signs cancel. -/
theorem signs_signs (a : ∀ q, K.X 0 q) : signs (signs a) = a := by
  funext q
  change (-1 : k) ^ q • (-1 : k) ^ q • a q = a q
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The signs anticommute with the differential. -/
theorem columnD_signs (a : ∀ q, K.X 0 q) : K.columnD 0 (signs a) = -signs (K.columnD 0 a) := by
  funext q
  rcases q with _ | q <;> simp [signs, pow_succ]

/-- Families of `K` are given by the first column and the lower columns. -/
theorem exists_lower_eq (a : ∀ q, K.X 0 q) (x : L.Total) :
    ∃ z : K.Total, z 0 = a ∧ S.lower z = x ∧ ∀ p q, x p q = 0 → z (p + 1) q = 0 := by
  choose g hg using fun p q => (S.bijective p q).2
  refine ⟨fun p => match p with
    | 0 => a
    | p + 1 => fun q => g p q ((-1 : k) ^ q • x p q), rfl, ?_, fun p q h => ?_⟩
  · funext p q
    rw [lower_apply, hg, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · refine (S.bijective p q).1 ?_
    rw [hg, h, smul_zero, map_zero]

/-- A family is a cocycle if its first column and the lower columns say so. -/
theorem totalD_eq_zero {z : K.Total} (h0 : K.columnD 0 (z 0) = 0)
    (h : L.totalD (S.lower z) + S.augment (signs (z 0)) = 0) : K.totalD z = 0 := by
  rw [← lower_totalD] at h
  funext p
  rcases p with _ | p
  · rw [totalD_zero, h0]
    rfl
  · funext q
    refine (S.bijective p q).1 ?_
    have h1 := congrArg ((-1 : k) ^ q • ·) (congrFun (congrFun h p) q)
    simp only [lower_apply, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h1
    rw [h1]
    simp

/-- **The augmentation is surjective on cohomology** if the augmented complex is exact. -/
theorem exists_augment_eq {n : ℕ} (hK : ∀ x ∈ K.cocycles (n + 1), ∃ y, K.totalD y = x) {x : L.Total}
    (hx : x ∈ L.cocycles n) : ∃ a, (∀ q ≠ n, a q = 0) ∧ K.columnD 0 a = 0 ∧
      ∃ y, L.totalD y + S.augment a = x := by
  obtain ⟨z, hz0, hzx, hz⟩ := S.exists_lower_eq 0 x
  have hzn : z ∈ K.homogeneous (n + 1) := by
    intro p q hpq
    rcases p with _ | p
    · rw [hz0]
      rfl
    · exact hz p q (hx.1 p q (by omega))
  have hDz : K.totalD z = 0 := S.totalD_eq_zero (by rw [hz0, map_zero]) (by
    rw [hzx, hz0, map_zero, map_zero, add_zero]
    exact hx.2)
  obtain ⟨w, hw, rfl⟩ := mem_coboundaries_of_eq hzn (hK z ⟨hzn, hDz⟩)
  refine ⟨signs (w 0), fun q hq => ?_, ?_, S.lower w, by rw [← lower_totalD, hzx]⟩
  · change (-1 : k) ^ q • w 0 q = 0
    rw [hw 0 q (by omega), smul_zero]
  · rw [columnD_signs, ← totalD_zero, hz0, map_zero, neg_zero]

/-- **The augmentation is injective on cohomology** if the augmented complex is exact. -/
theorem exists_columnD_eq {n : ℕ} (hK : ∀ x ∈ K.cocycles n, ∃ y, K.totalD y = x) {a : ∀ q, K.X 0 q}
    (ha : ∀ q ≠ n, a q = 0) (hda : K.columnD 0 a = 0) (h : ∃ y, L.totalD y = S.augment a) :
    ∃ b, K.columnD 0 b = a := by
  obtain ⟨y, hy, hya⟩ := mem_coboundaries_of_eq (S.augment_mem_homogeneous ha) h
  obtain ⟨z, hz0, hzy, hz⟩ := S.exists_lower_eq (signs a) (-y)
  have hzn : z ∈ K.homogeneous n := by
    intro p q hpq
    rcases p with _ | p
    · rw [hz0]
      change (-1 : k) ^ q • a q = 0
      rw [ha q (by omega), smul_zero]
    · refine hz p q ?_
      rw [Pi.neg_apply, Pi.neg_apply, hy p q (by omega), neg_zero]
  have hDz : K.totalD z = 0 := S.totalD_eq_zero
    (by rw [hz0, columnD_signs, hda, map_zero, neg_zero]) (by
      rw [hzy, hz0, signs_signs, map_neg, hya, neg_add_cancel])
  obtain ⟨w, rfl⟩ := hK z ⟨hzn, hDz⟩
  refine ⟨-signs (w 0), ?_⟩
  rw [map_neg, columnD_signs, neg_neg, ← totalD_zero, hz0, signs_signs]

end Shift

end FurtherNotions.WeightFiltration.DoubleComplex
