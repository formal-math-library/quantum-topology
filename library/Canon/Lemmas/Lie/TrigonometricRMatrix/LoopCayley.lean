import Canon.Lemmas.Lie.ClassicalRMatrix.Frame
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Operators of trigonometric r-matrices, degree by degree

Let `L` be graded periodically by the integers, so that `V n` is the part of degree `n` of the loop
algebra. A trigonometric r-matrix is given there by a family of operators `F n` on the `V n` with
the equations of the operator of a classical r-matrix, equal to `1` in high and to `0` in low
degrees.

For each degree the generalised eigenspace of `1` is `one n` and the sum of those of the nonzero
values is `upper n`. The family `upper` is closed under the bracket, `one` is an ideal in it and
`one n` is the orthogonal of `upper (-n)` in `V n`. The family `fun n ↦ 1 - F (-n)` for the reversed
grading has the same properties, with the roles of the values `0` and `1` exchanged.

## Main definitions

* `LieAlgebra.IsPeriodicGrading`: the periodic gradings.
* `LieAlgebra.BelavinDrinfeld.IsLoopCayley`: the equations on the family of operators.
* `LieAlgebra.BelavinDrinfeld.loopOne`, `loopUpper`, `loopMiddle`: sums of generalised eigenspaces.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.dual`: the family of the reversed grading.
* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.mem_one_of_orthogonal`: `one` as an orthogonal.
* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.isSolvable_middle`: the middle values span a solvable
  subalgebra.
-/

noncomputable section

open Module Module.End Submodule

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A grading of `L` by the integers that repeats with period `N`, multiplicative for the bracket,
in which `B` pairs only opposite degrees. -/
structure IsPeriodicGrading (B : LinearMap.BilinForm K L) (N : ℕ) (V : ℤ → Submodule K L) :
    Prop where
  ne_zero : N ≠ 0
  add_period : ∀ n, V (n + N) = V n
  iSup_eq_top : ⨆ n, V n = ⊤
  lie_mem : ∀ {m n : ℤ} {x y : L}, x ∈ V m → y ∈ V n → ⁅x, y⁆ ∈ V (m + n)
  form_eq_zero : ∀ {m n : ℤ} {x y : L}, ¬(N : ℤ) ∣ m + n → x ∈ V m → y ∈ V n → B x y = 0

namespace IsPeriodicGrading

variable {B : LinearMap.BilinForm K L} {N : ℕ} {V : ℤ → Submodule K L}

theorem add_mul_period (h : IsPeriodicGrading B N V) (n k : ℤ) : V (n + N * k) = V n := by
  induction k with
  | zero => simp
  | succ i ih => rw [show n + N * (i + 1 : ℤ) = n + N * i + N by ring, h.add_period, ih]
  | pred i ih =>
    rw [← ih, ← h.add_period (n + N * (-(i : ℤ) - 1))]
    congr 1
    ring

theorem eq_of_dvd (h : IsPeriodicGrading B N V) {m n : ℤ} (hd : (N : ℤ) ∣ m - n) : V m = V n := by
  obtain ⟨k, hk⟩ := hd
  rw [show m = n + N * k by linarith, h.add_mul_period]

theorem reverse (h : IsPeriodicGrading B N V) : IsPeriodicGrading B N fun n ↦ V (-n) where
  ne_zero := h.ne_zero
  add_period n := by
    rw [← h.add_period (-(n + N))]
    congr 1
    ring
  iSup_eq_top := by
    rw [← h.iSup_eq_top]
    exact (Equiv.neg ℤ).iSup_comp (g := V)
  lie_mem {m n x y} hx hy := by
    rw [neg_add]
    exact h.lie_mem hx hy
  form_eq_zero {m n x y} hd hx hy := by
    refine h.form_eq_zero (fun hd' ↦ hd ?_) hx hy
    rwa [← neg_add, Int.dvd_neg] at hd'

/-- An element of one degree that is orthogonal to the opposite degree is zero. -/
theorem eq_zero_of_orthogonal (h : IsPeriodicGrading B N V) (hB : B.Nondegenerate) {n : ℤ} {x : L}
    (hx : x ∈ V n) (h0 : ∀ y ∈ V (-n), B x y = 0) : x = 0 := by
  refine hB.1 x fun y ↦ ?_
  have hy : y ∈ ⨆ m, V m := by rw [h.iSup_eq_top]; trivial
  induction hy using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | mem m u hu =>
    by_cases hd : (N : ℤ) ∣ n + m
    · refine h0 u ?_
      rwa [h.eq_of_dvd (m := -n) (n := m) (by rwa [← neg_add', Int.dvd_neg])]
    · exact h.form_eq_zero hd hx hu

end IsPeriodicGrading

namespace BelavinDrinfeld

/-- The equations on the operators, degree by degree, of a trigonometric r-matrix with the form as
its symmetric part. -/
structure IsLoopCayley (B : LinearMap.BilinForm K L) (N : ℕ) (V : ℤ → Submodule K L)
    (F : ℤ → Module.End K L) : Prop where
  grading : IsPeriodicGrading B N V
  map_mem : ∀ {n : ℤ} {x : L}, x ∈ V n → F n x ∈ V n
  lie_map : ∀ {m n : ℤ} {x y : L}, x ∈ V m → y ∈ V n →
    ⁅F m x, F n y⁆ = F (m + n) (⁅F m x, y⁆ + ⁅x, F n y⁆ - ⁅x, y⁆)
  form_map : ∀ {n : ℤ} {x y : L}, x ∈ V n → y ∈ V (-n) →
    B (F n x) y + B x (F (-n) y) = B x y
  eventually : ∃ D : ℕ, ∀ (n : ℤ) (x : L), x ∈ V n →
    ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0)

variable (V : ℤ → Submodule K L) (F : ℤ → Module.End K L)

/-- The generalised eigenvectors of the value `a` in degree `n`. -/
def loopEigen (a : K) (n : ℤ) : Submodule K L := V n ⊓ (F n).maxGenEigenspace a

/-- The generalised eigenvectors of the value `1` in degree `n`. -/
def loopOne (n : ℤ) : Submodule K L := loopEigen V F 1 n

/-- The sum of the generalised eigenspaces of the nonzero values in degree `n`. -/
def loopUpper (n : ℤ) : Submodule K L := ⨆ a : {a : K // a ≠ 0}, loopEigen V F a n

/-- The sum of the generalised eigenspaces of the values other than `0` and `1` in degree `n`. -/
def loopMiddle (n : ℤ) : Submodule K L :=
  ⨆ a : {a : K // a ≠ 0 ∧ a ≠ 1}, loopEigen V F a n

namespace IsLoopCayley

variable {V : ℤ → Submodule K L} {F : ℤ → Module.End K L} {B : LinearMap.BilinForm K L} {N : ℕ}

theorem one_le_upper (n : ℤ) : loopOne V F n ≤ loopUpper V F n :=
  le_iSup (fun a : {a : K // a ≠ 0} ↦ loopEigen V F a n) ⟨1, one_ne_zero⟩

theorem middle_le_upper (n : ℤ) : loopMiddle V F n ≤ loopUpper V F n :=
  iSup_le fun a ↦ le_iSup (fun a : {a : K // a ≠ 0} ↦ loopEigen V F a n) ⟨a.1, a.2.1⟩

theorem upper_le (n : ℤ) : loopUpper V F n ≤ V n := iSup_le fun _ ↦ inf_le_left

theorem upper_eq_one_sup_middle (n : ℤ) :
    loopUpper V F n = loopOne V F n ⊔ loopMiddle V F n := by
  refine le_antisymm (iSup_le fun a ↦ ?_) (sup_le (one_le_upper n) (middle_le_upper n))
  by_cases h : (a : K) = 1
  · exact le_sup_of_le_left (by rw [loopOne, h])
  · exact le_sup_of_le_right
      (le_iSup (fun a : {a : K // a ≠ 0 ∧ a ≠ 1} ↦ loopEigen V F a n) ⟨a, a.2, h⟩)

/-- The family of the reversed grading. -/
theorem dual (hF : IsLoopCayley B N V F) :
    IsLoopCayley B N (fun n ↦ V (-n)) fun n ↦ 1 - F (-n) where
  grading := hF.grading.reverse
  map_mem hx := sub_mem hx (hF.map_mem hx)
  lie_map {m n x y} hx hy := by
    have h := hF.lie_map hx hy
    simp only [LinearMap.sub_apply, Module.End.one_apply, sub_lie, lie_sub, neg_add, map_sub,
      map_add] at h ⊢
    rw [h]
    abel
  form_map {n x y} hx hy := by
    rw [neg_neg] at hy ⊢
    have h := hF.form_map hx (by rwa [neg_neg])
    rw [neg_neg] at h
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply]
    linear_combination -h
  eventually := by
    obtain ⟨D, hD⟩ := hF.eventually
    refine ⟨D, fun n x hx ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · simp [(hD _ x hx).2 (by omega)]
    · simp [(hD _ x hx).1 (by omega)]

theorem eigen_dual (a : K) (n : ℤ) :
    loopEigen (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) a n = loopEigen V F (1 - a) (-n) := by
  rw [loopEigen, loopEigen, IsCayley.maxGenEigenspace_one_sub]

theorem map_mem_eigen (hF : IsLoopCayley B N V F) {a : K} {n : ℤ} {x : L}
    (hx : x ∈ loopEigen V F a n) : F n x ∈ loopEigen V F a n :=
  ⟨hF.map_mem hx.1, mapsTo_maxGenEigenspace_of_comm (Commute.refl (F n)) a hx.2⟩

/-- Generalised eigenspaces of opposite degrees pair only when the values add up to one. -/
theorem form_eq_zero_of_add_ne_one (hF : IsLoopCayley B N V F) {a b : K} (hab : a + b ≠ 1)
    {n : ℤ} {x y : L} (hx : x ∈ loopEigen V F a n) (hy : y ∈ loopEigen V F b (-n)) :
    B x y = 0 := by
  obtain ⟨hxV, hxa⟩ := hx
  obtain ⟨hyV, hyb⟩ := hy
  obtain ⟨i, hi⟩ := (mem_maxGenEigenspace (F n) a x).mp hxa
  obtain ⟨j, hj⟩ := (mem_maxGenEigenspace (F (-n)) b y).mp hyb
  clear hxa hyb
  induction hk : i + j using Nat.strong_induction_on generalizing i j x y with
  | _ k ih =>
    subst hk
    cases i with
    | zero =>
      obtain rfl : x = 0 := hi
      simp
    | succ i =>
      cases j with
      | zero =>
        obtain rfl : y = 0 := hj
        simp
      | succ j =>
        have hx' : F n x - a • x ∈ V n := sub_mem (hF.map_mem hxV) (smul_mem _ _ hxV)
        have hy' : F (-n) y - b • y ∈ V (-n) := sub_mem (hF.map_mem hyV) (smul_mem _ _ hyV)
        have h1 := ih (i + (j + 1)) (by omega) hx' hyV i (IsCayley.shift_apply hi) (j + 1) hj rfl
        have h2 := ih (i + 1 + j) (by omega) hxV hy' (i + 1) hi j (IsCayley.shift_apply hj) rfl
        have h3 := hF.form_map hxV hyV
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          sub_eq_zero] at h1 h2
        rw [h1, h2, ← add_mul] at h3
        exact (mul_eq_zero.mp (show (a + b - 1) * B x y = 0 by
          rw [sub_mul, one_mul, h3, sub_self])).resolve_left (sub_ne_zero.mpr hab)

theorem lie_mem_eigen_aux (hF : IsLoopCayley B N V F) {a b : K} {m n : ℤ} {x y : L}
    (hx : x ∈ loopEigen V F a m) (hy : y ∈ loopEigen V F b n) :
    ⁅x, y⁆ ∈ maxGenEigenspace
      ((a * b) • (1 : Module.End K L) - (a + b - 1) • F (m + n)) 0 := by
  obtain ⟨hxV, hxa⟩ := hx
  obtain ⟨hyV, hyb⟩ := hy
  set P : Module.End K L := (a * b) • (1 : Module.End K L) - (a + b - 1) • F (m + n) with hP
  set G := maxGenEigenspace P 0
  have hcomm : Commute (F (m + n)) P :=
    ((Commute.one_right _).smul_right _).sub_right ((Commute.refl _).smul_right _)
  have hfG : ∀ z ∈ G, F (m + n) z ∈ G :=
    fun z hz ↦ mapsTo_maxGenEigenspace_of_comm hcomm.symm 0 hz
  obtain ⟨i, hi⟩ := (mem_maxGenEigenspace (F m) a x).mp hxa
  obtain ⟨j, hj⟩ := (mem_maxGenEigenspace (F n) b y).mp hyb
  clear hxa hyb
  induction hk : i + j using Nat.strong_induction_on generalizing i j x y with
  | _ k ih =>
    subst hk
    cases i with
    | zero =>
      obtain rfl : x = 0 := hi
      simp
    | succ i =>
      cases j with
      | zero =>
        obtain rfl : y = 0 := hj
        simp
      | succ j =>
        set x' := F m x - a • x with hx'
        set y' := F n y - b • y with hy'
        have hx'V : x' ∈ V m := sub_mem (hF.map_mem hxV) (smul_mem _ _ hxV)
        have hy'V : y' ∈ V n := sub_mem (hF.map_mem hyV) (smul_mem _ _ hyV)
        have h1 := ih (i + (j + 1)) (by omega) hx'V hyV i (IsCayley.shift_apply hi) (j + 1) hj rfl
        have h2 := ih (i + 1 + j) (by omega) hxV hy'V (i + 1) hi j (IsCayley.shift_apply hj) rfl
        have h3 := ih (i + j) (by omega) hx'V hy'V i (IsCayley.shift_apply hi) j
          (IsCayley.shift_apply hj) rfl
        have key : P ⁅x, y⁆ = F (m + n) ⁅x', y⁆ + F (m + n) ⁅x, y'⁆ - a • ⁅x, y'⁆ -
            b • ⁅x', y⁆ - ⁅x', y'⁆ := by
          have hfx : F m x = a • x + x' := by rw [hx']; abel
          have hfy : F n y = b • y + y' := by rw [hy']; abel
          have h := hF.lie_map hxV hyV
          rw [hfx, hfy] at h
          simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_sub, map_smul] at h
          simp only [hP, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
          linear_combination (norm := module) h
        have hmem : P ⁅x, y⁆ ∈ G := by
          rw [key]
          exact sub_mem (sub_mem (sub_mem (add_mem (hfG _ h1) (hfG _ h2)) (smul_mem _ _ h2))
            (smul_mem _ _ h1)) h3
        obtain ⟨k, hk⟩ := (mem_maxGenEigenspace P 0 _).mp hmem
        refine (mem_maxGenEigenspace P 0 _).mpr ⟨k + 1, ?_⟩
        simpa [pow_succ] using hk

/-- The brackets of the generalised eigenspaces. -/
theorem lie_mem_eigen (hF : IsLoopCayley B N V F) {a b c : K} (hab : a + b ≠ 1)
    (hc : c * (a + b - 1) = a * b) {m n : ℤ} {x y : L}
    (hx : x ∈ loopEigen V F a m) (hy : y ∈ loopEigen V F b n) :
    ⁅x, y⁆ ∈ loopEigen V F c (m + n) := by
  refine ⟨hF.grading.lie_mem hx.1 hy.1, ?_⟩
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ 0 _).mp (hF.lie_mem_eigen_aux hx hy)
  refine (mem_maxGenEigenspace _ c _).mpr ⟨k, ?_⟩
  have hP : (a * b) • (1 : Module.End K L) - (a + b - 1) • F (m + n) - (0 : K) • 1 =
      (-(a + b - 1)) • (F (m + n) - c • (1 : Module.End K L)) := by
    rw [← hc]
    module
  rw [hP, smul_pow, LinearMap.smul_apply, smul_eq_zero] at hk
  exact hk.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr (sub_ne_zero.mpr hab)))

/-- Values other than `0` that add up to one commute. -/
theorem lie_eq_zero_of_add_eq_one (hF : IsLoopCayley B N V F) {a b : K} (hab : a + b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) {m n : ℤ} {x y : L}
    (hx : x ∈ loopEigen V F a m) (hy : y ∈ loopEigen V F b n) : ⁅x, y⁆ = 0 := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ 0 _).mp (hF.lie_mem_eigen_aux hx hy)
  rw [show a + b - 1 = 0 by rw [hab, sub_self], zero_smul, sub_zero, zero_smul, sub_zero,
    smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply, smul_eq_zero] at hk
  exact hk.resolve_left (pow_ne_zero _ (mul_ne_zero ha hb))

/-- `one` is an ideal of `upper`. -/
theorem lie_mem_one (hF : IsLoopCayley B N V F) {m n : ℤ} {x y : L}
    (hx : x ∈ loopUpper V F m) (hy : y ∈ loopOne V F n) : ⁅x, y⁆ ∈ loopOne V F (m + n) := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | mem a u hu => exact hF.lie_mem_eigen (by simpa using a.2) (by ring) hu hy

/-- `upper` is closed under the bracket. -/
theorem lie_mem_upper (hF : IsLoopCayley B N V F) {m n : ℤ} {x y : L}
    (hx : x ∈ loopUpper V F m) (hy : y ∈ loopUpper V F n) : ⁅x, y⁆ ∈ loopUpper V F (m + n) := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | mem a u hu =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add v w _ _ hv hw => rw [lie_add]; exact add_mem hv hw
    | mem b v hv =>
      by_cases hab : (a : K) + b = 1
      · simp [hF.lie_eq_zero_of_add_eq_one hab a.2 b.2 hu hv]
      · have hne := sub_ne_zero.mpr hab
        exact mem_iSup_of_mem (⟨_, div_ne_zero (mul_ne_zero a.2 b.2) hne⟩ : {a : K // a ≠ 0})
          (hF.lie_mem_eigen hab (div_mul_cancel₀ _ hne) hu hv)

theorem map_mem_upper (hF : IsLoopCayley B N V F) {n : ℤ} {x : L}
    (hx : x ∈ loopUpper V F n) : F n x ∈ loopUpper V F n := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | mem a u hu => exact mem_iSup_of_mem a (hF.map_mem_eigen hu)

theorem upper_le_iSup_ne_zero (n : ℤ) :
    loopUpper V F n ≤ ⨆ a : K, ⨆ _ : a ≠ 0, (F n).maxGenEigenspace a :=
  iSup_le fun a ↦ le_iSup₂_of_le a.1 a.2 inf_le_right

theorem upper_inf_ker (n : ℤ) {x : L} (hx : x ∈ loopUpper V F n) (h0 : F n x = 0) : x = 0 :=
  disjoint_def.mp ((F n).independent_maxGenEigenspace 0) x
    (eigenspace_le_maxGenEigenspace (by simpa using h0)) (upper_le_iSup_ne_zero n hx)

theorem one_inf_zero (n : ℤ) {x : L} (hx : x ∈ loopOne V F n)
    (hx0 : x ∈ loopEigen V F 0 n) : x = 0 :=
  disjoint_def.mp ((F n).independent_maxGenEigenspace 0) x hx0.2
    (upper_le_iSup_ne_zero n (one_le_upper n hx))

section FiniteDimensional

variable [FiniteDimensional K L] [IsAlgClosed K]

/-- Every element of a degree splits into generalised eigenvectors. -/
theorem le_iSup_eigen (hF : IsLoopCayley B N V F) (n : ℤ) : V n ≤ ⨆ a, loopEigen V F a n := by
  intro x hx
  have h := Submodule.inf_iSup_genEigenspace (f := F n) (p := V n) (fun _ ↦ hF.map_mem) ⊤
  rw [show (⨆ μ, (F n).genEigenspace μ ⊤) = ⊤ from iSup_maxGenEigenspace_eq_top _, inf_top_eq] at h
  exact h.le hx

/-- A degree is the sum of the value `0` and of `upper`. -/
theorem exists_zero_add_upper (hF : IsLoopCayley B N V F) {n : ℤ} {x : L} (hx : x ∈ V n) :
    ∃ z ∈ loopEigen V F 0 n, ∃ u ∈ loopUpper V F n, z + u = x := by
  refine Submodule.mem_sup.mp (?_ : x ∈ loopEigen V F 0 n ⊔ loopUpper V F n)
  refine (hF.le_iSup_eigen n).trans (iSup_le fun a ↦ ?_) hx
  by_cases ha : a = 0
  · exact le_sup_of_le_left (by rw [ha])
  · exact le_sup_of_le_right (le_iSup (fun a : {a : K // a ≠ 0} ↦ loopEigen V F a n) ⟨a, ha⟩)

omit [IsAlgClosed K] in
/-- `F` maps `upper` onto itself. -/
theorem exists_map_eq_of_mem_upper (hF : IsLoopCayley B N V F) {n : ℤ} {x : L}
    (hx : x ∈ loopUpper V F n) : ∃ y ∈ loopUpper V F n, F n y = x := by
  have hinj : Function.Injective ((F n).restrict fun _ ↦ hF.map_mem_upper (n := n)) :=
    (injective_iff_map_eq_zero _).mpr fun z hz ↦
      Subtype.ext (upper_inf_ker n z.2 (congrArg Subtype.val hz))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj ⟨x, hx⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

omit [IsAlgClosed K] in
/-- `F` maps `one` onto itself. -/
theorem exists_map_eq_of_mem_one (hF : IsLoopCayley B N V F) {n : ℤ} {x : L}
    (hx : x ∈ loopOne V F n) : ∃ y ∈ loopOne V F n, F n y = x := by
  have hinj : Function.Injective ((F n).restrict fun _ ↦ hF.map_mem_eigen (a := 1) (n := n)) :=
    (injective_iff_map_eq_zero _).mpr fun z hz ↦
      Subtype.ext (upper_inf_ker n (one_le_upper n z.2) (congrArg Subtype.val hz))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj ⟨x, hx⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

omit [FiniteDimensional K L] [IsAlgClosed K] in
/-- `one` pairs to zero with the opposite `upper`. -/
theorem form_one_upper (hF : IsLoopCayley B N V F) {n : ℤ} {x y : L}
    (hx : x ∈ loopOne V F n) (hy : y ∈ loopUpper V F (-n)) : B x y = 0 := by
  induction hy using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | mem b v hv => exact hF.form_eq_zero_of_add_ne_one (by simpa using b.2) hx hv

/-- An element orthogonal to the opposite `upper` lies in `one`. -/
theorem mem_one_of_orthogonal (hF : IsLoopCayley B N V F) (hB : B.Nondegenerate) {n : ℤ} {x : L}
    (hx : x ∈ V n) (h0 : ∀ y ∈ loopUpper V F (-n), B x y = 0) : x ∈ loopOne V F n := by
  have hsplit : x ∈ loopOne V F n ⊔ ⨆ a : {a : K // a ≠ 1}, loopEigen V F a n := by
    refine (hF.le_iSup_eigen n).trans (iSup_le fun a ↦ ?_) hx
    by_cases ha : a = 1
    · exact le_sup_of_le_left (by rw [ha, loopOne])
    · exact le_sup_of_le_right (le_iSup (fun a : {a : K // a ≠ 1} ↦ loopEigen V F a n) ⟨a, ha⟩)
  obtain ⟨p, hp, r, hr, rfl⟩ := Submodule.mem_sup.mp hsplit
  have hrV : r ∈ V n := (iSup_le fun _ ↦ inf_le_left :
    ⨆ a : {a : K // a ≠ 1}, loopEigen V F a n ≤ V n) hr
  suffices hr0 : r = 0 by rwa [hr0, add_zero]
  refine hF.grading.eq_zero_of_orthogonal hB hrV fun y hy ↦ ?_
  obtain ⟨z, hz, u, hu, rfl⟩ := hF.exists_zero_add_upper hy
  have hru : B r u = 0 := by
    have := h0 u hu
    rwa [map_add, LinearMap.add_apply, hF.form_one_upper hp hu, zero_add] at this
  have hrz : B r z = 0 := by
    clear hsplit h0 hru hx hrV
    induction hr using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
    | mem a v hv => exact hF.form_eq_zero_of_add_ne_one (by simpa using a.2) hv hz
  rw [map_add, hrz, hru, add_zero]

omit [FiniteDimensional K L] [IsAlgClosed K] in
theorem eventually_mem (hF : IsLoopCayley B N V F) : ∃ D : ℕ, ∀ (n : ℤ) (x : L), x ∈ V n →
    ((D : ℤ) < n → x ∈ loopOne V F n) ∧ (n < -(D : ℤ) → x ∈ loopEigen V F 0 n) := by
  obtain ⟨D, hD⟩ := hF.eventually
  exact ⟨D, fun n x hx ↦
    ⟨fun h ↦ ⟨hx, eigenspace_le_maxGenEigenspace (by simpa using (hD n x hx).1 h)⟩,
    fun h ↦ ⟨hx, eigenspace_le_maxGenEigenspace (by simpa using (hD n x hx).2 h)⟩⟩⟩

omit [FiniteDimensional K L] [IsAlgClosed K] in
theorem upper_eq_zero_of_lt (hF : IsLoopCayley B N V F) : ∃ D : ℕ, ∀ (n : ℤ) (x : L),
    n < -(D : ℤ) → x ∈ loopUpper V F n → x = 0 := by
  obtain ⟨D, hD⟩ := hF.eventually
  exact ⟨D, fun n x hn hx ↦ upper_inf_ker n hx ((hD n x (upper_le n hx)).2 hn)⟩

end FiniteDimensional

omit [Field K] in
theorem value_ne {K : Type*} [Field K] {t : K} (ht : t ≠ 0) (h1 : t - 1 ≠ 0) :
    t / (t - 1) ≠ 0 ∧ t / (t - 1) ≠ 1 := by
  refine ⟨div_ne_zero ht h1, fun h ↦ ?_⟩
  rw [div_eq_one_iff_eq h1] at h
  exact one_ne_zero (by linear_combination h)

/-- The middle values of all degrees span a solvable subalgebra. -/
theorem exists_isSolvable_middle [FiniteDimensional K L] (hF : IsLoopCayley B N V F) :
    ∃ M : LieSubalgebra K L, IsSolvable M ∧ ∀ n, loopMiddle V F n ≤ M.toSubmodule := by
  classical
  -- the sum over all degrees of one value
  let S : K → Submodule K L := fun a ↦ ⨆ n, loopEigen V F a n
  let T : Submodule K L := ⨆ a : {a : K // a ≠ 0 ∧ a ≠ 1}, S a
  have hS : ∀ {a b : K} {x y : L}, a ≠ 0 → b ≠ 0 → x ∈ S a → y ∈ S b →
      (a + b = 1 → ⁅x, y⁆ = 0) ∧
      ∀ c, c * (a + b - 1) = a * b → a + b ≠ 1 → ⁅x, y⁆ ∈ S c := by
    intro a b x y ha hb hx hy
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv =>
      refine ⟨fun h ↦ ?_, fun c hc hne ↦ ?_⟩
      · rw [add_lie, hu.1 h, hv.1 h, add_zero]
      · rw [add_lie]; exact add_mem (hu.2 c hc hne) (hv.2 c hc hne)
    | mem m u hu =>
      induction hy using Submodule.iSup_induction' with
      | zero => simp
      | add v w _ _ hv hw =>
        refine ⟨fun h ↦ ?_, fun c hc hne ↦ ?_⟩
        · rw [lie_add, hv.1 h, hw.1 h, add_zero]
        · rw [lie_add]; exact add_mem (hv.2 c hc hne) (hw.2 c hc hne)
      | mem n v hv =>
        exact ⟨fun h ↦ hF.lie_eq_zero_of_add_eq_one h ha hb hu hv,
          fun c hc hne ↦ mem_iSup_of_mem (m + n) (hF.lie_mem_eigen hne hc hu hv)⟩
  let M : LieSubalgebra K L :=
    { toSubmodule := T
      lie_mem' := by
        intro x y (hx : x ∈ T) (hy : y ∈ T)
        change ⁅x, y⁆ ∈ T
        induction hx using Submodule.iSup_induction' with
        | zero => simp
        | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
        | mem a u hu =>
          induction hy using Submodule.iSup_induction' with
          | zero => simp
          | add v w _ _ hv hw => rw [lie_add]; exact add_mem hv hw
          | mem b v hv =>
            obtain ⟨h0, h1⟩ := hS a.2.1 b.2.1 hu hv
            by_cases hab : a.1 + b.1 = 1
            · simp [h0 hab]
            · have hne := sub_ne_zero.mpr hab
              refine mem_iSup_of_mem (⟨a.1 * b.1 / (a.1 + b.1 - 1), div_ne_zero
                  (mul_ne_zero a.2.1 b.2.1) hne, fun h ↦ ?_⟩ : {a : K // a ≠ 0 ∧ a ≠ 1})
                (h1 _ (div_mul_cancel₀ _ hne) hab)
              rw [div_eq_one_iff_eq hne] at h
              have : (a.1 - 1) * (b.1 - 1) = 0 := by linear_combination h
              rcases mul_eq_zero.mp this with h' | h'
              exacts [a.2.2 (sub_eq_zero.mp h'), b.2.2 (sub_eq_zero.mp h')] }
  refine ⟨M, ?_, fun n ↦ iSup_le fun a ↦
    le_iSup_of_le a (le_iSup (fun n ↦ loopEigen V F a.1 n) n)⟩
  let value : Kˣ → K := fun t ↦ (t : K) / ((t : K) - 1)
  let W : Kˣ → Submodule K M := fun t ↦
    if t = 1 then ⊥ else (S (value t)).comap M.toSubmodule.subtype
  have hsub : ∀ t : Kˣ, t ≠ 1 → (t : K) - 1 ≠ 0 :=
    fun t ht ↦ sub_ne_zero.mpr fun h ↦ ht (Units.ext h)
  -- finitely many values occur
  obtain ⟨s, hs⟩ : ∃ s : Finset K, ∀ a, S a ≠ ⊥ → a ∈ s := by
    obtain ⟨D, hD⟩ := hF.eventually
    have hfin : ∀ n : ℤ, {a | (F n).maxGenEigenspace a ≠ ⊥}.Finite :=
      fun n ↦ WellFoundedGT.finite_ne_bot_of_iSupIndep (F n).independent_maxGenEigenspace
    refine ⟨((Finset.Icc (-(D : ℤ)) D).biUnion fun n ↦ (hfin n).toFinset) ∪ {0, 1},
      fun a ha ↦ ?_⟩
    by_contra hmem
    simp only [Finset.mem_union, Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or, not_exists, not_and, Finset.mem_Icc] at hmem
    obtain ⟨hmem, ha0, ha1⟩ := hmem
    refine ha (iSup_eq_bot.mpr fun n ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
    by_cases hn : -(D : ℤ) ≤ n ∧ n ≤ D
    · have hx2 : x ∈ (F n).maxGenEigenspace a := hx.2
      rw [show (F n).maxGenEigenspace a = ⊥ by simpa using hmem n hn] at hx2
      simpa using hx2
    · rcases not_and_or.mp hn with h | h
      · exact disjoint_def.mp ((F n).independent_maxGenEigenspace.pairwiseDisjoint ha0) x hx.2
          (eigenspace_le_maxGenEigenspace (by simpa using (hD n x hx.1).2 (by omega)))
      · exact disjoint_def.mp ((F n).independent_maxGenEigenspace.pairwiseDisjoint ha1) x hx.2
          (eigenspace_le_maxGenEigenspace (by simpa using (hD n x hx.1).1 (by omega)))
  have hfin : {t : Kˣ | W t ≠ ⊥}.Finite := by
    refine Set.Finite.of_finite_image (f := value) ?_ ?_
    · refine s.finite_toSet.subset ?_
      rintro _ ⟨t, ht, rfl⟩
      refine hs _ fun h0 ↦ ?_
      by_cases h1 : t = 1
      · simp [W, h1] at ht
      · refine ht ((Submodule.eq_bot_iff _).mpr fun z hz ↦ Subtype.ext ?_)
        change (z : L) = 0
        simp only [W, h1, if_false, Submodule.mem_comap] at hz
        exact (Submodule.eq_bot_iff _).mp h0 _ hz
    · intro u hu v hv huv
      have hu1 : u ≠ 1 := fun h ↦ hu (by simp [W, h])
      have hv1 : v ≠ 1 := fun h ↦ hv (by simp [W, h])
      simp only [value, div_eq_div_iff (hsub u hu1) (hsub v hv1)] at huv
      exact Units.ext (by linear_combination -huv)
  refine isSolvable_of_scalar_graded hfin.toFinset ?_ W ?_ ?_ ?_
  · simp [W]
  · intro t ht
    simpa using ht
  · intro u v x y hx hy
    by_cases hu : u = 1
    · simp only [W, hu, if_true, mem_bot] at hx
      simp [hx]
    by_cases hv : v = 1
    · simp only [W, hv, if_true, mem_bot] at hy
      simp [hy]
    simp only [W, hu, hv, if_false] at hx hy
    have hu' := hsub u hu
    have hv' := hsub v hv
    obtain ⟨h0, h1⟩ := hS (value_ne u.ne_zero hu').1 (value_ne v.ne_zero hv').1 hx hy
    have hsum : value u + value v - 1 = ((u : K) * v - 1) / (((u : K) - 1) * ((v : K) - 1)) := by
      simp only [value]
      field_simp
      ring
    by_cases huv : u * v = 1
    · have h' : (u : K) * v - 1 = 0 := by rw [← Units.val_mul, huv]; simp
      have hz : ⁅x, y⁆ = 0 :=
        Subtype.ext (h0 (sub_eq_zero.mp (by rw [← show value u + value v - 1 = 0 by
          rw [hsum, h', zero_div]])))
      simp [hz]
    · simp only [W, huv, if_false]
      have h' : (u : K) * v - 1 ≠ 0 := by
        simpa [sub_eq_zero] using fun h : (u : K) * v = 1 ↦ huv (Units.ext h)
      refine h1 (value (u * v)) ?_ fun h ↦ ?_
      · change value (u * v) * (value u + value v - 1) = value u * value v
        rw [hsum]
        simp only [value, Units.val_mul]
        field_simp
      · change value u + value v = 1 at h
        rw [h, sub_self] at hsum
        exact div_ne_zero h' (mul_ne_zero hu' hv') hsum.symm
  · refine (Submodule.map_injective_of_injective M.toSubmodule.injective_subtype) ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    refine le_antisymm (iSup_le fun t ↦ Submodule.map_subtype_le _ _) ?_
    change T ≤ _
    refine iSup_le fun a ↦ ?_
    have h1 : a.1 - 1 ≠ 0 := sub_ne_zero.mpr a.2.2
    set t : Kˣ := Units.mk0 _ (div_ne_zero a.2.1 h1)
    have ht : t ≠ 1 := fun h ↦ (value_ne a.2.1 h1).2 (congrArg Units.val h)
    have hval : value t = a.1 := by
      simp only [value]
      rw [div_eq_iff (hsub t ht), Units.val_mk0]
      field_simp [h1]
      ring
    refine le_trans ?_ (le_iSup (fun t ↦ (W t).map M.toSubmodule.subtype) t)
    intro x hx
    refine ⟨⟨x, mem_iSup_of_mem a hx⟩, ?_, rfl⟩
    simpa [W, ht, hval] using hx

end IsLoopCayley

end BelavinDrinfeld

end LieAlgebra
