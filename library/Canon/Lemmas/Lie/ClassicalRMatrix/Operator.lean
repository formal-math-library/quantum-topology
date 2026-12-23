import Canon.Lemmas.Lie.Graded.Solvable
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Operators of classical r-matrices

A tensor `r` of a Lie algebra with an invariant form satisfies the classical Yang-Baxter equation
and has the invariant form as its symmetric part when its operator `f` satisfies
`f + f† = 1` and `⁅f x, f y⁆ = f (⁅f x, y⁆ + ⁅x, f y⁆ - ⁅x, y⁆)`. For such an operator the bracket
of the generalised eigenspaces of the values `a`, `b` lies in the one of the value `c` for which
`c / (c - 1)` is the product of `a / (a - 1)` and `b / (b - 1)`.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsCayley.lie_mem_maxGenEigenspace`: the brackets of the generalised
  eigenspaces.
* `LieAlgebra.BelavinDrinfeld.IsCayley.isSolvable_middle`: the sum of the generalised eigenspaces
  of values other than `0` and `1` is a solvable subalgebra.
-/

noncomputable section

open Module Module.End Submodule

namespace LieAlgebra.BelavinDrinfeld

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The conditions on the operator of a tensor for the classical Yang-Baxter equation, with the
form as the symmetric part. -/
structure IsCayley (B : LinearMap.BilinForm K L) (f : Module.End K L) : Prop where
  lie_map : ∀ x y, ⁅f x, f y⁆ = f (⁅f x, y⁆ + ⁅x, f y⁆ - ⁅x, y⁆)
  form_map : ∀ x y, B (f x) y + B x (f y) = B x y

namespace IsCayley

variable {B : LinearMap.BilinForm K L} {f : Module.End K L}

theorem shift_apply {a : K} {k : ℕ} {x : L} (hx : ((f - a • 1) ^ (k + 1)) x = 0) :
    ((f - a • 1) ^ k) (f x - a • x) = 0 := by
  rwa [pow_succ, Module.End.mul_apply] at hx

/-- Orthogonality: generalised eigenspaces pair only when the values add up to one. -/
theorem form_eq_zero_of_add_ne_one (hf : IsCayley B f) {a b : K} (hab : a + b ≠ 1) {x y : L}
    (hx : x ∈ f.maxGenEigenspace a) (hy : y ∈ f.maxGenEigenspace b) : B x y = 0 := by
  obtain ⟨i, hi⟩ := (mem_maxGenEigenspace f a x).mp hx
  obtain ⟨j, hj⟩ := (mem_maxGenEigenspace f b y).mp hy
  clear hx hy
  induction hn : i + j using Nat.strong_induction_on generalizing i j x y with
  | _ n ih =>
    subst hn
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
        have h1 := ih (i + (j + 1)) (by omega) i (shift_apply hi) (j + 1) hj rfl
        have h2 := ih (i + 1 + j) (by omega) (i + 1) hi j (shift_apply hj) rfl
        have h3 := hf.form_map x y
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          sub_eq_zero] at h1 h2
        rw [h1, h2, ← add_mul] at h3
        exact (mul_eq_zero.mp (show (a + b - 1) * B x y = 0 by
          rw [sub_mul, one_mul, h3, sub_self])).resolve_left (sub_ne_zero.mpr hab)

/-- The bracket of two generalised eigenvectors is killed by a power of the operator
`a b - (a + b - 1) f`. -/
theorem lie_mem_maxGenEigenspace_aux (hf : IsCayley B f) {a b : K} {x y : L}
    (hx : x ∈ f.maxGenEigenspace a) (hy : y ∈ f.maxGenEigenspace b) :
    ⁅x, y⁆ ∈ maxGenEigenspace ((a * b) • (1 : Module.End K L) - (a + b - 1) • f) 0 := by
  set P : Module.End K L := (a * b) • (1 : Module.End K L) - (a + b - 1) • f with hP
  set G := maxGenEigenspace P 0
  have hcomm : Commute f P :=
    ((Commute.one_right f).smul_right _).sub_right ((Commute.refl f).smul_right _)
  have hfG : ∀ z ∈ G, f z ∈ G := fun z hz ↦ mapsTo_maxGenEigenspace_of_comm hcomm.symm 0 hz
  obtain ⟨i, hi⟩ := (mem_maxGenEigenspace f a x).mp hx
  obtain ⟨j, hj⟩ := (mem_maxGenEigenspace f b y).mp hy
  clear hx hy
  induction hn : i + j using Nat.strong_induction_on generalizing i j x y with
  | _ n ih =>
    subst hn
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
        set x' := f x - a • x with hx'
        set y' := f y - b • y with hy'
        have h1 := ih (i + (j + 1)) (by omega) i (shift_apply hi) (j + 1) hj rfl
        have h2 := ih (i + 1 + j) (by omega) (i + 1) hi j (shift_apply hj) rfl
        have h3 := ih (i + j) (by omega) i (shift_apply hi) j (shift_apply hj) rfl
        have key : P ⁅x, y⁆ =
            f ⁅x', y⁆ + f ⁅x, y'⁆ - a • ⁅x, y'⁆ - b • ⁅x', y⁆ - ⁅x', y'⁆ := by
          have hfx : f x = a • x + x' := by rw [hx']; abel
          have hfy : f y = b • y + y' := by rw [hy']; abel
          have h := hf.lie_map x y
          rw [hfx, hfy] at h
          simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_sub, map_smul]
            at h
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
theorem lie_mem_maxGenEigenspace (hf : IsCayley B f) {a b c : K} (hab : a + b ≠ 1)
    (hc : c * (a + b - 1) = a * b) {x y : L}
    (hx : x ∈ f.maxGenEigenspace a) (hy : y ∈ f.maxGenEigenspace b) :
    ⁅x, y⁆ ∈ f.maxGenEigenspace c := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ 0 _).mp (lie_mem_maxGenEigenspace_aux hf hx hy)
  refine (mem_maxGenEigenspace f c _).mpr ⟨k, ?_⟩
  have hP : (a * b) • (1 : Module.End K L) - (a + b - 1) • f - (0 : K) • 1 =
      (-(a + b - 1)) • (f - c • (1 : Module.End K L)) := by
    rw [← hc]
    module
  rw [hP, smul_pow, LinearMap.smul_apply, smul_eq_zero] at hk
  exact hk.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr (sub_ne_zero.mpr hab)))

/-- Generalised eigenspaces whose values add up to one commute, unless the values are `0`, `1`. -/
theorem lie_eq_zero_of_add_eq_one (hf : IsCayley B f) {a b : K} (hab : a + b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) {x y : L}
    (hx : x ∈ f.maxGenEigenspace a) (hy : y ∈ f.maxGenEigenspace b) : ⁅x, y⁆ = 0 := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ 0 _).mp (lie_mem_maxGenEigenspace_aux hf hx hy)
  simpa [hab, smul_pow, ha, hb] using hk

variable (f) in
/-- The sum of the generalised eigenspaces of values other than `0` and `1`. -/
def middle : Submodule K L :=
  ⨆ a : {a : K // a ≠ 0 ∧ a ≠ 1}, f.maxGenEigenspace a

theorem mem_middle_of_mem {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) {x : L}
    (hx : x ∈ f.maxGenEigenspace a) : x ∈ middle f :=
  mem_iSup_of_mem (⟨a, ha0, ha1⟩ : {a : K // a ≠ 0 ∧ a ≠ 1}) hx

theorem lie_mem_middle (hf : IsCayley B f) {x y : L} (hx : x ∈ middle f) (hy : y ∈ middle f) :
    ⁅x, y⁆ ∈ middle f := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | mem a u hu =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add v w _ _ hv hw => rw [lie_add]; exact add_mem hv hw
    | mem b v hv =>
      by_cases hab : a.1 + b.1 = 1
      · simp [lie_eq_zero_of_add_eq_one hf hab a.2.1 b.2.1 hu hv]
      · have hne := sub_ne_zero.mpr hab
        refine mem_middle_of_mem ?_ ?_
          (lie_mem_maxGenEigenspace hf hab (div_mul_cancel₀ _ hne) hu hv)
        · exact div_ne_zero (mul_ne_zero a.2.1 b.2.1) hne
        · intro h
          rw [div_eq_one_iff_eq hne] at h
          have : (a.1 - 1) * (b.1 - 1) = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h' | h'
          exacts [a.2.2 (sub_eq_zero.mp h'), b.2.2 (sub_eq_zero.mp h')]

/-- The subalgebra of the values other than `0` and `1`. -/
def middleSubalgebra (hf : IsCayley B f) : LieSubalgebra K L where
  __ := middle f
  lie_mem' := lie_mem_middle hf

/-- The subalgebra of the values other than `0` and `1` is solvable: it is graded by the units
`a / (a - 1)`, which are different from one. -/
theorem isSolvable_middle [FiniteDimensional K L] (hf : IsCayley B f) :
    IsSolvable (middleSubalgebra hf) := by
  classical
  set M := middleSubalgebra hf
  let value : Kˣ → K := fun t ↦ (t : K) / ((t : K) - 1)
  let V : Kˣ → Submodule K M := fun t ↦
    if t = 1 then ⊥ else (f.maxGenEigenspace (value t)).comap M.toSubmodule.subtype
  have hVinj : ∀ t : Kˣ, t ≠ 1 → (t : K) - 1 ≠ 0 :=
    fun t ht ↦ sub_ne_zero.mpr fun h ↦ ht (Units.ext h)
  have hfin : {t : Kˣ | V t ≠ ⊥}.Finite := by
    refine Set.Finite.of_finite_image (f := value) ?_ ?_
    · refine (WellFoundedGT.finite_ne_bot_of_iSupIndep
        f.independent_maxGenEigenspace).subset ?_
      rintro _ ⟨t, ht, rfl⟩ h0
      by_cases h1 : t = 1
      · simp [V, h1] at ht
      · refine ht ((Submodule.eq_bot_iff _).mpr fun z hz ↦ M.toSubmodule.injective_subtype ?_)
        rw [map_zero]
        simpa only [V, h1, if_false, h0, Submodule.mem_comap, Submodule.mem_bot] using hz
    · intro s hs t ht hst
      have hs1 : s ≠ 1 := fun h ↦ hs (by simp [V, h])
      have ht1 : t ≠ 1 := fun h ↦ ht (by simp [V, h])
      simp only [value, div_eq_div_iff (hVinj s hs1) (hVinj t ht1)] at hst
      exact Units.ext (by linear_combination -hst)
  refine isSolvable_of_scalar_graded hfin.toFinset ?_ V ?_ ?_ ?_
  · simp [V]
  · intro t ht
    simpa using ht
  · intro s t x y hx hy
    by_cases hs : s = 1
    · simp only [V, hs, if_true, mem_bot] at hx
      simp [hx]
    by_cases ht : t = 1
    · simp only [V, ht, if_true, mem_bot] at hy
      simp [hy]
    simp only [V, hs, ht, if_false] at hx hy
    have hs' := hVinj s hs
    have ht' := hVinj t ht
    have hs0 : value s ≠ 0 := div_ne_zero s.ne_zero hs'
    have ht0 : value t ≠ 0 := div_ne_zero t.ne_zero ht'
    have hsum : value s + value t - 1 = ((s : K) * t - 1) / (((s : K) - 1) * ((t : K) - 1)) := by
      simp only [value]
      field_simp
      ring
    by_cases hst : s * t = 1
    · have hst' : (s : K) * t - 1 = 0 := by rw [← Units.val_mul, hst]; simp
      have h0 := lie_eq_zero_of_add_eq_one hf
        (sub_eq_zero.mp (by rw [hsum, hst', zero_div])) hs0 ht0 hx hy
      have : ⁅x, y⁆ = 0 := Subtype.ext h0
      simp [this]
    · simp only [V, hst, if_false]
      have hst' : (s : K) * t - 1 ≠ 0 := by
        simpa [sub_eq_zero] using fun h : (s : K) * t = 1 ↦ hst (Units.ext h)
      refine lie_mem_maxGenEigenspace hf (c := value (s * t)) ?_ ?_ hx hy
      · intro h
        rw [h, sub_self] at hsum
        exact div_ne_zero hst' (mul_ne_zero hs' ht') hsum.symm
      · rw [hsum]
        simp only [value, Units.val_mul]
        field_simp
  · refine (Submodule.map_injective_of_injective M.toSubmodule.injective_subtype) ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    refine le_antisymm (iSup_le fun t ↦ Submodule.map_subtype_le _ _) ?_
    change middle f ≤ _
    refine iSup_le fun a ↦ ?_
    have ha : a.1 / (a.1 - 1) ≠ 0 := div_ne_zero a.2.1 (sub_ne_zero.mpr a.2.2)
    set t : Kˣ := Units.mk0 _ ha
    have hne : (t : K) ≠ 1 := by
      rw [Units.val_mk0, ne_eq, div_eq_one_iff_eq (sub_ne_zero.mpr a.2.2)]
      intro h
      exact one_ne_zero (by linear_combination h : (1 : K) = 0)
    have ht : t ≠ 1 := fun h ↦ hne (by rw [h]; simp)
    have hval : value t = a.1 := by
      have := hVinj t ht
      simp only [value]
      rw [div_eq_iff this, Units.val_mk0]
      field_simp [sub_ne_zero.mpr a.2.2]
      ring
    refine le_trans ?_ (le_iSup (fun t ↦ (V t).map M.toSubmodule.subtype) t)
    intro x hx
    refine ⟨⟨x, mem_middle_of_mem a.2.1 a.2.2 hx⟩, ?_, rfl⟩
    simpa [V, ht, hval] using hx

end IsCayley

end LieAlgebra.BelavinDrinfeld
