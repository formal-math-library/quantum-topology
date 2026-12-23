import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The grading of a nilpotent element

Let `L` be a finite-dimensional Lie algebra in characteristic zero, `e` an element with nilpotent
bracket and `f` one with `⁅⁅e, f⁆, e⁆ = 2 • e`, and let `h = ⁅e, f⁆`.  On the centraliser of `e`
the bracket with `h` is diagonalisable with natural eigenvalues, at least `i` on the image of
`(ad e) ^ i`.  Hence all eigenvalues of the bracket with `h` are integers and the sum `p` of the
generalised eigenspaces of eigenvalue at least zero contains the centraliser of `e`, is its own
normaliser and does not depend on the choice of `f`; in presence of an invariant non-degenerate
form it is orthogonal to `e`, and `ad e` maps the part of weight zero onto that of weight two.
Completion of `f` to an `sl₂`-triple is not needed for this.

## Main results

* `LanglandsSpectral.centralizer_le_weightAtLeast`: the centraliser has natural weights.
* `LanglandsSpectral.exists_int_of_maxGenEigenspace_ne_bot`: the weights are bounded integers.
* `LanglandsSpectral.weightAtLeast_eq_of_lie_lie`: `p` depends on `e` alone.
* `LanglandsSpectral.map_weightAtLeast_zero_eq`: `⁅e, L_{≥0}⁆ = L_{≥2}`, and the same for every
  element of `L_{≥2}` with a centraliser of the same dimension.
-/

open Module Module.End

namespace LanglandsSpectral

variable (K : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The sum of the generalised eigenspaces of the bracket with `h` of integral eigenvalue at
least `i`. -/
noncomputable def weightAtLeast (h : L) (i : ℤ) : Submodule K L :=
  ⨆ (z : ℤ) (_ : i ≤ z), (LieAlgebra.ad K L h).maxGenEigenspace (z : K)

variable {K}

/-- A larger bound gives a smaller part. -/
theorem weightAtLeast_anti (h : L) {i j : ℤ} (hij : i ≤ j) :
    weightAtLeast K h j ≤ weightAtLeast K h i :=
  iSup₂_le fun z hz => le_iSup₂_of_le z (hij.trans hz) le_rfl

/-- An eigenspace of large weight lies in the part. -/
theorem maxGenEigenspace_le_weightAtLeast (h : L) {i z : ℤ} (hz : i ≤ z) :
    (LieAlgebra.ad K L h).maxGenEigenspace (z : K) ≤ weightAtLeast K h i :=
  le_iSup₂_of_le z hz le_rfl

/-- The bracket adds the bounds of the weights. -/
theorem lie_mem_weightAtLeast (h : L) {i j : ℤ} {x y : L} (hx : x ∈ weightAtLeast K h i)
    (hy : y ∈ weightAtLeast K h j) : ⁅x, y⁆ ∈ weightAtLeast K h (i + j) := by
  induction hx using Submodule.iSup_induction' with
  | mem z x hx =>
    induction hx using Submodule.iSup_induction' with
    | mem hz x hx =>
      induction hy using Submodule.iSup_induction' with
      | mem w y hy =>
        induction hy using Submodule.iSup_induction' with
        | mem hw y hy =>
          have := LieModule.lie_mem_maxGenEigenspace_toEnd hx hy
          rw [← Int.cast_add] at this
          exact maxGenEigenspace_le_weightAtLeast h (by omega) this
        | zero => simp
        | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [add_lie]; exact add_mem h₁ h₂
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_lie]; exact add_mem h₁ h₂

/-- The bracket with `h` preserves each part. -/
theorem lie_self_mem_weightAtLeast (h : L) {i : ℤ} {y : L} (hy : y ∈ weightAtLeast K h i) :
    ⁅h, y⁆ ∈ weightAtLeast K h i := by
  have h₀ : h ∈ (LieAlgebra.ad K L h).maxGenEigenspace ((0 : ℤ) : K) :=
    (mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩
  simpa using lie_mem_weightAtLeast h (maxGenEigenspace_le_weightAtLeast h le_rfl h₀) hy

section Centralizer

variable [CharZero K] {e f : L}

/-- On the centraliser of `e` the bracket with `⁅e, f⁆` moves the image of `(ad e) ^ i` into that
of `(ad e) ^ (i + 1)` after subtracting `i`. -/
theorem lie_sub_smul_mem_range_pow (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e) {i : ℕ} {v : L}
    (hv : v ∈ LinearMap.range (LieAlgebra.ad K L e ^ i)) (h0 : ⁅e, v⁆ = 0) :
    ⁅⁅e, f⁆, v⁆ - (i : K) • v ∈ LinearMap.range (LieAlgebra.ad K L e ^ (i + 1)) := by
  obtain ⟨w, rfl⟩ := hv
  set E := LieAlgebra.ad K L e with hE
  -- move the bracket with `f` through the powers of the bracket with `e`
  have hH : ∀ (m : ℕ) (x : L),
      ⁅⁅e, f⁆, (E ^ m) x⁆ = (E ^ m) ⁅⁅e, f⁆, x⁆ + (2 * m : K) • (E ^ m) x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hE, LieAlgebra.ad_apply,
        leibniz_lie, he, ih, lie_add, lie_smul, smul_lie, ← add_assoc,
        add_comm ((2 : K) • _) , add_assoc, ← add_smul]
      congr 2
      push_cast
      ring
  have key : ∀ (m : ℕ) (x : L), (E ^ (m + 1)) ⁅f, x⁆ = ⁅f, (E ^ (m + 1)) x⁆ +
      ((m + 1 : ℕ) : K) • (⁅⁅e, f⁆, (E ^ m) x⁆ - (m : K) • (E ^ m) x) := by
    intro m
    induction m with
    | zero =>
      intro x
      simp only [hE, zero_add, pow_one, pow_zero, LieAlgebra.ad_apply, Module.End.one_apply,
        Nat.cast_one, Nat.cast_zero, zero_smul, sub_zero, one_smul]
      rw [leibniz_lie e f x, add_comm]
    | succ m ih =>
      intro x
      rw [pow_succ' E (m + 1), Module.End.mul_apply, ih, Module.End.mul_apply]
      have h1 : ∀ y : L, E ⁅f, y⁆ = ⁅⁅e, f⁆, y⁆ + ⁅f, E y⁆ := fun y => leibniz_lie e f y
      have h2 : E ⁅⁅e, f⁆, (E ^ m) x⁆ =
          ⁅⁅e, f⁆, (E ^ (m + 1)) x⁆ - (2 : K) • (E ^ (m + 1)) x := by
        rw [pow_succ', Module.End.mul_apply]
        change ⁅e, ⁅⁅e, f⁆, (E ^ m) x⁆⁆ =
          ⁅⁅e, f⁆, ⁅e, (E ^ m) x⁆⁆ - (2 : K) • ⁅e, (E ^ m) x⁆
        rw [leibniz_lie ⁅e, f⁆ e, he, smul_lie, add_sub_cancel_left]
      have h3 : E ((E ^ m) x) = (E ^ (m + 1)) x := by rw [pow_succ', Module.End.mul_apply]
      rw [map_add, h1, map_smul, map_sub, map_smul, h2, h3]
      push_cast
      module
  refine ⟨((i + 1 : ℕ) : K)⁻¹ • ⁅f, w⁆, ?_⟩
  have hw : (E ^ (i + 1)) w = 0 := by
    rw [pow_succ', Module.End.mul_apply]
    exact h0
  rw [map_smul, key, hw, lie_zero, zero_add,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 i.succ_ne_zero)]

/-- An element of the centraliser of `e` in the image of `(ad e) ^ i` is a sum of eigenvectors in
the centraliser of natural eigenvalues from `i` on and below the nilpotency order of `ad e`. -/
theorem mem_iSup_eigenspace_of_lie_eq_zero (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e) {n : ℕ}
    (hn : LieAlgebra.ad K L e ^ n = 0) {i : ℕ} {v : L}
    (hv : v ∈ LinearMap.range (LieAlgebra.ad K L e ^ i)) (h0 : ⁅e, v⁆ = 0) :
    v ∈ ⨆ (j : ℕ) (_ : i ≤ j ∧ j < n),
      (LieAlgebra.ad K L ⁅e, f⁆).eigenspace (j : K) ⊓ LinearMap.ker (LieAlgebra.ad K L e) := by
  set H := LieAlgebra.ad K L ⁅e, f⁆
  set Z := LinearMap.ker (LieAlgebra.ad K L e) with hZ
  induction hk : n - i using Nat.strong_induction_on generalizing i v with
  | _ k ih =>
    by_cases hin : i < n
    · have hr := lie_sub_smul_mem_range_pow he hv h0
      have h0' : ⁅e, ⁅⁅e, f⁆, v⁆ - (i : K) • v⁆ = 0 := by
        rw [lie_sub, lie_smul, h0, smul_zero, sub_zero, leibniz_lie, h0, lie_zero, add_zero,
          ← lie_skew e, he, neg_lie, smul_lie, h0, smul_zero, neg_zero]
      have hw := ih _ (by omega) hr h0' rfl
      have hle : (⨆ (j : ℕ) (_ : i + 1 ≤ j ∧ j < n), H.eigenspace (j : K) ⊓ Z) ≤
          ⨆ (j : ℕ) (_ : i ≤ j ∧ j < n), H.eigenspace (j : K) ⊓ Z :=
        iSup₂_le fun j hj => le_iSup₂_of_le j ⟨by omega, hj.2⟩ le_rfl
      have hw' : ∃ u ∈ ⨆ (j : ℕ) (_ : i + 1 ≤ j ∧ j < n), H.eigenspace (j : K) ⊓ Z,
          H u - (i : K) • u = ⁅⁅e, f⁆, v⁆ - (i : K) • v := by
        generalize ⁅⁅e, f⁆, v⁆ - (i : K) • v = w at hw
        induction hw using Submodule.iSup_induction' with
        | mem j x hx =>
          induction hx using Submodule.iSup_induction' with
          | mem hj x hx =>
            refine ⟨((j : K) - i)⁻¹ • x, Submodule.smul_mem _ _
              (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hx)), ?_⟩
            obtain ⟨hx, -⟩ := hx
            rw [SetLike.mem_coe, mem_eigenspace_iff] at hx
            rw [map_smul, hx, smul_comm (i : K), ← smul_sub, ← sub_smul,
              inv_smul_smul₀ (sub_ne_zero.2 (Nat.cast_injective.ne (by omega)))]
          | zero => exact ⟨0, zero_mem _, by simp⟩
          | add x y _ _ hx hy =>
            obtain ⟨u, hu, rfl⟩ := hx
            obtain ⟨v, hv, rfl⟩ := hy
            exact ⟨u + v, add_mem hu hv, by rw [map_add, smul_add]; abel⟩
        | zero => exact ⟨0, zero_mem _, by simp⟩
        | add x y _ _ hx hy =>
          obtain ⟨u, hu, rfl⟩ := hx
          obtain ⟨v, hv, rfl⟩ := hy
          exact ⟨u + v, add_mem hu hv, by rw [map_add, smul_add]; abel⟩
      obtain ⟨u, hu, huv⟩ := hw'
      have hi : v - u ∈ H.eigenspace (i : K) := by
        rw [mem_eigenspace_iff, map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub]
        exact huv.symm
      rw [← sub_add_cancel v u]
      have huZ : u ∈ Z := (iSup₂_le fun _ _ => inf_le_right : _ ≤ Z) hu
      exact add_mem (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem ⟨le_rfl, hin⟩
        ⟨hi, sub_mem h0 huZ⟩)) (hle hu)
    · obtain ⟨w, rfl⟩ := hv
      rw [pow_eq_zero_of_le (not_lt.1 hin) hn, LinearMap.zero_apply]
      exact zero_mem _

/-- An element of the centraliser of `e` in the image of `(ad e) ^ i` has weights at least `i`. -/
theorem mem_weightAtLeast_of_lie_eq_zero (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e)
    (hnil : IsNilpotent (LieAlgebra.ad K L e)) {i : ℕ} {v : L}
    (hv : v ∈ LinearMap.range (LieAlgebra.ad K L e ^ i)) (h0 : ⁅e, v⁆ = 0) :
    v ∈ weightAtLeast K ⁅e, f⁆ i := by
  obtain ⟨n, hn⟩ := hnil
  refine (iSup₂_le fun j hj => ?_ : _ ≤ weightAtLeast K ⁅e, f⁆ i)
    (mem_iSup_eigenspace_of_lie_eq_zero he hn hv h0)
  refine inf_le_left.trans (le_trans ?_
    (maxGenEigenspace_le_weightAtLeast _ (z := (j : ℤ)) (by omega)))
  rw [Int.cast_natCast]
  exact eigenspace_le_maxGenEigenspace

/-- **The centraliser of `e` has natural weights.** -/
theorem centralizer_le_weightAtLeast (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e)
    (hnil : IsNilpotent (LieAlgebra.ad K L e)) :
    LinearMap.ker (LieAlgebra.ad K L e) ≤ weightAtLeast K ⁅e, f⁆ 0 :=
  fun v hv => mem_weightAtLeast_of_lie_eq_zero he hnil (i := 0) ⟨v, rfl⟩ hv

omit [CharZero K] in
/-- The bracket with `e` raises the weight by two. -/
theorem lie_mem_maxGenEigenspace_add_two (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e) {a : K} {v : L}
    (hv : v ∈ (LieAlgebra.ad K L ⁅e, f⁆).maxGenEigenspace a) :
    ⁅e, v⁆ ∈ (LieAlgebra.ad K L ⁅e, f⁆).maxGenEigenspace (a + 2) := by
  rw [add_comm]
  refine LieModule.lie_mem_maxGenEigenspace_toEnd ?_ hv
  exact eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 he)

/-- **The weights are integers**, and bounded by the nilpotency order of `ad e`. -/
theorem exists_int_of_maxGenEigenspace_ne_bot (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e) {n : ℕ}
    (hn : LieAlgebra.ad K L e ^ n = 0) {a : K}
    (ha : (LieAlgebra.ad K L ⁅e, f⁆).maxGenEigenspace a ≠ ⊥) :
    ∃ z : ℤ, a = z ∧ -(2 * (n : ℤ)) ≤ z ∧ z < n := by
  set H := LieAlgebra.ad K L ⁅e, f⁆
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  set E := LieAlgebra.ad K L e with hE
  obtain ⟨m, hm0, hm1⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun j => (E ^ j) v = 0) (by simpa using hv0) ⟨n, by rw [hn, LinearMap.zero_apply]⟩
  have hmn : m < n := by
    by_contra hge
    exact hm0 (by rw [pow_eq_zero_of_le (not_lt.1 hge) hn, LinearMap.zero_apply])
  have hmem : ∀ j : ℕ, (E ^ j) v ∈ H.maxGenEigenspace (a + 2 * j) := by
    intro j
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      exact lie_mem_maxGenEigenspace_add_two he ih
  have h0 : ⁅e, (E ^ m) v⁆ = 0 := by
    rw [pow_succ', Module.End.mul_apply] at hm1
    exact hm1
  have hsup := mem_iSup_eigenspace_of_lie_eq_zero he hn (i := m) ⟨v, rfl⟩ h0
  obtain ⟨j, hj, hja⟩ : ∃ j : ℕ, j < n ∧ a + 2 * m = j := by
    by_contra! hcon
    have hle : (⨆ (j : ℕ) (_ : m ≤ j ∧ j < n),
        H.eigenspace (j : K) ⊓ LinearMap.ker E) ≤
          ⨆ (b : K) (_ : b ≠ a + 2 * m), H.maxGenEigenspace b :=
      iSup₂_le fun j hj => le_iSup₂_of_le (j : K) (hcon j hj.2).symm
        (inf_le_left.trans eigenspace_le_maxGenEigenspace)
    exact hm0 (Submodule.disjoint_def.1 ((independent_maxGenEigenspace H) (a + 2 * m)) _ (hmem m)
      (hle hsup))
  refine ⟨(j : ℤ) - 2 * m, ?_, by omega, by omega⟩
  push_cast
  rw [← hja]
  ring

variable [IsAlgClosed K] [FiniteDimensional K L]

/-- The generalised eigenspaces of integral weight are everything. -/
theorem iSup_int_maxGenEigenspace_eq_top (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e)
    (hnil : IsNilpotent (LieAlgebra.ad K L e)) :
    ⨆ z : ℤ, (LieAlgebra.ad K L ⁅e, f⁆).maxGenEigenspace (z : K) = ⊤ := by
  obtain ⟨n, hn⟩ := hnil
  rw [eq_top_iff, ← iSup_maxGenEigenspace_eq_top (LieAlgebra.ad K L ⁅e, f⁆)]
  refine iSup_le fun a => ?_
  by_cases ha : (LieAlgebra.ad K L ⁅e, f⁆).maxGenEigenspace a = ⊥
  · rw [ha]; exact bot_le
  · obtain ⟨z, rfl, -, -⟩ := exists_int_of_maxGenEigenspace_ne_bot he hn ha
    exact le_iSup (fun z : ℤ => (LieAlgebra.ad K L ⁅e, f⁆).maxGenEigenspace (z : K)) z

/-- **The part of natural weights is its own normaliser**: already the bracket with `h` detects
it. -/
theorem mem_weightAtLeast_zero_of_lie_self_mem (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e)
    (hnil : IsNilpotent (LieAlgebra.ad K L e)) {x : L}
    (hx : ⁅⁅e, f⁆, x⁆ ∈ weightAtLeast K ⁅e, f⁆ 0) : x ∈ weightAtLeast K ⁅e, f⁆ 0 := by
  set H := LieAlgebra.ad K L ⁅e, f⁆ with hH
  set p := weightAtLeast K ⁅e, f⁆ 0
  -- split off the part of negative weight, on which the bracket with `h` is injective
  let q : Submodule K L := ⨆ (z : ℤ) (_ : z < 0), H.maxGenEigenspace (z : K)
  have htop : p ⊔ q = ⊤ := by
    rw [eq_top_iff, ← iSup_int_maxGenEigenspace_eq_top he hnil]
    refine iSup_le fun z => ?_
    rcases le_or_gt 0 z with hz | hz
    · exact le_sup_of_le_left (maxGenEigenspace_le_weightAtLeast _ hz)
    · exact le_sup_of_le_right (le_iSup₂_of_le z hz le_rfl)
  have hpq : Disjoint p q :=
    ((independent_maxGenEigenspace H).comp (f := fun z : ℤ => (z : K))
      Int.cast_injective).disjoint_biSup_biSup
      (Set.disjoint_left.2 fun z (h₁ : 0 ≤ z) (h₂ : z < 0) => not_lt.2 h₁ h₂)
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := x))
  rw [lie_add] at hx
  have hHw : H w ∈ p := (Submodule.add_mem_iff_right _ (lie_self_mem_weightAtLeast _ hy)).1 hx
  have hq : ∀ u ∈ q, H u ∈ q := fun u hu => by
    induction hu using Submodule.iSup_induction' with
    | mem z u hu =>
      induction hu using Submodule.iSup_induction' with
      | mem hz u hu =>
        exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz
          (mapsTo_maxGenEigenspace_of_comm rfl _ hu))
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  have hHw0 : H w = 0 := Submodule.disjoint_def.1 hpq _ hHw (hq w hw)
  have hw0 : w ∈ p := maxGenEigenspace_le_weightAtLeast _ (le_refl 0)
    (eigenspace_le_maxGenEigenspace
      (mem_eigenspace_iff.2 (by rw [Int.cast_zero, zero_smul]; exact hHw0)))
  exact add_mem hy hw0

/-- **The part of natural weights does not depend on `f`.** -/
theorem weightAtLeast_le_of_lie_lie {f' : L} (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e)
    (he' : ⁅⁅e, f'⁆, e⁆ = (2 : K) • e) (hnil : IsNilpotent (LieAlgebra.ad K L e)) :
    weightAtLeast K ⁅e, f'⁆ 0 ≤ weightAtLeast K ⁅e, f⁆ 0 := by
  set h := ⁅e, f⁆
  set h' := ⁅e, f'⁆
  set p := weightAtLeast K h 0
  -- the difference has positive weight
  have hd : h' - h ∈ weightAtLeast K h 1 := by
    refine mem_weightAtLeast_of_lie_eq_zero he hnil (i := 1) ⟨f' - f, ?_⟩ ?_
    · simp [h, h']
    · rw [← lie_skew, sub_lie, he, he', sub_self, neg_zero]
  let d := h' - h
  have hh' : ∀ x : L, ⁅h', x⁆ = ⁅h, x⁆ + ⁅d, x⁆ := fun x => by
    rw [← add_lie, add_sub_cancel]
  have hstab : ∀ (i : ℤ), ∀ x ∈ weightAtLeast K h i, ⁅h', x⁆ ∈ weightAtLeast K h i := by
    intro i x hx
    rw [hh']
    exact add_mem (lie_self_mem_weightAtLeast h hx)
      (weightAtLeast_anti h (by omega) (lie_mem_weightAtLeast h hd hx))
  -- a weight of `h'` on a vector whose weights are at least `i`
  have key : ∀ (m : ℕ) (i : ℤ), -(i : ℤ) ≤ m → ∀ (z : ℤ), 0 ≤ z → ∀ x ∈ weightAtLeast K h i,
      x ∈ (LieAlgebra.ad K L h').maxGenEigenspace (z : K) → x ∈ p := by
    intro m
    induction m with
    | zero => exact fun i hi z hz x hx _ => weightAtLeast_anti h (by omega) hx
    | succ m ih =>
      intro i hi z hz x hx hxz
      by_cases hi0 : 0 ≤ i
      · exact weightAtLeast_anti h hi0 hx
      refine ih (i + 1) (by omega) z hz x ?_ hxz
      obtain ⟨N, hN⟩ := (mem_maxGenEigenspace _ _ _).1 hxz
      -- one step: split off weight `i`
      have hsplit : ∀ y ∈ weightAtLeast K h i, ∃ y₀ ∈ (LieAlgebra.ad K L h).maxGenEigenspace
          (i : K), y - y₀ ∈ weightAtLeast K h (i + 1) := by
        intro y hy
        have hy' : y ∈ (LieAlgebra.ad K L h).maxGenEigenspace (i : K) ⊔
            weightAtLeast K h (i + 1) := by
          refine (iSup₂_le fun w hw => ?_ : weightAtLeast K h i ≤ _) hy
          rcases hw.eq_or_lt with rfl | hw'
          · exact le_sup_left
          · exact le_sup_of_le_right (maxGenEigenspace_le_weightAtLeast h (by omega))
        obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.1 hy'
        exact ⟨y₀, hy₀, by rwa [add_sub_cancel_left]⟩
      obtain ⟨x₀, hx₀, hx₁⟩ := hsplit x hx
      let B := LieAlgebra.ad K L h' - (z : K) • (1 : Module.End K L)
      let C := LieAlgebra.ad K L h - (z : K) • (1 : Module.End K L)
      have hB : ∀ y, B y = ⁅h', y⁆ - (z : K) • y := fun y => by simp [B]
      have hC : ∀ y, C y = ⁅h, y⁆ - (z : K) • y := fun y => by simp [C]
      have hBi : ∀ y ∈ weightAtLeast K h (i + 1), B y ∈ weightAtLeast K h (i + 1) := fun y hy => by
        rw [hB]
        exact sub_mem (hstab _ y hy) (Submodule.smul_mem _ _ hy)
      have hCi : ∀ y ∈ (LieAlgebra.ad K L h).maxGenEigenspace (i : K),
          C y ∈ (LieAlgebra.ad K L h).maxGenEigenspace (i : K) := fun y hy => by
        rw [hC]
        exact sub_mem (mapsTo_maxGenEigenspace_of_comm rfl _ hy) (Submodule.smul_mem _ _ hy)
      have hpow : ∀ N : ℕ, (B ^ N) x - (C ^ N) x₀ ∈ weightAtLeast K h (i + 1) ∧
          (C ^ N) x₀ ∈ (LieAlgebra.ad K L h).maxGenEigenspace (i : K) := by
        intro N
        induction N with
        | zero => exact ⟨by simpa using hx₁, by simpa using hx₀⟩
        | succ N ihN =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          refine ⟨?_, hCi _ ihN.2⟩
          have hdx : ⁅d, (C ^ N) x₀⁆ ∈ weightAtLeast K h (i + 1) := by
            rw [add_comm i]
            exact lie_mem_weightAtLeast h hd (maxGenEigenspace_le_weightAtLeast h le_rfl ihN.2)
          have : B ((B ^ N) x) - C ((C ^ N) x₀) =
              B ((B ^ N) x - (C ^ N) x₀) + ⁅d, (C ^ N) x₀⁆ := by
            rw [map_sub, hB ((C ^ N) x₀), hC, hh']
            abel
          rw [this]
          exact add_mem (hBi _ ihN.1) hdx
      obtain ⟨hsub, hmemC⟩ := hpow N
      have hxN : (B ^ N) x = 0 := hN
      rw [hxN, zero_sub, Submodule.neg_mem_iff] at hsub
      have hdis : Disjoint ((LieAlgebra.ad K L h).maxGenEigenspace (i : K))
          (weightAtLeast K h (i + 1)) :=
        ((independent_maxGenEigenspace (LieAlgebra.ad K L h)).comp (f := fun w : ℤ => (w : K))
          Int.cast_injective).disjoint_biSup (y := {w | i + 1 ≤ w}) (by simp)
      have hC0 : (C ^ N) x₀ = 0 := Submodule.disjoint_def.1 hdis _ hmemC hsub
      have hz0 : x₀ = 0 := Submodule.disjoint_def.1
        (disjoint_genEigenspace (LieAlgebra.ad K L h)
          (Int.cast_injective.ne (show i ≠ z by omega)) ⊤ ⊤) _ hx₀
        ((mem_maxGenEigenspace _ _ _).2 ⟨N, hC0⟩)
      rwa [hz0, sub_zero] at hx₁
  obtain ⟨n, hn⟩ := hnil
  have htop : weightAtLeast K h (-(2 * (n : ℤ))) = ⊤ := by
    rw [eq_top_iff, ← iSup_maxGenEigenspace_eq_top (LieAlgebra.ad K L h)]
    refine iSup_le fun a => ?_
    by_cases ha : (LieAlgebra.ad K L h).maxGenEigenspace a = ⊥
    · rw [ha]; exact bot_le
    · obtain ⟨z, rfl, hz, -⟩ := exists_int_of_maxGenEigenspace_ne_bot he hn ha
      exact maxGenEigenspace_le_weightAtLeast h hz
  exact iSup₂_le fun z hz x hx =>
    key (2 * n) (-(2 * (n : ℤ))) (by simp) z hz x (htop ▸ Submodule.mem_top) hx

/-- The part of natural weights depends only on `e`. -/
theorem weightAtLeast_eq_of_lie_lie {f' : L} (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e)
    (he' : ⁅⁅e, f'⁆, e⁆ = (2 : K) • e) (hnil : IsNilpotent (LieAlgebra.ad K L e)) :
    weightAtLeast K ⁅e, f'⁆ 0 = weightAtLeast K ⁅e, f⁆ 0 :=
  le_antisymm (weightAtLeast_le_of_lie_lie he he' hnil) (weightAtLeast_le_of_lie_lie he' he hnil)

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] in
/-- An automorphism carries the generalised eigenspaces of an element to those of its image. -/
theorem map_mem_maxGenEigenspace (g : L ≃ₗ⁅K⁆ L) {h x : L} {a : K}
    (hx : x ∈ (LieAlgebra.ad K L h).maxGenEigenspace a) :
    g x ∈ (LieAlgebra.ad K L (g h)).maxGenEigenspace a := by
  obtain ⟨N, hN⟩ := (mem_maxGenEigenspace _ _ _).1 hx
  refine (mem_maxGenEigenspace _ _ _).2 ⟨N, ?_⟩
  have hmap : ∀ y, g ((LieAlgebra.ad K L h - a • (1 : Module.End K L)) y) =
      (LieAlgebra.ad K L (g h) - a • (1 : Module.End K L)) (g y) := fun y => by
    change (g : L →ₗ⁅K⁆ L) (⁅h, y⁆ - a • y) = ⁅g h, g y⁆ - a • g y
    rw [map_sub, map_smul, LieHom.map_lie]
    rfl
  have hit : ∀ (n : ℕ) y, g (((LieAlgebra.ad K L h - a • (1 : Module.End K L)) ^ n) y) =
      ((LieAlgebra.ad K L (g h) - a • (1 : Module.End K L)) ^ n) (g y) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro y; rw [pow_succ, pow_succ, Module.End.mul_apply, ih, hmap]; rfl
  rw [← hit, hN]
  exact map_zero (g : L →ₗ⁅K⁆ L).toLinearMap

/-- An automorphism that fixes `e` keeps the part of natural weights. -/
theorem map_weightAtLeast_of_fixes (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e)
    (hnil : IsNilpotent (LieAlgebra.ad K L e)) (g : L ≃ₗ⁅K⁆ L) (hg : g e = e) :
    (weightAtLeast K ⁅e, f⁆ 0).map (g : L →ₗ⁅K⁆ L).toLinearMap = weightAtLeast K ⁅e, f⁆ 0 := by
  have hgh : g ⁅e, f⁆ = ⁅e, g f⁆ := by rw [LieEquiv.map_lie, hg]
  have he' : ⁅⁅e, g f⁆, e⁆ = (2 : K) • e := by
    calc ⁅⁅e, g f⁆, e⁆ = ⁅g ⁅e, f⁆, g e⁆ := by rw [hgh, hg]
      _ = g ⁅⁅e, f⁆, e⁆ := (LieEquiv.map_lie g _ _).symm
      _ = (2 : K) • g e := by rw [he]; exact map_smul (g : L →ₗ⁅K⁆ L).toLinearMap _ _
      _ = (2 : K) • e := by rw [hg]
  conv_rhs => rw [← weightAtLeast_eq_of_lie_lie he he' hnil]
  simp only [weightAtLeast, Submodule.map_iSup]
  refine iSup_congr fun z => iSup_congr fun _ => le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hgh]
    exact map_mem_maxGenEigenspace g hx
  · intro x hx
    refine ⟨g.symm x, ?_, g.apply_symm_apply x⟩
    have := map_mem_maxGenEigenspace g.symm hx
    rwa [← hgh, LieEquiv.symm_apply_apply] at this

section Form

variable (B : LinearMap.BilinForm K L) (hB : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] in
include hB in
/-- Eigenspaces of weights that are not opposite are orthogonal for an invariant form. -/
theorem apply_eq_zero_of_maxGenEigenspace (h : L) {a b : K} (hab : a + b ≠ 0) {x y : L}
    (hx : x ∈ (LieAlgebra.ad K L h).maxGenEigenspace a)
    (hy : y ∈ (LieAlgebra.ad K L h).maxGenEigenspace b) : B x y = 0 := by
  set H := LieAlgebra.ad K L h with hH
  have hskew : ∀ u v, B (H u) v = -B u (H v) := fun u v => by
    rw [hH, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew, map_neg, LinearMap.neg_apply, hB]
  obtain ⟨n, hn⟩ := (mem_maxGenEigenspace _ _ _).1 hx
  obtain ⟨m, hm⟩ := (mem_maxGenEigenspace _ _ _).1 hy
  induction hk : n + m using Nat.strong_induction_on generalizing n m x y with
  | _ k ih =>
    obtain rfl | n := n
    · simp only [pow_zero, Module.End.one_apply] at hn
      simp [hn]
    obtain rfl | m := m
    · simp only [pow_zero, Module.End.one_apply] at hm
      simp [hm]
    have hx' : B (H x - a • x) y = 0 := by
      refine ih (n + (m + 1)) (by omega)
        (sub_mem (mapsTo_maxGenEigenspace_of_comm rfl _ hx) (Submodule.smul_mem _ _ hx)) hy n ?_
        (m + 1) hm rfl
      rw [pow_succ, Module.End.mul_apply] at hn
      simpa using hn
    have hy' : B x (H y - b • y) = 0 := by
      refine ih ((n + 1) + m) (by omega) hx
        (sub_mem (mapsTo_maxGenEigenspace_of_comm rfl _ hy) (Submodule.smul_mem _ _ hy)) (n + 1) hn
        m ?_ rfl
      rw [pow_succ, Module.End.mul_apply] at hm
      simpa using hm
    have := hskew x y
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hx' hy'
    have hz : (a + b) * B x y = 0 := by linear_combination this - hx' - hy'
    exact (mul_eq_zero.1 hz).resolve_left hab

omit [FiniteDimensional K L] [IsAlgClosed K] in
include hB in
/-- The part of natural weights is orthogonal to `e`. -/
theorem apply_eq_zero_of_mem_weightAtLeast_zero (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e) {x : L}
    (hx : x ∈ weightAtLeast K ⁅e, f⁆ 0) : B x e = 0 := by
  induction hx using Submodule.iSup_induction' with
  | mem z x hx =>
    induction hx using Submodule.iSup_induction' with
    | mem hz x hx =>
      refine apply_eq_zero_of_maxGenEigenspace B hB _ (b := (2 : K)) ?_ hx
        (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 he))
      exact_mod_cast (by omega : z + 2 ≠ 0)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

include hB in
/-- **`ad e` maps each part of natural weight onto that of weight two more.** -/
theorem exists_lie_eq_of_mem_maxGenEigenspace (hnd : B.Nondegenerate) (hrefl : B.IsRefl)
    (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e) (hnil : IsNilpotent (LieAlgebra.ad K L e)) {z : ℤ}
    (hz0 : 0 ≤ z) {y : L}
    (hy : y ∈ (LieAlgebra.ad K L ⁅e, f⁆).maxGenEigenspace ((z : K) + 2)) :
    ∃ x ∈ (LieAlgebra.ad K L ⁅e, f⁆).maxGenEigenspace (z : K), ⁅e, x⁆ = y := by
  set H := LieAlgebra.ad K L ⁅e, f⁆
  have hsplit : ∀ (a : K) (x : L), ∃ x₀ ∈ H.maxGenEigenspace a,
      x - x₀ ∈ ⨆ (b : K) (_ : b ≠ a), H.maxGenEigenspace b := by
    intro a x
    have hx : x ∈ H.maxGenEigenspace a ⊔ ⨆ (b : K) (_ : b ≠ a), H.maxGenEigenspace b := by
      refine (iSup_le fun b => ?_ : (⨆ b, H.maxGenEigenspace b) ≤ _)
        (by rw [iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top)
      by_cases hb : b = a
      · subst hb; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le b hb le_rfl)
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨x₀, hx₀, by rwa [add_sub_cancel_left]⟩
  have hortho : ∀ (a : K) (u v : L), u ∈ H.maxGenEigenspace a →
      v ∈ (⨆ (b : K) (_ : b ≠ -a), H.maxGenEigenspace b) → B v u = 0 := by
    intro a u v hu hv
    induction hv using Submodule.iSup_induction' with
    | mem b v hv =>
      induction hv using Submodule.iSup_induction' with
      | mem hb v hv =>
        exact apply_eq_zero_of_maxGenEigenspace B hB _
          (fun h0 => hb (eq_neg_of_add_eq_zero_left h0)) hv hu
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  let W : Submodule K L := (H.maxGenEigenspace (z : K)).map (LieAlgebra.ad K L e)
  suffices y ∈ W from this
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl W]
  intro v hv
  -- only the component of opposite weight matters, and it commutes with `e`
  obtain ⟨v₀, hv₀, hv₁⟩ := hsplit (-((z : K) + 2)) v
  have hzero : ⁅e, v₀⁆ = 0 := by
    refine hnd.2 _ fun x => ?_
    obtain ⟨x₀, hx₀, hx₁⟩ := hsplit (z : K) x
    have hev : ⁅e, v₀⁆ ∈ H.maxGenEigenspace (-(z : K)) := by
      have := lie_mem_maxGenEigenspace_add_two he hv₀
      rwa [show -((z : K) + 2) + 2 = -(z : K) by ring] at this
    have h₁ : B ⁅e, x₀⁆ v = 0 := hv _ ⟨x₀, hx₀, rfl⟩
    have h₂ : B ⁅e, x₀⁆ (v - v₀) = 0 :=
      hrefl _ _ (hortho _ _ _ (lie_mem_maxGenEigenspace_add_two he hx₀) hv₁)
    rw [map_sub, h₁, zero_sub, neg_eq_zero, ← lie_skew, map_neg, LinearMap.neg_apply, hB,
      neg_eq_zero] at h₂
    rw [← sub_add_cancel x x₀, map_add, LinearMap.add_apply, h₂, add_zero]
    exact hortho _ _ _ hev (by rwa [neg_neg])
  have hv00 : v₀ = 0 := by
    refine Submodule.disjoint_def.1 ((independent_maxGenEigenspace H) _) _ hv₀ ?_
    refine (iSup₂_le fun w hw => le_iSup₂_of_le (w : K) ?_ le_rfl :
      weightAtLeast K ⁅e, f⁆ 0 ≤ _) (centralizer_le_weightAtLeast he hnil hzero)
    exact_mod_cast (by omega : w ≠ -(z + 2))
  rw [hv00, sub_zero] at hv₁
  exact hortho _ _ _ hy hv₁

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] in
/-- The bracket with an element of weight at least two takes natural weights into weights at
least two. -/
theorem lie_mem_weightAtLeast_two {h e' x : L} (he' : e' ∈ weightAtLeast K h 2)
    (hx : x ∈ weightAtLeast K h 0) : ⁅e', x⁆ ∈ weightAtLeast K h 2 :=
  lie_mem_weightAtLeast h (i := 2) (j := 0) he' hx

include hB in
/-- **`ad e` maps the part of natural weights onto that of weights at least two.** -/
theorem map_weightAtLeast_zero_eq (hnd : B.Nondegenerate) (hrefl : B.IsRefl)
    (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e) (hnil : IsNilpotent (LieAlgebra.ad K L e)) :
    (weightAtLeast K ⁅e, f⁆ 0).map (LieAlgebra.ad K L e) = weightAtLeast K ⁅e, f⁆ 2 := by
  refine le_antisymm ?_ (iSup₂_le fun z hz y hy => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    refine lie_mem_weightAtLeast_two (maxGenEigenspace_le_weightAtLeast _ le_rfl ?_) hx
    rw [Int.cast_ofNat]
    exact eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 he)
  · obtain ⟨x, hx, rfl⟩ := exists_lie_eq_of_mem_maxGenEigenspace B hB hnd hrefl he hnil
      (show (0 : ℤ) ≤ z - 2 by omega) (by push_cast; rwa [sub_add_cancel])
    exact ⟨x, maxGenEigenspace_le_weightAtLeast _ (by omega) hx, rfl⟩

include hB in
/-- **An element of weight at least two with centraliser of the same dimension as that of `e`
maps the natural weights onto the weights at least two.** -/
theorem map_weightAtLeast_zero_eq_of_finrank_ker (hnd : B.Nondegenerate) (hrefl : B.IsRefl)
    (he : ⁅⁅e, f⁆, e⁆ = (2 : K) • e) (hnil : IsNilpotent (LieAlgebra.ad K L e)) {e' : L}
    (he' : e' ∈ weightAtLeast K ⁅e, f⁆ 2)
    (hdim : finrank K (LinearMap.ker (LieAlgebra.ad K L e')) ≤
      finrank K (LinearMap.ker (LieAlgebra.ad K L e))) :
    (weightAtLeast K ⁅e, f⁆ 0).map (LieAlgebra.ad K L e') = weightAtLeast K ⁅e, f⁆ 2 := by
  set p := weightAtLeast K ⁅e, f⁆ 0
  have hle : p.map (LieAlgebra.ad K L e') ≤ weightAtLeast K ⁅e, f⁆ 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact lie_mem_weightAtLeast_two he' hx
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [← map_weightAtLeast_zero_eq B hB hnd hrefl he hnil]
  change finrank K (p.map (LieAlgebra.ad K L e)) ≤ finrank K (p.map (LieAlgebra.ad K L e'))
  have hrk : ∀ a : L, finrank K (p.map (LieAlgebra.ad K L a)) +
      finrank K (LinearMap.ker ((LieAlgebra.ad K L a).domRestrict p)) = finrank K p := fun a => by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_add_finrank_ker _
  have hker : ∀ a : L, LinearMap.ker ((LieAlgebra.ad K L a).domRestrict p) =
      (LinearMap.ker (LieAlgebra.ad K L a)).comap p.subtype := fun a => rfl
  have h₁ := hrk e
  have h₂ := hrk e'
  rw [hker] at h₁ h₂
  have h₃ : finrank K ((LinearMap.ker (LieAlgebra.ad K L e')).comap p.subtype) ≤
      finrank K (LinearMap.ker (LieAlgebra.ad K L e')) := by
    rw [(Submodule.equivMapOfInjective p.subtype Subtype.val_injective
      ((LinearMap.ker (LieAlgebra.ad K L e')).comap p.subtype)).finrank_eq]
    exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
  have h₄ : finrank K ((LinearMap.ker (LieAlgebra.ad K L e)).comap p.subtype) =
      finrank K (LinearMap.ker (LieAlgebra.ad K L e)) :=
    (Submodule.comapSubtypeEquivOfLe (centralizer_le_weightAtLeast he hnil)).finrank_eq
  omega

end Form

end Centralizer

end LanglandsSpectral
