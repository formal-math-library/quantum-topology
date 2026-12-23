/-
The elements of the Weyl group of a torus that fix a hyperplane.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylReflections
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.Reflections
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The reflections of the Weyl group

Let a torus of a connected group have a root decomposition.  An element of its Weyl group, other
than the unit, that fixes a hyperplane of the Lie algebra of the torus is the reflection of a root.

## Main results

* `HopfAlgebra.RootDecomposition.exists_eq_rootReflection`: only the roots give reflections.
-/

noncomputable section

open Module

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]

omit [CharZero k] in
variable (k) in
/-- There is an integral point of the Lie algebra of the torus at which no differential of finitely
many given characters vanishes. -/
theorem exists_integral_forall_ne_zero [Module.Finite ℤ X] {ι : Type*} [Finite ι] {χ : ι → X}
    (hχ : ∀ i, χ i ≠ 0) :
    ∃ y, ∀ i, ∃ n : ℤ, n ≠ 0 ∧ characterDifferential (k := k) (χ i) y = n := by
  obtain ⟨l, hl⟩ : ∃ l : Dual ℤ X, ∀ i, l (χ i) ≠ 0 := by
    by_contra! hcon
    have := Fintype.ofFinite ι
    obtain ⟨i, -, hi⟩ := Submodule.exists_finiteIndex_of_cover (s := Finset.univ)
      (p := fun i ↦ LinearMap.ker (Dual.eval ℤ X (χ i))) (Set.eq_univ_of_forall fun l ↦ by
        simpa using hcon l)
    refine hχ i ((forall_dual_apply_eq_zero_iff ℤ _).1 fun l ↦ ?_)
    have h := AddSubgroup.nsmul_index_mem (LinearMap.ker (Dual.eval ℤ X (χ i))).toAddSubgroup l
    have h0 : (LinearMap.ker (Dual.eval ℤ X (χ i))).toAddSubgroup.index • l (χ i) = 0 := by
      simpa using h
    exact (smul_eq_zero.1 h0).resolve_left hi.index_ne_zero
  exact ⟨torusVector k X ((Int.castAddHom k).comp l.toAddMonoidHom),
    fun i ↦ ⟨l (χ i), hl i, characterDifferential_torusVector _ _⟩⟩

/-- The Lie algebra of a torus is finite-dimensional. -/
instance finiteDimensional_lie_torus [Module.Finite ℤ X] :
    FiniteDimensional k (PointDerivation k (AddMonoidAlgebra k X)) :=
  Module.Finite.equiv (torusLieEquiv (Module.Free.chooseBasis ℤ X)).symm

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include F in
/-- **Only the roots give reflections in the Weyl group.** -/
theorem RootDecomposition.exists_eq_rootReflection [Finite ι] [ConnectedSpace (PrimeSpectrum H)]
    {σ : torusWeylGroup φ} (h1 : σ ≠ 1) {a : Dual k (PointDerivation k (AddMonoidAlgebra k X))}
    (ha : ∀ x, a x = 0 → σ • x = x) :
    ∃ i, ∀ x, σ • x =
      x - characterDifferential (R.root i) x • torusVector k X (corootMap k R i) := by
  have := finite_torusWeylGroup F.surjective
  let α (i : ι) : Dual k (PointDerivation k (AddMonoidAlgebra k X)) :=
    characterDifferential (R.root i)
  -- the translates of the roots
  have hr (i : ι) (m : ℕ) : ∃ j, ∀ x, α i (σ ^ m • x) = α j x := by
    obtain ⟨j, hj⟩ := F.exists_root_comp_eq (σ ^ m).2 i
    exact ⟨j, LinearMap.congr_fun hj⟩
  choose r hr using hr
  have hsum (i : ι) (x : PointDerivation k (AddMonoidAlgebra k X)) :
      α i (∑ m ∈ Finset.range (orderOf σ), σ ^ m • x) =
        characterDifferential (∑ m ∈ Finset.range (orderOf σ), R.root (r i m)) x := by
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    simp only [map_sum, hr, α, characterDifferential_torusVector]
  -- the translates of some root add up to zero
  obtain ⟨i, hi⟩ : ∃ i, ∑ m ∈ Finset.range (orderOf σ), R.root (r i m) = 0 := by
    by_contra! hne
    obtain ⟨y, hy⟩ := exists_integral_forall_ne_zero k hne
    refine h1 (Subtype.ext (F.eq_one_of_fixes_regular σ.2
      (y := ∑ m ∈ Finset.range (orderOf σ), σ ^ m • y) (fun i ↦ ?_) ?_))
    · obtain ⟨q, hq, hqy⟩ := hy i
      exact ⟨q, hq, (hsum i y).trans hqy⟩
    · change σ • ∑ m ∈ Finset.range (orderOf σ), σ ^ m • y = _
      rw [Finset.smul_sum]
      simp only [← mul_smul, ← pow_succ']
      have h2 := Finset.sum_range_succ' (fun m ↦ σ ^ m • y) (orderOf σ)
      rw [Finset.sum_range_succ, pow_orderOf_eq_one, pow_zero] at h2
      exact (add_right_cancel h2).symm
  have hsum0 (x : PointDerivation k (AddMonoidAlgebra k X)) :
      ∑ m ∈ Finset.range (orderOf σ), α i (σ ^ m • x) = 0 := by
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    rw [← map_sum, hsum, hi, characterDifferential_torusVector, map_zero]
  -- so the hyperplane is the one on which the root vanishes
  have hn : (orderOf σ : k) ≠ 0 := Nat.cast_ne_zero.2 (orderOf_pos σ).ne'
  have hker (x) (hx : a x = 0) : α i x = 0 := by
    have hpow (m : ℕ) : σ ^ m • x = x := by
      induction m with
      | zero => rw [pow_zero, one_smul]
      | succ m ih => rw [pow_succ, mul_smul, ha x hx, ih]
    have h2 := hsum0 x
    simp only [hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hn
  set h := torusVector k X (corootMap k R i)
  have h2 : α i h = 2 := characterDifferential_root_coroot k R i
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (by
    have := mem_span_of_iInf_ker_le_ker (L := fun _ : Unit ↦ a) (K := α i) fun x hx ↦
      hker x (by simpa using hx)
    rwa [Set.range_const] at this : α i ∈ k ∙ a)
  have hfix (x) (hx : α i x = 0) : σ • x = x := by
    refine ha x ((mul_eq_zero.1 (?_ : t * a x = 0)).resolve_left fun h0 ↦ ?_)
    · rw [← hx, ← ht]; rfl
    · rw [← ht, h0, zero_smul, LinearMap.zero_apply] at h2
      exact two_ne_zero h2.symm
  -- it multiplies the root by an integer over two, so by minus one
  obtain ⟨y, hy⟩ : ∃ y, σ • h = y := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℤ, α i y = p := by
    have h3 := hr i 1 h
    rw [pow_one, hy] at h3
    exact ⟨_, h3.trans (characterDifferential_torusVector _ _)⟩
  have hσ (x) : σ • x = x + (α i x / 2) • (y - h) := by
    have h3 := hfix (x - (α i x / 2) • h) (by rw [map_sub, map_smul, h2, smul_eq_mul]; ring)
    rw [smul_sub, smul_comm, hy, sub_eq_iff_eq_add] at h3
    rw [h3]
    module
  have hα (m : ℕ) (x) : α i (σ ^ m • x) = (p / 2) ^ m * α i x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_smul, hσ (σ ^ m • x), map_add, LinearMap.map_smul, map_sub, hp, h2, ih,
        smul_eq_mul]
      ring
  have hp2 : p = -2 := by
    have h3 : (p : k) ^ orderOf σ = 2 ^ orderOf σ := by
      have := hα (orderOf σ) h
      rw [pow_orderOf_eq_one, one_smul, h2, eq_comm, mul_eq_right₀ two_ne_zero, div_pow] at this
      exact (div_eq_one_iff_eq (pow_ne_zero _ two_ne_zero)).1 this
    have h4 : p ^ orderOf σ = 2 ^ orderOf σ := by exact_mod_cast h3
    have h5 : p.natAbs = 2 := by
      have := congrArg Int.natAbs h4
      rw [Int.natAbs_pow, Int.natAbs_pow] at this
      exact Nat.pow_left_injective (orderOf_pos σ).ne' this
    obtain rfl | rfl := Int.natAbs_eq_iff.1 h5
    · have := hsum0 h
      simp only [hα, h2] at this
      simp [hn] at this
    · rfl
  -- the product with the reflection of the root is unipotent of finite order
  obtain ⟨s, hs, hsx⟩ := F.exists_rootReflection_mem i
  have hmul (m : ℕ) (x) : (σ * ⟨s, hs⟩) ^ m • x = x - (m * α i x / 2) • (y + h) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsx' (x) : (⟨s, hs⟩ : torusWeylGroup φ) • x = x - α i x • h := hsx x
      rw [pow_succ', mul_smul, ih, mul_smul, hsx', hσ]
      simp only [map_sub, map_add, map_smul, hp, h2, hp2, smul_eq_mul]
      push_cast
      module
  have h4 : y + h = 0 := by
    have := hmul (orderOf (σ * ⟨s, hs⟩)) h
    rw [pow_orderOf_eq_one, one_smul, eq_comm, sub_eq_self, h2,
      mul_div_cancel_right₀ _ two_ne_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (orderOf_pos _).ne')
  refine ⟨i, fun x ↦ ?_⟩
  rw [hσ, eq_neg_of_add_eq_zero_left h4]
  module

include F in
open FurtherTheory.GinzburgKazhdan in
/-- **The reflections of the roots** on the linear forms of the Lie algebra of the torus. -/
theorem RootDecomposition.exists_isReflectionFamily [Finite ι] [ConnectedSpace (PrimeSpectrum H)] :
    ∃ s : ι → torusWeylGroup φ, IsReflectionFamily
      (Representation.ofDistribMulAction k (torusWeylGroup φ)
        (PointDerivation k (AddMonoidAlgebra k X))).dual s
      (fun i ↦ Dual.eval k _ (torusVector k X (corootMap k R i)))
      (fun i ↦ characterDifferential (R.root i)) := by
  choose s hs hsx using F.exists_rootReflection_mem
  let s' (i : ι) : torusWeylGroup φ := ⟨s i, hs i⟩
  have hsx' (i x) : s' i • x =
    x - characterDifferential (R.root i) x • torusVector k X (corootMap k R i) := hsx i x
  have hinv (i) : (s' i)⁻¹ = s' i := by
    refine inv_eq_of_mul_eq_one_left (Subtype.ext (LinearEquiv.ext fun x ↦ ?_))
    change s' i • s' i • x = x
    rw [hsx', hsx', map_sub, map_smul, characterDifferential_root_coroot, smul_eq_mul]
    module
  refine ⟨s', fun i l ↦ LinearMap.ext fun x ↦ ?_, characterDifferential_root_coroot k R,
    fun {w a} hw ha ↦ ?_⟩
  · change l ((s' i)⁻¹ • x) = _
    rw [hinv, hsx', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Dual.eval_apply,
      smul_eq_mul, smul_eq_mul, mul_comm]
  · obtain ⟨i, hi⟩ := F.exists_eq_rootReflection (inv_ne_one.2 hw) (a := a) fun x hx ↦ by
      rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff k]
      intro l
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (ha l)
      have h := LinearMap.congr_fun ht x
      rw [LinearMap.smul_apply, hx, smul_zero] at h
      rw [map_sub]
      exact h.symm
    refine ⟨i, inv_injective (Subtype.ext (LinearEquiv.ext fun x ↦ ?_))⟩
    rw [hinv]
    exact (hi x).trans (hsx' i x).symm

end HopfAlgebra
