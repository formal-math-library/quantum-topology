/-
The enveloping algebra is spanned by the powers of the elements of the Lie algebra.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NoncommRing

/-!
# The powers of elements of a Lie algebra span its enveloping algebra

Over a commutative `ℚ`-algebra `k` every element of the enveloping algebra of a Lie algebra
is a combination of powers `x ^ j` of elements `x` of the Lie algebra
(`UniversalEnvelopingAlgebra.span_range_ι_pow`).  A product of `j + 1` elements is, up to
products of at most `j` of them, a combination of such powers: the coefficient of `t` in
`(x + t y) ^ (j + 1)` is `(j + 1) y x ^ j` up to shorter products, and it lies in the span of the
values at the rational numbers `t`.
-/

noncomputable section

namespace UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

/-- The span of the products of at most `d` elements of the Lie algebra. -/
def productSpan (d : ℕ) : Submodule k (UniversalEnvelopingAlgebra k g) :=
  Submodule.span k ((fun l : List g => (l.map (ι k)).prod) '' {l | l.length ≤ d})

/-- The span of the powers, with exponent at most `d`, of the elements of the Lie algebra. -/
def powerSpan (d : ℕ) : Submodule k (UniversalEnvelopingAlgebra k g) :=
  Submodule.span k ((fun p : g × ℕ => ι k p.1 ^ p.2) '' {p | p.2 ≤ d})

variable {k g}

/-- A power `x ^ j` with `j ≤ d` is a combination of products of at most `d` elements. -/
theorem pow_mem_productSpan (x : g) {j d : ℕ} (h : j ≤ d) : ι k x ^ j ∈ productSpan k g d :=
  Submodule.subset_span ⟨List.replicate j x, by simpa using h, by simp⟩

/-- Multiplying by an element of the Lie algebra adds one to the length of products. -/
theorem ι_mul_mem_productSpan (y : g) {d : ℕ} {a : UniversalEnvelopingAlgebra k g}
    (ha : a ∈ productSpan k g d) : ι k y * a ∈ productSpan k g (d + 1) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    exact Submodule.subset_span ⟨y :: l, by simpa using hl, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

/-- The coefficient of `X` in a power of `x + y X`. -/
theorem coeff_one_pow_sub_mem_productSpan (x y : g) (m : ℕ) :
    ((Polynomial.C (ι k x) + Polynomial.C (ι k y) * Polynomial.X) ^ (m + 1)).coeff 1 -
      (m + 1 : k) • (ι k y * ι k x ^ m) ∈ productSpan k g m := by
  induction m with
  | zero => simp
  | succ m ih =>
    set p : Polynomial (UniversalEnvelopingAlgebra k g) :=
      Polynomial.C (ι k x) + Polynomial.C (ι k y) * Polynomial.X with hp
    have h0 : ∀ n, (p ^ n).coeff 0 = ι k x ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [pow_succ', Polynomial.mul_coeff_zero, ihn, pow_succ']; simp [hp]
    have h1 : (p ^ (m + 1 + 1)).coeff 1 =
        ι k x * (p ^ (m + 1)).coeff 1 + ι k y * ι k x ^ (m + 1) := by
      rw [pow_succ', hp, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ← hp, h0]
    have hsum : ι k x * (p ^ (m + 1)).coeff 1 + ι k y * ι k x ^ (m + 1) -
          ((m + 1 : ℕ) + 1 : k) • (ι k y * ι k x ^ (m + 1)) =
        ι k x * ((p ^ (m + 1)).coeff 1 - (m + 1 : k) • (ι k y * ι k x ^ m)) +
          (m + 1 : k) • (ι k ⁅x, y⁆ * ι k x ^ m) := by
      rw [LieHom.map_lie, Ring.lie_def]
      simp only [pow_succ', Nat.cast_add, Nat.cast_one, add_smul, one_smul, mul_assoc, sub_mul,
        smul_sub, mul_sub, mul_add, mul_smul_comm]
      abel
    rw [h1, hsum]
    exact add_mem (ι_mul_mem_productSpan x ih) (Submodule.smul_mem _ _
      (ι_mul_mem_productSpan _ (pow_mem_productSpan x le_rfl)))

variable [Algebra ℚ k]

/-- Products of at most `d` elements are combinations of powers with exponent at most `d`. -/
theorem productSpan_le_powerSpan (d : ℕ) : productSpan k g d ≤ powerSpan k g d := by
  induction d with
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    exact Submodule.subset_span ⟨(0, 0), show (0 : ℕ) ≤ 0 from le_rfl, by simp⟩
  | succ d ih =>
    have hmono : powerSpan k g d ≤ powerSpan k g (d + 1) :=
      Submodule.span_mono (Set.image_mono fun p hp => Nat.le_succ_of_le hp)
    have key : ∀ (y x : g) (j : ℕ), j ≤ d → ι k y * ι k x ^ j ∈ powerSpan k g (d + 1) := by
      intro y x j hj
      rcases hj.lt_or_eq with hj' | rfl
      · exact hmono (ih (Submodule.subset_span
          ⟨y :: List.replicate j x, by simpa using hj', by simp⟩))
      set p : Polynomial (UniversalEnvelopingAlgebra k g) :=
        (Polynomial.C (ι k x) + Polynomial.C (ι k y) * Polynomial.X) ^ (j + 1) with hp
      have hc : p.coeff 1 ∈ powerSpan k g (j + 1) := by
        by_contra hc
        let _ : Module ℚ (UniversalEnvelopingAlgebra k g) := Module.compHom _ (algebraMap ℚ k)
        have : IsScalarTower ℚ k (UniversalEnvelopingAlgebra k g) :=
          ⟨fun q c a => (congrArg (· • a) (Algebra.smul_def q c)).trans (mul_smul _ _ _)⟩
        obtain ⟨L, hL, hLker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
          (p := (powerSpan k g (j + 1)).restrictScalars ℚ) hc inferInstance
        have heval : ∀ t : ℚ, (∑ i ∈ Finset.range (p.natDegree + 1),
            Polynomial.C (L (p.coeff i)) * Polynomial.X ^ i).eval t = 0 := by
          intro t
          obtain ⟨c, hc⟩ : ∃ c : k, c = algebraMap ℚ k t := ⟨_, rfl⟩
          have hmem : ι k (x + c • y) ^ (j + 1) ∈ powerSpan k g (j + 1) :=
            Submodule.subset_span ⟨(x + c • y, j + 1), show j + 1 ≤ j + 1 from le_rfl, rfl⟩
          have h0 : L (ι k (x + c • y) ^ (j + 1)) = 0 := by
            have := Submodule.mem_map_of_mem (f := L)
              (p := (powerSpan k g (j + 1)).restrictScalars ℚ) hmem
            rwa [hLker, Submodule.mem_bot] at this
          have hval : ι k (x + c • y) ^ (j + 1) =
              p.eval (algebraMap k (UniversalEnvelopingAlgebra k g) c) := by
            let E : Polynomial (UniversalEnvelopingAlgebra k g) →+*
                UniversalEnvelopingAlgebra k g :=
              Polynomial.eval₂RingHom' (RingHom.id _) (algebraMap k _ c) fun a =>
                (Algebra.commutes c a).symm
            show _ = E p
            have hC : ∀ a, E (Polynomial.C a) = a := fun a => Polynomial.eval₂_C _ _
            have hX : E Polynomial.X = algebraMap k _ c := Polynomial.eval₂_X _ _
            rw [hp, map_pow E, map_add E, map_mul E, hC, hC, hX, map_add, map_smul,
              Algebra.smul_def, Algebra.commutes]
          rw [hval, Polynomial.eval_eq_sum_range, map_sum] at h0
          simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          rw [← h0]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← map_pow, ← Algebra.commutes, ← Algebra.smul_def, hc, ← map_pow, algebraMap_smul,
            map_smul, smul_eq_mul, mul_comm]
        have : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
        have hzero := Polynomial.funext (q := (0 : Polynomial ℚ)) fun t => by
          rw [heval t, Polynomial.eval_zero]
        have h1 := congrArg (fun q => Polynomial.coeff q 1) hzero
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Polynomial.coeff_zero] at h1
        split_ifs at h1 with hr
        · exact hL h1
        · refine hc ?_
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hr; omega)]
          exact zero_mem _
      have hrest := hmono (ih (coeff_one_pow_sub_mem_productSpan (k := k) x y j))
      have hne : algebraMap ℚ k (j + 1 : ℚ)⁻¹ * (j + 1 : k) = 1 := by
        rw [show (j + 1 : k) = algebraMap ℚ k (j + 1 : ℚ) by simp, ← map_mul,
          inv_mul_cancel₀ (by exact_mod_cast j.succ_ne_zero), map_one]
      have h := sub_mem hc hrest
      rw [← hp, sub_sub_cancel] at h
      have h1 := Submodule.smul_mem _ (algebraMap ℚ k (j + 1 : ℚ)⁻¹) h
      rwa [smul_smul, hne, one_smul] at h1
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    rcases l with _ | ⟨y, l⟩
    · exact Submodule.subset_span ⟨(0, 0), Nat.zero_le _, by simp⟩
    have hl' : (l.map (ι k)).prod ∈ powerSpan k g d :=
      ih (Submodule.subset_span ⟨l, by simpa using hl, rfl⟩)
    show ((y :: l).map (ι k)).prod ∈ powerSpan k g (d + 1)
    rw [List.map_cons, List.prod_cons]
    generalize (l.map (ι k)).prod = a at hl' ⊢
    induction hl' using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨⟨x, j⟩, hj, rfl⟩ := ha
      exact key y x j hj
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

variable (k g) in
/-- **The powers of the elements of the Lie algebra span the enveloping algebra.** -/
theorem span_range_ι_pow :
    Submodule.span k (Set.range fun p : g × ℕ => ι k p.1 ^ p.2) = ⊤ := by
  refine eq_top_iff.mpr fun a _ => ?_
  have hadj : a ∈ Algebra.adjoin k (Set.range (ι k : g → UniversalEnvelopingAlgebra k g)) := by
    set C := Algebra.adjoin k (Set.range (ι k : g → UniversalEnvelopingAlgebra k g))
    let f : g →ₗ⁅k⁆ C :=
      { toFun := fun x => ⟨ι k x, Algebra.subset_adjoin ⟨x, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add (ι k) x y)
        map_smul' := fun r x => Subtype.ext (map_smul (ι k) r x)
        map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie (ι k) x y) }
    have h : C.val.comp (lift k f) = AlgHom.id k _ := hom_ext k (by ext x; simp [f])
    rw [← AlgHom.id_apply (R := k) a, ← h]
    exact (lift k f a).2
  have hgen : a ∈ Submodule.span k (Set.range fun l : List g => (l.map (ι k)).prod) := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hadj
    refine Submodule.span_mono (fun z hz => ?_) hadj
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hz
    choose x hx using hl
    exact ⟨l.pmap (fun y hy => x y hy) fun _ h => h, by
      simp [List.map_pmap, hx]⟩
  refine Submodule.span_le.mpr ?_ hgen
  rintro _ ⟨l, rfl⟩
  exact Submodule.span_mono (Set.image_subset_range _ _)
    (productSpan_le_powerSpan l.length
      (Submodule.subset_span ⟨l, show l.length ≤ l.length from le_rfl, rfl⟩))

end UniversalEnvelopingAlgebra

end
