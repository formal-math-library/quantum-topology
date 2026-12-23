/-
Elements of rank one in orders over a curve.
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.SplitAlgebras
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Elements of rank one

Let `A` be the ring of an affine curve over an algebraically closed field `k`, and `R` a finite
`A`-algebra whose fibres at the points of the curve are the algebra of matrices of degree `n` over
`k`.  The function field has no central simple algebras but algebras of matrices, so `R` has an
element that has rank at most one at every point and is not zero.

## Main results

* `TwistedModuli.exists_forall_rank_le_one`: **elements of rank one.**
-/

open Module TensorProduct CurveField Matrix

namespace TwistedModuli

/-- A matrix `X` has rank at most one if all products `X M X` are multiples of `X`. -/
theorem rank_le_one_of_mul_mul {k : Type*} [Field k] {n : ℕ} {X : Matrix (Fin n) (Fin n) k}
    (h : ∀ M, ∃ c : k, X * M * X = c • X) : X.rank ≤ 1 := by
  by_cases hX : X = 0
  · simp [hX]
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h0
    exact hX (Matrix.ext h0)
  obtain ⟨c, hc⟩ := h (single j i 1)
  have h1 (p q) : X p j * X i q = c * X p q := by
    have h2 := congrFun₂ hc p q
    rwa [mul_assoc, Matrix.mul_apply, Finset.sum_eq_single j, single_mul_apply_same, one_mul,
      Matrix.smul_apply, smul_eq_mul] at h2
    · intro b _ hb
      rw [single_mul_apply_of_ne _ _ _ _ _ hb, mul_zero]
    · simp
  have hc0 : c = X i j := mul_right_cancel₀ hij (h1 i j).symm
  have h2 : X = vecMulVec (fun p => X p j) fun q => c⁻¹ * X i q := Matrix.ext fun p q => by
    rw [vecMulVec_apply, mul_left_comm, h1, inv_mul_cancel_left₀ (hc0 ▸ hij)]
  rw [h2]
  exact rank_vecMulVec_le _ _

/-- **Orders over a curve with fibres the matrices have elements of rank one.** -/
theorem exists_forall_rank_le_one (k : Type*) {A R Z : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [IsDomain A] [Algebra k A] [IsCurveField k (FractionRing A)] [Ring R] [Algebra A R]
    [Module.Finite A R] {n : ℕ} [NeZero n] {v : Z → A →+* k}
    {φ : Z → R →+* Matrix (Fin n) (Fin n) k} (hv : ∀ a, (∀ z, v z a = 0) → a = 0)
    (hφ : ∀ r, (∀ z, φ z r = 0) → r = 0) (hs : ∀ z a, φ z (algebraMap A R a) = v z a • 1)
    (hsurj : ∀ z, Function.Surjective (φ z))
    (hscal : ∀ r, (∀ z, ∃ c : k, φ z r = c • 1) → ∃ a, algebraMap A R a = r)
    (hadj : ∀ r, ∃ r' a, r * r' = algebraMap A R a ∧ ∀ z, v z a = (φ z r).det) :
    ∃ r ≠ 0, ∀ z, (φ z r).rank ≤ 1 := by
  let K := FractionRing A
  let ι : R →ₐ[A] K ⊗[A] R := Algebra.TensorProduct.includeRight
  have hloc : IsLocalizedModule (nonZeroDivisors A) ι.toLinearMap :=
    inferInstanceAs (IsLocalizedModule _ (TensorProduct.mk A K R 1))
  -- the two-sided ideal of a nonzero element contains a nonzero function
  have key (r : R) (hr : r ≠ 0) : ∃ a ≠ 0, ∃ (p q : Fin n → R) (r' : R),
      (∑ l, p l * r * q l) * r' = algebraMap A R a := by
    obtain ⟨z, hz⟩ : ∃ z, φ z r ≠ 0 := by
      by_contra! h
      exact hr (hφ r h)
    obtain ⟨i, j, hij⟩ : ∃ i j, φ z r i j ≠ 0 := by
      by_contra! h
      exact hz (Matrix.ext h)
    choose p hp using fun l => hsurj z (single l i (φ z r i j)⁻¹)
    choose q hq using fun l => hsurj z (single j l 1)
    obtain ⟨r', a, h, ha⟩ := hadj (∑ l, p l * r * q l)
    refine ⟨a, fun h0 => ?_, p, q, r', h⟩
    have h1 : φ z (∑ l, p l * r * q l) = 1 := by
      simp only [map_sum, map_mul, hp, hq, single_mul_mul_single, inv_mul_cancel₀ hij, mul_one,
        sum_single_one]
    have h2 := ha z
    rw [h0, map_zero, h1, det_one] at h2
    exact zero_ne_one h2
  have hA (a : A) (ha : algebraMap A R a = 0) : a = 0 := hv a fun z => by
    have h := hs z a
    rw [ha, map_zero] at h
    simpa using congrFun₂ h.symm 0 0
  have htf : Module.IsTorsionFree A R := .of_smul_eq_zero fun a r h => by
    by_contra! h0
    obtain ⟨b, hb, p, q, r', h1⟩ := key r h0.2
    have h2 (l) : a • (p l * r * q l) = 0 := by
      rw [← smul_mul_assoc, ← mul_smul_comm, h, mul_zero, zero_mul]
    refine mul_ne_zero h0.1 hb (hA _ ?_)
    rw [map_mul, ← h1, ← Algebra.smul_def, ← smul_mul_assoc, Finset.smul_sum,
      Finset.sum_eq_zero fun l _ => h2 l, zero_mul]
  have hι : Function.Injective ι := fun x y h => by
    obtain ⟨c, hc⟩ := hloc.exists_of_eq h
    exact smul_right_injective _ (nonZeroDivisors.ne_zero c.2) hc
  have hmk (x : K ⊗[A] R) : ∃ (s : K) (r : R), s ≠ 0 ∧ s • x = ι r := by
    obtain ⟨⟨r, s⟩, h⟩ := hloc.surj x
    exact ⟨algebraMap A K s, r, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2,
      (algebraMap_smul K s.1 x).trans h⟩
  have : Nontrivial R := ⟨1, 0, fun h => one_ne_zero (hA 1 ((map_one _).trans h))⟩
  have : Nontrivial (K ⊗[A] R) := hι.nontrivial
  have : IsSimpleRing (K ⊗[A] R) := .of_eq_bot_or_eq_top fun I => by
    refine or_iff_not_imp_left.2 fun hI => ?_
    obtain ⟨x, hx, hx0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hI)
    obtain ⟨s, r, hs, hr⟩ := hmk x
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [map_zero] at hr
      exact hx0 ((smul_eq_zero.1 hr).resolve_left hs)
    obtain ⟨a, ha, p, q, r', h⟩ := key r hr0
    have h1 : ι r ∈ I := by
      rw [← hr, ← one_mul x, ← smul_mul_assoc]
      exact I.mul_mem_left _ _ hx
    have h2 : ι (algebraMap A R a) ∈ I := by
      rw [← h, map_mul, map_sum]
      refine I.mul_mem_right _ _ (sum_mem fun l _ => ?_)
      rw [map_mul, map_mul]
      exact I.mul_mem_right _ _ (I.mul_mem_left _ _ h1)
    have h3 : ι (algebraMap A R a) = algebraMap K _ (algebraMap A K a) := by
      rw [ι.commutes, IsScalarTower.algebraMap_apply A K]
    have ha' : algebraMap A K a ≠ 0 := by simpa using ha
    rw [← I.one_mem_iff]
    have h4 := I.mul_mem_left (algebraMap K _ (algebraMap A K a)⁻¹) _ (h3 ▸ h2)
    rwa [← map_mul, inv_mul_cancel₀ ha', map_one] at h4
  have : Algebra.IsCentral K (K ⊗[A] R) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨s, r, hs', hr⟩ := hmk x
    have h1 (r₁ : R) : r * r₁ = r₁ * r := hι <| by
      rw [map_mul, map_mul, ← hr, smul_mul_assoc, mul_smul_comm,
        Subalgebra.mem_center_iff.1 hx]
    obtain ⟨a, rfl⟩ := hscal r fun z => by
      obtain ⟨c, hc⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => by
        obtain ⟨r₁, h⟩ := hsurj z (single i j 1)
        have h2 := congrArg (φ z) (h1 r₁)
        rw [map_mul, map_mul, h] at h2
        exact h2.symm
      exact ⟨c, by rw [← hc, scalar_apply, smul_one_eq_diagonal]⟩
    refine Algebra.mem_bot.2 ⟨s⁻¹ * algebraMap A K a, ?_⟩
    rw [ι.commutes, IsScalarTower.algebraMap_apply A K] at hr
    rw [map_mul, ← hr, ← Algebra.smul_def, inv_smul_smul₀ hs']
  obtain ⟨m, hm, ⟨e⟩⟩ := exists_algEquiv_matrix_of_isCurveField k K (K ⊗[A] R)
  obtain ⟨s, r, hs', hr⟩ := hmk (e.symm (single 0 0 1))
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, smul_eq_zero, or_iff_right hs', EmbeddingLike.map_eq_zero_iff] at hr
    simpa using congrFun₂ hr 0 0
  -- the products of the element with others are multiples of it
  let f : R →ₗ[A] K :=
    { toFun := fun x => s * e (ι x) 0 0
      map_add' := fun x y => by rw [map_add, map_add, Matrix.add_apply, mul_add]
      map_smul' := fun a x => by
        rw [map_smul, ← algebraMap_smul K a (ι x), map_smul, Matrix.smul_apply, smul_eq_mul,
          mul_left_comm, RingHom.id_apply, Algebra.smul_def] }
  have hf (x : R) : ι (r * x * r) = f x • ι r := by
    have h : e.symm (single 0 0 1) * ι x * e.symm (single 0 0 1) =
        e (ι x) 0 0 • e.symm (single 0 0 1) := e.injective <| by
      rw [map_mul, map_mul, map_smul, e.apply_symm_apply, single_mul_mul_single, one_mul, mul_one,
        smul_single, smul_eq_mul, mul_one]
    rw [map_mul, map_mul, ← hr, smul_mul_assoc, smul_mul_smul_comm, h, smul_smul, smul_smul]
    congr 1
    change _ = s * _ * s
    ring
  obtain ⟨b, hb, hfb⟩ : ∃ b : A, b ≠ 0 ∧ ∀ x, ∃ a, algebraMap A K b * f x = algebraMap A K a := by
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := A) (M := R)
    classical
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
      (t.image f)
    refine ⟨b, nonZeroDivisors.ne_zero b.2, fun x => ?_⟩
    have hx : x ∈ Submodule.span A (t : Set R) := ht ▸ trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha⟩ := hb _ (Finset.mem_image_of_mem f hx)
      exact ⟨a, by rw [ha, Algebra.smul_def]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨a', ha'⟩ := hy
      exact ⟨a + a', by rw [map_add, mul_add, ha, ha', map_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c * a, by rw [map_smul, Algebra.smul_def, mul_left_comm, ha, map_mul]⟩
  refine ⟨b • r, smul_ne_zero hb hr0, fun z => rank_le_one_of_mul_mul fun M => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj z M
  obtain ⟨a, ha⟩ := hfb x
  refine ⟨v z a, ?_⟩
  have h1 : b • (r * x * r) = a • r := hι <| by
    rw [map_smul, map_smul, hf, ← algebraMap_smul K b, smul_smul, ha, algebraMap_smul]
  have h2 : b • r * x * b • r = algebraMap A R a * b • r := by
    rw [smul_mul_assoc, smul_mul_smul_comm, mul_smul, h1, smul_comm, Algebra.smul_def a]
  have h3 := congrArg (φ z) h2
  rwa [map_mul, map_mul, map_mul, hs, smul_one_mul] at h3

end TwistedModuli
