import Canon.Lemmas.HandleCalculus.Proofs.Gompf.OddForm.Determinant
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.OddForm.NormDeterminant
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.UnimodularGram
import Mathlib.RingTheory.Localization.Submodule

/-!
# Forms over the double cover that unwraps a loop

Two loops `x`, `y` act by anticommuting units. On the double cover that unwraps `y`, the loop `x`
acts by a unit `t`, on the other sheet by `-t`, and the square of `y` by a unit `c`. Consider a
hermitian matrix over the Laurent polynomials in `t` and `c` that is the Gram matrix of elements
`x i`, and of their images under `y`, in a module with a perfect form. Its determinant is a product
of norms of quaternions, up to a unit, and this determines the constant term modulo sixteen.

## Main results

* `HandleCalculus.Gompf.sum_augmentation_mul_eq_zero`: a hermitian matrix that is hyperbolic modulo
  two and has such a determinant has Arf invariant zero.
* `HandleCalculus.Gompf.exists_associated_squareInner_det`: the determinant of a Gram matrix is the
  product of a norm of quaternions with its inversion.
* `exists_ring_sum_mul_eq_zero`: both results together, with the rings that they need.
-/

open LaurentPolynomial Module Submodule Matrix
open scoped Polynomial

namespace HandleCalculus.Gompf

/-- The augmentation modulo two. -/
noncomputable def augmentation : BiLaurent →+* ZMod 2 :=
  eval₂ (eval₂ (Int.castRingHom (ZMod 2)) 1) 1

theorem augmentation_invertBoth (a : BiLaurent) : augmentation (invertBoth a) = augmentation a := by
  refine DFunLike.congr_fun (f := augmentation.comp (invertBoth : BiLaurent →+* BiLaurent))
    (ringHom_ext_int ?_ ?_) a
  · rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, invertBoth_C_T]
    simp [augmentation]
  · rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, invertBoth_T]
    simp [augmentation]

/-- The change of the sign of the inner variable is trivial modulo two. -/
theorem two_dvd_negInner_sub (a : BiLaurent) : 2 ∣ negInner a - a := by
  obtain ⟨b, d, rfl⟩ := exists_eq_squareInner_add a
  exact ⟨-(C (T 1) * squareInner d), by rw [negInner_add]; ring⟩

theorem augmentation_negInner (a : BiLaurent) : augmentation (negInner a) = augmentation a := by
  obtain ⟨b, hb⟩ := two_dvd_negInner_sub a
  rw [← sub_eq_zero, ← map_sub, hb, map_mul, map_ofNat, (by decide : (2 : ZMod 2) = 0), zero_mul]

/-- On elements fixed by the inversion the augmentation is the constant term modulo two. -/
theorem augmentation_eq_constantTerm {a : BiLaurent} (ha : invertBoth a = a) :
    augmentation a = constantTerm a := by
  obtain ⟨w, hw⟩ := exists_eq_constantTerm_add ha
  nth_rw 1 [hw]
  rw [map_add, map_add, augmentation_invertBoth, map_intCast, add_assoc, CharTwo.add_self_eq_zero,
    add_zero]

/-- A unit fixed by the inversion is a sign. -/
theorem eq_one_or_of_isUnit {u : BiLaurent} (hu : IsUnit u) (h : invertBoth u = u) :
    u = 1 ∨ u = -1 := by
  obtain ⟨a, q, ha, rfl⟩ := exists_eq_C_mul_T_of_isUnit hu
  obtain ⟨n, p, hn, rfl⟩ := exists_eq_C_mul_T_of_isUnit ha
  refine mul_self_eq_one_iff.1 ?_
  nth_rw 2 [← h]
  rw [invertBoth_monomial]
  calc _ = C (C (n * n) * (T p * T (-p))) * (T q * T (-q)) := by
        simp only [map_mul]
        ring
    _ = 1 := by
      rw [Int.isUnit_mul_self hn, ← T_add, ← T_add, add_neg_cancel, add_neg_cancel]
      simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a map that is linear over the quadratic extension, with the blocks `A` and `B`. -/
noncomputable def laurentBlocks (A B : Matrix ι ι BiLaurent) : Matrix (ι ⊕ ι) (ι ⊕ ι) BiLaurent :=
  fromBlocks A B ((T 1 : BiLaurent) • B.map negInner) (A.map negInner)

/-- Both automorphisms fix the determinant of a hermitian matrix over the quadratic extension. -/
theorem map_det_laurentBlocks {A B : Matrix ι ι BiLaurent} (hA : ∀ i j, invertBoth (A i j) = A j i)
    (hB : ∀ i j, invertBoth (B i j) = T 1 * negInner (B j i)) :
    invertBoth (laurentBlocks A B).det = (laurentBlocks A B).det ∧
      negInner (laurentBlocks A B).det = (laurentBlocks A B).det := by
  constructor
  · rw [RingEquiv.map_det, ← det_transpose (laurentBlocks A B), laurentBlocks]
    refine congrArg det (Matrix.ext ?_)
    rintro (i | i) (j | j)
    all_goals simp only [RingEquiv.mapMatrix_apply, map_apply, transpose_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
    · exact hA i j
    · exact hB i j
    · rw [map_mul, ← negInner_invertBoth, hB, map_mul, negInner_negInner, negInner_T, invertBoth_T,
        ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
    · rw [← negInner_invertBoth, hA]
  · let N := fromBlocks A ((T 1 : BiLaurent) • B) (B.map negInner) (A.map negInner)
    have h1 : negInner.mapMatrix (laurentBlocks A B) =
        N.submatrix (Equiv.sumComm ι ι) (Equiv.sumComm ι ι) := by
      refine Matrix.ext ?_
      rintro (i | i) (j | j)
      all_goals simp [N, laurentBlocks, negInner_negInner, negInner_T]
    have h2 : (fromBlocks 1 0 0 ((T 1 : BiLaurent) • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) BiLaurent) * N =
        laurentBlocks A B * fromBlocks 1 0 0 ((T 1 : BiLaurent) • 1) := by
      simp [N, laurentBlocks, fromBlocks_multiply]
    have h3 := congrArg det h2
    rw [det_mul, det_mul, mul_comm] at h3
    rw [RingEquiv.map_det, h1, det_submatrix_equiv_self]
    refine mul_right_cancel₀ ?_ h3
    rw [det_fromBlocks_zero₂₁, det_one, one_mul, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (isUnit_T 1).ne_zero

/-- The constant term of the determinant of a hermitian matrix that is hyperbolic modulo two, up to
units. -/
theorem constantTerm_det_laurentBlocks {A B : Matrix (ι ⊕ ι) (ι ⊕ ι) BiLaurent}
    {k l : ι → BiLaurent} (hA : ∀ i j, invertBoth (A i j) = A j i)
    (hB : ∀ i j, invertBoth (B i j) = T 1 * negInner (B j i))
    (hk : ∀ i, A (.inl i) (.inl i) = 2 * k i) (hl : ∀ i, A (.inr i) (.inr i) = 2 * l i)
    (hAk : ∀ i j, 2 ∣ A (.inl i) (.inl j)) (hAl : ∀ i j, 2 ∣ A (.inr i) (.inr j))
    (hu : ∀ i, ∃ b, 2 ∣ A (.inl i) (.inr i) * b - 1)
    (hAkl : ∀ i j, i ≠ j → 2 ∣ A (.inl i) (.inr j)) (hB2 : ∀ i j, 2 ∣ B i j) :
    4 ∣ (laurentBlocks A B).det - 1 ∧ 16 ∣ constantTerm (laurentBlocks A B).det - 1 -
      8 * ∑ i, constantTerm (k i) * constantTerm (l i) := by
  choose p q hpq using fun i ↦ exists_modTwo_eq (hu i).choose_spec
  let w : ι ⊕ ι → BiLaurent := Sum.elim 1 fun i ↦ C (T (p i)) * T (q i)
  have hw : ∀ i, w i * invertBoth (w i) = 1 := by
    rintro (i | i)
    · simp [w]
    · exact monomial_mul_invertBoth (p i) (q i)
  let A' : Matrix (ι ⊕ ι) (ι ⊕ ι) BiLaurent := .of fun i j ↦ w i * A i j * invertBoth (w j)
  let B' : Matrix (ι ⊕ ι) (ι ⊕ ι) BiLaurent :=
    .of fun i j ↦ w i * B i j * invertBoth (negInner (w j))
  have h1 : (laurentBlocks A' B').det = (laurentBlocks A B).det := by
    let v : (ι ⊕ ι) ⊕ (ι ⊕ ι) → BiLaurent := Sum.elim w (negInner ∘ w)
    have h2 : laurentBlocks A' B' =
        diagonal v * laurentBlocks A B * diagonal (invertBoth ∘ v) := by
      refine Matrix.ext fun i j ↦ ?_
      rw [mul_diagonal, diagonal_mul]
      obtain i | i := i <;> obtain j | j := j
      all_goals simp only [laurentBlocks, A', B', v, of_apply, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply, map_apply, Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, map_mul, negInner_invertBoth,
        negInner_negInner]
      ring
    have h3 : ∀ i, v i * (invertBoth ∘ v) i = 1 := by
      rintro (i | i)
      · exact hw i
      · simp only [v, Sum.elim_inr, Function.comp_apply]
        rw [← negInner_invertBoth, ← map_mul, hw, map_one]
    rw [h2, det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm,
      ← Finset.prod_mul_distrib, Fintype.prod_eq_one _ h3, one_mul]
  rw [← h1]
  refine constantTerm_det (σ := negInner.toRingHom) (τ := invertBoth.toRingHom)
    (fun a h ↦ (mul_eq_zero.1 h).resolve_left two_ne_zero) negInner_negInner invertBoth_invertBoth
    (negInner_T 1) (fun a ↦ by
      obtain ⟨b, d, rfl⟩ := exists_eq_squareInner_add a
      exact ⟨squareInner b, (congrArg (_ + ·) (negInner_add b d)).trans (by ring)⟩)
    constantTerm constantTerm_one constantTerm_invertBoth constantTerm_negInner
    two_dvd_constantTerm_sq_sub (fun _ _ ↦ two_dvd_constantTerm_mul_sub)
    two_dvd_constantTerm_mul_negInner (fun _ _ ↦ two_dvd_constantTerm_mul_invertBoth) A' B' k l
    (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
    (fun i j ↦ ?_) fun i j ↦ ?_
  · change invertBoth (w i * A i j * invertBoth (w j)) = w j * A j i * invertBoth (w i)
    rw [map_mul, map_mul, hA, invertBoth_invertBoth]
    ring
  · change invertBoth (w i * B i j * invertBoth (negInner (w j))) =
      T 1 * negInner (w j * B j i * invertBoth (negInner (w i)))
    rw [map_mul, map_mul, hB, invertBoth_invertBoth, map_mul, map_mul, negInner_invertBoth,
      negInner_negInner]
    ring
  · exact (mul_right_comm _ _ _).trans (by rw [hw, one_mul, hk])
  · exact (mul_right_comm _ _ _).trans (by rw [hw, one_mul, hl])
  · exact ((hAk i j).mul_left _).mul_right _
  · exact ((hAl i j).mul_left _).mul_right _
  · split_ifs with hij
    · subst hij
      rw [← modTwo_eq_zero, map_sub, sub_eq_zero]
      change modTwo (w (.inl i) * A (.inl i) (.inr i) * invertBoth (w (.inr i))) = _
      rw [map_mul, map_mul, hpq, ← map_mul, ← map_mul]
      refine congrArg modTwo ?_
      rw [← hw (.inr i)]
      simp [w]
    · rw [sub_zero]
      exact ((hAkl i j hij).mul_left _).mul_right _
  · exact ((hB2 i j).mul_left _).mul_right _

/-- **Theorem.** Let `A` and `B` be the blocks of a hermitian matrix over the quadratic extension
that is hyperbolic modulo two, with the diagonal entries `2 k i` and `2 l i`. If its determinant is,
up to a unit, the product of a norm of quaternions with its inversion, then the sum of the products
`k i * l i` has augmentation zero. -/
theorem sum_augmentation_mul_eq_zero {A B : Matrix (ι ⊕ ι) (ι ⊕ ι) BiLaurent} {k l : ι → BiLaurent}
    (hA : ∀ i j, invertBoth (A i j) = A j i)
    (hB : ∀ i j, invertBoth (B i j) = T 1 * negInner (B j i))
    (hk : ∀ i, A (.inl i) (.inl i) = 2 * k i) (hl : ∀ i, A (.inr i) (.inr i) = 2 * l i)
    (hAk : ∀ i j, 2 ∣ A (.inl i) (.inl j)) (hAl : ∀ i j, 2 ∣ A (.inr i) (.inr j))
    (hu : ∀ i, ∃ b, 2 ∣ A (.inl i) (.inr i) * b - 1)
    (hAkl : ∀ i j, i ≠ j → 2 ∣ A (.inl i) (.inr j)) (hB2 : ∀ i j, 2 ∣ B i j)
    {N : BiLaurent} (hN : IsQuaternionNorm N)
    (h : Associated (squareInner (N * invertBoth N)) (laurentBlocks A B).det) :
    ∑ i, augmentation (k i) * augmentation (l i) = 0 := by
  obtain ⟨h1, h2⟩ := constantTerm_det_laurentBlocks hA hB hk hl hAk hAl hu hAkl hB2
  obtain ⟨u, hu⟩ := h
  have h3 := (map_det_laurentBlocks hA hB).1
  set d := (laurentBlocks A B).det
  have hd1 : 2 ∣ d - 1 := Dvd.dvd.trans ⟨2, by norm_num⟩ h1
  have hd : d ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := hd1
    exact prime_two.not_isUnit (isUnit_of_dvd_one ⟨-m, by linear_combination h0 - hm⟩)
  have hτ : invertBoth (squareInner (N * invertBoth N)) = squareInner (N * invertBoth N) := by
    rw [invertBoth_squareInner, map_mul, invertBoth_invertBoth, mul_comm]
  have hu1 : (u : BiLaurent) = 1 ∨ (u : BiLaurent) = -1 := by
    refine eq_one_or_of_isUnit u.isUnit (mul_left_cancel₀ (left_ne_zero_of_mul (hu ▸ hd)) ?_)
    nth_rw 1 [← hτ]
    rw [← map_mul, hu, h3]
  have hN2 : 2 ∣ N * invertBoth N - 1 := by
    rw [← squareInner_dvd_iff, map_sub, map_one, map_ofNat]
    obtain ⟨m, hm⟩ := hd1
    obtain hu1 | hu1 := hu1
    · exact ⟨m, by rw [← hm, ← hu, hu1, mul_one]⟩
    · exact ⟨-m - 1, by linear_combination -hm - hu + squareInner (N * invertBoth N) * hu1⟩
  have h4 := sixteen_dvd_constantTerm_sub_one hN hN2
  have h20 : (2 : BiLaurent) ≠ 0 := two_ne_zero
  have hkf : ∀ i, invertBoth (k i) = k i := fun i ↦ mul_left_cancel₀ h20 (by
    rw [← hk, ← hA, hk, map_mul, map_ofNat])
  have hlf : ∀ i, invertBoth (l i) = l i := fun i ↦ mul_left_cancel₀ h20 (by
    rw [← hl, ← hA, hl, map_mul, map_ofNat])
  have h5 : 2 ∣ ∑ i, constantTerm (k i) * constantTerm (l i) := by
    have h6 := constantTerm_squareInner (N * invertBoth N)
    obtain hu1 | hu1 := hu1
    · rw [hu1, mul_one] at hu
      rw [hu] at h6
      omega
    · have h7 : d + squareInner (N * invertBoth N) = 0 := by
        linear_combination squareInner (N * invertBoth N) * hu1 - hu
      have h8 := congrArg constantTerm h7
      rw [map_add, h6, map_zero] at h8
      omega
  simp only [augmentation_eq_constantTerm (hkf _), augmentation_eq_constantTerm (hlf _)]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h5

/-- **Theorem.** Let the elements `x i` and `y (x i)` span a module with a perfect hermitian form up
to torsion, where `y` is a semilinear isometry whose square is multiplication by the outer variable.
The determinant of their Gram matrix is, up to a unit, the product of a norm of quaternions with its
inversion. -/
theorem exists_associated_squareInner_det {A B : Matrix ι ι BiLaurent} {d : BiLaurent}
    (hd : d = (laurentBlocks A B).det) (hd0 : d ≠ 0) (hdτ : invertBoth d = d)
    (hdσ : negInner d = d) {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Algebra BiLaurent R] [IsLocalization (coprimeSubmonoid d) R]
    (hR : IsUnit (2 : R)) {τ σ : R ≃+* R}
    (hτ : ∀ a, τ (algebraMap BiLaurent R a) = algebraMap BiLaurent R (invertBoth a))
    (hσ : ∀ a, σ (algebraMap BiLaurent R a) = algebraMap BiLaurent R (negInner a))
    {K : Type*} [AddCommGroup K] [Module R K] [Module.Finite R K]
    (h : K →ₗ[R] K →ₛₗ[(τ : R →+* R)] R) (y : K →ₛₗ[(σ : R →+* R)] K) (x : ι → K)
    (hh : ∀ f : K →ₗ[R] R, ∃ z, ∀ w, h w z = f w)
    (hy : ∀ z : K, y (y z) = algebraMap BiLaurent R (T 1) • z)
    (hyh : ∀ z w : K, h (y z) (y w) = σ (h z w))
    (hxx : ∀ i j, h (x i) (x j) = algebraMap BiLaurent R (2 * A i j))
    (hxy : ∀ i j, h (x i) (y (x j)) = algebraMap BiLaurent R (2 * B i j))
    (hspan : ∀ z : K, ∃ r : R, r ≠ 0 ∧ r • z ∈ span R (Set.range (Sum.elim x (y ∘ x)))) :
    ∃ N : BiLaurent, IsQuaternionNorm N ∧ Associated (squareInner (N * invertBoth N)) d := by
  have hinj : Function.Injective (algebraMap BiLaurent R) :=
    IsLocalization.injective R (coprimeSubmonoid_le_nonZeroDivisors d)
  have hT : algebraMap BiLaurent R (T 1) * algebraMap BiLaurent R (T (-1)) = 1 := by
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  have hyx : ∀ i j, h (y (x i)) (x j) = algebraMap BiLaurent R (T 1 * negInner (2 * B i j)) := by
    intro i j
    have h1 := hyh (x i) (y (x j))
    rw [hy, map_smulₛₗ, RingEquiv.coe_toRingHom, hτ, invertBoth_T, hxy, hσ, smul_eq_mul] at h1
    rw [map_mul, ← h1, ← mul_assoc, hT, one_mul]
  have h1 : Associated (Matrix.of fun i j ↦ h (Sum.elim x (y ∘ x) i) (Sum.elim x (y ∘ x) j)).det
      (algebraMap BiLaurent R d) := by
    have h2 : (Matrix.of fun i j ↦ h (Sum.elim x (y ∘ x) i) (Sum.elim x (y ∘ x) j)) =
        (algebraMap BiLaurent R).mapMatrix ((2 : BiLaurent) • laurentBlocks A B) := by
      refine Matrix.ext ?_
      rintro (i | i) (j | j)
      all_goals simp only [laurentBlocks, of_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      · exact hxx i j
      · exact hxy i j
      · rw [hyx, map_mul negInner, map_ofNat, mul_left_comm]
      · rw [hyh, hxx, hσ, map_mul negInner, map_ofNat]
    rw [h2, ← RingHom.map_det, det_smul, ← hd, map_mul, map_pow, map_ofNat]
    exact associated_unit_mul_left _ _ (hR.pow _)
  obtain ⟨h', b, hh', hb⟩ := LinearMap.exists_basis_quotient_torsion τ.injective h hh _
    (h1.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hd0)) hspan
  have hyT : torsion R K ≤ (torsion R K).comap y := by
    intro z hz
    obtain ⟨⟨a, ha⟩, haz⟩ := (mem_torsion_iff z).1 hz
    refine (mem_torsion_iff (y z)).2 ⟨⟨σ a, mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff σ σ.injective).2 (nonZeroDivisors.ne_zero ha))⟩, ?_⟩
    have h2 := y.map_smulₛₗ a z
    rw [show a • z = 0 from haz, map_zero] at h2
    exact h2.symm
  let z := (torsion R K).mkQ ∘ Sum.elim x (y ∘ x)
  have hz : ∀ i, z i ∈ span R (Set.range z) := fun i ↦ subset_span ⟨i, rfl⟩
  have hzz : (Matrix.of fun i j ↦ h' (z i) (z j)) =
      Matrix.of fun i j ↦ h (Sum.elim x (y ∘ x) i) (Sum.elim x (y ∘ x) j) :=
    Matrix.ext fun i j ↦ hh' _ _
  have h2 := LinearMap.det_gram h' b z
  rw [hzz] at h2
  have hd1 := h1.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hd0)
  obtain ⟨N, hN, hNd, hbN⟩ := det_mem_normSubmonoid hdσ hσ b
    ((torsion R K).mapQ (torsion R K) y hyT) (fun w ↦ by
      obtain ⟨w, rfl⟩ := (torsion R K).mkQ_surjective w
      exact congrArg (torsion R K).mkQ (hy w)) z
    (left_ne_zero_of_mul (left_ne_zero_of_mul (h2 ▸ hd1))) (by
      rintro (i | i)
      · exact hz (.inr i)
      · have h2 : (torsion R K).mapQ (torsion R K) y hyT (z (.inr i)) =
            algebraMap BiLaurent R (T 1) • z (.inl i) := congrArg (torsion R K).mkQ (hy (x i))
        exact h2 ▸ Submodule.smul_mem _ _ (hz (.inl i)))
  have h3 : Associated (algebraMap BiLaurent R d)
      (algebraMap BiLaurent R (squareInner (N * invertBoth N))) := by
    rw [map_mul, ← invertBoth_squareInner, map_mul, ← hτ]
    exact (h1.symm.trans (h2 ▸ associated_mul_unit_left _ _ hb)).trans (hbN.mul_mul (hbN.map τ))
  refine ⟨N, hN, associated_of_dvd_dvd (dvd_of_algebraMap_dvd (a := d) (R := R) ?_ (fun p hp h ↦ ?_)
    h3.symm.dvd) (dvd_of_algebraMap_dvd (a := d) (R := R) hd0 (fun _ _ h ↦ h) h3.dvd)⟩
  · exact (map_ne_zero_iff _ hinj).1 (h3.ne_zero_iff.1 ((map_ne_zero_iff _ hinj).2 hd0))
  · rw [map_mul, ← invertBoth_squareInner] at h
    refine (hp.dvd_or_dvd h).elim (hNd p hp) fun h ↦ ?_
    rw [← invertBoth_invertBoth p, ← hdτ]
    refine map_dvd invertBoth (hNd _ ((MulEquiv.prime_iff invertBoth).2 hp) ?_)
    rw [← invertBoth_invertBoth (squareInner N)]
    exact map_dvd invertBoth h

end HandleCalculus.Gompf

open HandleCalculus.Gompf

universe u v

/-- **Theorem.** There is a noetherian domain `S` of characteristic zero with two units `t` and `c`,
an involution `τ` that inverts both, an involution `σ` that fixes `c` and changes the sign of `t`,
and an augmentation `ε` modulo two, with the following property. Let `A` and `B` be the blocks of a
hermitian matrix over the quadratic extension, with the diagonal entries `2 k i` and `2 l i`, that
is modulo two the Gram matrix of a symplectic basis, up to units. Then there is a principal ideal
domain `R` with the same fractions as `S`, to which the involutions extend, such that the sum of the
products `ε (k i) * ε (l i)` is zero if the doubles of `A` and `B` are the products of elements
`x i` with the `x j` and the `y (x j)` in a finitely generated `R`-module with a perfect hermitian
form and a semilinear isometry `y` of square `c`, and these elements span the module up to
torsion. -/
theorem exists_ring_sum_mul_eq_zero : ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S)
    (_ : IsNoetherianRing S) (_ : CharZero S) (t c : Sˣ) (τ σ : S ≃+* S) (ε : S →+* ZMod 2),
    τ t = t⁻¹ ∧ τ c = c⁻¹ ∧ σ t = -t ∧ σ c = c ∧ (∀ a, τ (τ a) = a) ∧ (∀ a, σ (σ a) = a) ∧
      (∀ a, τ (σ a) = σ (τ a)) ∧ (∀ a, ε (τ a) = ε a) ∧ (∀ a, ε (σ a) = ε a) ∧
      (∀ a, 2 ∣ σ a - a) ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (A B : Matrix (ι ⊕ ι) (ι ⊕ ι) S) (k l : ι → S),
        (∀ i j, τ (A i j) = A j i) → (∀ i j, τ (B i j) = c * σ (B j i)) →
        (∀ i, A (.inl i) (.inl i) = 2 * k i) → (∀ i, A (.inr i) (.inr i) = 2 * l i) →
        (∀ i j, 2 ∣ A (.inl i) (.inl j)) → (∀ i j, 2 ∣ A (.inr i) (.inr j)) →
        (∀ i, ∃ b, 2 ∣ A (.inl i) (.inr i) * b - 1) →
        (∀ i j, i ≠ j → 2 ∣ A (.inl i) (.inr j)) → (∀ i j, 2 ∣ B i j) →
        ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsPrincipalIdealRing R) (φ : S →+* R)
          (τ' σ' : R ≃+* R), IsUnit (2 : R) ∧ Function.Injective φ ∧
            (∀ x, ∃ a s, s ≠ 0 ∧ φ s * x = φ a) ∧ (∀ a, τ' (φ a) = φ (τ a)) ∧
            (∀ a, σ' (φ a) = φ (σ a)) ∧
            ∀ {K : Type v} [AddCommGroup K] [Module R K] [Module.Finite R K]
              (h : K →ₗ[R] K →ₛₗ[(τ' : R →+* R)] R) (y : K →ₛₗ[(σ' : R →+* R)] K)
              (x : ι ⊕ ι → K), (∀ f : K →ₗ[R] R, ∃ z, ∀ w, h w z = f w) →
              (∀ z : K, y (y z) = φ (c : S) • z) → (∀ z w : K, h (y z) (y w) = σ' (h z w)) →
              (∀ i j, h (x i) (x j) = φ (2 * A i j)) → (∀ i j, h (x i) (y (x j)) = φ (2 * B i j)) →
              (∀ z : K, ∃ r : R, r ≠ 0 ∧ r • z ∈ span R (Set.range (Sum.elim x (y ∘ x)))) →
              ∑ i, ε (k i) * ε (l i) = 0 := by
  have hS : IsNoetherianRing ℤ[T;T⁻¹][T;T⁻¹] := by
    have h1 : IsNoetherianRing ℤ[T;T⁻¹] :=
      IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : ℤ[X])) _ inferInstance
    exact IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : ℤ[T;T⁻¹][X])) _
      inferInstance
  refine ⟨ℤ[T;T⁻¹][T;T⁻¹], inferInstance, inferInstance, hS, inferInstance,
    ((isUnit_T 1).map C).unit, (isUnit_T 1).unit, invertBoth, negInner, augmentation, ?_, ?_,
    negInner_C_T, negInner_T 1, invertBoth_invertBoth, negInner_negInner,
    fun a ↦ (negInner_invertBoth a).symm, augmentation_invertBoth, augmentation_negInner,
    two_dvd_negInner_sub, fun A B k l hA hB hk hl hAk hAl hu hAkl hB2 ↦ ?_⟩
  · refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
    rw [IsUnit.unit_spec, invertBoth_C_T, ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  · refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
    rw [IsUnit.unit_spec, invertBoth_T, ← T_add, add_neg_cancel, T_zero]
  obtain ⟨hτ, hσ⟩ := map_det_laurentBlocks hA hB
  have h1 := (constantTerm_det_laurentBlocks hA hB hk hl hAk hAl hu hAkl hB2).1
  have hN := fun N hN h ↦ sum_augmentation_mul_eq_zero hA hB hk hl hAk hAl hu hAkl hB2 (N := N) hN h
  generalize hd : (laurentBlocks A B).det = d at hτ hσ h1 hN
  have hd2 : 2 ∈ coprimeSubmonoid d := ⟨two_ne_zero, fun p hp hpd hp2 ↦
    hp.not_isUnit (isUnit_of_dvd_one (by
      rw [← sub_sub_cancel d 1]
      exact dvd_sub hpd (hp2.trans (Dvd.dvd.trans ⟨2, by norm_num⟩ h1))))⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd2.2 2 prime_two (dvd_zero 2) dvd_rfl
  let R := Localization (coprimeSubmonoid d)
  have : IsDomain R := IsLocalization.isDomain_localization (coprimeSubmonoid_le_nonZeroDivisors d)
  have h2 : IsUnit (2 : R) := by
    rw [← map_ofNat (algebraMap ℤ[T;T⁻¹][T;T⁻¹] R)]
    exact IsLocalization.map_units R (⟨2, hd2⟩ : coprimeSubmonoid d)
  have h3 := IsLocalization.ringEquivOfRingEquiv_eq (Q := R) (S := R) (map_coprimeSubmonoid hτ)
  have h4 := IsLocalization.ringEquivOfRingEquiv_eq (Q := R) (S := R) (map_coprimeSubmonoid hσ)
  have h5 : IsPrincipalIdealRing R := isPrincipalIdealRing_of_isLocalization hd0
  refine ⟨R, inferInstance, inferInstance, h5,
    algebraMap _ R, IsLocalization.ringEquivOfRingEquiv R R _ (map_coprimeSubmonoid hτ),
    IsLocalization.ringEquivOfRingEquiv R R _ (map_coprimeSubmonoid hσ), h2,
    IsLocalization.injective R (coprimeSubmonoid_le_nonZeroDivisors d), fun x ↦ ?_, h3, h4,
    fun h y x hh hy hyh hxx hxy hspan ↦ ?_⟩
  · obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (coprimeSubmonoid d) x
    exact ⟨a, s, s.2.1, by rw [mul_comm, h]⟩
  · obtain ⟨N, hN', h6⟩ := exists_associated_squareInner_det hd.symm hd0 hτ hσ h2 h3 h4 h y x hh hy
      hyh hxx hxy hspan
    exact hN N hN' h6
