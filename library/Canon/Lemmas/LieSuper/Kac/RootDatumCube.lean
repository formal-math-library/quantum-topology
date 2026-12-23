/-
The roots of F(4) from a cube of weights of the even roots.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatumBasic
import Canon.Lemmas.LieSuper.Kac.RootDatumIsotropic

/-!
# The roots of `F(4)` from a cube

Let `D` be a root datum of a Lie superalgebra all of whose odd roots have length zero.  Suppose
that among the even roots there are the vectors `±e i`, `±e i ± e j` for an orthogonal frame
`e 0`, `e 1`, `e 2` of one non-zero length `s`, that every even root not orthogonal to the frame
is one of them, and that some odd root pairs with the frame as a vertex `(±e 0 ± e 1 ± e 2) / 2`
of the cube does.  Then `D` has the roots of `F(4)`.

## Main statement

* `LieSuperalgebraB.SuperRootDatum.exists_isTypeF_of_cube`: such a root datum has the roots of
  `F(4)` for the given frame.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Two signs are equal or opposite. -/
private theorem IsSign.eq_or_eq_neg {w w' : K} (hw : IsSign w) (hw' : IsSign w') :
    w' = w ∨ w' = -w := by
  rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> simp

/-- A combination of two members of a frame with coefficients `0`, `1`, `-1`, not both zero, is
a signed member or a signed sum of two members. -/
private theorem exists_sign_of_two (e : Fin 3 → V) {i j : Fin 3} (hij : i ≠ j) {ci cj : K}
    (hi : ci = 0 ∨ ci = 1 ∨ ci = -1) (hj : cj = 0 ∨ cj = 1 ∨ cj = -1) (hne : ci ≠ 0 ∨ cj ≠ 0) :
    (∃ k, ∃ t : K, IsSign t ∧ ci • e i + cj • e j = t • e k) ∨
      ∃ k l, ∃ t u : K, k ≠ l ∧ IsSign t ∧ IsSign u ∧ ci • e i + cj • e j = t • e k + u • e l := by
  rcases hi with rfl | hi
  · rcases hj with rfl | hj
    · simp at hne
    · exact Or.inl ⟨j, cj, hj, by rw [zero_smul, zero_add]⟩
  · rcases hj with rfl | hj
    · exact Or.inl ⟨i, ci, hi, by rw [zero_smul, add_zero]⟩
    · exact Or.inr ⟨i, j, ci, cj, hij, hi, hj, rfl⟩

/-- A combination of a frame of three vectors with coefficients `0`, `1`, `-1`, one of them zero
and one not, is a signed member or a signed sum of two members. -/
private theorem exists_sign_of_sum (e : Fin 3 → V) {c : Fin 3 → K}
    (hc : ∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) (h0 : ∃ i, c i = 0) (h1 : ∃ i, c i ≠ 0) :
    (∃ k, ∃ t : K, IsSign t ∧ ∑ i, c i • e i = t • e k) ∨
      ∃ k l, ∃ t u : K, k ≠ l ∧ IsSign t ∧ IsSign u ∧ ∑ i, c i • e i = t • e k + u • e l := by
  obtain ⟨k, hk⟩ := h0
  obtain ⟨k', hk'⟩ := h1
  rw [Fin.sum_univ_three]
  fin_cases k
  · have hne : c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      fin_cases k'
      · exact absurd hk hk'
      · exact Or.inl hk'
      · exact Or.inr hk'
    have h := exists_sign_of_two e (i := 1) (j := 2) (by decide) (hc 1) (hc 2) hne
    simp only [Fin.zero_eta] at hk
    rwa [hk, zero_smul, zero_add]
  · have hne : c 0 ≠ 0 ∨ c 2 ≠ 0 := by
      fin_cases k'
      · exact Or.inl hk'
      · exact absurd hk hk'
      · exact Or.inr hk'
    have h := exists_sign_of_two e (i := 0) (j := 2) (by decide) (hc 0) (hc 2) hne
    simp only [Fin.mk_one] at hk
    rwa [hk, zero_smul, add_zero]
  · have hne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      fin_cases k'
      · exact Or.inl hk'
      · exact Or.inr hk'
      · exact absurd hk hk'
    have h := exists_sign_of_two e (i := 0) (j := 1) (by decide) (hc 0) (hc 1) hne
    simp only [Fin.reduceFinMk] at hk
    rwa [hk, zero_smul, add_zero]

/-- The list of the even roots of `F(4)`. -/
private def cubeEven (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] (d : V)
    (e : Fin 3 → V) (v : V) : Prop :=
  (∃ t : K, IsSign t ∧ v = t • d) ∨ (∃ i, ∃ t : K, IsSign t ∧ v = t • e i) ∨
    ∃ i j, ∃ t u : K, i ≠ j ∧ IsSign t ∧ IsSign u ∧ v = t • e i + u • e j

/-- The list of the odd roots of `F(4)`. -/
private def cubeOdd (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] (d : V)
    (e : Fin 3 → V) (v : V) : Prop :=
  ∃ t u₀ u₁ u₂ : K, IsSign t ∧ IsSign u₀ ∧ IsSign u₁ ∧ IsSign u₂ ∧
    v = (2 : K)⁻¹ • (t • d + u₀ • e 0 + u₁ • e 1 + u₂ • e 2)

/-- **The roots of `F(4)` from a cube.**  If all odd roots have length zero, the even roots
contain the roots `±e i`, `±e i ± e j` of an orthogonal frame `e 0`, `e 1`, `e 2` of non-zero
length `s` and no other root not orthogonal to the frame, and an odd root `a` has
`2 (a, e i) = u i * s` with signs `u i` for all `i`, then the root datum is that of `F(4)` for
this frame and a suitable vector `d` (the proof takes `d = 2 a - ∑ i, u i • e i`). -/
theorem exists_isTypeF_of_cube [CharZero K] (D : SuperRootDatum K V)
    (h : ∀ a ∈ D.odd, D.form a a = 0) (e : Fin 3 → V) (s : K) (hs : s ≠ 0)
    (hee : ∀ i j, D.form (e i) (e j) = if i = j then s else 0)
    (hmem : ∀ c : Fin 3 → K, (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) → (∃ i, c i = 0) →
      (∃ i, c i ≠ 0) → ∑ i, c i • e i ∈ D.even)
    (hPhi : ∀ v ∈ D.even, (∃ i, D.form v (e i) ≠ 0) → ∃ c : Fin 3 → K,
      (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ (∃ i, c i = 0) ∧ (∃ i, c i ≠ 0) ∧
        v = ∑ i, c i • e i)
    {a : V} (ha : a ∈ D.odd) (u : Fin 3 → K) (hu : ∀ i, u i = 1 ∨ u i = -1)
    (hae : ∀ i, 2 * D.form a (e i) = u i * s) : ∃ d, D.IsTypeF d e s := by
  classical
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  -- the frame
  have hsum : ∀ (c : Fin 3 → K) (k : Fin 3), D.form (∑ i, c i • e i) (e k) = c k * s := by
    intro c k
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hee,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have he : ∀ i, ∀ t : K, IsSign t → t • e i ∈ D.even := by
    intro i t ht
    obtain ⟨k, hk⟩ := exists_ne i
    have h1 := hmem (Pi.single i t) (fun j => by
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        exact Or.inr ht
      · rw [Pi.single_eq_of_ne hj]
        exact Or.inl rfl) ⟨k, Pi.single_eq_of_ne hk _⟩
      ⟨i, by rw [Pi.single_eq_same]; exact IsSign.ne_zero ht⟩
    rwa [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same] at h1
  have he2 : ∀ i j, i ≠ j → ∀ t w : K, IsSign t → IsSign w → t • e i + w • e j ∈ D.even := by
    intro i j hij t w ht hw
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      revert i j
      decide
    have h1 := hmem (Pi.single i t + Pi.single j w) (fun l => by
      by_cases hli : l = i
      · subst hli
        rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
        exact Or.inr ht
      · by_cases hlj : l = j
        · subst hlj
          rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hli, zero_add]
          exact Or.inr hw
        · rw [Pi.add_apply, Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj, add_zero]
          exact Or.inl rfl)
      ⟨k, by rw [Pi.add_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, add_zero]⟩
      ⟨i, by
        rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
        exact IsSign.ne_zero ht⟩
    have h3 : ∑ l, (Pi.single i t + Pi.single j w : Fin 3 → K) l • e l = t • e i + w • e j := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_smul])
        (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same,
        Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_smul])
        (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same]
    rwa [h3] at h1
  have he1 : ∀ i, e i ∈ D.even := fun i => by simpa using he i 1 (Or.inl rfl)
  have h00 : D.form (e 0) (e 0) = s := by rw [hee, if_pos rfl]
  have h11 : D.form (e 1) (e 1) = s := by rw [hee, if_pos rfl]
  have h22 : D.form (e 2) (e 2) = s := by rw [hee, if_pos rfl]
  have h01 : D.form (e 0) (e 1) = 0 := by rw [hee, if_neg (by decide)]
  have h02 : D.form (e 0) (e 2) = 0 := by rw [hee, if_neg (by decide)]
  have h10 : D.form (e 1) (e 0) = 0 := by rw [hee, if_neg (by decide)]
  have h12 : D.form (e 1) (e 2) = 0 := by rw [hee, if_neg (by decide)]
  have h20 : D.form (e 2) (e 0) = 0 := by rw [hee, if_neg (by decide)]
  have h21 : D.form (e 2) (e 1) = 0 := by rw [hee, if_neg (by decide)]
  have hu0 : u 0 * u 0 = 1 := IsSign.mul_self (hu 0)
  have hu1 : u 1 * u 1 = 1 := IsSign.mul_self (hu 1)
  have hu2 : u 2 * u 2 = 1 := IsSign.mul_self (hu 2)
  have haa := h a ha
  have hea : ∀ i, D.form (e i) a = D.form a (e i) := fun i => D.form_symm _ _
  -- the vector `d`
  set d : V := (2 : K) • a - (u 0 • e 0 + u 1 • e 1 + u 2 • e 2) with hd
  have hd0 : D.form d (e 0) = 0 := by
    simp only [hd, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, h00, h10, h20]
    linear_combination hae 0
  have hd1 : D.form d (e 1) = 0 := by
    simp only [hd, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, h01, h11, h21]
    linear_combination hae 1
  have hd2 : D.form d (e 2) = 0 := by
    simp only [hd, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, h02, h12, h22]
    linear_combination hae 2
  have h0d : D.form (e 0) d = 0 := (D.form_symm _ _).trans hd0
  have h1d : D.form (e 1) d = 0 := (D.form_symm _ _).trans hd1
  have h2d : D.form (e 2) d = 0 := (D.form_symm _ _).trans hd2
  have hda : D.form d a = -(3 / 2) * s := by
    simp only [hd, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, haa, hea]
    linear_combination (-(u 0) / 2) * hae 0 + (-(u 1) / 2) * hae 1 + (-(u 2) / 2) * hae 2 -
      (s / 2) * hu0 - (s / 2) * hu1 - (s / 2) * hu2
  have hdv : ∀ v, D.form d v = 2 * D.form a v -
      (u 0 * D.form (e 0) v + u 1 * D.form (e 1) v + u 2 * D.form (e 2) v) := by
    intro v
    simp only [hd, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
  have hdd : D.form d d = -3 * s := by
    rw [hdv d, D.form_symm a d, hda, h0d, h1d, h2d]
    ring
  -- the pairing with `a` of a root orthogonal to the frame
  have hab_of : ∀ b : V, (∀ i, D.form b (e i) = 0) → D.form b d ≠ 0 → D.form a b ≠ 0 := by
    intro b hbe hbd hab
    apply hbd
    rw [D.form_symm b d, hdv b, hab, D.form_symm (e 0) b, D.form_symm (e 1) b,
      D.form_symm (e 2) b, hbe 0, hbe 1, hbe 2]
    ring
  -- the sixteen vectors `(± d ± e 0 ± e 1 ± e 2) / 2`
  have hav : a = (2 : K)⁻¹ • ((1 : K) • d + u 0 • e 0 + u 1 • e 1 + u 2 • e 2) := by
    rw [hd]
    module
  have hAe0 : ∀ t w0 w1 w2 : K, 2 * D.form ((2 : K)⁻¹ • (t • d + w0 • e 0 + w1 • e 1 + w2 • e 2))
      (e 0) = w0 * s := by
    intro t w0 w1 w2
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hd0,
      h00, h10, h20]
    field_simp
    ring
  have hAe1 : ∀ t w0 w1 w2 : K, 2 * D.form ((2 : K)⁻¹ • (t • d + w0 • e 0 + w1 • e 1 + w2 • e 2))
      (e 1) = w1 * s := by
    intro t w0 w1 w2
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hd1,
      h01, h11, h21]
    field_simp
    ring
  have hAe2 : ∀ t w0 w1 w2 : K, 2 * D.form ((2 : K)⁻¹ • (t • d + w0 • e 0 + w1 • e 1 + w2 • e 2))
      (e 2) = w2 * s := by
    intro t w0 w1 w2
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hd2,
      h02, h12, h22]
    field_simp
    ring
  -- the reflection in a member of the frame
  have hflip : ∀ b ∈ D.odd, ∀ i, ∀ w : K, 2 * D.form b (e i) = w * s → b - w • e i ∈ D.odd := by
    intro b hb i w hbi
    obtain ⟨n, hn, hn'⟩ := D.exists_int_odd (he1 i) hb
    have hnw : (n : K) = w := by
      rw [hee, if_pos rfl, hbi] at hn
      exact (mul_right_cancel₀ hs hn).symm
    rwa [← Int.cast_smul_eq_zsmul K n (e i), hnw] at hn'
  have hA1 : ∀ w0 w1 w2 : K, IsSign w0 → IsSign w1 → IsSign w2 →
      (2 : K)⁻¹ • ((1 : K) • d + w0 • e 0 + w1 • e 1 + w2 • e 2) ∈ D.odd := by
    intro w0 w1 w2 hw0 hw1 hw2
    have s0 : (2 : K)⁻¹ • ((1 : K) • d + w0 • e 0 + u 1 • e 1 + u 2 • e 2) ∈ D.odd := by
      rcases IsSign.eq_or_eq_neg (hu 0) hw0 with rfl | rfl
      · exact hav ▸ ha
      · have h1 := hflip a ha 0 (u 0) (hae 0)
        have h3 : a - u 0 • e 0 =
            (2 : K)⁻¹ • ((1 : K) • d + -u 0 • e 0 + u 1 • e 1 + u 2 • e 2) := by
          rw [hd]
          module
        rwa [h3] at h1
    have s1 : (2 : K)⁻¹ • ((1 : K) • d + w0 • e 0 + w1 • e 1 + u 2 • e 2) ∈ D.odd := by
      rcases IsSign.eq_or_eq_neg (hu 1) hw1 with rfl | rfl
      · exact s0
      · have h1 := hflip _ s0 1 (u 1) (hAe1 _ _ _ _)
        have h3 : (2 : K)⁻¹ • ((1 : K) • d + w0 • e 0 + u 1 • e 1 + u 2 • e 2) - u 1 • e 1 =
            (2 : K)⁻¹ • ((1 : K) • d + w0 • e 0 + -u 1 • e 1 + u 2 • e 2) := by
          module
        rwa [h3] at h1
    rcases IsSign.eq_or_eq_neg (hu 2) hw2 with rfl | rfl
    · exact s1
    · have h1 := hflip _ s1 2 (u 2) (hAe2 _ _ _ _)
      have h3 : (2 : K)⁻¹ • ((1 : K) • d + w0 • e 0 + w1 • e 1 + u 2 • e 2) - u 2 • e 2 =
          (2 : K)⁻¹ • ((1 : K) • d + w0 • e 0 + w1 • e 1 + -u 2 • e 2) := by
        module
      rwa [h3] at h1
  have hA : ∀ t w0 w1 w2 : K, IsSign t → IsSign w0 → IsSign w1 → IsSign w2 →
      (2 : K)⁻¹ • (t • d + w0 • e 0 + w1 • e 1 + w2 • e 2) ∈ D.odd := by
    rintro t w0 w1 w2 (rfl | rfl) hw0 hw1 hw2
    · exact hA1 w0 w1 w2 hw0 hw1 hw2
    · have h1 := D.neg_mem_odd _ (hA1 (-w0) (-w1) (-w2) (IsSign.neg hw0) (IsSign.neg hw1)
        (IsSign.neg hw2))
      have h3 : -((2 : K)⁻¹ • ((1 : K) • d + -w0 • e 0 + -w1 • e 1 + -w2 • e 2)) =
          (2 : K)⁻¹ • ((-1 : K) • d + w0 • e 0 + w1 • e 1 + w2 • e 2) := by
        module
      rwa [h3] at h1
  -- `d` is an even root
  have hdeven : d ∈ D.even := by
    have ha'' := hA1 (-u 0) (-u 1) (-u 2) (IsSign.neg (hu 0)) (IsSign.neg (hu 1))
      (IsSign.neg (hu 2))
    have h3 : (2 : K)⁻¹ • ((1 : K) • d + -u 0 • e 0 + -u 1 • e 1 + -u 2 • e 2) =
        a - (u 0 • e 0 + u 1 • e 1 + u 2 • e 2) := by
      rw [hd]
      module
    rw [h3] at ha''
    have hne : D.form a (a - (u 0 • e 0 + u 1 • e 1 + u 2 • e 2)) ≠ 0 := by
      have h4 : D.form a (a - (u 0 • e 0 + u 1 • e 1 + u 2 • e 2)) = -(3 / 2) * s := by
        simp only [map_sub, map_add, map_smul, smul_eq_mul, haa]
        linear_combination (-(u 0) / 2) * hae 0 + (-(u 1) / 2) * hae 1 + (-(u 2) / 2) * hae 2 -
          (s / 2) * hu0 - (s / 2) * hu1 - (s / 2) * hu2
      rw [h4]
      exact mul_ne_zero (by norm_num) hs
    rcases D.isotropic_odd a ha haa _ ha'' hne with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h4 : a - (u 0 • e 0 + u 1 • e 1 + u 2 • e 2) + a = d := by
        rw [hd]
        module
      rwa [h4] at h1
    · exfalso
      have h4 : a - (u 0 • e 0 + u 1 • e 1 + u 2 • e 2) - a = ∑ i, (-u i) • e i := by
        rw [Fin.sum_univ_three]
        module
      rw [h4] at h1
      have hne0 : ∀ k, -u k * s ≠ 0 := fun k =>
        mul_ne_zero (neg_ne_zero.mpr (IsSign.ne_zero (hu k))) hs
      obtain ⟨c, -, ⟨k, hk⟩, -, hceq⟩ := hPhi _ h1 ⟨0, by rw [hsum]; exact hne0 0⟩
      have h5 := congrArg (fun v => D.form v (e k)) hceq
      simp only [hsum, hk, zero_mul] at h5
      exact hne0 k h5
  -- an odd root that pairs with the frame as a vertex of the cube is one of the sixteen
  have hcube : ∀ b ∈ D.odd, ∀ w0 w1 w2 : K, IsSign w0 → IsSign w1 → IsSign w2 →
      2 * D.form b (e 0) = w0 * s → 2 * D.form b (e 1) = w1 * s →
      2 * D.form b (e 2) = w2 * s →
      ∃ τ : K, IsSign τ ∧ b = (2 : K)⁻¹ • (τ • d + w0 • e 0 + w1 • e 1 + w2 • e 2) := by
    intro b hb w0 w1 w2 hw0 hw1 hw2 hb0 hb1 hb2
    have hU : ∀ v0 v1 v2 τ : K, (∃ c : Fin 3 → K,
        b - τ • ((2 : K)⁻¹ • ((1 : K) • d + v0 • e 0 + v1 • e 1 + v2 • e 2)) = ∑ i, c i • e i) →
        b = (2 : K)⁻¹ • (τ • d + w0 • e 0 + w1 • e 1 + w2 • e 2) := by
      rintro v0 v1 v2 τ ⟨c, hc⟩
      have hlin : ∀ (x : V) (i : Fin 3),
          D.form (b - τ • x) (e i) = D.form b (e i) - τ * D.form x (e i) := fun x i => by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      have hc0 : c 0 = (w0 - τ * v0) / 2 := by
        have h5 : D.form b (e 0) - τ * D.form ((2 : K)⁻¹ • ((1 : K) • d + v0 • e 0 + v1 • e 1 +
            v2 • e 2)) (e 0) = c 0 * s := by
          rw [← hsum c 0, ← hc, hlin]
        have h6 := hAe0 1 v0 v1 v2
        rw [eq_div_iff h2]
        apply mul_right_cancel₀ hs
        linear_combination (-2 : K) * h5 + hb0 - τ * h6
      have hc1 : c 1 = (w1 - τ * v1) / 2 := by
        have h5 : D.form b (e 1) - τ * D.form ((2 : K)⁻¹ • ((1 : K) • d + v0 • e 0 + v1 • e 1 +
            v2 • e 2)) (e 1) = c 1 * s := by
          rw [← hsum c 1, ← hc, hlin]
        have h6 := hAe1 1 v0 v1 v2
        rw [eq_div_iff h2]
        apply mul_right_cancel₀ hs
        linear_combination (-2 : K) * h5 + hb1 - τ * h6
      have hc2 : c 2 = (w2 - τ * v2) / 2 := by
        have h5 : D.form b (e 2) - τ * D.form ((2 : K)⁻¹ • ((1 : K) • d + v0 • e 0 + v1 • e 1 +
            v2 • e 2)) (e 2) = c 2 * s := by
          rw [← hsum c 2, ← hc, hlin]
        have h6 := hAe2 1 v0 v1 v2
        rw [eq_div_iff h2]
        apply mul_right_cancel₀ hs
        linear_combination (-2 : K) * h5 + hb2 - τ * h6
      have hb' : b = τ • ((2 : K)⁻¹ • ((1 : K) • d + v0 • e 0 + v1 • e 1 + v2 • e 2)) +
          (c 0 • e 0 + c 1 • e 1 + c 2 • e 2) := by
        rw [← Fin.sum_univ_three (fun i => c i • e i), ← hc]
        abel
      rw [hb', hc0, hc1, hc2]
      module
    -- a partner `q` not orthogonal to `b`
    have hstep : ∀ v0 v1 v2 : K, IsSign v0 → IsSign v1 → IsSign v2 →
        D.form ((2 : K)⁻¹ • ((1 : K) • d + v0 • e 0 + v1 • e 1 + v2 • e 2)) b ≠ 0 →
        (∃ i, D.form (b + (2 : K)⁻¹ • ((1 : K) • d + v0 • e 0 + v1 • e 1 + v2 • e 2)) (e i) ≠ 0) →
        (∃ i, D.form (b - (2 : K)⁻¹ • ((1 : K) • d + v0 • e 0 + v1 • e 1 + v2 • e 2)) (e i) ≠ 0) →
        ∃ τ : K, IsSign τ ∧ b = (2 : K)⁻¹ • (τ • d + w0 • e 0 + w1 • e 1 + w2 • e 2) := by
      intro v0 v1 v2 hv0 hv1 hv2 hqb hplus hminus
      have hq := hA1 v0 v1 v2 hv0 hv1 hv2
      rcases D.isotropic_odd _ hq (h _ hq) b hb hqb with ⟨h1, -⟩ | ⟨h1, -⟩
      · obtain ⟨c, -, -, -, hceq⟩ := hPhi _ h1 hplus
        exact ⟨-1, Or.inr rfl, hU v0 v1 v2 (-1) ⟨c, by rw [← hceq]; module⟩⟩
      · obtain ⟨c, -, -, -, hceq⟩ := hPhi _ h1 hminus
        exact ⟨1, Or.inl rfl, hU v0 v1 v2 1 ⟨c, by rw [← hceq]; module⟩⟩
    have hw0s : w0 * s ≠ 0 := mul_ne_zero (IsSign.ne_zero hw0) hs
    have hw2s : w2 * s ≠ 0 := mul_ne_zero (IsSign.ne_zero hw2) hs
    have hdiff : D.form ((2 : K)⁻¹ • ((1 : K) • d + w0 • e 0 + w1 • e 1 + -w2 • e 2)) b -
        D.form ((2 : K)⁻¹ • ((1 : K) • d + -w0 • e 0 + -w1 • e 1 + w2 • e 2)) b = s / 2 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        D.form_symm (e 0) b, D.form_symm (e 1) b, D.form_symm (e 2) b]
      linear_combination (w0 / 2) * hb0 + (w1 / 2) * hb1 - (w2 / 2) * hb2 +
        (s / 2) * IsSign.mul_self hw0 + (s / 2) * IsSign.mul_self hw1 -
        (s / 2) * IsSign.mul_self hw2
    by_cases hp : D.form ((2 : K)⁻¹ • ((1 : K) • d + w0 • e 0 + w1 • e 1 + -w2 • e 2)) b = 0
    · refine hstep (-w0) (-w1) w2 (IsSign.neg hw0) (IsSign.neg hw1) hw2 ?_ ⟨2, ?_⟩ ⟨0, ?_⟩
      · intro h0
        rw [hp, h0, sub_zero] at hdiff
        exact hs (by linear_combination (-2 : K) * hdiff)
      · intro h0
        rw [map_add, LinearMap.add_apply] at h0
        exact hw2s (by
          linear_combination h0 - (1 / 2 : K) * hb2 - (1 / 2 : K) * hAe2 1 (-w0) (-w1) w2)
      · intro h0
        rw [map_sub, LinearMap.sub_apply] at h0
        exact hw0s (by
          linear_combination h0 - (1 / 2 : K) * hb0 + (1 / 2 : K) * hAe0 1 (-w0) (-w1) w2)
    · refine hstep w0 w1 (-w2) hw0 hw1 (IsSign.neg hw2) hp ⟨0, ?_⟩ ⟨2, ?_⟩
      · intro h0
        rw [map_add, LinearMap.add_apply] at h0
        exact hw0s (by
          linear_combination h0 - (1 / 2 : K) * hb0 - (1 / 2 : K) * hAe0 1 w0 w1 (-w2))
      · intro h0
        rw [map_sub, LinearMap.sub_apply] at h0
        exact hw2s (by
          linear_combination h0 - (1 / 2 : K) * hb2 + (1 / 2 : K) * hAe2 1 w0 w1 (-w2))
  -- every root not orthogonal to `d` and the frame is in the two lists
  have key : ∀ b ∈ D.even ∪ D.odd, (D.form b d ≠ 0 ∨ ∃ i, D.form b (e i) ≠ 0) →
      cubeEven K d e b ∨ cubeOdd K d e b := by
    rintro b (hb | hb) hbn
    · by_cases hfr : ∃ i, D.form b (e i) ≠ 0
      · obtain ⟨c, hc, h0, h1, rfl⟩ := hPhi b hb hfr
        exact Or.inl (Or.inr (exists_sign_of_sum e hc h0 h1))
      · rw [not_exists] at hfr
        simp only [not_not] at hfr
        have hbd : D.form b d ≠ 0 := hbn.resolve_right (fun ⟨i, hi⟩ => hi (hfr i))
        have hab := hab_of b hfr hbd
        rcases D.isotropic_even a ha haa b hb hab with ⟨h1, -⟩ | ⟨h1, -⟩
        · obtain ⟨τ, hτ, hc⟩ := hcube (b + a) h1 (u 0) (u 1) (u 2) (hu 0) (hu 1) (hu 2)
            (by rw [map_add, LinearMap.add_apply, hfr 0, zero_add]; exact hae 0)
            (by rw [map_add, LinearMap.add_apply, hfr 1, zero_add]; exact hae 1)
            (by rw [map_add, LinearMap.add_apply, hfr 2, zero_add]; exact hae 2)
          have hb' : b = ((τ - 1) / 2) • d := by
            have h5 : b = (b + a) - a := by abel
            rw [h5, hc, hd]
            module
          rcases hτ with rfl | rfl
          · exfalso
            apply D.ne_zero_of_mem_even hb
            rw [hb', sub_self, zero_div, zero_smul]
          · refine Or.inl (Or.inl ⟨-1, Or.inr rfl, ?_⟩)
            rw [hb']
            norm_num
        · obtain ⟨τ, hτ, hc⟩ := hcube (b - a) h1 (-u 0) (-u 1) (-u 2) (IsSign.neg (hu 0))
            (IsSign.neg (hu 1)) (IsSign.neg (hu 2))
            (by rw [map_sub, LinearMap.sub_apply, hfr 0, zero_sub]; linear_combination -(hae 0))
            (by rw [map_sub, LinearMap.sub_apply, hfr 1, zero_sub]; linear_combination -(hae 1))
            (by rw [map_sub, LinearMap.sub_apply, hfr 2, zero_sub]; linear_combination -(hae 2))
          have hb' : b = ((τ + 1) / 2) • d := by
            have h5 : b = (b - a) + a := by abel
            rw [h5, hc, hd]
            module
          rcases hτ with rfl | rfl
          · refine Or.inl (Or.inl ⟨1, Or.inl rfl, ?_⟩)
            rw [hb']
            norm_num
          · exfalso
            apply D.ne_zero_of_mem_even hb
            rw [hb', neg_add_cancel, zero_div, zero_smul]
    · have hP1 : ∀ i, D.form b (e i) = 0 ∨ 2 * D.form b (e i) = s ∨
          2 * D.form b (e i) = -s := by
        intro i
        have h5 := D.two_mul_form_eq_of_forall_isotropic h hb (he1 i)
        rwa [hee i i, if_pos rfl] at h5
      have hB : ∀ i j, i ≠ j → D.form b (e i) = 0 → D.form b (e j) = 0 := by
        intro i j hij hi
        have hg : (1 : K) • e i + (1 : K) • e j ∈ D.even :=
          he2 i j hij 1 1 (Or.inl rfl) (Or.inl rfl)
        have h5 := D.two_mul_form_eq_of_forall_isotropic h hb hg
        have hgg : D.form ((1 : K) • e i + (1 : K) • e j) ((1 : K) • e i + (1 : K) • e j) =
            2 * s := by
          simp only [one_smul, map_add, LinearMap.add_apply, hee, if_pos, if_neg hij,
            if_neg (Ne.symm hij)]
          ring
        rw [hgg] at h5
        simp only [one_smul, map_add, hi, zero_add] at h5
        rcases hP1 j with h6 | h6 | h6
        · exact h6
        · rcases h5 with h7 | h7 | h7
          · exact h7
          · exact absurd (by linear_combination h6 - h7 : s = 0) hs
          · exact absurd (by linear_combination (h7 - h6) / 3 : s = 0) hs
        · rcases h5 with h7 | h7 | h7
          · exact h7
          · exact absurd (by linear_combination (h6 - h7) / 3 : s = 0) hs
          · exact absurd (by linear_combination h7 - h6 : s = 0) hs
      by_cases hfr : ∃ i, D.form b (e i) ≠ 0
      · obtain ⟨i, hi⟩ := hfr
        have hall : ∀ j, D.form b (e j) ≠ 0 := by
          intro j hj
          by_cases hji : j = i
          · exact hi (hji ▸ hj)
          · exact hi (hB j i hji hj)
        have hw : ∀ j, ∃ w : K, IsSign w ∧ 2 * D.form b (e j) = w * s := by
          intro j
          rcases hP1 j with h6 | h6 | h6
          · exact absurd h6 (hall j)
          · exact ⟨1, Or.inl rfl, by rw [h6, one_mul]⟩
          · exact ⟨-1, Or.inr rfl, by rw [h6, neg_one_mul]⟩
        obtain ⟨w0, hw0, hb0⟩ := hw 0
        obtain ⟨w1, hw1, hb1⟩ := hw 1
        obtain ⟨w2, hw2, hb2⟩ := hw 2
        obtain ⟨τ, hτ, hbeq⟩ := hcube b hb w0 w1 w2 hw0 hw1 hw2 hb0 hb1 hb2
        exact Or.inr ⟨τ, w0, w1, w2, hτ, hw0, hw1, hw2, hbeq⟩
      · rw [not_exists] at hfr
        simp only [not_not] at hfr
        exfalso
        have hbd : D.form b d ≠ 0 := hbn.resolve_right (fun ⟨i, hi⟩ => hi (hfr i))
        have hab := hab_of b hfr hbd
        have hcontra : ∀ g ∈ D.even, (2 * D.form g (e 0) = u 0 * s ∨
            2 * D.form g (e 0) = -(u 0 * s)) → False := by
          intro g hg hg0
          have hu0s : u 0 * s ≠ 0 := mul_ne_zero (IsSign.ne_zero (hu 0)) hs
          have hne : D.form g (e 0) ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hg0
            rcases hg0 with h7 | h7
            · exact hu0s h7.symm
            · exact hu0s (neg_eq_zero.mp h7.symm)
          obtain ⟨c, hc, -, -, rfl⟩ := hPhi g hg ⟨0, hne⟩
          rw [hsum] at hg0
          have h8 : 2 * c 0 = u 0 ∨ 2 * c 0 = -u 0 := by
            rcases hg0 with h7 | h7
            · exact Or.inl (mul_right_cancel₀ hs (by linear_combination h7))
            · exact Or.inr (mul_right_cancel₀ hs (by linear_combination h7))
          rcases hc 0 with h9 | h9 | h9 <;> rcases hu 0 with h10 | h10 <;>
            rcases h8 with h8 | h8 <;> rw [h9, h10] at h8 <;> norm_num at h8
        rcases D.isotropic_odd a ha haa b hb hab with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hcontra _ h1 (Or.inl (by
            rw [map_add, LinearMap.add_apply, hfr 0, zero_add]
            exact hae 0))
        · exact hcontra _ h1 (Or.inr (by
            rw [map_sub, LinearMap.sub_apply, hfr 0, zero_sub]
            linear_combination -(hae 0)))
  -- the two lists consist of roots
  have hEv : ∀ v, cubeEven K d e v → v ∈ D.even := by
    rintro v (⟨t, ht, rfl⟩ | ⟨i, t, ht, rfl⟩ | ⟨i, j, t, w, hij, ht, hw, rfl⟩)
    · rcases ht with rfl | rfl
      · rwa [one_smul]
      · rw [neg_one_smul]
        exact D.neg_mem_even d hdeven
    · exact he i t ht
    · exact he2 i j hij t w ht hw
  have hOd : ∀ v, cubeOdd K d e v → v ∈ D.odd := by
    rintro v ⟨t, w0, w1, w2, ht, hw0, hw1, hw2, rfl⟩
    exact hA t w0 w1 w2 ht hw0 hw1 hw2
  -- and exhaust the roots
  have hall : ∀ b ∈ D.even ∪ D.odd, cubeEven K d e b ∨ cubeOdd K d e b := by
    refine D.mem_of_orthogonal {v | cubeEven K d e v ∨ cubeOdd K d e v} ?_ a
      (Or.inr ⟨1, u 0, u 1, u 2, Or.inl rfl, hu 0, hu 1, hu 2, hav⟩) (Or.inr ha)
    intro p hp _ b hbS hb
    by_contra hpb
    apply hbS
    refine key b hb ?_
    by_contra hcon
    rw [not_or, not_exists] at hcon
    obtain ⟨hbd, hbe⟩ := hcon
    simp only [not_not] at hbd hbe
    have hdb : D.form d b = 0 := (D.form_symm _ _).trans hbd
    have heb : ∀ i, D.form (e i) b = 0 := fun i => (D.form_symm _ _).trans (hbe i)
    apply hpb
    rcases hp with (⟨t, ht, rfl⟩ | ⟨i, t, ht, rfl⟩ | ⟨i, j, t, w, hij, ht, hw, rfl⟩) |
      ⟨t, w0, w1, w2, ht, hw0, hw1, hw2, rfl⟩ <;>
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hdb,
      heb, mul_zero, add_zero]
  refine ⟨d, hs, hee, hdd, ?_, fun v => ⟨fun hv => ?_, hEv v⟩, fun v => ⟨fun hv => ?_, hOd v⟩⟩
  · intro i
    fin_cases i
    exacts [hd0, hd1, hd2]
  · rcases hall v (Or.inl hv) with h1 | h1
    · exact h1
    · exact absurd (hOd v h1) (D.notMem_odd v hv)
  · rcases hall v (Or.inr hv) with h1 | h1
    · exact absurd hv (D.notMem_odd v (hEv v h1))
    · exact h1

end SuperRootDatum

end LieSuperalgebraB
