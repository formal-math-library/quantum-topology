/-
Two commuting independent isometries of a free, properly discontinuous group of isometries of
hyperbolic 3-space: the group contains a parabolic isometry.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.ConjugacyTrace
import Canon.Lemmas.Hyperbolic.IsometryClassification

/-!
# Commuting independent isometries are parabolic

Let `Γ` be a group of isometries of hyperbolic 3-space that acts freely and such that every
closed ball meets only finitely many of its translates. If `Γ` contains two commuting elements
`a` and `b` that generate a free abelian group of rank two, then a conjugate of `Γ` contains a
horizontal translation `(z, t) ↦ (z + w, t)` with `w ≠ 0`.

* `Hyperbolic.reflection_mul_moebius_mul_reflection`: the reflection `(z, t) ↦ (conj z, t)`
  conjugates the Möbius transformation of a matrix to that of the matrix with conjugate entries.
* `Hyperbolic.exists_moebius_eq_mul_self`: the square of an isometry is a Möbius transformation.
* `Hyperbolic.dilationHom`: the homomorphism `u ↦ (z ↦ exp u * z)` from the additive group of
  the complex numbers to the isometry group, conjugated by a fixed isometry.
* `Hyperbolic.not_commute_conj_dilation`: a loxodromic element of `Γ` does not commute with an
  independent Möbius transformation of `Γ`. The second one would have the same two end points,
  the products `aᵐ bⁿ` would be pairwise different translations along the common axis, and for
  every `n` some `m` makes the length of the translation at most half that of `a`.
* `Hyperbolic.trace_eq_two_or_eq_neg_two_of_moebius_commute`: each of them has trace `± 2`.
* `Hyperbolic.exists_conj_translation_mem_of_moebius_commute`,
  `Hyperbolic.CompleteStructure.exists_conj_translation_mem_of_commute`: the statement above,
  for Möbius transformations and for the group of a complete hyperbolic structure.
-/

open Complex ComplexConjugate Matrix Metric Set

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-! ### Squares of isometries -/

/-- The reflection `(z, t) ↦ (conj z, t)` conjugates the Möbius transformation of a matrix of
`SL(2, ℂ)` to the Möbius transformation of the matrix with the conjugate entries. -/
theorem reflection_mul_moebius_mul_reflection (M : SpecialLinearGroup (Fin 2) ℂ) :
    reflection * moebius M * reflection =
      moebius (SpecialLinearGroup.map (starRingEnd ℂ) M) := by
  have hM : ∀ i j, SpecialLinearGroup.map (starRingEnd ℂ) M i j = conj (M i j) := fun i j => rfl
  have h1 : ∀ z : ℂ, normSq (conj (M 1 0) * z + conj (M 1 1)) =
      normSq (M 1 0 * conj z + M 1 1) := fun z => by
    have h : conj (M 1 0 * conj z + M 1 1) = conj (M 1 0) * z + conj (M 1 1) := by
      simp only [map_add, map_mul, conj_conj]
    rw [← h, normSq_conj]
  have h2 : normSq (conj (M 1 0)) = normSq (M 1 0) := normSq_conj _
  refine IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_
  · show conj ((M • reflection p).z) = (SpecialLinearGroup.map (starRingEnd ℂ) M • p).z
    rw [smul_z_eq, smul_z_eq, hM, hM, hM, hM, h1, h2, reflection_apply_z, reflection_apply_t,
      map_div₀, conj_ofReal]
    congr 1
    simp only [map_add, map_mul, conj_conj, map_pow, conj_ofReal]
  · show (M • reflection p).t = (SpecialLinearGroup.map (starRingEnd ℂ) M • p).t
    rw [smul_t_eq, smul_t_eq, hM, hM, h1, h2, reflection_apply_z, reflection_apply_t]

/-- The square of an isometry of hyperbolic 3-space is the Poincaré extension of a Möbius
transformation. -/
theorem exists_moebius_eq_mul_self (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, f * f = moebius A := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection f
  · exact ⟨A * A, (map_mul moebius A A).symm⟩
  · refine ⟨A * SpecialLinearGroup.map (starRingEnd ℂ) A, ?_⟩
    rw [map_mul, ← reflection_mul_moebius_mul_reflection]
    simp only [mul_assoc]

/-! ### Dilations along a geodesic -/

/-- The isometries `(z, t) ↦ (exp u * z, exp (re u) * t)`, conjugated by a fixed isometry `h`:
a homomorphism from the additive group of the complex numbers to the isometry group. Its elements
are the translations along the image under `h` of the vertical line through `(0, 1)`, composed
with rotations about that line. -/
def dilationHom (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    Multiplicative ℂ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) where
  toFun u := h * moebius (affineMatrix (Multiplicative.toAdd u) 0) * h⁻¹
  map_one' := by
    show h * moebius (affineMatrix 0 0) * h⁻¹ = 1
    rw [affineMatrix_zero_zero, map_one, mul_one, mul_inv_cancel]
  map_mul' u v := by
    show h * moebius (affineMatrix (Multiplicative.toAdd u + Multiplicative.toAdd v) 0) * h⁻¹ =
      h * moebius (affineMatrix (Multiplicative.toAdd u) 0) * h⁻¹ *
        (h * moebius (affineMatrix (Multiplicative.toAdd v) 0) * h⁻¹)
    have h1 : affineMatrix (Multiplicative.toAdd u + Multiplicative.toAdd v) 0 =
        affineMatrix (Multiplicative.toAdd u) 0 * affineMatrix (Multiplicative.toAdd v) 0 := by
      rw [affineMatrix_mul, mul_zero, add_zero]
    rw [h1, map_mul]
    group

/-- The value of `dilationHom h` at `u`. -/
theorem dilationHom_ofAdd (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ) :
    dilationHom h (Multiplicative.ofAdd u) = h * moebius (affineMatrix u 0) * h⁻¹ :=
  rfl

/-- The isometry `dilationHom h u` moves the point `h (0, 1)` by the distance `|re u|`. -/
theorem dist_dilationHom_apply (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ) :
    dist (dilationHom h (Multiplicative.ofAdd u) (h basePoint)) (h basePoint) = |u.re| := by
  have h1 : dilationHom h (Multiplicative.ofAdd u) (h basePoint) =
      h (affineMatrix u 0 • basePoint) := by
    show h (moebius (affineMatrix u 0) (h⁻¹ (h basePoint))) = _
    rw [show h⁻¹ (h basePoint) = basePoint from h.symm_apply_apply basePoint, moebius_apply]
  have h2 : affineMatrix u 0 • basePoint = UpperHalfSpace.mk 0 (Real.exp u.re) (Real.exp_pos _) :=
    UpperHalfSpace.ext (by rw [affineMatrix_smul_z, basePoint_z, mul_zero, add_zero]; rfl)
      (by rw [affineMatrix_smul_t, basePoint_t, mul_one]; rfl)
  rw [h1, h.dist_eq, h2]
  show dist (UpperHalfSpace.mk 0 (Real.exp u.re) (Real.exp_pos _)) (UpperHalfSpace.mk 0 1 one_pos) =
    |u.re|
  rw [dist_mk_mk_of_z_eq, one_div, Real.log_inv, Real.log_exp, abs_neg]

/-- A matrix of `SL(2, ℂ)` whose Möbius transformation commutes with `z ↦ exp u * z`, where
`re u > 0`, is diagonal: it is the matrix of a map `z ↦ exp v * z`. -/
theorem exists_eq_affineMatrix_of_commute {u : ℂ} (hu : 0 < u.re)
    (K : SpecialLinearGroup (Fin 2) ℂ)
    (hK : moebius (affineMatrix u 0) * moebius K = moebius K * moebius (affineMatrix u 0)) :
    ∃ v : ℂ, K = affineMatrix v 0 := by
  have hdet := Geodesic.det_eq K
  have hζ : exp (u / 2) * exp (-(u / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hζ0 : exp (u / 2) ≠ 0 := Complex.exp_ne_zero _
  have hζ0' : exp (-(u / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hnorm : ‖exp (-(u / 2))‖ < ‖exp (u / 2)‖ := by
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_lt_exp]
    simp
    linarith
  have hne : exp (u / 2) ≠ exp (-(u / 2)) := fun h => by rw [h] at hnorm; exact lt_irrefl _ hnorm
  have hne' : exp (u / 2) ≠ -exp (-(u / 2)) := fun h => by
    rw [h, norm_neg] at hnorm; exact lt_irrefl _ hnorm
  have hmul : moebius (affineMatrix u 0 * K) = moebius (K * affineMatrix u 0) := by
    rw [map_mul, map_mul, hK]
  have key := eq_or_eq_neg_of_forall_smul_eq (affineMatrix u 0 * K) (K * affineMatrix u 0)
    fun p => congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) hmul
  rw [affineMatrix_mul_coe, mul_affineMatrix_coe] at key
  have hdiag : K 0 1 = 0 ∧ K 1 0 = 0 := by
    rcases key with key | key
    · have h01 := congrFun (congrFun key 0) 1
      have h10 := congrFun (congrFun key 1) 0
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, mul_zero, zero_add] at h01 h10
      constructor
      · have h : K 0 1 * (exp (u / 2) - exp (-(u / 2))) = 0 := by linear_combination h01
        exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hne)
      · have h : K 1 0 * (exp (u / 2) - exp (-(u / 2))) = 0 := by linear_combination -h10
        exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hne)
    · exfalso
      have h00 := congrFun (congrFun key 0) 0
      have h01 := congrFun (congrFun key 0) 1
      have h11 := congrFun (congrFun key 1) 1
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, mul_zero, zero_add, Matrix.neg_apply]
        at h00 h01 h11
      have e00 : K 0 0 = 0 := by
        have h : K 0 0 * (2 * exp (u / 2)) = 0 := by linear_combination h00
        exact (mul_eq_zero.1 h).resolve_right (mul_ne_zero two_ne_zero hζ0)
      have e01 : K 0 1 = 0 := by
        have h : K 0 1 * (exp (u / 2) + exp (-(u / 2))) = 0 := by linear_combination h01
        refine (mul_eq_zero.1 h).resolve_right fun h0 => hne' ?_
        linear_combination h0
      rw [e00, e01, zero_mul, zero_mul, sub_zero] at hdet
      exact zero_ne_one hdet
  obtain ⟨h01, h10⟩ := hdiag
  rw [h01, zero_mul, sub_zero] at hdet
  have h00 : K 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at hdet; exact zero_ne_one hdet
  refine ⟨2 * Complex.log (K 0 0), Subtype.ext ?_⟩
  have e1 : exp (2 * Complex.log (K 0 0) / 2) = K 0 0 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_log h00]
  have e2 : exp (-(2 * Complex.log (K 0 0) / 2)) = K 1 1 := by
    rw [Complex.exp_neg, e1]
    exact (eq_inv_of_mul_eq_one_right hdet).symm
  show (K : Matrix (Fin 2) (Fin 2) ℂ) =
    !![exp (2 * Complex.log (K 0 0) / 2), 0 * exp (-(2 * Complex.log (K 0 0) / 2)); 0,
      exp (-(2 * Complex.log (K 0 0) / 2))]
  rw [e1, e2, zero_mul]
  conv_lhs => rw [Matrix.eta_fin_two (K : Matrix (Fin 2) (Fin 2) ℂ), h01, h10]

/-! ### Commuting independent elements -/

/-- A loxodromic element and an independent Möbius transformation that commutes with it do not
both lie in a group of isometries for which every closed ball meets only finitely many of its
translates. -/
theorem not_commute_conj_dilation {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {u : ℂ} (hu : 0 < u.re) (P B : SpecialLinearGroup (Fin 2) ℂ)
    (hA : moebius P * moebius (affineMatrix u 0) * (moebius P)⁻¹ ∈ Γ) (hB : moebius B ∈ Γ)
    (hab : moebius P * moebius (affineMatrix u 0) * (moebius P)⁻¹ * moebius B =
      moebius B * (moebius P * moebius (affineMatrix u 0) * (moebius P)⁻¹))
    (hind : ∀ m n : ℤ,
      (moebius P * moebius (affineMatrix u 0) * (moebius P)⁻¹) ^ m * moebius B ^ n = 1 →
        m = 0 ∧ n = 0) : False := by
  have hK : moebius (affineMatrix u 0) * moebius (P⁻¹ * B * P) =
      moebius (P⁻¹ * B * P) * moebius (affineMatrix u 0) := by
    rw [map_mul, map_mul, map_inv]
    calc moebius (affineMatrix u 0) * ((moebius P)⁻¹ * moebius B * moebius P)
        = (moebius P)⁻¹ *
          (moebius P * moebius (affineMatrix u 0) * (moebius P)⁻¹ * moebius B) * moebius P := by
          group
      _ = (moebius P)⁻¹ * (moebius B * (moebius P * moebius (affineMatrix u 0) *
          (moebius P)⁻¹)) * moebius P := by rw [hab]
      _ = (moebius P)⁻¹ * moebius B * moebius P * moebius (affineMatrix u 0) := by group
  obtain ⟨v, hv⟩ := exists_eq_affineMatrix_of_commute hu (P⁻¹ * B * P) hK
  have hB' : moebius B = dilationHom (moebius P) (Multiplicative.ofAdd v) := by
    rw [dilationHom_ofAdd, ← hv, map_mul, map_mul, map_inv]
    group
  rw [hB'] at hB hind
  rw [← dilationHom_ofAdd] at hA hind
  set φ := dilationHom (moebius P) with hφ
  have hpow : ∀ m n : ℤ, φ (Multiplicative.ofAdd u) ^ m * φ (Multiplicative.ofAdd v) ^ n =
      φ (Multiplicative.ofAdd (m * u + n * v)) := fun m n => by
    have h1 : Multiplicative.ofAdd ((m : ℂ) * u + n * v) =
        Multiplicative.ofAdd u ^ m * Multiplicative.ofAdd v ^ n := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, zsmul_eq_mul, zsmul_eq_mul]
    rw [h1, map_mul, map_zpow, map_zpow]
  set F : ℤ → UpperHalfSpace ≃ᵢ UpperHalfSpace := fun n =>
    φ (Multiplicative.ofAdd u) ^ (-round (n * v.re / u.re)) * φ (Multiplicative.ofAdd v) ^ n
    with hF
  have hFn : ∀ n : ℤ, F n =
      φ (Multiplicative.ofAdd ((-round (n * v.re / u.re) : ℤ) * u + n * v)) := fun n =>
    hpow _ _
  have hmem : ∀ n, F n ∈ {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ Γ ∧
      (g '' closedBall (moebius P basePoint) (u.re / 2) ∩
        closedBall (moebius P basePoint) (u.re / 2)).Nonempty} := fun n => by
    refine ⟨Γ.mul_mem (Γ.zpow_mem hA _) (Γ.zpow_mem hB _), F n (moebius P basePoint),
      ⟨_, mem_closedBall_self (by positivity), rfl⟩, mem_closedBall.2 ?_⟩
    rw [hFn, dist_dilationHom_apply]
    have h1 : ((-round (n * v.re / u.re) : ℤ) * u + n * v : ℂ).re =
        u.re * (n * v.re / u.re - round (n * v.re / u.re)) := by
      have e1 : (((-round (n * v.re / u.re) : ℤ) : ℂ) * u).re =
          -(round (n * v.re / u.re) : ℝ) * u.re := by
        rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul]
        push_cast
        ring
      have e2 : ((n : ℂ) * v).re = n * v.re := by
        rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul]
      rw [Complex.add_re, e1, e2]
      field_simp
      ring
    rw [h1, abs_mul, abs_of_pos hu]
    have h2 := abs_sub_round (n * v.re / u.re)
    nlinarith
  have hinj : Function.Injective F := fun n n' h => by
    rw [hFn, hFn] at h
    have h1 : φ (Multiplicative.ofAdd (((-round (n * v.re / u.re) : ℤ) -
        (-round (n' * v.re / u.re) : ℤ) : ℤ) * u + ((n - n' : ℤ) : ℂ) * v)) = 1 := by
      have h2 : Multiplicative.ofAdd ((((-round (n * v.re / u.re) : ℤ) -
          (-round (n' * v.re / u.re) : ℤ) : ℤ) : ℂ) * u + ((n - n' : ℤ) : ℂ) * v) =
          Multiplicative.ofAdd (((-round (n * v.re / u.re) : ℤ) : ℂ) * u + (n : ℂ) * v) /
            Multiplicative.ofAdd
              (((-round (n' * v.re / u.re) : ℤ) : ℂ) * u + (n' : ℂ) * v) := by
        rw [← ofAdd_sub]
        congr 1
        push_cast
        ring
      rw [h2, map_div, h, div_self']
    rw [← hpow] at h1
    have h3 := (hind _ _ h1).2
    omega
  exact Set.infinite_of_injective_forall_mem hinj hmem (hpd _ _)

/-- The Möbius transformation `z ↦ z + 1` is the horizontal translation by `1`. -/
theorem moebius_affineMatrix_zero_one : moebius (affineMatrix 0 1) = translation 1 :=
  IsometryEquiv.ext fun p => UpperHalfSpace.ext
    (by rw [moebius_apply, affineMatrix_smul_z, Complex.exp_zero, one_mul]; rfl)
    (by rw [moebius_apply, affineMatrix_smul_t, Complex.zero_re, Real.exp_zero, one_mul]; rfl)

/-- In a group of isometries of hyperbolic 3-space that acts freely and properly discontinuously
a Möbius transformation that commutes with an independent one has trace `± 2`. -/
theorem trace_eq_two_or_eq_neg_two_of_moebius_commute
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {A B : SpecialLinearGroup (Fin 2) ℂ} (hA : moebius A ∈ Γ) (hB : moebius B ∈ Γ)
    (hab : moebius A * moebius B = moebius B * moebius A)
    (hind : ∀ m n : ℤ, moebius A ^ m * moebius B ^ n = 1 → m = 0 ∧ n = 0) :
    (A : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨ (A : Matrix (Fin 2) (Fin 2) ℂ).trace = -2 := by
  have hne : moebius A ≠ 1 := fun h1 => by
    have h2 := (hind 1 0 (by rw [zpow_one, zpow_zero, mul_one, h1])).1
    exact one_ne_zero h2
  by_cases htr : (A : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
      |(A : Matrix (Fin 2) (Fin 2) ℂ).trace.re| ≤ 2
  · obtain ⟨him, hre⟩ := htr
    rcases hre.lt_or_eq with hlt | heq
    · exfalso
      rw [Matrix.trace_fin_two] at him hlt
      obtain ⟨p, hp⟩ := (exists_smul_eq_self_iff A).2 (Or.inr (Or.inr ⟨him, hlt⟩))
      exact hne (hfree _ hA p hp)
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 heq with h | h
      · exact Or.inl (Complex.ext (by rw [h]; rfl) (by rw [him]; rfl))
      · exact Or.inr (Complex.ext (by rw [h]; rfl) (by rw [him]; simp))
  · exfalso
    obtain ⟨u, hu, P, hP⟩ := (exists_moebius_eq_conj_dilation_iff A).2 htr
    rw [hP] at hA hab hind
    exact not_commute_conj_dilation hpd hu P B hA hB hab hind

/-- Let `Γ` be a group of isometries of hyperbolic 3-space that acts freely and such that every
closed ball meets only finitely many of its translates. If `Γ` contains two commuting Möbius
transformations that generate a free abelian group of rank two, then a conjugate of `Γ`
contains a horizontal translation other than the identity: the first of the two is parabolic. -/
theorem exists_conj_translation_mem_of_moebius_commute
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {A B : SpecialLinearGroup (Fin 2) ℂ} (hA : moebius A ∈ Γ) (hB : moebius B ∈ Γ)
    (hab : moebius A * moebius B = moebius B * moebius A)
    (hind : ∀ m n : ℤ, moebius A ^ m * moebius B ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : ℂ),
      w ≠ 0 ∧ h⁻¹ * translation w * h ∈ Γ := by
  have hne : moebius A ≠ 1 := fun h1 => by
    have h2 := (hind 1 0 (by rw [zpow_one, zpow_zero, mul_one, h1])).1
    exact one_ne_zero h2
  obtain ⟨P, hP⟩ := (exists_moebius_eq_conj_translation_iff A).2
    ⟨hne, trace_eq_two_or_eq_neg_two_of_moebius_commute hfree hpd hA hB hab hind⟩
  refine ⟨(moebius P)⁻¹, 1, one_ne_zero, ?_⟩
  rw [inv_inv, ← moebius_affineMatrix_zero_one, ← hP]
  exact hA

/-- **Commuting independent elements of the group of a complete hyperbolic 3-manifold are
parabolic.** If the group of a complete hyperbolic structure contains two commuting isometries
`a` and `b` with `a ^ m * b ^ n ≠ 1` unless `m = n = 0`, then a conjugate of the group contains a
horizontal translation `(z, t) ↦ (z + w, t)` with `w ≠ 0`. -/
theorem CompleteStructure.exists_conj_translation_mem_of_commute {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) {a b : UpperHalfSpace ≃ᵢ UpperHalfSpace} (ha : a ∈ S.Γ)
    (hb : b ∈ S.Γ) (hab : a * b = b * a)
    (hind : ∀ m n : ℤ, a ^ m * b ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : ℂ),
      w ≠ 0 ∧ h⁻¹ * translation w * h ∈ S.Γ := by
  obtain ⟨A, hA⟩ := exists_moebius_eq_mul_self a
  obtain ⟨B, hB⟩ := exists_moebius_eq_mul_self b
  have hc : Commute a b := hab
  refine exists_conj_translation_mem_of_moebius_commute S.free S.properlyDiscontinuous
    (A := A) (B := B) (hA ▸ S.Γ.mul_mem ha ha) (hB ▸ S.Γ.mul_mem hb hb) ?_ fun m n h => ?_
  · rw [← hA, ← hB]
    exact (hc.mul_left hc).mul_right (hc.mul_left hc)
  · rw [← hA, ← hB, ← pow_two, ← pow_two, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul] at h
    have h1 := hind _ _ h
    omega

end Hyperbolic
