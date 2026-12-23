/-
The framed Floer rank of the surgeries of slope four on the figure-eight knot.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CountRigid
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FigureEightSurgery
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Proofs.MarkedSplitting
import Canon.Lemmas.Manifold3.SurgeryHomology

/-!
# The surgeries of slope `± 4` on the figure-eight knot

The slopes `± 4` are the boundary slopes of the figure-eight knot.  The equations of the irreducible
characters of the filling reduce there to `m ^ 2 = -1` and `t ^ 2 - 5 t + 5 = 0`, so that there are
two irreducible characters besides the three abelian ones, and both solutions are simple.  So the
count of `FarTopology.SkeinFloer.hasFramedFloerRank_zero_of_rigid` applies: the degree zero part of
the framed Floer cohomology has dimension five.

## Main results

* `FurtherProofs.SkeinFloer.ncard_characterSet_four`: there are five characters.
* `FurtherProofs.SkeinFloer.exists_commutator_eq_four`: every first order deformation of a
  representation is a conjugation.
* `FurtherProofs.SkeinFloer.hasFramedFloerRank_four`: the framed Floer rank is five.
-/

open scoped Manifold ContDiff MatrixGroups
open CharacterVariety Matrix TrivSqZeroExt Skein.FigureEightFilling

namespace FurtherProofs.SkeinFloer

section Ring

variable {R : Type*} [CommRing R]

/-- The slope equation at `p = ± 4`, `q = ± 1` over a commutative ring: the eigenvalue of the
longitude is `n ^ 4` or `m ^ 4`. -/
theorem eq_pow_four_of_zpow_mul_zpow {p q : ℤ} (hp : |p| = 4) (hq : |q| = 1) {m n l : R}
    (h : m * n = 1) (u v : Rˣ) (hu : (u : R) = m) (hv : (v : R) = l)
    (hs : u ^ p * v ^ q = 1) : l = n ^ 4 ∨ l = m ^ 4 := by
  have hn : ((u⁻¹ : Rˣ) : R) = n := Units.inv_eq_of_mul_eq_one_right (by rw [hu, h])
  have key : v = u⁻¹ ^ 4 ∨ v = u ^ 4 := by
    rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl <;>
      rcases eq_or_eq_neg_of_abs_eq hq with rfl | rfl
    · left
      rw [zpow_one] at hs
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_right (by exact_mod_cast hs)
    · right
      rw [_root_.zpow_neg_one] at hs
      exact (mul_inv_eq_one.1 (by exact_mod_cast hs)).symm
    · right
      rw [zpow_one, _root_.zpow_neg] at hs
      exact (inv_mul_eq_one.1 (by exact_mod_cast hs)).symm
    · left
      rw [_root_.zpow_neg_one, _root_.zpow_neg, ← mul_inv, inv_eq_one] at hs
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_right (by exact_mod_cast hs)
  rcases key with h' | h'
  · left
    rw [← hv, h', Units.val_pow_eq_pow_val, hn]
  · right
    rw [← hv, h', Units.val_pow_eq_pow_val, hu]

end Ring

/-- **The parameters at the slopes `± 4`**: the meridian has order four. -/
theorem sq_eq_neg_one {p q : ℤ} (hp : |p| = 4) (hq : |q| = 1) {m n t : ℂ} (h : m * n = 1)
    (hφ : rileyRel m n t = 0) (hs : m ^ p * longitudeEntry m n t ^ q = 1) :
    m ^ 2 = -1 ∧ t ^ 2 - 5 * t + 5 = 0 := by
  have hl := longitudeEntry_mul_swap_eq_one h hφ
  have hsum := longitudeEntry_add_swap m n t h
  have hm0 := left_ne_zero_of_mul_eq_one h
  have hl0 := left_ne_zero_of_mul_eq_one hl
  have key : longitudeEntry m n t = n ^ 4 ∨ longitudeEntry m n t = m ^ 4 :=
    eq_pow_four_of_zpow_mul_zpow hp hq h (Units.mk0 m hm0) (Units.mk0 _ hl0) rfl rfl
      (Units.ext (by simpa using hs))
  have hu : m ^ 2 + n ^ 2 = -2 := by
    have h4 : (m * n) ^ 4 = 1 := by rw [h, one_pow]
    have hl' : longitudeEntry m n t + longitudeEntry n m t = m ^ 4 + n ^ 4 := by
      rcases key with hk | hk
      · have : longitudeEntry n m t = m ^ 4 := by
          refine mul_left_cancel₀ hl0 ?_
          rw [hl, hk]
          linear_combination -h4
        rw [hk, this, add_comm]
      · have : longitudeEntry n m t = n ^ 4 := by
          refine mul_left_cancel₀ hl0 ?_
          rw [hl, hk]
          linear_combination -h4
        rw [hk, this]
    rw [hl'] at hsum
    linear_combination hsum + 2 * (m * n + 1) * h
  have hm : m ^ 2 = -1 := by
    have : (m ^ 2 + 1) ^ 2 = 0 := by
      linear_combination m ^ 2 * hu - (m * n + 1) * h
    linear_combination (pow_eq_zero_iff two_ne_zero).1 this
  refine ⟨hm, ?_⟩
  unfold rileyRel at hφ
  rw [hu] at hφ
  linear_combination hφ

variable {p q : ℤ}

/-- The two irreducible values at the slopes `± 4`. -/
theorem irreducibleValues_four (hp : |p| = 4) (hq : |q| = 1) :
    ∃ v w : ℂ, v ≠ w ∧ irreducibleValues p q = {(0, v), (0, w)} := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ℂ) two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  refine ⟨(1 + s) / 2, (1 - s) / 2, fun h => hs0 (by linear_combination h), ?_⟩
  have hI : Complex.I⁻¹ = -Complex.I := Complex.inv_I
  have hI4 : Complex.I ^ p = 1 := by
    rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl
    · exact_mod_cast Complex.I_pow_four
    · rw [_root_.zpow_neg, inv_eq_one]
      exact_mod_cast Complex.I_pow_four
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨m, t⟩, ⟨hm0, -, hφ, hsl⟩, h⟩
    obtain ⟨hm, ht⟩ := sq_eq_neg_one hp hq (mul_inv_cancel₀ hm0) hφ hsl
    have hinv : m⁻¹ = -m := by
      refine inv_eq_of_mul_eq_one_right ?_
      linear_combination -hm
    simp only [hinv, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h0 : x = 0 := by linear_combination -h1
    have hy : (y - (1 + s) / 2) * (y - (1 - s) / 2) = 0 := by
      have : y = -2 + t := by linear_combination -h2 + 2 * hm
      rw [this]
      linear_combination ht - hs / 4
    rcases mul_eq_zero.1 hy with h' | h'
    · exact Or.inl (Prod.ext h0 (sub_eq_zero.1 h'))
    · exact Or.inr (Prod.ext h0 (sub_eq_zero.1 h'))
  · have key : ∀ t : ℂ, t ^ 2 - 5 * t + 5 = 0 → ((0 : ℂ), -2 + t) ∈ irreducibleValues p q := by
      intro t ht
      refine ⟨(Complex.I, t), ⟨Complex.I_ne_zero, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Complex.I_sq]
        norm_num
      · unfold rileyRel
        simp only [hI, neg_sq, Complex.I_sq]
        linear_combination ht
      · have : longitudeEntry Complex.I Complex.I⁻¹ t = 1 := by
          unfold longitudeEntry
          rw [hI, show (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, neg_sq, Complex.I_sq]
          ring
        simp only [this, _root_.one_zpow, mul_one, hI4]
      · simp only [hI, neg_sq, Complex.I_sq, add_neg_cancel]
        norm_num
    rintro (h | h)
    · rw [h]
      convert key ((5 + s) / 2) (by linear_combination hs / 4) using 2
      ring
    · rw [Set.mem_singleton_iff.1 h]
      convert key ((5 - s) / 2) (by linear_combination hs / 4) using 2
      ring

/-- **Five characters.**  A group with the presentation of the filling of the figure-eight knot at
the slope `± 4` has five characters. -/
theorem ncard_characterSet_four {Γ : Type*} [Group Γ] {a b : Γ} (hp : |p| = 4) (hq : |q| = 1)
    (hgen : Subgroup.closure {a, b} = ⊤) (hf : IsFillingPair p q a b)
    (hlift : ∀ A B : SpecialLinearGroup (Fin 2) ℂ, IsFillingPair p q A B →
      ∃ ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ, ρ a = A ∧ ρ b = B) :
    (characterSet Γ).Finite ∧ (characterSet Γ).ncard = 5 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    norm_num at hp
  obtain ⟨hfinA, hcardA⟩ := ncard_abelianValues hp0
  obtain ⟨v, w, hvw, hI⟩ := irreducibleValues_four hp hq
  have himage := image_valuePair hp0 hf hlift
  have hinj := injOn_valuePair hgen hf
  have hfinI : (irreducibleValues p q).Finite := hI ▸ Set.toFinite _
  refine ⟨Set.Finite.of_finite_image (himage ▸ hfinI.union hfinA) hinj, ?_⟩
  have h4 : p.natAbs = 4 := by
    rw [Int.abs_eq_natAbs] at hp
    exact_mod_cast hp
  rw [← hinj.ncard_image, himage,
    Set.ncard_union_eq (disjoint_irreducibleValues_abelianValues hp0) hfinI hfinA, hcardA, h4, hI,
    Set.ncard_pair fun h => hvw (Prod.ext_iff.1 h).2]

/-- Over a square zero extension of `ℂ` a simple root of a quadratic polynomial is constant. -/
theorem eq_algebraMap_of_quadratic {S : Type*} [CommRing S] [Algebra ℂ S] (π : S →ₐ[ℂ] ℂ)
    (hπ : ∀ a b : S, π a = 0 → π b = 0 → a * b = 0) {b c : ℂ} {y : S}
    (h₀ : π y ^ 2 + b * π y + c = 0) (hne : 2 * π y + b ≠ 0)
    (h : y ^ 2 + algebraMap ℂ S b * y + algebraMap ℂ S c = 0) : y = algebraMap ℂ S (π y) := by
  have hδ : π (y - algebraMap ℂ S (π y)) = 0 := by simp
  have hδδ := hπ _ _ hδ hδ
  have h₁ := congrArg (algebraMap ℂ S) h₀
  simp only [map_add, map_mul, map_pow, map_zero] at h₁
  have h₂ : algebraMap ℂ S (2 * π y + b) * (y - algebraMap ℂ S (π y)) = 0 := by
    rw [map_add, map_mul, map_ofNat]
    linear_combination h - h₁ - hδδ
  exact sub_eq_zero.1 (((IsUnit.mk0 _ hne).map (algebraMap ℂ S)).mul_right_eq_zero.1 h₂)

/-- **First order rigidity at the slopes `± 4`.**  Over a square zero extension of `ℂ` a pair of
triangular matrices with the relations of the filling, the lower left entry of the second a unit,
has constant diagonal and constant trace of the product. -/
theorem eq_algebraMap_of_isFillingPair_triangular {S : Type*} [CommRing S] [Algebra ℂ S]
    (π : S →ₐ[ℂ] ℂ) (hπ : ∀ a b : S, π a = 0 → π b = 0 → a * b = 0) (hp : |p| = 4) (hq : |q| = 1)
    {m n c d : S} (h : m * n = 1) (hd : π d ≠ 0)
    (hf : IsFillingPair p q (upperMatrix m n c h) (lowerMatrix m n d h)) :
    m = algebraMap ℂ S (π m) ∧ c * d = algebraMap ℂ S (π (c * d)) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    norm_num at hp
  have h₀ : π m * π n = 1 := by rw [← map_mul, h, map_one]
  have hu₀ : SpecialLinearGroup.map π.toRingHom (upperMatrix m n c h) =
      upperMatrix (π m) (π n) (π c) h₀ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_upperMatrix]
  have hl₀' : SpecialLinearGroup.map π.toRingHom (lowerMatrix m n d h) =
      lowerMatrix (π m) (π n) (π d) h₀ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_lowerMatrix]
  have hf₀ := hf.map (SpecialLinearGroup.map π.toRingHom)
  rw [hu₀, hl₀'] at hf₀
  obtain ⟨-, -, hφ₀, hs₀⟩ := parameter_of_isFillingPair_triangular hp0 h₀ hd hf₀
  obtain ⟨hm₀, ht₀⟩ := sq_eq_neg_one hp hq h₀ hφ₀ hs₀
  rw [← map_mul] at ht₀
  have hφ : rileyRel m n (c * d) = 0 :=
    (((IsUnit.of_mul_eq_one _ h).mul
      (FarTopology.SkeinFloer.isUnit_of_apply_ne_zero π hπ hd)).mul_right_eq_zero).1
      (mul_rileyRel_eq_zero h hf.1)
  obtain ⟨hl1, hl0⟩ := longitudeWord_apply h hφ
  have hl := longitudeEntry_mul_swap_eq_one h hφ
  set t := c * d with ht
  have key : longitudeEntry m n t = n ^ 4 ∨ longitudeEntry m n t = m ^ 4 :=
    eq_pow_four_of_zpow_mul_zpow hp hq h ⟨m, n, h, by rw [mul_comm, h]⟩
      ⟨longitudeEntry m n t, longitudeEntry n m t, hl, by rw [mul_comm, hl]⟩ rfl rfl
      (units_zpow_mul_zpow_eq_one (by simp [coe_upperMatrix]) hl1 _ _
        (by simp [coe_upperMatrix]) hl0 hf.2)
  -- the square of the meridian eigenvalue is constant
  obtain ⟨e, he⟩ : ∃ e : S, e = m ^ 2 + 1 := ⟨_, rfl⟩
  have hπe : π e = 0 := by
    rw [he, map_add, map_pow, hm₀, map_one, neg_add_cancel]
  have hee : e * e = 0 := hπ _ _ hπe hπe
  have hm : m ^ 2 = -1 + e := by linear_combination -he
  have hn : n ^ 2 = -1 - e := by
    linear_combination n ^ 2 * (1 + e) * hm - (1 + e) * (m * n + 1) * h + n ^ 2 * hee
  have he0 : e = 0 := by
    have hunit : ∀ k : ℂ, (k = 3 ∨ k = 7) → IsUnit (algebraMap ℂ S k - 2 * t) := fun k hk =>
      FarTopology.SkeinFloer.isUnit_of_apply_ne_zero π hπ fun h0 => by
        have h1 : k - 2 * π t = 0 := by simpa [map_ofNat] using h0
        rcases hk with rfl | rfl
        · have : (1 : ℂ) = 0 := by linear_combination -4 * ht₀ - (2 * π t - 7) * h1
          exact one_ne_zero this
        · have : (1 : ℂ) = 0 := by linear_combination -4 * ht₀ - (2 * π t - 3) * h1
          exact one_ne_zero this
    unfold longitudeEntry at key
    rcases key with hk | hk
    · refine (hunit 3 (Or.inl rfl)).mul_left_eq_zero.1 ?_
      rw [map_ofNat]
      linear_combination hk + (2 - t) * hn - (1 - t) * hm
    · refine (hunit 7 (Or.inr rfl)).mul_left_eq_zero.1 ?_
      rw [map_ofNat]
      linear_combination hk + (2 - t) * hn - (1 - t) * hm + (m ^ 2 - 1 + e) * hm -
        (n ^ 2 - 1 - e) * hn
  rw [he0, add_zero] at hm
  rw [he0, sub_zero] at hn
  constructor
  · refine eq_algebraMap_of_quadratic π hπ (b := 0) (c := 1) (by linear_combination hm₀) ?_ ?_
    · rw [add_zero]
      exact mul_ne_zero two_ne_zero (left_ne_zero_of_mul_eq_one h₀)
    · rw [map_zero, map_one]
      linear_combination hm
  · refine eq_algebraMap_of_quadratic π hπ (b := -5) (c := 5) (by linear_combination ht₀) (fun h0 => ?_) ?_
    · have : (5 : ℂ) = 0 := by linear_combination (2 * π t - 5) * h0 - 4 * ht₀
      norm_num at this
    · rw [map_neg, map_ofNat]
      unfold rileyRel at hφ
      linear_combination hφ + (1 - t) * (hm + hn)

/-- A pair over a square zero extension whose value at the closed point is conjugate to a pair of
triangular matrices is conjugate to such a pair, for each factorisation of the characteristic
polynomial that lifts the one at the closed point. -/
theorem exists_conj_triangular {S : Type*} [CommRing S] [Algebra ℂ S] (π : S →ₐ[ℂ] ℂ)
    (hπ : ∀ a b : S, π a = 0 → π b = 0 → a * b = 0) {A B : SL(2, S)} {m n : S} (h : m * n = 1)
    (hA : A.1.trace = m + n) (hB : B.1.trace = m + n) {P : SL(2, ℂ)} {c d : ℂ}
    {h₀ : π m * π n = 1}
    (hPA : P * SpecialLinearGroup.map π.toRingHom A * P⁻¹ = upperMatrix (π m) (π n) c h₀)
    (hPB : P * SpecialLinearGroup.map π.toRingHom B * P⁻¹ = lowerMatrix (π m) (π n) d h₀)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ (Q : SL(2, S)) (c' d' : S), Q * A * Q⁻¹ = upperMatrix m n c' h ∧
      Q * B * Q⁻¹ = lowerMatrix m n d' h ∧ π d' ≠ 0 := by
  obtain ⟨P', hP'⟩ : ∃ P' : SL(2, S), SpecialLinearGroup.map π.toRingHom P' = P :=
    ⟨SpecialLinearGroup.map (algebraMap ℂ S) P, by
      apply Subtype.ext
      ext i j
      simp⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = P' * A * P'⁻¹ := ⟨_, rfl⟩
  have hA₁π : SpecialLinearGroup.map π.toRingHom A₁ = upperMatrix (π m) (π n) c h₀ := by
    rw [← hPA, hA₁, map_mul, map_mul, map_inv, hP']
  have e01 : π (A₁.1 0 1) = c := by
    simpa [coe_upperMatrix] using congrFun (congrFun (congrArg Subtype.val hA₁π) 0) 1
  have e00 : π (A₁.1 0 0) = π m := by
    simpa [coe_upperMatrix] using congrFun (congrFun (congrArg Subtype.val hA₁π) 0) 0
  obtain ⟨s, hs, hA₂⟩ := exists_conj_upperMatrix h (A := A₁)
    (by rw [hA₁, Skein.FigureEightFilling.trace_conj, hA])
    (FarTopology.SkeinFloer.isUnit_of_apply_ne_zero π hπ (e01.symm ▸ hc))
  have hs0 : π s = 0 := by
    have := congrArg π hs
    rw [map_mul, map_sub, e01, e00, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right hc
  obtain ⟨L, hL⟩ : ∃ L : SL(2, S), L = lowerMatrix 1 1 s (one_mul 1) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = L * (P' * B * P'⁻¹) * L⁻¹ := ⟨_, rfl⟩
  have hB₂π : π (B₂.1 1 0) = d := by
    have h1 : SpecialLinearGroup.map π.toRingHom L = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hL, coe_lowerMatrix, hs0]
    have h2 : SpecialLinearGroup.map π.toRingHom B₂ = lowerMatrix (π m) (π n) d h₀ := by
      rw [hB₂, map_mul, map_mul, map_inv, h1, one_mul, inv_one, mul_one, map_mul, map_mul,
        map_inv, hP', hPB]
    simpa [coe_lowerMatrix] using congrFun (congrFun (congrArg Subtype.val h2) 1) 0
  obtain ⟨r, hr⟩ := exists_conj_lowerMatrix h (B := B₂)
    (by rw [hB₂, Skein.FigureEightFilling.trace_conj, Skein.FigureEightFilling.trace_conj, hB])
    (FarTopology.SkeinFloer.isUnit_of_apply_ne_zero π hπ (hB₂π.symm ▸ hd))
  refine ⟨upperMatrix 1 1 r (one_mul 1) * L * P', A₁.1 0 1 + r * (n - m), B₂.1 1 0, ?_, ?_,
    hB₂π.symm ▸ hd⟩
  · rw [← conj_upperMatrix m n _ r h, ← hA₂, hA₁, hL]
    simp only [_root_.mul_inv_rev, mul_assoc]
  · rw [← hr, hB₂]
    simp only [_root_.mul_inv_rev, mul_assoc]

/-- **Constant traces at the slopes `± 4`.**  Over a square zero extension of `ℂ` a pair with the
relations of the filling, whose two values at the closed point are different, has constant traces of
the first matrix and of the product. -/
theorem trace_eq_algebraMap_four {S : Type*} [CommRing S] [Algebra ℂ S] (π : S →ₐ[ℂ] ℂ)
    (hπ : ∀ a b : S, π a = 0 → π b = 0 → a * b = 0) (hp : |p| = 4) (hq : |q| = 1) {A B : SL(2, S)}
    (hf : IsFillingPair p q A B)
    (hne : SpecialLinearGroup.map π.toRingHom A ≠ SpecialLinearGroup.map π.toRingHom B) :
    A.1.trace = algebraMap ℂ S (π A.1.trace) ∧
      (A * B).1.trace = algebraMap ℂ S (π (A * B).1.trace) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    norm_num at hp
  have hf₀ := hf.map (SpecialLinearGroup.map π.toRingHom)
  have htr₀ : (SpecialLinearGroup.map π.toRingHom A).1.trace = π A.1.trace := by
    simp [Matrix.trace_fin_two]
  obtain ⟨k, hk, hktr⟩ := exists_add_inv_eq (π A.1.trace)
  have hk2 : k ^ 2 = -1 := by
    obtain ⟨-, c, d, -, -, -, -, -, hφ, hs⟩ := (eq_or_exists_conj_triangular hp0 hf₀
      (mul_inv_cancel₀ hk) (by rw [htr₀, hktr])).resolve_left hne
    exact (sq_eq_neg_one hp hq (mul_inv_cancel₀ hk) hφ hs).1
  have hkinv : k⁻¹ = -k := inv_eq_of_mul_eq_one_right (by linear_combination -hk2)
  have hx : π A.1.trace = 0 := by rw [← hktr, hkinv, add_neg_cancel]
  have hxx := hπ _ _ hx hx
  -- a factorisation of the characteristic polynomial
  obtain ⟨m, hm⟩ : ∃ m : S, m = algebraMap ℂ S k + algebraMap ℂ S (1 / 2) * A.1.trace := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : S, n = -algebraMap ℂ S k + algebraMap ℂ S (1 / 2) * A.1.trace := ⟨_, rfl⟩
  have h : m * n = 1 := by
    have := congrArg (algebraMap ℂ S) hk2
    rw [map_pow, map_neg, map_one] at this
    rw [hm, hn]
    linear_combination -this + algebraMap ℂ S (1 / 2) ^ 2 * hxx
  have hA : A.1.trace = m + n := by
    have : algebraMap ℂ S (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℂ S), ← map_mul, ← map_one (algebraMap ℂ S)]
      norm_num
    rw [hm, hn]
    linear_combination -A.1.trace * this
  have h₀ : π m * π n = 1 := by rw [← map_mul, h, map_one]
  obtain ⟨P, c, d, hPA, hPB, hc, hd, -⟩ := (eq_or_exists_conj_triangular hp0 hf₀ h₀
    (by rw [htr₀, hA, map_add])).resolve_left hne
  obtain ⟨Q, c', d', hQA, hQB, hd'⟩ := exists_conj_triangular π hπ h hA
    (by rw [hf.1.trace_eq, hA]) hPA hPB hc hd
  have hf' := hf.map (MulAut.conj Q).toMonoidHom
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hQA, hQB] at hf'
  obtain ⟨hm', ht'⟩ := eq_algebraMap_of_isFillingPair_triangular π hπ hp hq h hd' hf'
  have hn' : n = algebraMap ℂ S (π n) := by
    refine left_inv_eq_right_inv (a := m) (by rw [mul_comm, h]) ?_
    rw [hm', ← map_mul, h₀, map_one]
  refine ⟨by rw [hA, map_add, map_add, ← hm', ← hn'], ?_⟩
  have hprod : (A * B).1.trace = m ^ 2 + n ^ 2 + c' * d' := by
    rw [← trace_upperMatrix_mul_lowerMatrix m n _ _ h, ← hQA, ← hQB,
      ← Skein.FigureEightFilling.trace_conj Q (A * B),
      show Q * A * Q⁻¹ * (Q * B * Q⁻¹) = Q * (A * B) * Q⁻¹ by simp [mul_assoc]]
  rw [hprod, map_add, map_add, map_add, map_add, map_pow, map_pow, map_pow, map_pow, ← hm', ← hn',
    ← ht']

open FarTopology.SkeinFloer FarTopology.SkeinFloer.FigureEight in
/-- **First order deformations at the slopes `± 4`.**  In a group with the presentation of the
filling every first order deformation of a representation is a conjugation. -/
theorem exists_commutator_eq_four {Γ : Type*} [Group Γ] {a b : Γ} (hp : |p| = 4) (hq : |q| = 1)
    (hgen : Subgroup.closure {a, b} = ⊤) (hf : IsFillingPair p q a b) {ρ : Γ →* SL(2, ℂ)}
    {σ : Γ →* SL(2, DualNumber ℂ)} (hσ : ∀ g, (σ g).1.map fst = (ρ g).1) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ g).1 - (ρ g).1 * A := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    norm_num at hp
  have hπ : ∀ u v : DualNumber ℂ, fstHom ℂ ℂ ℂ u = 0 → fstHom ℂ ℂ ℂ v = 0 → u * v = 0 :=
    fun _ _ => dualNumber_mul_eq_zero
  have hmap : ∀ g, SpecialLinearGroup.map (fstHom ℂ ℂ ℂ).toRingHom (σ g) = ρ g :=
    fun g => Subtype.ext (hσ g)
  by_cases he : ρ a = ρ b
  · have hpow := (hf.map ρ).2
    rw [← he, longitudeWord_self, _root_.one_zpow, mul_one] at hpow
    obtain ⟨Q, hQ, hQσ⟩ := exists_conj_const (fstHom ℂ ℂ ℂ) hπ hp0 hf hgen σ
      (by rw [hmap, hmap, he]) (by rw [hmap, hpow])
    exact exists_commutator_eq_of_conj_const hσ hQ hQσ
  · obtain ⟨ha, hab⟩ := trace_eq_algebraMap_four (fstHom ℂ ℂ ℂ) hπ hp hq (hf.map σ)
      (by rwa [hmap, hmap])
    have hall : ∀ g, (σ g).1.trace ∈ (algebraMap ℂ (DualNumber ℂ)).range := fun g => by
      have hg : σ g ∈ Subgroup.closure {σ a, σ b} := by
        rw [← Set.image_pair, ← MonoidHom.map_closure, hgen]
        exact Subgroup.mem_map_of_mem _ (Subgroup.mem_top g)
      have hA : (σ a).1.trace ∈ (algebraMap ℂ (DualNumber ℂ)).range := ⟨_, ha.symm⟩
      exact trace_mem_of_mem_closure_pair (algebraMap ℂ (DualNumber ℂ)).range hA
        (by rw [(hf.map σ).1.trace_eq]; exact hA) ⟨_, hab.symm⟩ hg
    refine exists_commutator_eq_of_forall_trace_eq_zero
      ((not_exists_eigenvector_or_eq hp0 hf ρ).resolve_right fun h => he h.1) (fun g h => ?_)
      fun g => ?_
    · rw [← hσ, ← hσ, map_mul]
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · obtain ⟨c, hc⟩ := hall g
      have := congrArg snd hc
      rw [Matrix.trace_fin_two, algebraMap_eq_inl, snd_inl] at this
      rw [Matrix.trace_fin_two]
      simpa using this.symm

open FarTopology.SkeinFloer FarTopology.SkeinFloer.FigureEight in
/-- **The framed Floer rank at the slopes `± 4`.**  For the surgeries of slope `± 4` on the
figure-eight knot the framed `SL(2, ℂ)` Floer cohomology has dimension five in degree zero. -/
theorem hasFramedFloerRank_four (hp : |p| = 4) (hq : |q| = 1)
    {T : Knot.Tube Knot.figureEight.toSphere} (hT : T.IsZeroFramed) {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    HasFramedFloerRank ℂ M 0 5 := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : CompactSpace M := by
    obtain ⟨-, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := hM
    exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
      (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  have := hM.pathConnectedSpace_of_sphere
  refine hasFramedFloerRank_zero_of_rigid ℂ _ (exists_splittingMarking oM) fun y => ?_
  obtain ⟨p', q', α, β, hpp, hqq, hgen, hf, hlift⟩ :=
    exists_isFillingPair_fundamentalGroup hT hM y
  have hp' : p' ≠ 0 := by
    rw [← abs_ne_zero, hpp, hp]
    norm_num
  obtain ⟨hfin, hcard⟩ := ncard_characterSet_four (hpp.trans hp) (hqq.trans hq) hgen hf hlift
  have := hfin.to_subtype
  exact ⟨fun ρ hρ => ((not_exists_eigenvector_or_eq hp' hf ρ).resolve_left (not_not_intro hρ)).elim
      (exists_conj_diag hp' hgen ρ),
    fun _ _ hσ => exists_commutator_eq_four (hpp.trans hp) (hqq.trans hq) hgen hf hσ,
    Finite.of_equiv _ characterPointsEquiv.symm, hcard⟩

end FurtherProofs.SkeinFloer
