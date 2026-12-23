/-
The finitely many wide tubes and the generators of their stabilisers.
-/
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Covering
import Mathlib.GroupTheory.Archimedean

/-!
# The wide tubes of a structure of finite volume

The elements preserving the axis of a wide tube are diagonal in its frame and are, up to sign,
the powers of one of them. In finite volume the tubes have finitely many orbits.

## Main results

* `Hyperbolic.ThickTriangulation.exists_axial_generator`: the generator.
* `Hyperbolic.ThickTriangulation.ThickNet.exists_tube_frames`: one frame in each orbit of tubes.
-/

noncomputable section

open Complex Matrix MatrixGroups Set

namespace Hyperbolic.ThickTriangulation

open Jorgensen SiteCells

variable {H : Subgroup SL(2, ℂ)} (hH : IsLift H)

/-- The eigenvalues of the elements that are diagonal in a frame. -/
def axialGroup (H : Subgroup SL(2, ℂ)) (P : SL(2, ℂ)) : Subgroup ℂˣ :=
  H.comap ((MulAut.conj P⁻¹).toMonoidHom.comp diagHom)

/-- Membership in the eigenvalues of a frame. -/
theorem mem_axialGroup {P : SL(2, ℂ)} {u : ℂˣ} :
    u ∈ axialGroup H P ↔ P⁻¹ * diagHom u * P ∈ H := by
  simp [axialGroup]

include hH

/-- The eigenvalues of modulus one are the signs. -/
theorem sq_eq_one_of_norm_eq_one {P : SL(2, ℂ)} {u : ℂˣ} (hu : u ∈ axialGroup H P)
    (h : ‖(u : ℂ)‖ = 1) : (u : ℂ) ^ 2 = 1 := by
  by_contra hne
  exact hH.norm_ne_one ⟨mem_axialGroup.1 hu, hne⟩ h

/-- The logarithms of the moduli of the eigenvalues are isolated at zero. -/
theorem exists_pos_le_abs_log_norm (P : SL(2, ℂ)) :
    ∃ a > 0, ∀ u ∈ axialGroup H P, Real.log ‖(u : ℂ)‖ ≠ 0 → a ≤ |Real.log ‖(u : ℂ)‖| := by
  have := hH.discrete
  obtain ⟨η, hη, hsep⟩ := exists_pos_le_norm_sq_sub_one (H := H) hH.neg_mem P
  set T := {z : ℂ | ∃ u ∈ axialGroup H P, |Real.log ‖(u : ℂ)‖| ≤ 1 ∧ z = (u : ℂ) ^ 2}
  have hbd : ∀ u : ℂˣ, |Real.log ‖(u : ℂ)‖| ≤ 1 →
      Real.exp (-2) ≤ ‖(u : ℂ) ^ 2‖ ∧ ‖(u : ℂ) ^ 2‖ ≤ Real.exp 2 := fun u hu => by
    have hn : ‖(u : ℂ) ^ 2‖ = Real.exp (2 * Real.log ‖(u : ℂ)‖) := by
      rw [norm_pow, two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.2 u.ne_zero), sq]
    rw [abs_le] at hu
    rw [hn, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> linarith
  have hfar : T.Pairwise fun z w => η * Real.exp (-2) ≤ dist z w := by
    rintro _ ⟨u, hu, hul, rfl⟩ _ ⟨v, hv, hvl, rfl⟩ hne
    have he : (u : ℂ) ^ 2 - (v : ℂ) ^ 2 = (((u * v⁻¹ : ℂˣ) : ℂ) ^ 2 - 1) * (v : ℂ) ^ 2 := by
      have := v.ne_zero
      push_cast
      field_simp
    have hmem : u * v⁻¹ ∈ axialPart H P :=
      ⟨mem_axialGroup.1 (mul_mem hu (inv_mem hv)), fun h1 => hne (by
        rw [h1, sub_self, zero_mul, sub_eq_zero] at he
        exact he)⟩
    rw [Complex.dist_eq, he, norm_mul]
    exact mul_le_mul (hsep _ hmem) (hbd v hvl).1 (Real.exp_pos _).le (norm_nonneg _)
  have hTfin : T.Finite := by
    have hη' : 0 < η * Real.exp (-2) := mul_pos hη (Real.exp_pos _)
    obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.1
      (isCompact_closedBall (0 : ℂ) (Real.exp 2)).totallyBounded _ (half_pos hη')
    have key : ∀ z ∈ T, ∃ c ∈ t, dist z c < η * Real.exp (-2) / 2 := fun z hz => by
      obtain ⟨u, -, hul, rfl⟩ := hz
      obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (ht (show (u : ℂ) ^ 2 ∈ Metric.closedBall 0 _ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hbd u hul).2))
      exact ⟨c, hc, hzc⟩
    choose! c hc hd using key
    refine Set.Finite.of_finite_image (f := c) (htf.subset (image_subset_iff.2 hc))
      fun z hz w hw hzw => by_contra fun hne => ?_
    have h1 := hd z hz
    rw [hzw] at h1
    linarith [hfar hz hw hne, dist_triangle_right z w (c w), hd w hw]
  obtain ⟨a, ha, hle⟩ := (((hTfin.image fun z : ℂ => |Real.log ‖z‖| / 2).sdiff
    (t := {0})).toFinset ∪ {1}).exists_min_image id (by simp)
  have ha0 : 0 < a := by
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, mem_sdiff, mem_singleton_iff,
      Finset.mem_singleton] at ha
    rcases ha with ⟨⟨z, -, rfl⟩, hne⟩ | rfl
    · exact (div_nonneg (abs_nonneg _) two_pos.le).lt_of_ne' hne
    · exact one_pos
  refine ⟨a, ha0, fun u hu hne => ?_⟩
  by_cases h1 : |Real.log ‖(u : ℂ)‖| ≤ 1
  · have he : |Real.log ‖(u : ℂ) ^ 2‖| / 2 = |Real.log ‖(u : ℂ)‖| := by
      rw [norm_pow, Real.log_pow, Nat.cast_two, abs_mul, abs_two, mul_div_cancel_left₀ _ two_ne_zero]
    exact hle _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2
      ⟨⟨_, ⟨u, hu, h1, rfl⟩, he⟩, fun h => hne (abs_eq_zero.1 h)⟩))
  · have := hle 1 (Finset.mem_union_right _ (Finset.mem_singleton_self 1))
    exact this.trans (not_le.1 h1).le

/-- **The generator**: the elements diagonal in the frame of a wide tube are the powers of one,
up to sign. -/
theorem exists_axial_generator {E : ℝ} {P : SL(2, ℂ)} (hP : IsTube H E P) :
    ∃ u₀ ∈ axialGroup H P, 1 < ‖(u₀ : ℂ)‖ ∧
      ∀ u ∈ axialGroup H P, ∃ k : ℤ, (u : ℂ) ^ 2 = ((u₀ : ℂ) ^ 2) ^ k := by
  obtain ⟨v, hv⟩ : (axialPart H P).Nonempty := by
    by_contra hne
    have h0 : (0 : ℝ) ∈ thickRadii H E P := ⟨le_rfl, fun u hu => absurd ⟨u, hu⟩ hne⟩
    have : tubeRadius H E P ≤ 0 := csInf_le ⟨0, fun x hx => hx.1⟩ h0
    linarith [show Real.sinh 4 ≤ tubeRadius H E P from hP, Real.sinh_pos_iff.2 (four_pos (α := ℝ))]
  let M : AddSubgroup ℝ :=
    { carrier := {s | ∃ u ∈ axialGroup H P, Real.log ‖(u : ℂ)‖ = s}
      zero_mem' := ⟨1, one_mem _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨u * w, mul_mem hu hw, by
          rw [Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 u.ne_zero)
            (norm_ne_zero_iff.2 w.ne_zero)]⟩
      neg_mem' := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u⁻¹, inv_mem hu, by rw [Units.val_inv_eq_inv_val, norm_inv, Real.log_inv]⟩ }
  obtain ⟨a, ha, hiso⟩ := exists_pos_le_abs_log_norm hH P
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero (H := M) ha (by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨h0, h1⟩
    have := hiso u hu h0.ne'
    rw [abs_of_pos h0] at this
    linarith)
  have hb0 : b ≠ 0 := by
    rintro rfl
    have hmem : Real.log ‖(v : ℂ)‖ ∈ M := ⟨v, hv.1 |> mem_axialGroup.2, rfl⟩
    rw [hb, AddSubgroup.closure_singleton_zero, AddSubgroup.mem_bot] at hmem
    exact hH.norm_ne_one hv
      (Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 v.ne_zero) hmem)
  have hbM : |b| ∈ M := by
    have : b ∈ M := hb ▸ AddSubgroup.subset_closure (mem_singleton b)
    rcases abs_choice b with h | h <;> rw [h]
    exacts [this, neg_mem this]
  obtain ⟨u₀, hu₀, he₀⟩ := hbM
  refine ⟨u₀, hu₀, (Real.log_pos_iff (norm_nonneg _)).1 (he₀ ▸ abs_pos.2 hb0), fun u hu => ?_⟩
  have hmem : Real.log ‖(u : ℂ)‖ ∈ M := ⟨u, hu, rfl⟩
  rw [hb, AddSubgroup.mem_closure_singleton] at hmem
  obtain ⟨m, hm⟩ := hmem
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Real.log ‖(u : ℂ)‖ = k * Real.log ‖(u₀ : ℂ)‖ := by
    rcases abs_choice b with h | h <;> rw [h] at he₀
    · exact ⟨m, by rw [← hm, he₀, zsmul_eq_mul]⟩
    · exact ⟨-m, by rw [← hm, he₀, zsmul_eq_mul]; push_cast; ring⟩
  refine ⟨k, ?_⟩
  have hw : u * (u₀ ^ k)⁻¹ ∈ axialGroup H P := mul_mem hu (inv_mem (zpow_mem hu₀ k))
  have hnorm : ‖((u * (u₀ ^ k)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
    refine Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 (Units.ne_zero _)) ?_
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, norm_mul, norm_inv,
      norm_zpow, Real.log_mul (norm_ne_zero_iff.2 u.ne_zero)
        (inv_ne_zero (zpow_ne_zero _ (norm_ne_zero_iff.2 u₀.ne_zero))), Real.log_inv,
      Real.log_zpow, hk, add_neg_cancel]
  have h := sq_eq_one_of_norm_eq_one hH hw hnorm
  rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, mul_pow, inv_pow,
    mul_inv_eq_one₀ (pow_ne_zero 2 (zpow_ne_zero k u₀.ne_zero))] at h
  rw [h, ← _root_.zpow_natCast, ← _root_.zpow_natCast (u₀ : ℂ), ← _root_.zpow_mul,
    ← _root_.zpow_mul, mul_comm]

/-- An element of the group that preserves the axis of a frame is diagonal in it. -/
theorem exists_mem_axialGroup_of_isAxial {P A : SL(2, ℂ)} (hA : A ∈ H)
    (h : IsAxial (P * A * P⁻¹)) : ∃ u ∈ axialGroup H P, A = P⁻¹ * diagHom u * P := by
  set M := P * A * P⁻¹ with hM
  have hd := det_eq M
  have hAM : A = P⁻¹ * M * P := by rw [hM]; group
  rcases h with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · rw [h01, zero_mul, sub_zero] at hd
    let u : ℂˣ := Units.mk0 (M 0 0) (left_ne_zero_of_mul_eq_one hd)
    have e : M = diagHom u := by
      obtain ⟨a, b, c, d⟩ := diagHom_apply u
      refine ext_two a.symm (h01.trans b.symm) (h10.trans c.symm) ?_
      rw [d]
      exact eq_inv_of_mul_eq_one_right hd
    exact ⟨u, mem_axialGroup.2 (by rw [← e, ← hAM]; exact hA), by rw [← e, ← hAM]⟩
  · exfalso
    rw [h00, zero_mul, zero_sub] at hd
    have hsq : M * M = -1 := by
      refine ext_two ?_ ?_ ?_ ?_ <;>
        simp only [mul_apply_two, h00, h11, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one,
          Matrix.neg_apply, Matrix.one_apply_eq, ne_eq, Matrix.one_apply_ne, Fin.reduceEq,
          not_false_eq_true] <;> first | linear_combination -hd | ring1
    have h4 : A ^ 4 = 1 := by
      rw [hAM, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq, sq,
        show P⁻¹ * M * P * (P⁻¹ * M * P) = P⁻¹ * (M * M) * P by group, hsq]
      simp
    rcases hH.eq_of_pow A hA 4 (by norm_num) h4 with h' | h' <;>
      simp [hM, h', SpecialLinearGroup.coe_one] at h00

omit hH

namespace ThickNet

variable {X : Type*} [TopologicalSpace X] {K : Scale} {S : CompleteStructure X}
  (Nt : ThickNet K S) (hΓ : S.Γ ≤ orientationPreserving) (hS : S.volume < ⊤)

include Nt hΓ hS in
/-- **One frame in each orbit of wide tubes**, and finitely many. -/
theorem exists_tube_frames :
    ∃ T : Finset SL(2, ℂ), (∀ P ∈ T, IsTube S.matrixGroup K.E P) ∧
      (∀ p P, IsTube S.matrixGroup K.E P → InTube S.matrixGroup K.E P p →
        ∃ Q ∈ T, ∃ A ∈ S.matrixGroup, InTube S.matrixGroup K.E Q (A • p) ∧
          radius (Q • A • p) = radius (P • p)) ∧
      ∀ P ∈ T, ∀ Q ∈ T, ∀ A ∈ S.matrixGroup, ∀ p, InTube S.matrixGroup K.E P p → InTube S.matrixGroup K.E Q (A • p) →
        P = Q ∧ IsAxial (P * A * P⁻¹) := by
  classical
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  obtain ⟨R, -, hR, -⟩ :=
    exists_orbit_representatives S hS K.δ_pos Nt.invariant Nt.separated Nt.far
  let good : Finset SL(2, ℂ) → Prop := fun T => (∀ P ∈ T, IsTube S.matrixGroup K.E P) ∧
    ∀ p P, IsTube S.matrixGroup K.E P → InTube S.matrixGroup K.E P p →
      ∃ Q ∈ T, ∃ A ∈ S.matrixGroup, InTube S.matrixGroup K.E Q (A • p) ∧ radius (Q • A • p) = radius (P • p)
  have hex : ∃ m, ∃ T, good T ∧ T.card = m := by
    let Q₀ : UpperHalfSpace → SL(2, ℂ) := fun r =>
      if h : ∃ Q, InBand S.matrixGroup K.E K.δ Q r then h.choose else 1
    refine ⟨_, (R.filter fun r => ∃ Q, InBand S.matrixGroup K.E K.δ Q r).image Q₀, ⟨?_, ?_⟩, rfl⟩
    · intro P hP
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨-, h⟩ := Finset.mem_filter.1 hr
      simp only [Q₀, dif_pos h]
      exact h.choose_spec.1
    · intro p P hP hp
      have h4 := hP.four_le
      obtain ⟨q, hq, hqP, -⟩ := Nt.exists_band_near hΓ hP
        (p := P⁻¹ • UpperHalfSpace.mk 0 1 one_pos) (by
          rw [smul_inv_smul, axisDist, radius]
          simp
          linarith [K.δ_le])
      obtain ⟨g, hg, hgR⟩ := hR q hq
      obtain ⟨A, hA, rfl⟩ := S.exists_matrix hΓ hg
      have hb : InBand S.matrixGroup K.E K.δ (P * A⁻¹) (A • q) := by
        rw [inBand_mul_mem (S.matrixGroup.inv_mem hA), inv_smul_smul]
        exact hqP
      have h : ∃ Q, InBand S.matrixGroup K.E K.δ Q (A • q) := ⟨_, hb⟩
      refine ⟨Q₀ (A • q), Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hgR, h⟩, rfl⟩, A, hA, ?_⟩
      simp only [Q₀, dif_pos h]
      obtain ⟨e1, e2⟩ := K.tube_eq_of_near hH (hb.inTube K.δ_pos)
        (h.choose_spec.inTube K.δ_pos) (by simp)
      have e : radius (h.choose • A • p) = radius (P • p) := by
        rw [e2, mul_smul, inv_smul_smul]
      refine ⟨?_, e⟩
      rw [InTube, e, e1, tubeRadius_mul_mem (S.matrixGroup.inv_mem hA)]
      exact hp
  obtain ⟨T, ⟨hT, hcov⟩, hcard⟩ := Nat.find_spec hex
  refine ⟨T, hT, hcov, fun P hP Q hQ A hA p hp hq => ?_⟩
  have hin : InTube S.matrixGroup K.E (Q * A) p := (inTube_mul_mem hA).2 hq
  have hax := K.isAxial_of_near hH hp hin (by simp)
  obtain ⟨e1, e2⟩ := K.tube_eq_of_near hH hp hin (by simp)
  have hPQ : P = Q := by
    by_contra hne
    have hgood : good (T.erase P) := by
      refine ⟨fun R' hR' => hT R' (Finset.mem_of_mem_erase hR'), fun p' P' hP' hp' => ?_⟩
      obtain ⟨Q', hQ', B, hB, hin', hr'⟩ := hcov p' P' hP' hp'
      by_cases he : Q' = P
      · subst he
        have e3 : radius (Q • (A * B) • p') = radius (P' • p') := by
          rw [← hr', ← mul_smul Q, ← mul_assoc, mul_smul, e2]
        refine ⟨Q, Finset.mem_erase.2 ⟨Ne.symm hne, hQ⟩, A * B, S.matrixGroup.mul_mem hA hB, ?_, e3⟩
        rw [InTube, e3, ← hr', ← tubeRadius_mul_mem hA, e1]
        exact hin'
      · exact ⟨Q', Finset.mem_erase.2 ⟨he, hQ'⟩, B, hB, hin', hr'⟩
    exact (Finset.card_erase_lt_of_mem hP).not_ge
      (hcard ▸ Nat.find_min' hex ⟨_, hgood, rfl⟩)
  subst hPQ
  exact ⟨rfl, hax⟩

end ThickNet

end Hyperbolic.ThickTriangulation
