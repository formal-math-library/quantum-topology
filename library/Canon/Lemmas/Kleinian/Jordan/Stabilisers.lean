/-
Stabilisers of parabolic points in two actions of one group.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspStabiliser
import Canon.Lemmas.Kleinian.Jordan.Limits
import Canon.Lemmas.Kleinian.Jordan.ModelLimits
import Canon.Lemmas.Kleinian.SubgroupTranslates.Inherit

/-!
# Stabilisers of parabolic points in two actions

The stabiliser of a parabolic point of a discrete group of real matrices is the cyclic group of a
translation up to a finite set.  If the group acts a second time by Möbius transformations, the
same element being parabolic there, then what fixes the one fixed point fixes the other, since two
parabolic elements with one fixed point commute; so both stabilisers are of this form.  A real
matrix of a discrete group is of finite order, parabolic or hyperbolic.

## Main results

* `Kleinian.Jordan.exists_finite_stabiliser`: virtually cyclic stabilisers.
* `Kleinian.Jordan.apply_fixed_of_apply_fixed`: comparing the stabilisers of two actions.
* `Kleinian.Jordan.exists_finite_stabiliser_pair`: the stabilisers on both sides of a real action.
* `Kleinian.Jordan.exists_pow_eq_one`: elliptic elements have finite order.
* `Kleinian.Jordan.isParabolic_complexMatrix`: trace `±2`.
-/

open Filter Topology Set Complex Hyperbolic
open UpperHalfPlane hiding I
open Kleinian.Uniformisation
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Jordan

variable {G : Type*} [Group G] {ρ ρ' : G →* SL(2, ℂ)} {x x' : OnePoint ℂ} {τ k : G}

/-- The turning and translation parts of the powers of a parabolic element. -/
theorem cuspRot_zpow_eq_one {M τ : SL(2, ℂ)} (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity M ∞) = moebiusAtInfinity M ∞) (n : ℤ) :
    cuspRot M (τ ^ n) = 1 ∧ cuspShift M (τ ^ n) = n * cuspShift M τ := by
  obtain ⟨h0, h1, -⟩ := parabolic_coordinates hpar hfix
  have hr : cuspRot M τ = 1 := h1
  induction n with
  | zero => simp [cuspRot, cuspShift]
  | succ i ih =>
    rw [_root_.zpow_add_one, cuspRot_mul hfix, cuspShift_mul hfix, ih.1, ih.2, hr]
    push_cast
    exact ⟨mul_one _, by ring⟩
  | pred i ih =>
    have e : τ ^ (-(i : ℤ) - 1) * τ = τ ^ (-(i : ℤ)) := by
      rw [← _root_.zpow_add_one, sub_add_cancel]
    have e1 : cuspRot M (τ ^ (-(i : ℤ) - 1)) * cuspRot M τ = 1 := by
      rw [← cuspRot_mul hfix, e, ih.1]
    rw [hr, mul_one] at e1
    have e2 := cuspShift_mul (δ := τ ^ (-(i : ℤ) - 1)) hfix
    rw [e, ih.2, e1] at e2
    refine ⟨e1, ?_⟩
    push_cast at e2 ⊢
    linear_combination -e2

/-- **Virtually cyclic stabilisers**: if the translation parts of the elements fixing a parabolic
point are real multiples of that of one parabolic element, then up to a finite set they are its
powers. -/
theorem exists_finite_stabiliser [DiscreteTopology ρ.range] (hker : {g | ρ g = 1}.Finite)
    {M : SL(2, ℂ)} (hpar : (ρ τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity (ρ τ) (moebiusAtInfinity M ∞) = moebiusAtInfinity M ∞)
    (hline : ∀ k, moebiusAtInfinity (ρ k) (moebiusAtInfinity M ∞) = moebiusAtInfinity M ∞ →
      ∃ r : ℝ, cuspShift M (ρ k) = r * cuspShift M (ρ τ)) :
    ∃ R : Set G, R.Finite ∧ ∀ k,
      moebiusAtInfinity (ρ k) (moebiusAtInfinity M ∞) = moebiusAtInfinity M ∞ →
        ∃ n : ℤ, ∃ r ∈ R, k = τ ^ n * r := by
  have hF := finite_cuspShift_le (Γ := ρ.range) ⟨τ, rfl⟩ hpar hfix ‖cuspShift M (ρ τ)‖
  refine ⟨ρ ⁻¹' _, hF.preimage' fun γ hγ => ?_, fun k hk => ?_⟩
  · obtain ⟨⟨g₀, rfl⟩, -⟩ := hγ
    refine (hker.image (g₀ * ·)).subset fun g hg => ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    simp only [mem_preimage, mem_singleton_iff] at hg
    simp [hg]
  · obtain ⟨r, hr⟩ := hline k hk
    refine ⟨⌊r⌋, (τ ^ ⌊r⌋)⁻¹ * k, ⟨⟨_, rfl⟩, ?_, ?_⟩, (mul_inv_cancel_left _ _).symm⟩
    · have hn : moebiusAtInfinity (ρ τ ^ (-⌊r⌋)) (moebiusAtInfinity M ∞) =
          moebiusAtInfinity M ∞ :=
        (zpow_mem (show ρ τ ∈ (MulAction.stabilizer (GL (Fin 2) ℂ)
          (moebiusAtInfinity M ∞)).comap Matrix.SpecialLinearGroup.toGL from hfix) _ :)
      rw [← zpow_neg, map_mul, map_zpow, moebiusAtInfinity_mul, hk, hn]
    · have e := cuspRot_zpow_eq_one hpar hfix (-⌊r⌋)
      rw [← zpow_neg, map_mul, map_zpow, cuspShift_mul hk, e.1, e.2, hr, one_mul]
      rw [show (r : ℂ) * cuspShift M (ρ τ) + ((-⌊r⌋ : ℤ) : ℂ) * cuspShift M (ρ τ) =
        ((r - ⌊r⌋ : ℝ) : ℂ) * cuspShift M (ρ τ) by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (Int.floor_le r))]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Int.lt_floor_add_one r])

/-- Two parabolic elements with one fixed point commute on the sphere. -/
theorem apply_comm_of_isParabolic {σ τ : SL(2, ℂ)}
    (hσ : (σ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hσx : moebiusAtInfinity σ x = x)
    (hτ : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hτx : moebiusAtInfinity τ x = x)
    (y : OnePoint ℂ) :
    moebiusAtInfinity σ (moebiusAtInfinity τ y) = moebiusAtInfinity τ (moebiusAtInfinity σ y) := by
  obtain ⟨g, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  obtain ⟨v, -, hv⟩ := exists_zpow_apply_eq_add hσ hσx
  obtain ⟨w, -, hw⟩ := exists_zpow_apply_eq_add hτ hτx
  obtain ⟨u, rfl⟩ : ∃ u, moebiusAtInfinity g u = y := ⟨_, moebiusAtInfinity_apply_inv g y⟩
  induction u using OnePoint.rec with
  | infty => rw [hτx, hσx, hτx]
  | coe z =>
    have hv1 : ∀ z : ℂ, moebiusAtInfinity σ (moebiusAtInfinity g z) =
        moebiusAtInfinity g ((z + v : ℂ) : OnePoint ℂ) := fun z => by simpa using hv 1 z
    have hw1 : ∀ z : ℂ, moebiusAtInfinity τ (moebiusAtInfinity g z) =
        moebiusAtInfinity g ((z + w : ℂ) : OnePoint ℂ) := fun z => by simpa using hw 1 z
    rw [hw1, hv1, hv1, hw1, add_right_comm]

/-- **Comparing two stabilisers**: if one element is parabolic in two actions with the same
trivially acting elements, what fixes its fixed point in the first fixes it in the second. -/
theorem apply_fixed_of_apply_fixed
    (htriv : ∀ g, (∀ y, moebiusAtInfinity (ρ g) y = y) → ∀ y, moebiusAtInfinity (ρ' g) y = y)
    (hpar : (ρ τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hfix : moebiusAtInfinity (ρ τ) x = x)
    (hpar' : (ρ' τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix' : moebiusAtInfinity (ρ' τ) x' = x') (hk : moebiusAtInfinity (ρ k) x = x) :
    moebiusAtInfinity (ρ' k) x' = x' := by
  set σ := k * τ * k⁻¹
  have hσ : ∀ {f : G →* SL(2, ℂ)} {p : OnePoint ℂ},
      (f τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic → moebiusAtInfinity (f τ) p = p →
      (f σ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
        moebiusAtInfinity (f σ) (moebiusAtInfinity (f k) p) = moebiusAtInfinity (f k) p :=
    fun {f p} hp hf => by
    refine ⟨?_, ?_⟩
    · simpa [σ, mul_assoc] using (isParabolic_conj_iff' (f k)⁻¹ (f τ)).2 hp
    · simp only [σ, map_mul, map_inv]
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hf]
  obtain ⟨hσp, hσf⟩ := hσ hpar hfix
  rw [hk] at hσf
  have hsplit : ∀ (f : G →* SL(2, ℂ)) (u v : G) y, moebiusAtInfinity (f (u * v)) y =
      moebiusAtInfinity (f u) (moebiusAtInfinity (f v) y) := fun f u v y => by
    rw [map_mul, moebiusAtInfinity_mul]
  have hcomm : ∀ y, moebiusAtInfinity (ρ' σ) (moebiusAtInfinity (ρ' τ) y) =
      moebiusAtInfinity (ρ' τ) (moebiusAtInfinity (ρ' σ) y) := fun y => by
    have h := htriv ((τ * σ)⁻¹ * (σ * τ)) (fun y => by
      rw [hsplit, hsplit ρ σ τ, apply_comm_of_isParabolic hσp hσf hpar hfix, ← hsplit ρ τ σ,
        ← hsplit, inv_mul_cancel, map_one]
      simp [moebiusAtInfinity]) y
    calc moebiusAtInfinity (ρ' σ) (moebiusAtInfinity (ρ' τ) y)
        = moebiusAtInfinity (ρ' (τ * σ)) (moebiusAtInfinity (ρ' ((τ * σ)⁻¹ * (σ * τ))) y) := by
          rw [← hsplit ρ' (τ * σ), mul_inv_cancel_left, hsplit ρ' σ τ]
      _ = moebiusAtInfinity (ρ' τ) (moebiusAtInfinity (ρ' σ) y) := by rw [h, hsplit ρ' τ σ]
  have huniq : ∀ {p q : OnePoint ℂ} {M : SL(2, ℂ)}, (M : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic →
      moebiusAtInfinity M p = p → moebiusAtInfinity M q = q → q = p := fun hM hp hq =>
    ((isParabolic_and_fixed_iff _ _).1 ⟨hM, hp⟩).2 _ |>.1 hq
  obtain ⟨hσp', hσf'⟩ := hσ hpar' hfix'
  have h1 : moebiusAtInfinity (ρ' σ) x' = x' :=
    huniq hpar' hfix' (by rw [← hcomm, hfix'])
  exact huniq hσp' h1 hσf'

/-- Translation parts of real matrices at a point of the line are real multiples of each other. -/
theorem exists_cuspShift_eq_mul {g a b : SL(2, ℝ)}
    (hb : cuspShift (complexMatrix g) (complexMatrix b) ≠ 0) :
    ∃ r : ℝ, cuspShift (complexMatrix g) (complexMatrix a) =
      r * cuspShift (complexMatrix g) (complexMatrix b) := by
  have e : ∀ c : SL(2, ℝ), cuspShift (complexMatrix g) (complexMatrix c) =
      (((g⁻¹ * c * g) 0 0 * (g⁻¹ * c * g) 0 1 : ℝ) : ℂ) := fun c => by
    rw [cuspShift, ← complexMatrix_inv, ← complexMatrix_mul, ← complexMatrix_mul,
      complexMatrix_apply, complexMatrix_apply, ofReal_mul]
  rw [e] at hb ⊢
  rw [e]
  refine ⟨((g⁻¹ * a * g) 0 0 * (g⁻¹ * a * g) 0 1) / ((g⁻¹ * b * g) 0 0 * (g⁻¹ * b * g) 0 1), ?_⟩
  rw [← ofReal_mul, div_mul_cancel₀ _ (ofReal_ne_zero.1 hb)]

/-- Every point of the completed line is the image of `∞` under a real matrix. -/
theorem exists_complexMatrix_infty_eq {ξ : OnePoint ℂ} (hξ : ξ ∈ realCircle) :
    ∃ g : SL(2, ℝ), moebiusAtInfinity (complexMatrix g) ∞ = ξ := by
  obtain ⟨g, hg⟩ := exists_complexMatrix_zero_eq hξ
  obtain ⟨f, hf⟩ := exists_complexMatrix_zero_eq infty_mem_realCircle
  refine ⟨g * f⁻¹, ?_⟩
  rw [complexMatrix_mul, complexMatrix_inv, moebiusAtInfinity_mul, ← hf,
    moebiusAtInfinity_inv_apply, hg]

/-- **Stabilisers on both sides**: of an element parabolic in a real action and in a second one
with the same trivially acting elements, both stabilisers are its powers up to a finite set. -/
theorem exists_finite_stabiliser_pair [DiscreteTopology ρ.range] (hker : {g | ρ g = 1}.Finite)
    (hreal : ∀ g, ∃ a : SL(2, ℝ), complexMatrix a = ρ g)
    (htriv : ∀ g, (∀ y, moebiusAtInfinity (ρ' g) y = y) → ∀ y, moebiusAtInfinity (ρ g) y = y)
    (hx : x ∈ realCircle) (hpar : (ρ τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity (ρ τ) x = x)
    (hpar' : (ρ' τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix' : moebiusAtInfinity (ρ' τ) x' = x') :
    ∃ R : Set G, R.Finite ∧ ∀ k,
      (moebiusAtInfinity (ρ k) x = x ∨ moebiusAtInfinity (ρ' k) x' = x') →
        ∃ n : ℤ, ∃ r ∈ R, k = τ ^ n * r := by
  obtain ⟨g, rfl⟩ := exists_complexMatrix_infty_eq hx
  obtain ⟨b, hb⟩ := hreal τ
  obtain ⟨R, hR, hcov⟩ := exists_finite_stabiliser hker hpar hfix fun k _ => by
    obtain ⟨a, ha⟩ := hreal k
    rw [← ha, ← hb]
    refine exists_cuspShift_eq_mul ?_
    rw [hb]
    exact (parabolic_coordinates hpar hfix).2.2
  exact ⟨R, hR, fun k hk => hcov k (hk.elim id
    (apply_fixed_of_apply_fixed htriv hpar' hfix' hpar hfix))⟩

/-- An elliptic element of a discrete group of real matrices has finite order. -/
theorem exists_pow_eq_one {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ] {a : SL(2, ℝ)}
    (ha : complexMatrix a ∈ Γ) (htr : (a 0 0 + a 1 1) ^ 2 < 4) :
    ∃ n : ℕ, 0 < n ∧ a ^ n = 1 := by
  have hdet := a.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hc : a 1 0 ≠ 0 := fun e => by
    rw [e] at hdet
    nlinarith [sq_nonneg (a 0 0 - a 1 1)]
  set s := Real.sqrt (4 - (a 0 0 + a 1 1) ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 4 - (a 0 0 + a 1 1) ^ 2 := Real.sq_sqrt (by linarith)
  have hy : 0 < s / (2 * |a 1 0|) := by positivity
  set u := (a 0 0 - a 1 1) / (2 * a 1 0) with hu
  set v := s / (2 * |a 1 0|) with hv
  set w : ℍ := UpperHalfPlane.mk ((u : ℂ) + (v : ℂ) * I) (by simpa using hy)
  have hfix : a • w = w := by
    apply UpperHalfPlane.ext
    have hden : (a 1 0 : ℂ) * w + a 1 1 ≠ 0 := fun e => by
      have := congrArg Complex.im e
      simp [w, hc] at this
      exact hy.ne' this
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, div_eq_iff (by simpa using hden)]
    have hu2 : 2 * a 1 0 * u = a 0 0 - a 1 1 := by rw [hu]; field_simp
    have hv2 : 4 * a 1 0 ^ 2 * v ^ 2 = s ^ 2 := by
      rw [← sq_abs (a 1 0), hv]; field_simp; ring
    have key : a 0 0 * u + a 0 1 - a 1 0 * u ^ 2 - a 1 1 * u + a 1 0 * v ^ 2 = 0 := by
      refine (mul_eq_zero.1 (?_ : 4 * a 1 0 * _ = 0)).resolve_left (mul_ne_zero four_ne_zero hc)
      linear_combination (-(2 * a 1 0 * u - (a 0 0 - a 1 1))) * hu2 + hv2 + hs2 - 4 * hdet
    apply Complex.ext <;> simp [w]
    · linear_combination key
    · linear_combination (-v) * hu2
  obtain ⟨C, hC⟩ := exists_sq_entries_le
    (isCompact_closedBall w (dist UpperHalfPlane.I w))
  have hpow : ∀ n : ℕ, a ^ n • UpperHalfPlane.I ∈
      Metric.closedBall w (dist UpperHalfPlane.I w) := fun n => by
    have hn : a ^ n • w = w := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_smul, hfix, ih]
    rw [Metric.mem_closedBall]
    conv_lhs => arg 2; rw [← hn]
    rw [dist_smul]
  have hT : (range fun n : ℕ => complexMatrix (a ^ n)).Finite := by
    refine SubgroupTranslates.finite_of_bounded (G := Γ) ?_ (C := Real.sqrt C) ?_
    · rintro _ ⟨n, rfl⟩
      show complexMatrix (a ^ n) ∈ Γ
      rw [show complexMatrix (a ^ n) = complexMatrix a ^ n from
        map_pow (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ)) a n]
      exact pow_mem ha n
    · rintro _ ⟨n, rfl⟩ i j
      rw [complexMatrix_apply, Complex.norm_real]
      exact Real.abs_le_sqrt (hC _ (hpow n) i j)
  obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun n : ℕ => complexMatrix (a ^ n)) (fun n _ => mem_range_self n) hT
  wlog h : m < n generalizing m n with H
  · exact H n m hmn.symm e.symm (lt_of_le_of_ne (not_lt.1 h) hmn.symm)
  refine ⟨n - m, Nat.sub_pos_of_lt h, mul_left_cancel (a := a ^ m) ?_⟩
  rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one]
  exact (Subtype.ext (Matrix.ext fun i j => ofReal_injective
    (congrArg (fun M : SL(2, ℂ) => M i j) e)) : a ^ m = a ^ n).symm

/-- A real matrix of trace `±2` which moves a point of the half-plane is parabolic. -/
theorem isParabolic_complexMatrix {a : SL(2, ℝ)} (htr : (a 0 0 + a 1 1) ^ 2 = 4)
    (hne : ∃ z : ℍ, a • z ≠ z) :
    (complexMatrix a : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    obtain ⟨z, hz⟩ := hne
    refine hz (UpperHalfPlane.ext (OnePoint.coe_injective ?_))
    rw [← moebiusAtInfinity_complexMatrix, moebiusAtInfinity_coe, spherePoint,
      show complexMatrix a 0 1 = 0 by rw [← hc]; simp, show complexMatrix a 1 0 = 0 by
        rw [← hc]; simp]
    have h00 : complexMatrix a 0 0 = c := by rw [← hc]; simp
    have h11 : complexMatrix a 1 1 = c := by rw [← hc]; simp
    have hc0 : c ≠ 0 := fun e => by
      have hd := (complexMatrix a).det_coe
      rw [← hc] at hd
      simp [e] at hd
    simp [h00, h11, hc0]
  · rw [Matrix.discr_fin_two, (complexMatrix a).det_coe, Matrix.trace_fin_two, complexMatrix_apply,
      complexMatrix_apply]
    rw [← ofReal_add, ← ofReal_pow, htr]
    norm_num

end Kleinian.Jordan
