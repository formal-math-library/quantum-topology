/-
Cocompact groups of isometries of hyperbolic 3-space have loxodromic elements.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair

/-!
# Cobounded free discrete groups

Let a group `G` act on hyperbolic 3-space through `φ`, so that each point is within bounded
distance of the orbit of `o`, only finitely many elements move `o` a given amount, and only the
identity fixes a point.

## Main results

* `Hyperbolic.exists_pos_le_dist_apply`: the displacements are bounded below.
* `Hyperbolic.exists_moebius_cobounded`: the orientation-preserving elements act coboundedly.
* `Hyperbolic.exists_conj_dilation`: some element is loxodromic.
-/

open Metric Matrix

namespace Hyperbolic

open UpperHalfSpace

variable {G : Type*} [Group G] (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace}
  {D : ℝ}

/-- The displacements of the elements other than the identity have a positive lower bound. -/
theorem exists_pos_le_dist_apply (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (hfree : ∀ g : G, ∀ p, φ g p = p → g = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : G, g ≠ 1 → ∀ p, ε ≤ dist p (φ g p) := by
  have hF := hfin (2 * |D| + 1)
  have hpos : ∀ g ∈ hF.toFinset, ∃ ε : ℝ, 0 < ε ∧
      (g ≠ 1 → ∀ q ∈ closedBall o |D|, ε ≤ dist q (φ g q)) := by
    intro g _
    by_cases hg : g = 1
    · exact ⟨1, one_pos, fun h => absurd hg h⟩
    obtain ⟨q, _, hq⟩ := (isCompact_closedBall o |D|).exists_isMinOn
      ⟨o, mem_closedBall_self (abs_nonneg D)⟩
      (f := fun q => dist q (φ g q))
      (continuous_id.dist (φ g).continuous).continuousOn
    exact ⟨_, dist_pos.2 fun h => hg (hfree g q h.symm), fun _ x hx => hq hx⟩
  choose ε hε hle using hpos
  set m := ((insert 1 ((hF.toFinset.attach.image fun g => ε g.1 g.2))) : Finset ℝ).min'
    (Finset.insert_nonempty _ _) with hm
  have hm0 : 0 < m := by
    refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact hε _ _
  refine ⟨m, hm0, fun g hg p => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := hD p
  have hm1 : m ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have e : φ (k⁻¹ * g * k) (φ k⁻¹ p) = φ k⁻¹ (φ g p) := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one, map_mul,
      IsometryEquiv.mul_apply]
  have e' : dist (φ k⁻¹ p) o = dist p (φ k o) := by
    rw [← (φ k).dist_eq, ← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      IsometryEquiv.coe_one, id_eq]
  have hq : φ k⁻¹ p ∈ closedBall o |D| := by
    rw [mem_closedBall, e']
    exact hk.trans (le_abs_self D)
  have hmem : k⁻¹ * g * k ∈ hF.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have h1 := dist_triangle4 o (φ k⁻¹ p) (φ (k⁻¹ * g * k) (φ k⁻¹ p)) (φ (k⁻¹ * g * k) o)
    rw [(φ (k⁻¹ * g * k)).dist_eq, e, (φ k⁻¹).dist_eq] at h1
    linarith [le_abs_self D, e', dist_comm o (φ k⁻¹ p)]
  have hne : k⁻¹ * g * k ≠ 1 := fun h => hg (by
    calc g = k * (k⁻¹ * g * k) * k⁻¹ := by group
      _ = 1 := by rw [h]; group)
  have h2 := hle _ hmem hne _ hq
  rw [e, (φ k⁻¹).dist_eq] at h2
  have h3 : m ≤ ε _ hmem :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨⟨_, hmem⟩, Finset.mem_attach _ _, rfl⟩))
  linarith

/-- The orientation-preserving elements act coboundedly. -/
theorem exists_moebius_cobounded (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D) :
    ∃ D' : ℝ, ∀ p, ∃ (g : G) (A : SpecialLinearGroup (Fin 2) ℂ),
      φ g = moebius A ∧ dist p (φ g o) ≤ D' := by
  by_cases h : ∀ g : G, ∃ A, φ g = moebius A
  · exact ⟨D, fun p => let ⟨g, hg⟩ := hD p; let ⟨A, hA⟩ := h g; ⟨g, A, hA, hg⟩⟩
  push Not at h
  obtain ⟨r, hr⟩ := h
  obtain ⟨B, hB⟩ := exists_moebius_eq_or_eq_mul_reflection (φ r)
  replace hB := hB.resolve_left (hr B)
  refine ⟨D + dist o (φ r o), fun p => ?_⟩
  obtain ⟨g, hg⟩ := hD p
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection (φ g)
  · exact ⟨g, A, hA, hg.trans (le_add_of_nonneg_right dist_nonneg)⟩
  · refine ⟨g * r, A * SpecialLinearGroup.map (starRingEnd ℂ) B, ?_, ?_⟩
    · rw [map_mul, hA, hB, map_mul, ← reflection_mul_moebius_mul_reflection]
      simp only [mul_assoc]
    · rw [map_mul, IsometryEquiv.mul_apply]
      have h2 := dist_triangle p (φ g o) (φ g (φ r o))
      rw [(φ g).dist_eq] at h2
      linarith

/-- A cobounded, free and discrete group of isometries of hyperbolic 3-space has a loxodromic
element. -/
theorem exists_conj_dilation (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (hfree : ∀ g : G, ∀ p, φ g p = p → g = 1) :
    ∃ (g : G) (u : ℂ) (P : SpecialLinearGroup (Fin 2) ℂ), 0 < u.re ∧
      φ g = moebius P * moebius (affineMatrix u 0) * (moebius P)⁻¹ := by
  obtain ⟨D', hD'⟩ := exists_moebius_cobounded φ hD
  obtain ⟨ε, hε, hdisp⟩ := exists_pos_le_dist_apply φ hD hfin hfree
  -- some point is far from `o`
  obtain ⟨g, A, hA, hg⟩ := hD' (mk o.z (Real.exp (|D'| + 1) * o.t)
    (mul_pos (Real.exp_pos _) o.t_pos))
  have hg1 : g ≠ 1 := by
    rintro rfl
    rw [map_one, IsometryEquiv.coe_one, id_eq] at hg
    have h1 := abs_log_t_sub_log_t_le (mk o.z (Real.exp (|D'| + 1) * o.t)
      (mul_pos (Real.exp_pos _) o.t_pos)) o
    rw [mk_t, Real.log_mul (Real.exp_pos _).ne' o.t_pos.ne', Real.log_exp,
      add_sub_cancel_right, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self D']
  by_cases htr : (A : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
      |(A : Matrix (Fin 2) (Fin 2) ℂ).trace.re| ≤ 2
  · exfalso
    obtain ⟨him, hre⟩ := htr
    rcases hre.lt_or_eq with hlt | heq
    · rw [Matrix.trace_fin_two] at him hlt
      obtain ⟨p, hp⟩ := (exists_smul_eq_self_iff A).2 (Or.inr (Or.inr ⟨him, hlt⟩))
      exact hg1 (hfree g p (by rw [hA]; exact hp))
    · have h2 : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨
          (A : Matrix (Fin 2) (Fin 2) ℂ).trace = -2 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 heq with h | h
        · exact Or.inl (Complex.ext (by rw [h]; rfl) (by rw [him]; rfl))
        · exact Or.inr (Complex.ext (by rw [h]; rfl) (by rw [him]; simp))
      have hne : moebius A ≠ 1 := fun h => hg1 (hfree g o (by rw [hA, h]; rfl))
      obtain ⟨P, hP⟩ := (exists_moebius_eq_conj_translation_iff A).2 ⟨hne, h2⟩
      -- a conjugate of a translation moves high points very little
      set x := mk 0 (2 / ε) (by positivity) with hx
      have h4 := hdisp g hg1 (moebius P x)
      rw [hA, hP, ← IsometryEquiv.mul_apply, inv_mul_cancel_right, IsometryEquiv.mul_apply,
        (moebius P).dist_eq, moebius_affineMatrix_zero_one] at h4
      have h5 := sinh_half_dist x (translation 1 x)
      rw [translation_apply_z, translation_apply_t, hx, mk_z, mk_t] at h5
      simp at h5
      have h6 : dist x (translation 1 x) / 2 ≤ Real.sinh (dist x (translation 1 x) / 2) :=
        Real.self_le_sinh_iff.2 (by positivity)
      have h7 : Real.sinh (dist x (translation 1 x) / 2) = ε / 4 := by
        rw [hx, h5, Real.sqrt_mul_self (by positivity)]
        field_simp
        ring
      linarith
  · obtain ⟨u, hu, P, hP⟩ := (exists_moebius_eq_conj_dilation_iff A).2 htr
    exact ⟨g, u, P, hu, hA.trans hP⟩

end Hyperbolic
