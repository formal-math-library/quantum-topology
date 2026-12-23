/-
Closed loops of frames of three-space that the unit quaternions do not close.
-/
import Canon.Lemmas.KnotContact.CappingFilling

/-!
# Odd loops of frames

Two vectors of `ℝ³` that are not parallel make a frame, and the frames are covered twice by the unit
quaternions.  A closed loop of frames is odd if its lift changes the sign; this is the nontrivial
class of loops of rotations.

## Main definitions

* `KnotContact.framePair v t`: the frame with the unit vector of `t` and the unit vector of the part
  of `v` that is orthogonal to it.
* `KnotContact.IsOddFrame v t`: the loop of frames of `v` and `t` is odd.

## Main results

* `KnotContact.IsOddFrame.of_homotopy`: oddness depends only on the homotopy class.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace Quaternion
open Set Metric Quaternion

/-- A multiple of the part of `v` that is orthogonal to `t`. -/
def normalPart (v t : Space) : Space := ‖t‖ ^ 2 • v - ⟪t, v⟫ • t

/-- The frame of the vectors `v` and `t`: the unit vector of the part of `v` that is orthogonal to
`t`, and the unit vector of `t`. -/
def framePair (v t : Space) : ℍ[ℝ] × ℍ[ℝ] :=
  (imQuat (‖normalPart v t‖⁻¹ • normalPart v t), imQuat (‖t‖⁻¹ • t))

/-- The orthogonal part of a vector that is not parallel to `t` is not zero. -/
theorem normalPart_ne_zero {v t : Space} (ht : t ≠ 0) (hv : ∀ c : ℝ, v ≠ c • t) :
    normalPart v t ≠ 0 := fun h => by
  have h1 : ‖t‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 ht)
  refine hv ((‖t‖ ^ 2)⁻¹ * ⟪t, v⟫) ?_
  rw [mul_smul, ← sub_eq_zero.1 h, smul_smul, inv_mul_cancel₀ h1, one_smul]

theorem framePair_mem {v t : Space} (ht : t ≠ 0) (hv : ∀ c : ℝ, v ≠ c • t) :
    framePair v t ∈ ImPairs := by
  have h1 := normalPart_ne_zero ht hv
  have h2 : ⟪normalPart v t, t⟫ = 0 := by
    rw [normalPart, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  refine imQuat_pair_mem ?_ ?_ ?_
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h1)]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ht)]
  · rw [real_inner_smul_left, real_inner_smul_right, h2, mul_zero, mul_zero]

/-- The frame of a unit vector that is orthogonal to `t`. -/
theorem framePair_eq {v t : Space} (hv : ‖v‖ = 1) (h : ⟪v, t⟫ = 0) (ht : t ≠ 0) :
    framePair v t = (imQuat v, imQuat (‖t‖⁻¹ • t)) := by
  have h1 : normalPart v t = ‖t‖ ^ 2 • v := by
    rw [normalPart, real_inner_comm, h, zero_smul, sub_zero]
  have h2 : ‖t‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 ht)
  rw [framePair, h1, norm_smul, hv, mul_one, norm_pow, norm_norm, smul_smul, inv_mul_cancel₀ h2,
    one_smul]

/-- The frame is continuous. -/
theorem continuous_framePair {X : Type*} [TopologicalSpace X] {v t : X → Space} (hv : Continuous v)
    (ht : Continuous t) (hne : ∀ x, t x ≠ 0) (hind : ∀ x, ∀ c : ℝ, v x ≠ c • t x) :
    Continuous fun x => framePair (v x) (t x) := by
  have h1 : Continuous fun x => normalPart (v x) (t x) := by
    unfold normalPart
    fun_prop
  exact (continuous_imQuat.comp ((h1.norm.inv₀ fun x =>
    norm_ne_zero_iff.2 (normalPart_ne_zero (hne x) (hind x))).smul h1)).prodMk
      (continuous_imQuat.comp ((ht.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul ht))

/-- Two lifts of one family of frames agree up to one sign. -/
theorem eq_or_eq_neg_of_adPair_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → sphere (0 : ℍ[ℝ]) 1} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, adPair (f x) = adPair (g x)) : (∀ x, f x = g x) ∨ ∀ x, f x = -g x := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact .inl fun x => (hX.false x).elim
  rcases adPair_eq_iff.1 (h x₀).symm with h0 | h0
  · exact .inl fun x => congrFun (isCoveringMap_adPairCover.eq_of_comp_eq hf hg
      (funext fun x => Subtype.ext (h x)) x₀ h0) x
  · exact .inr fun x => congrFun (isCoveringMap_adPairCover.eq_of_comp_eq (g₂ := fun x => -g x) hf
      hg.neg (funext fun x => Subtype.ext ((h x).trans (adPair_neg _).symm)) x₀ h0) x

/-- The closed loop of the frames of `v` and `t` lifts to the unit quaternions with a change of the
sign. -/
def IsOddFrame (v t : ℝ → Space) : Prop :=
  ∃ R : ℝ → sphere (0 : ℍ[ℝ]) 1, Continuous R ∧
    (∀ s, adPair (R s) = framePair (v s) (t s)) ∧ ∀ s, R (s + 2 * Real.pi) = -R s

/-- **Odd loops of frames stay odd in homotopies.** -/
theorem IsOddFrame.of_homotopy {v t : ℝ × ℝ → Space} (hv : Continuous v) (ht : Continuous t)
    (hvp : ∀ u s, v (u, s + 2 * Real.pi) = v (u, s))
    (htp : ∀ u s, t (u, s + 2 * Real.pi) = t (u, s)) (hne : ∀ a, t a ≠ 0)
    (hind : ∀ a, ∀ c : ℝ, v a ≠ c • t a) (h : IsOddFrame (fun s => v (0, s)) fun s => t (0, s)) :
    IsOddFrame (fun s => v (1, s)) fun s => t (1, s) := by
  let F : C(ℝ × ℝ, ImPairs) := ⟨fun a => ⟨framePair (v a) (t a), framePair_mem (hne a) (hind a)⟩,
    (continuous_framePair hv ht hne hind).subtype_mk _⟩
  obtain ⟨p₀, hp₀⟩ := exists_adPair_eq (framePair_mem (hne 0) (hind 0))
  obtain ⟨R, ⟨-, hR⟩, -⟩ := isCoveringMap_adPairCover.existsUnique_continuousMap_lifts F 0 p₀
    (Subtype.ext hp₀)
  have hRF : ∀ a, adPair (R a) = framePair (v a) (t a) := fun a =>
    congrArg Subtype.val (congrFun hR a)
  have hshift : ∀ a : ℝ × ℝ, adPair (R (a.1, a.2 + 2 * Real.pi)) = adPair (R a) := fun a => by
    rw [hRF, hRF, hvp, htp]
  rcases eq_or_eq_neg_of_adPair_eq (f := fun a : ℝ × ℝ => R (a.1, a.2 + 2 * Real.pi))
    (by fun_prop) R.continuous hshift with h1 | h1
  · obtain ⟨R₀, hR₀, hR₀F, hR₀s⟩ := h
    have h2 : R (0, 0 + 2 * Real.pi) = -R (0, 0) := by
      rcases eq_or_eq_neg_of_adPair_eq (f := fun s : ℝ => R (0, s)) (by fun_prop) hR₀
        (fun s => (hRF _).trans (hR₀F s).symm) with h3 | h3
      · rw [h3, h3, hR₀s]
      · rw [h3, h3, hR₀s]
    exact absurd ((h1 (0, 0)).symm.trans h2) (ne_neg_of_mem_unit_sphere ℝ _)
  · exact ⟨fun s => R (1, s), by fun_prop, fun s => hRF _, fun s => h1 (1, s)⟩

/-- After an odd number of turns the half turn has changed its sign. -/
theorem halfTurn_add_odd (φ : ℝ) (m : ℕ) :
    halfTurn (φ + (2 * m + 1) * (2 * Real.pi)) = -halfTurn φ := by
  have h1 : (φ + (2 * m + 1) * (2 * Real.pi)) / 2 = φ / 2 + Real.pi + m * (2 * Real.pi) := by ring
  refine Subtype.ext ?_
  show (⟨Real.cos _, Real.sin _, 0, 0⟩ : ℍ[ℝ]) = -⟨Real.cos _, Real.sin _, 0, 0⟩
  rw [h1, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_pi,
    Real.sin_add_pi]
  ext <;> simp

/-- **A horizontal vector that turns an odd number of times makes an odd loop** with a vertical
one. -/
theorem isOddFrame_turn {n : ℕ} (hn : Odd n) : IsOddFrame (fun _ => EuclideanSpace.single 2 1)
    fun s => !₂[-Real.sin (n * s), Real.cos (n * s), 0] := by
  have h3 : ‖(EuclideanSpace.single 2 1 : Space)‖ = 1 := by simp
  have h2 : ‖(EuclideanSpace.single 1 1 : Space)‖ = 1 := by simp
  have h32 : ⟪(EuclideanSpace.single 2 1 : Space), EuclideanSpace.single 1 1⟫ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  obtain ⟨q, hq⟩ := exists_adPair_eq (imQuat_pair_mem h3 h2 h32)
  refine ⟨fun s => q * halfTurn (n * s), by
    exact continuous_const.mul (continuous_halfTurn.comp (by fun_prop)), fun s => ?_, fun s => ?_⟩
  · have h4 : Real.cos (n * s) • (EuclideanSpace.single 1 1 : Space) +
        Real.sin (n * s) • cross (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1) =
          !₂[-Real.sin (n * s), Real.cos (n * s), 0] := by
      ext i
      fin_cases i <;> simp [cross, crossProduct]
    have h5 : ‖(!₂[-Real.sin (n * s), Real.cos (n * s), 0] : Space)‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have h6 : (!₂[-Real.sin (n * s), Real.cos (n * s), 0] : Space) ≠ 0 := fun h => by
      rw [h, norm_zero] at h5
      exact zero_ne_one h5
    rw [adPair_mul_halfTurn, hq, framePair_eq h3
      (by simp [EuclideanSpace.inner_single_left]) h6, h5, inv_one, one_smul, ← h4,
      imQuat_turn h32]
  · obtain ⟨m, rfl⟩ := hn
    have h4 : ((2 * m + 1 : ℕ) : ℝ) * (s + 2 * Real.pi) =
        (2 * m + 1 : ℕ) * s + (2 * m + 1) * (2 * Real.pi) := by
      push_cast
      ring
    refine (congrArg (fun φ => q * halfTurn φ) h4).trans ?_
    simp only [halfTurn_add_odd]
    exact Subtype.ext (mul_neg (q : ℍ[ℝ]) _)

end KnotContact
