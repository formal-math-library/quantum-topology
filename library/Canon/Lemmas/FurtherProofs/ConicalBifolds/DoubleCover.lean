/-
Conical charts of bifolds across two axes are branched double covers.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Frame
import Canon.Lemmas.FurtherProofs.ConicalBifolds.PlaneSquare
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Connected

/-!
# Conical charts across two axes

A square across two axes is `w ↦ w²` or its conjugate in a complex coordinate, up to a factor which
depends on the other coordinates.  So it is a double cover which is branched along the zeros of a
smooth function.

## Main result

* `FurtherProofs.ConicalBifolds.IsFrame.exists_isRootAt`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter InstantonWeb Complex

namespace FurtherProofs.ConicalBifolds

variable {n : ℕ} {J : Finset (Fin n)} {q φ g : Coord n → Coord n} {D : Coord n ≃L[ℝ] Coord n}

/-- Two axes as a complex coordinate. -/
private theorem exists_plane (hJ : J.card = 2) : ∃ (ξ : Coord n →L[ℝ] ℂ) (ι : ℂ →L[ℝ] Coord n),
    (∀ w, ξ (ι w) = w) ∧ (∀ v, ι (ξ v) = v - along J v) ∧ ∀ w, ‖ι w‖ = ‖w‖ := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hJ
  refine ⟨(EuclideanSpace.proj a).smulRight 1 + (EuclideanSpace.proj b).smulRight I,
    reCLM.smulRight (EuclideanSpace.single a 1) + imCLM.smulRight (EuclideanSpace.single b 1),
    fun w => ?_, fun v => ?_, fun w => ?_⟩
  · simp [hab, hab.symm]
  · ext k
    by_cases hka : k = a
    · subst hka
      simp [along_apply, stretch, hab]
    · by_cases hkb : k = b
      · subst hkb
        simp [along_apply, stretch, hka]
      · simp [along_apply, stretch, hka, hkb]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, reCLM_apply, imCLM_apply]
    rw [norm_add_sq_real]
    simp [norm_smul, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, hab,
      pow_two]

open Orbifold in
/-- **Across two axes** a conical chart is a branched double cover. -/
theorem IsFrame.exists_isRootAt (h : IsFrame J q φ g D) (hJ : J.card = 2) :
    ∃ f w : Coord n → ℂ, f 0 = 0 ∧ ContDiff ℝ ∞ f ∧ (∀ v, Surjective (fderiv ℝ f v)) ∧
      ∀ᶠ v in 𝓝 0, IsRootAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) q f w v := by
  have hqs : ContDiff ℝ ∞ q := h.square.2.2.2.1 hJ
  obtain ⟨ξ, ι, hξι, hιξ, hι⟩ := exists_plane hJ
  have hPι (w) : along J (ι w) = 0 := by
    have := hιξ (ι w)
    rwa [hξι, eq_comm, sub_eq_self] at this
  have hξP (v) : ξ (along J v) = 0 := by
    rw [← hξι (ξ (along J v)), hιξ, along_along, sub_self, map_zero]
  let Q (v : Coord n) (w : ℂ) : ℂ := ξ (q (along J v + ι w))
  have hQ (w) : ContDiff ℝ ∞ fun v => Q v w :=
    ξ.contDiff.comp (hqs.comp ((along J).contDiff.add contDiff_const))
  have hPQ (v w) : along J (along J v + ι w) = along J v := by
    rw [map_add, along_along, hPι, add_zero]
  have hQs (v) (r : ℝ) (hr : 0 ≤ r) (w) : Q v (r • w) = r ^ 2 • Q v w := by
    have h1 : along J v + ι (r • w) = stretch J r (along J v + ι w) := by
      rw [stretch_eq, hPQ, add_sub_cancel_left, map_smul]
    simp only [Q]
    rw [h1, h.square.2.1 r hr, stretch_eq, map_add, map_smul, map_sub, hξP, zero_add, sub_zero]
  have hQn (v w) : ‖Q v w‖ = ‖w‖ ^ 2 := by
    have h1 := h.square.2.2.1 (along J v + ι w)
    rw [← along_apply, hPQ, add_sub_cancel_left, hι] at h1
    rw [← h1, ← hι, hιξ, along_square h.square, hPQ]
  have hQv (v) : Q v (ξ v) = ξ (q v) := by
    simp only [Q]
    rw [hιξ, add_sub_cancel]
  have h1 (v) : Q v 1 * conj (Q v 1) = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hQn]
  obtain h0 | ⟨κ, hκ⟩ := exists_eventually_eq_sq (Q := Q) (x := 0)
    (fun w => (hQ w).continuous.continuousAt)
    (fun v => (ξ.contDiff.comp (hqs.comp (contDiff_const.add ι.contDiff))).of_le (by norm_cast))
    hQs hQn
  -- the fibres of `|w|²` are infinite
  · have h2 (z : Circle) : ∃ s : Fin n → ℤˣ, D (ι z) = signAct s (D (ι 1)) := by
      refine h.exists_signAct_of_eq (hPι 1) (hPι z) ?_
      have h3 (w) : q (ι w) = ι (Q 0 w) := by
        simp only [Q]
        rw [map_zero, zero_add, hιξ, along_square h.square, hPι, sub_zero]
      rw [h3, h3, h0 z, Complex.mul_conj, Circle.normSq_coe, ofReal_one, mul_one]
    choose s hs using h2
    have : Nontrivial Circle := ⟨⟨-1, 1, fun e => by
      have := congrArg (fun z : Circle => (z : ℂ).re) e
      norm_num at this⟩⟩
    have : Infinite Circle := PreconnectedSpace.infinite
    refine (not_injective_infinite_finite s fun z z' hz => ?_).elim
    have h3 := D.injective ((hs z).trans ((hz ▸ hs z').symm))
    exact Subtype.val_injective (by rw [← hξι z, h3, hξι])
  have hfs : ContDiff ℝ ∞ fun v => conj (Q v 1) * ξ v :=
    (conjCLE.contDiff.comp (hQ 1)).mul ξ.contDiff
  have hf (v) : Surjective (fderiv ℝ (fun v => conj (Q v 1) * ξ v) v) := fun c => by
    refine ⟨ι (Q v 1 * c), ?_⟩
    have h2 : HasDerivAt (fun t : ℝ => v + t • ι (Q v 1 * c)) (ι (Q v 1 * c)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add v).congr_deriv (one_smul ℝ _)
    have h3 := (hfs.differentiable (by simp) (v + (0 : ℝ) • ι (Q v 1 * c))).hasFDerivAt
    have h4 : HasDerivAt (fun t : ℝ => conj (Q v 1) * (ξ v + t • (Q v 1 * c))) c 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const (Q v 1 * c)).const_add (ξ v)).const_mul _).congr_deriv
        (by rw [one_smul, ← mul_assoc, mul_comm (conj _), h1, one_mul])
    have h5 := h3.comp_hasDerivAt (0 : ℝ) h2
    rw [zero_smul, add_zero] at h5
    refine h5.unique (h4.congr_of_eventuallyEq (.of_forall fun t => ?_))
    have h6 : Q (v + t • ι (Q v 1 * c)) 1 = Q v 1 := by
      simp only [Q, map_add, map_smul, hPι, smul_zero, add_zero]
    simp only [comp_apply, h6, map_add, map_smul, hξι]
  refine ⟨fun v => conj (Q v 1) * ξ v, fun v => κ (ξ v), by simp, hfs, hf, ?_⟩
  filter_upwards [hκ.eventually_nhds] with v hv
  refine ⟨.of_forall fun u => hqs.contMDiff u,
    .of_forall fun u => (κ.contDiff.comp ξ.contDiff).contMDiff u, ?_, fun u hu hu' => ?_⟩
  · filter_upwards [hv] with u hu
    have h2 : Q (q u) 1 = Q u 1 := by simp only [Q, along_square h.square]
    rw [h2, ← hQv, hu (ξ u), ← mul_assoc, mul_comm (conj _), h1, one_mul]
  · have h2 : HasFDerivAt (fun u => along J (q u)) ((along J).comp (fderiv ℝ q v)) v :=
      (along J).hasFDerivAt.comp v (hqs.differentiable (by simp) v).hasFDerivAt
    rw [funext (along_square h.square)] at h2
    rw [mfderiv_eq_fderiv] at hu hu'
    have h3 : along J u = 0 := by
      have := congrArg (fun L : Coord n →L[ℝ] Coord n => L u) (h2.unique (along J).hasFDerivAt)
      rw [← this]
      exact (congrArg (along J) hu).trans (map_zero _)
    have h4 : fderiv ℝ (fun u => κ (ξ u)) v u = κ (ξ u) :=
      congrArg (fun L : Coord n →L[ℝ] ℂ => L u)
        ((κ : ℂ →L[ℝ] ℂ).hasFDerivAt.comp v ξ.hasFDerivAt).fderiv
    have h5 : ξ u = 0 := κ.map_eq_zero_iff.1 (h4.symm.trans hu')
    have h6 (u : Coord n) (h : along J u = 0) (h' : ξ u = 0) : u = 0 := by
      have := hιξ u
      rwa [h, h', map_zero, sub_zero, eq_comm] at this
    exact h6 u h3 h5

end FurtherProofs.ConicalBifolds
