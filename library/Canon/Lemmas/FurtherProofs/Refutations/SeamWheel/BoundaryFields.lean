/-
Three boundary fields of which the boundary operator sees the last.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.Graphs
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.SeamForm
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.WheelJoins

/-!
# The boundary fields

Two functions and a two-form on the boundary of a four-manifold with disjoint supports.  The
differential of the two-form is a volume form, and those of the functions live where the edges to
them are flat.

## Main definitions

* `FurtherProofs.SeamWheel.tripleForms`: three forms as a family.

## Main results

* `FurtherProofs.SeamWheel.exists_boundaryFields`: the boundary fields.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

/-- Three forms as a family. -/
def tripleForms {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {s : Set N} {q₀ q₁ q₂ : ℕ} (α₀ : sideForms 3 N s q₀)
    (α₁ : sideForms 3 N s q₁) (α₂ : sideForms 3 N s q₂) :
    ∀ a : Fin 3, sideForms 3 N s (![q₀, q₁, q₂] a)
  | 0 => α₀
  | 1 => α₁
  | 2 => α₂

/-- Where the function `slopeBox j` changes in a horizontal direction, `outerBox j` is flat in the
direction of the first coordinate. -/
theorem fderiv_outerBox_eq_zero {j : Fin 3} {w e : E₄} (he : e 0 = 0)
    (h : fderiv ℝ (slopeBox j) w e ≠ 0) : slopeBox j w ≠ 0 ∧
      fderiv ℝ (outerBox j) w (EuclideanSpace.single 1 1) = 0 := by
  have h0 : slopeBox j w ≠ 0 := fun h0 => h (by
    rw [show fderiv ℝ (slopeBox j) w = 0 from fderiv_boxPlateau_eq_zero h0]
    rfl)
  refine ⟨h0, ?_⟩
  obtain ⟨h1, h2⟩ := slopeBox_bounds h0
  obtain ⟨k, hk, h3⟩ : ∃ k : Fin (3 + 1), k ≠ 0 ∧
      fderiv ℝ (slopeBox j) w (EuclideanSpace.single k 1) ≠ 0 := by
    by_contra! hc
    refine h ?_
    rw [show e = ∑ k, e k • EuclideanSpace.single k (1 : ℝ) by
      ext k
      simp [Pi.single_apply], map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul]
    by_cases hk : k = 0
    · rw [hk, he, zero_smul]
    · rw [hc k hk, smul_zero]
  have h4 := not_le.1 fun h' => h3 (fderiv_boxPlateau_single_eq_zero h')
  have h5 : ∀ k : Fin (3 + 1), 2 ≤ |(1 : ℝ) * (w k - ![0, 10 * ((j : ℕ) : ℝ), 0, 0] k)| →
      fderiv ℝ (outerBox j) w (EuclideanSpace.single 1 1) = 0 := fun k hk => by
    have h6 : outerBox j w = 0 := by_contra fun h6 =>
      (boxPlateau_pos_iff.1 ((boxPlateau_nonneg _).lt_of_ne' h6) k).not_ge hk
    rw [show fderiv ℝ (outerBox j) w = 0 from fderiv_boxPlateau_eq_zero h6]
    rfl
  fin_cases k
  · exact absurd rfl hk
  · replace h4 : 1 < |(1 : ℝ) * (w 1 - (10 * (j : ℕ) + 2))| := h4
    rw [one_mul, lt_abs] at h4
    rcases h4 with h4 | h4
    · exact h5 1 (by
        show 2 ≤ |(1 : ℝ) * (w 1 - 10 * (j : ℕ))|
        rw [one_mul, le_abs]
        left
        linarith)
    · refine fderiv_boxPlateau_single_eq_zero ?_
      show |(1 : ℝ) * (w 1 - 10 * (j : ℕ))| ≤ 1
      rw [one_mul, abs_le]
      constructor <;> linarith
  · replace h4 : 1 < |(1 / 2 : ℝ) * (w 2 - 0)| := h4
    refine h5 2 ?_
    show 2 ≤ |(1 : ℝ) * (w 2 - 0)|
    rw [abs_mul, abs_of_pos one_half_pos] at h4
    rw [one_mul]
    linarith
  · replace h4 : 1 < |(1 / 2 : ℝ) * (w 3 - 0)| := h4
    refine h5 3 ?_
    show 2 ≤ |(1 : ℝ) * (w 3 - 0)|
    rw [abs_mul, abs_of_pos one_half_pos] at h4
    rw [one_mul]
    linarith

/-- **The boundary fields.** -/
theorem exists_boundaryFields {ι : Type} {Q : PolarisedManifold 3} {t : Q.N} {c : ℝ} {b : Q.M → E₄}
    (hb : IsCentredChart Q (Q.incl t) c 1000 b) (hB : ∀ z ∈ Q.bPart, 1000 ≤ ‖b (Q.incl z)‖)
    (G : GaugeData 3 Q.M Q.N) (hG : G.aPart = Q.aPart) (i : Fin 3 → ι) :
    ∃ (α₀ α₁ : sideForms 3 Q.N G.aPart 0) (α₂ : sideForms 3 Q.N G.aPart 2)
      (δ₀ δ₁ : sideForms 3 Q.N G.aPart 1) (δ₂ : sideForms 3 Q.N G.aPart 3) (ε : ℝ), ε ≠ 0 ∧
      (∀ a a', a ≠ a' → ∀ y, (∀ᶠ z in 𝓝 y, (tripleForms α₀ α₁ α₂ a).1 z = 0) ∨
        ∀ᶠ z in 𝓝 y, (tripleForms α₀ α₁ α₂ a').1 z = 0) ∧
      (∀ y v, α₀.1 y v = slopeBox 0 (b (Q.incl y))) ∧
      (∀ y v, α₁.1 y v = slopeBox 1 (b (Q.incl y))) ∧
      (∀ y, α₂.1 y ≠ 0 → outerBox 2 (b (Q.incl y)) ≠ 0) ∧
      (∀ y, δ₀.1 y ≠ 0 → slopeBox 0 (b (Q.incl y)) ≠ 0 ∧
        fderiv ℝ (outerBox 0) (b (Q.incl y)) (EuclideanSpace.single 1 1) = 0) ∧
      (∀ y, δ₁.1 y ≠ 0 → slopeBox 1 (b (Q.incl y)) ≠ 0 ∧
        fderiv ℝ (outerBox 1) (b (Q.incl y)) (EuclideanSpace.single 1 1) = 0) ∧
      (∀ y, δ₂.1 y = ε • coordinateDet (V := EuclideanSpace ℝ (Fin 3))
        (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (fun z => fieldMap (b (Q.incl z))) y)) ∧
      ∀ F : List (G.variables ι).Point → StateRing,
        PowerSeries.coeff 3 (F (threeFields G i _ (tripleForms δ₀ α₁ α₂))) = 0 →
        PowerSeries.coeff 3 (F (threeFields G i _ (tripleForms α₀ δ₁ α₂))) = 0 →
        PowerSeries.coeff 3 (F (threeFields G i _ (tripleForms α₀ α₁ δ₂))) ≠ 0 →
        PowerSeries.coeff 3 (boundaryDeRhamOperator G F
          (threeFields G i _ (tripleForms α₀ α₁ α₂))) ≠ 0 := by
  have hbi : ContMDiff (𝓡 3) 𝓘(ℝ, E₄) ∞ fun y => b (Q.incl y) := hb.contMDiff.comp Q.smooth_incl
  have hcl : IsClosed G.aPart := hG ▸ Q.isClopen_aPart.isClosed
  have hout : ∀ y ∉ G.aPart, 1000 ≤ ‖b (Q.incl y)‖ := fun y hy => hB y (hG ▸ hy : y ∉ Q.aPart)
  have hnorm : ∀ {j : Fin 3} {u : E₄}, slopeBox j u ≠ 0 → ‖u‖ ≤ 800 := fun {j u} =>
    norm_le_of_boxPlateau_ne_zero (fun k => by fin_cases k <;> norm_num) fun k => by
      have hj : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.2
      have hj' : (0 : ℝ) ≤ 10 * (j : ℕ) + 2 := by positivity
      fin_cases k <;> norm_num [abs_of_nonneg hj']
      linarith
  -- the functions
  let f (j : Fin 3) : sideForms 3 Q.N G.aPart 0 :=
    ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0)
      (slopeBox j (b (Q.incl y))), (Manifold.isSmoothForm_constOfIsEmpty_iff _).2
        (contDiff_boxPlateau.contMDiff.comp hbi), fun y hy => ContinuousAlternatingMap.ext fun v =>
          by_contra fun h => absurd ((hout y hy).trans (hnorm h)) (by norm_num)⟩
  have hf : ∀ (j : Fin 3) (r : ℤ) (y : Q.N), (signedDerivative G.aPart r 0 (f j)).1 y ≠ 0 →
      slopeBox j (b (Q.incl y)) ≠ 0 ∧
        fderiv ℝ (outerBox j) (b (Q.incl y)) (EuclideanSpace.single 1 1) = 0 := fun j r y hy => by
    rw [signedDerivative_apply hcl] at hy
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (right_ne_zero_of_smul hy)
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₄) (fun y => b (Q.incl y)) y :=
      hbi.mdifferentiable (by simp) y
    have h1 : Manifold.extDeriv (𝓡 3) (f j).1 y v = fderiv ℝ (slopeBox j) (b (Q.incl y))
        (mfderiv (𝓡 3) 𝓘(ℝ, E₄) (fun y => b (Q.incl y)) y (v 0)) := by
      have h2 := (hasFDerivAt_slopeBox j (b (Q.incl y))).hasMFDerivAt.comp y hd.hasMFDerivAt
      rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl]
      exact (Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓡 3) _ y h2.mdifferentiableAt (v 0)).trans
        (DFunLike.congr_fun h2.mfderiv (v 0))
    rw [h1] at hv
    refine fderiv_outerBox_eq_zero ?_ hv
    have h2 : ‖b (Q.incl y)‖ < 1000 := by
      refine (hnorm (j := j) fun h => hv ?_).trans_lt (by norm_num)
      rw [show fderiv ℝ (slopeBox j) (b (Q.incl y)) = 0 from fderiv_boxPlateau_eq_zero h]
      rfl
    have h3 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (3 + 1)) : E₄ →L[ℝ] ℝ) ∘
        (fun y => b (Q.incl y)) =ᶠ[𝓝 y] fun _ => 0 :=
      (hbi.continuous.norm.continuousAt.eventually (gt_mem_nhds h2)).mono fun z hz =>
        hb.apply_incl_zero hz
    have h4 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (3 + 1)) :
      E₄ →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.comp y hd.hasMFDerivAt
    exact (DFunLike.congr_fun h4.mfderiv (v 0)).symm.trans
      (DFunLike.congr_fun (h3.mfderiv_eq.trans mfderiv_const) (v 0))
  -- the two-form
  have hfm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => fieldMap (b (Q.incl y)) :=
    (contDiff_pi.2 fun k => by
      fin_cases k
      · exact (contDiff_boxPlateau : ContDiff ℝ ∞ (outerBox 2))
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin (3 + 1))).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin (3 + 1))).contDiff :
        ContDiff ℝ ∞ fieldMap).comp_contMDiff hbi
  have hg0 : ∀ y, outerBox 2 (b (Q.incl y)) = 0 → Manifold.pullback (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ)
      (fun y => fieldMap (b (Q.incl y))) areaForm y = 0 := fun y hy =>
    ContinuousAlternatingMap.ext fun v => by
      show outerBox 2 (b (Q.incl y)) * _ = 0
      rw [hy, zero_mul]
  let g : sideForms 3 Q.N G.aPart 2 := ⟨Manifold.pullback (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ)
    (fun y => fieldMap (b (Q.incl y))) areaForm,
      ((Manifold.isSmoothForm_self_iff _).2 contDiff_areaForm).pullback hfm,
        fun y hy => hg0 y ((box_eq_zero (hout y hy)).2.1 2)⟩
  refine ⟨f 0, f 1, g, signedDerivative G.aPart (compositeDegree 3 true 1 - (0 : ℕ)) 0 (f 0),
    signedDerivative G.aPart (compositeDegree 3 true 1 - (0 : ℕ)) 0 (f 1),
    signedDerivative G.aPart (compositeDegree 3 true 1 - (2 : ℕ)) 2 g,
    (((compositeDegree 3 true 1 - (2 : ℕ)).negOnePow : ℤˣ) : ℤ), Int.cast_ne_zero.2
      (Units.ne_zero _), fun a a' haa y => ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun y hy h => hy (hg0 y h), hf 0 _, hf 1 _, fun y => ?_, fun F h0 h1 h2 => ?_⟩
  · have hK : ∀ a z, (tripleForms (f 0) (f 1) g a).1 z ≠ 0 →
        b (Q.incl z) 1 ∈ Icc (![(0 : ℝ), 10, 18] a) (![(4 : ℝ), 14, 22] a) := fun a z h => by
      have h1 : ∀ j, (f j).1 z ≠ 0 → 10 * ((j : ℕ) : ℝ) < b (Q.incl z) 1 ∧
          b (Q.incl z) 1 < 10 * (j : ℕ) + 4 := fun j h =>
        slopeBox_bounds fun h0 => h (ContinuousAlternatingMap.ext fun _ => h0)
      fin_cases a
      · have h2 := h1 0 h
        norm_num at h2 ⊢
        exact ⟨h2.1.le, h2.2.le⟩
      · have h2 := h1 1 h
        norm_num at h2 ⊢
        exact ⟨h2.1.le, h2.2.le⟩
      · have h2 := outerBox_bounds fun h0 => h (hg0 z h0)
        norm_num at h2 ⊢
        exact ⟨h2.1.le, h2.2.le⟩
    have hE : ∀ a, b (Q.incl y) 1 ∉ Icc (![(0 : ℝ), 10, 18] a) (![(4 : ℝ), 14, 22] a) →
        ∀ᶠ z in 𝓝 y, (tripleForms (f 0) (f 1) g a).1 z = 0 := fun a h =>
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (3 + 1))).continuous.comp
        hbi.continuous).continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds h)).mono
          fun z hz => by_contra fun h => hz (hK a z h)
    by_cases h : b (Q.incl y) 1 ∈ Icc (![(0 : ℝ), 10, 18] a) (![(4 : ℝ), 14, 22] a)
    · refine Or.inr (hE a' fun h' => haa ?_)
      have h1 := And.intro (h.1.trans h'.2) (h'.1.trans h.2)
      fin_cases a <;> fin_cases a' <;> first | rfl | norm_num at h1
    · exact Or.inl (hE a h)
  · rw [signedDerivative_apply hcl]
    refine congrArg (_ • ·) ((congrFun (Manifold.extDeriv_pullback
      ((Manifold.isSmoothForm_self_iff _).2 contDiff_areaForm) hfm) y).trans ?_)
    have h := extDeriv_areaForm (fieldMap (b (Q.incl y)))
    rw [← Manifold.extDeriv_self] at h
    exact congrArg (fun ξ : (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ => ξ.compContinuousLinearMap _) h
  · have hs : ∀ (u v : ℤ) (S : StateRing), PowerSeries.coeff 3 (koszulSign StateRing u v * S) =
        (((u * v).negOnePow : ℤˣ) : ℤ) • PowerSeries.coeff 3 S := fun u v S => by
      rw [koszulSign, ← zsmul_eq_mul, map_zsmul]
    obtain ⟨p, p', p'', h3⟩ : ∃ p p' p'' : ℤ, boundaryDeRhamOperator G F
        (threeFields G i _ (tripleForms (f 0) (f 1) g)) =
          constantCoefficient ((-1) ^ (3 + 1) * Complex.I) 1 * (koszulSign StateRing (-1) p *
            (F (threeFields G i _ (tripleForms (signedDerivative G.aPart
              (compositeDegree 3 true 1 - (0 : ℕ)) 0 (f 0)) (f 1) g)) + 0) +
            (koszulSign StateRing (-1) p' * (F (threeFields G i _ (tripleForms (f 0)
              (signedDerivative G.aPart (compositeDegree 3 true 1 - (0 : ℕ)) 0 (f 1)) g)) + 0) +
            (koszulSign StateRing (-1) p'' * (F (threeFields G i _ (tripleForms (f 0) (f 1)
              (signedDerivative G.aPart (compositeDegree 3 true 1 - (2 : ℕ)) 2 g))) + 0) + 0))) :=
      ⟨_, _, _, rfl⟩
    rw [h3, constantCoefficient, PowerSeries.coeff_C_mul, map_add, map_add, map_add, hs, hs, hs,
      add_zero, add_zero, add_zero, h0, h1, smul_zero, smul_zero, zero_add, zero_add, map_zero,
      add_zero]
    refine mul_ne_zero (mul_ne_zero ((map_ne_zero LaurentPolynomial.C).2 (by simp))
      (LaurentPolynomial.isUnit_T 1).ne_zero) ?_
    rcases Int.units_eq_one_or (-1 * p'').negOnePow with h | h <;> simpa [h] using h2

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
