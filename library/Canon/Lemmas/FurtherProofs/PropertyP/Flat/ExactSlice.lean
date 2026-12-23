/-
Closed two-forms on a closed three-manifold which are exact.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ExactEnd

/-!
# Exact two-forms on a closed three-manifold

A closed two-form on a closed three-manifold is exact if its integrals against the harmonic
one-forms vanish.

## Main results

* `FurtherProofs.PropertyP.exists_frameCurl_eq`: real forms.
* `FurtherProofs.PropertyP.IsClosedTwoForm.exists_extDeriv_eq`: forms with values in the
  quaternions.
-/

open Set MeasureTheory Manifold
open Manifold.FrameHodge
open SeibergWitten (imQCLM)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N]
  {f : Fin 3 → (y : N) → TangentSpace I y} (hf : IsLocalFrameOn I E ∞ f univ)

/-- **A closed real two-form on a closed three-manifold is exact** if its integrals against the
harmonic one-forms vanish.  The form has the values `B k` on the fields `k + 1` and `k + 2`. -/
theorem exists_frameCurl_eq {B : N → Fin 3 → ℝ} (hB : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ B)
    (hcl : ∀ y, codifferential hf (fun k z => B z k) y = 0)
    (horth : ∀ h ∈ harmonicForms hf, ∫ y, ∑ k, B y k * h y k ∂frameVolume f = 0) :
    ∃ u : N → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ u ∧
      ∀ k y, frameCurl hf (fun i z => u z i) k y = B y k := by
  obtain ⟨p, q, hp, hq, hSq, hpq⟩ := exists_signature_decomposition_smooth hf
    (y := fun y => imQCLM (B y)) (contMDiff_imQCLM hB)
  obtain ⟨-, hh⟩ := frameDeriv_reCoord_eq_zero_of_signature_eq_zero hf hq hSq
  have hg : ContMDiff I 𝓘(ℝ) ∞ fun y => reCoord (p y) := reCoord.contMDiff.comp hp
  have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => imCoords (p y) := imCoords.contMDiff.comp hp
  set c : N → Fin 3 → ℝ := fun y => imCoords (p y)
  set h : N → Fin 3 → ℝ := fun y => imCoords (q y)
  set d : N → Fin 3 → ℝ := fun y k => frameDeriv f k (fun z => reCoord (p z)) y
  have hd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d := contMDiff_frameDeriv_pi hf hg
  have hhs := (contMDiff_and_signature_eq_zero hh).1
  have hsum : ∀ y k, d y k + frameCurl hf (fun i z => c z i) k y + h y k = B y k := fun y k => by
    have h1 := congrArg (imCoord k) (hpq y)
    rwa [map_add, imCoord_signature hf (hp.mdifferentiableAt (by simp)), imCoord_imQCLM] at h1
  -- the form is orthogonal to the parts `d` and `h` of its decomposition
  have h1 : ∫ y, ∑ k, B y k * d y k ∂frameVolume f = 0 := by
    have h2 := integral_inner_signature hf (contMDiff_mk_zero hg) (contMDiff_imQCLM hB)
    simp only [signature_mk_zero hf (hg.mdifferentiableAt (by simp)),
      signature_imQCLM hf (hB.mdifferentiableAt (by simp)), inner_eq_coord, reCoord_mk, imCoord_mk,
      reCoord_imQCLM, imCoord_imQCLM, hcl, mul_zero, zero_mul, Pi.zero_apply,
      Finset.sum_const_zero, add_zero, zero_add, integral_zero] at h2
    rw [h2]
    exact integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have h2 := integral_sum_frameCurl_mul_eq_zero hf hc hd
    fun k y => frameCurl_frameDeriv hf hg k y
  have h3 := integral_sum_frameCurl_mul_eq_zero hf hc hhs ((mem_harmonicForms hf).1 hh).2.1
  have hint : ∀ {u w : N → Fin 3 → ℝ}, Continuous u → Continuous w →
      Integrable (fun y => ∑ k, u y k * w y k) (frameVolume f) := fun hu hw =>
    have := isLocallyFiniteMeasure_frameVolume hf
    (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hu).mul
      ((continuous_apply k).comp hw)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcc := (contMDiff_frameCurl_pi hf hc).continuous
  have h0 : ∀ y, imQCLM (d y + h y) = 0 := eq_zero_of_integral_inner_self hf
    (imQCLM.continuous.comp (hd.continuous.add hhs.continuous)) (by
      have e1 : (fun y => ⟪imQCLM (d y + h y), imQCLM (d y + h y)⟫) = fun y =>
          (∑ k, B y k * d y k + ∑ k, B y k * h y k) -
            (∑ k, frameCurl hf (fun i z => c z i) k y * d y k +
              ∑ k, frameCurl hf (fun i z => c z i) k y * h y k) := by
        funext y
        simp only [inner_eq_coord, reCoord_imQCLM, imCoord_imQCLM, mul_zero, zero_add,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          rw [← hsum y k, Pi.add_apply]
          ring
      have i1 := hint hB.continuous hd.continuous
      have i2 := hint hB.continuous hhs.continuous
      have i3 := hint hcc hd.continuous
      have i4 := hint hcc hhs.continuous
      rw [e1]
      refine (integral_sub (i1.add i2) (i3.add i4)).trans ?_
      rw [integral_add' i1 i2, integral_add' i3 i4, h1, h2, h3, horth h hh]
      ring)
  refine ⟨c, hc, fun k y => ?_⟩
  have h4 : d y k + h y k = 0 := by simpa using congrArg (imCoord k) (h0 y)
  rw [← hsum y k]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N] in
/-- The components of a one-form and its exterior derivative. -/
theorem inner_extDeriv {u : Fin 3 → N → ℍ[ℝ]} (hu : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (u i))
    (v : ℍ[ℝ]) (k : Fin 3) (y : N) : ⟪v, extDeriv hf u (k + 1) (k + 2) y⟫ =
      frameCurl hf (fun i z => ⟪v, u i z⟫) k y := by
  have hL : ∀ i j, frameDeriv f j (fun y => ⟪v, u i y⟫) y = ⟪v, frameDeriv f j (u i) y⟫ :=
    fun i j => frameDeriv_clm_apply f j (innerSL ℝ v) ((hu i).mdifferentiableAt (by simp))
  simp only [extDeriv, frameCurl, hL, inner_sub_right, inner_sum, real_inner_smul_right]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N] in
/-- A two-form vanishes on twice the same field. -/
theorem IsClosedTwoForm.apply_self {ι : Type*} [Fintype ι] {f : ι → (y : N) → TangentSpace I y}
    {hf : IsLocalFrameOn I E ∞ f univ} {B : ι → ι → N → ℍ[ℝ]} (hB : IsClosedTwoForm hf B) (i : ι)
    (y : N) : B i i y = 0 := by
  have h := eq_neg_iff_add_eq_zero.1 (hB.neg i i y)
  rw [← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

variable {hf} {B : Fin 3 → Fin 3 → N → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N] in
/-- A two-form on a three-manifold is given by three components. -/
theorem IsClosedTwoForm.eq_of_apply_add {D : Fin 3 → Fin 3 → N → ℍ[ℝ]} (hB : IsClosedTwoForm hf B)
    (hD : IsClosedTwoForm hf D) (h : ∀ k, D (k + 1) (k + 2) = B (k + 1) (k + 2)) : D = B := by
  have h12 : D 1 2 = B 1 2 := h 0
  have h20 : D 2 0 = B 2 0 := h 1
  have h01 : D 0 1 = B 0 1 := h 2
  funext i j y
  fin_cases i <;> fin_cases j
  · exact (hD.apply_self 0 y).trans (hB.apply_self 0 y).symm
  · exact congrFun h01 y
  · exact (hD.neg 2 0 y).trans ((congrArg Neg.neg (congrFun h20 y)).trans (hB.neg 2 0 y).symm)
  · exact (hD.neg 0 1 y).trans ((congrArg Neg.neg (congrFun h01 y)).trans (hB.neg 0 1 y).symm)
  · exact (hD.apply_self 1 y).trans (hB.apply_self 1 y).symm
  · exact congrFun h12 y
  · exact congrFun h20 y
  · exact (hD.neg 1 2 y).trans ((congrArg Neg.neg (congrFun h12 y)).trans (hB.neg 1 2 y).symm)
  · exact (hD.apply_self 2 y).trans (hB.apply_self 2 y).symm

/-- **A closed two-form on a closed three-manifold is exact** if its integrals against the harmonic
one-forms vanish. -/
theorem IsClosedTwoForm.exists_extDeriv_eq (hB : IsClosedTwoForm hf B)
    (horth : ∀ v : ℍ[ℝ], ∀ h ∈ harmonicForms hf,
      ∫ y, ∑ k, ⟪v, B (k + 1) (k + 2) y⟫ * h y k ∂frameVolume f = 0) :
    ∃ u : Fin 3 → N → ℍ[ℝ], (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (u i)) ∧ extDeriv hf u = B := by
  set b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have hcl : ∀ m y, codifferential hf (fun k y => ⟪b m, B (k + 1) (k + 2) y⟫) y = 0 := fun m y => by
    have hL : ∀ i j k, frameDeriv f k (fun y => ⟪b m, B i j y⟫) y =
        ⟪b m, frameDeriv f k (B i j) y⟫ :=
      fun i j k => frameDeriv_clm_apply f k (innerSL ℝ (b m))
        ((hB.contMDiff i j).mdifferentiableAt (by simp))
    have h1 := congrArg (inner ℝ (b m)) (hB.closed 0 1 2 y)
    have h3 : ∀ i k, structureFunction hf i i k y = 0 := fun i k =>
      self_eq_neg.1 (structureFunction_neg hf i i k y)
    simp only [inner_add_right, real_inner_smul_right, Fin.sum_univ_three] at h1
    simp only [codifferential, frameDivergence, hL, Fin.sum_univ_three, Fin.reduceAdd, zero_add, h3]
    simp only [hB.apply_self, inner_zero_right, hB.neg 0 1, hB.neg 0 2, hB.neg 1 2, inner_neg_right,
      structureFunction_neg hf 0 1, structureFunction_neg hf 0 2,
      structureFunction_neg hf 1 2] at h1 ⊢
    linarith
  choose w hw h using fun m => exists_frameCurl_eq hf (contMDiff_pi_space.2 fun k =>
    (innerSL ℝ (b m)).contMDiff.comp (hB.contMDiff (k + 1) (k + 2))) (hcl m) (horth (b m))
  have hu : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => ∑ m, w m y i • b m := fun i =>
    ContMDiff.sum fun m _ => (contMDiff_pi_space.1 (hw m) i).smul contMDiff_const
  refine ⟨fun i y => ∑ m, w m y i • b m, hu,
    hB.eq_of_apply_add (isClosedTwoForm_extDeriv hf hu) fun k => funext fun y => ?_⟩
  rw [← b.sum_repr' (extDeriv hf _ _ _ y), ← b.sum_repr' (B _ _ y)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_extDeriv hf hu, ← show _ = ⟪b m, B (k + 1) (k + 2) y⟫ from h m k y]
  simp only [inner_sum, real_inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

end FurtherProofs.PropertyP
