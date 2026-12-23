/-
The frame of a chart and an orthonormal framing read in that chart have the same connection.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Interface
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.HodgeSystem
import Canon.Lemmas.Manifold.HodgeDecomposition.ParallelFrame
import Canon.Lemmas.Manifold.LeviCivitaChart
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The connection of a framing in a chart

Two frames over a chart that give the same metric have connections with the same Christoffel
symbols.  An orthonormal framing read in a chart has for connection the cross product with the
vector `Gauge.AxelrodSinger.frameConnectionVector`, so the differential of the coordinates of a
vector in the framing is the Christoffel symbol less that cross product.

## Main definitions

* `Gauge.AxelrodSinger.framingInverse`: the coordinates in the framing of a vector of the chart.

## Main results

* `Gauge.AxelrodSinger.fderiv_inverse_frame`: the differential of the coordinates in a frame.
* `Gauge.AxelrodSinger.eq_of_inner_inverse_eq`: uniqueness of the Christoffel symbols.
* `Gauge.AxelrodSinger.fderiv_framingInverse`: the framing in a chart.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

section Coordinates

variable {L L' : E₃ → E₃ →L[ℝ] E₃} {z : E₃} {Ω Ω' Γ Γ' : E₃ →L[ℝ] E₃ →L[ℝ] E₃}

/-- **The differential of the coordinates in a frame.** -/
theorem fderiv_inverse_frame (hL : DifferentiableAt ℝ L z) (hi : (L z).IsInvertible)
    (hrel : ∀ v x, fderiv ℝ L z v x + Γ v (L z x) = L z (Ω v x)) (v a : E₃) :
    fderiv ℝ (fun y => (L y).inverse) z v a =
      (L z).inverse (Γ v a) - Ω v ((L z).inverse a) := by
  conv_lhs => rw [← hi.self_apply_inverse a]
  rw [FormCoeff.fderiv_inverse_apply hL hi, eq_sub_of_add_eq (hrel v ((L z).inverse a)), map_sub,
    hi.inverse_apply_self, hi.self_apply_inverse, neg_sub]

/-- **Frames of one metric have the same Christoffel symbols.** -/
theorem eq_of_inner_inverse_eq (hL : DifferentiableAt ℝ L z) (hi : (L z).IsInvertible)
    (hL' : DifferentiableAt ℝ L' z) (hi' : (L' z).IsInvertible)
    (hskew : ∀ v x y, ⟪Ω v x, y⟫ = -⟪x, Ω v y⟫) (hskew' : ∀ v x y, ⟪Ω' v x, y⟫ = -⟪x, Ω' v y⟫)
    (hsym : ∀ v w, Γ v w = Γ w v) (hsym' : ∀ v w, Γ' v w = Γ' w v)
    (hrel : ∀ v x, fderiv ℝ L z v x + Γ v (L z x) = L z (Ω v x))
    (hrel' : ∀ v x, fderiv ℝ L' z v x + Γ' v (L' z x) = L' z (Ω' v x))
    (hg : ∀ᶠ y in 𝓝 z, ∀ a b,
      ⟪(L y).inverse a, (L y).inverse b⟫ = ⟪(L' y).inverse a, (L' y).inverse b⟫) :
    Γ = Γ' := by
  have hD : ∀ {K : E₃ → E₃ →L[ℝ] E₃}, DifferentiableAt ℝ K z → (K z).IsInvertible →
      ∀ a, DifferentiableAt ℝ (fun y => (K y).inverse a) z ∧ ∀ v,
        fderiv ℝ (fun y => (K y).inverse a) z v =
          fderiv ℝ (fun y => (K y).inverse) z v a := by
    intro K hK hKi a
    have h := (((hKi.contDiffAt_map_inverse (n := (1 : WithTop ℕ∞))).differentiableAt
      one_ne_zero).comp z hK).hasFDerivAt.clm_apply (hasFDerivAt_const a z)
    refine ⟨h.differentiableAt, fun v => ?_⟩
    refine (congrArg (fun D => D v) h.fderiv).trans ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add]
    rfl
  set J := (L z).inverse with hJ
  set J' := (L' z).inverse with hJ'
  have hg0 : ∀ a b, ⟪J a, J b⟫ = ⟪J' a, J' b⟫ := hg.self_of_nhds
  set T : E₃ → E₃ → E₃ → ℝ := fun v a b => ⟪J (Γ v a - Γ' v a), J b⟫ with hT
  have hskewT : ∀ v a b, T v a b = -T v b a := by
    intro v a b
    obtain ⟨d1, e1⟩ := hD hL hi a
    obtain ⟨d2, e2⟩ := hD hL hi b
    obtain ⟨d1', e1'⟩ := hD hL' hi' a
    obtain ⟨d2', e2'⟩ := hD hL' hi' b
    have h := congrArg (fun D => D v) (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      (hg.mono fun y hy => hy a b))
    simp only [fderiv_inner_apply ℝ d1 d2, fderiv_inner_apply ℝ d1' d2', e1, e2, e1', e2',
      fderiv_inverse_frame hL hi hrel, fderiv_inverse_frame hL' hi' hrel', ← hJ, ← hJ',
      inner_sub_left, inner_sub_right, hskew, hskew'] at h
    simp only [← hg0] at h
    simp only [hT, map_sub, inner_sub_left]
    rw [real_inner_comm (J a) (J (Γ v b)), real_inner_comm (J a) (J (Γ' v b))]
    linarith [h]
  have hsymT : ∀ v a b, T v a b = T a v b := fun v a b => by simp only [hT, hsym v a, hsym' v a]
  have h0 : ∀ v a b, T v a b = 0 := fun v a b => by
    linarith [hskewT v a b, hsymT v b a, hskewT b v a, hsymT b a v, hskewT a b v, hsymT a v b]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun a => ?_
  have h := h0 v a (Γ v a - Γ' v a)
  simp only [hT, inner_self_eq_zero] at h
  have h' := congrArg (L z) h
  rw [hi.self_apply_inverse, map_zero, sub_eq_zero] at h'
  exact h'

end Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The coordinates in the framing `τ` of a vector in the coordinates of the chart at `c`. -/
def framingInverse (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (c : M)
    (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    ((τ ((extChartAt (𝓡 3) c).symm z)).symm.toLinearMap.comp
      (tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z)
        ((extChartAt (𝓡 3) c).symm z)).toLinearMap)

/-- The fields of the framing in the coordinates of the chart at `c`. -/
def framingInChart (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (c : M)
    (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    ((tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) c).symm z) c
        ((extChartAt (𝓡 3) c).symm z)).toLinearMap.comp
      (τ ((extChartAt (𝓡 3) c).symm z)).toLinearMap)

variable {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {c : M}
  {z : EuclideanSpace ℝ (Fin 3)}

/-- The coordinates in the framing invert the framing. -/
theorem inverse_framingInChart (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    (framingInChart τ c z).IsInvertible ∧
      (framingInChart τ c z).inverse = framingInverse τ c z := by
  set q := (extChartAt (𝓡 3) c).symm z with hq
  have hqs : q ∈ (extChartAt (𝓡 3) c).source := (extChartAt (𝓡 3) c).map_target hz
  have h1 : ∀ v, tangentCoordChange (𝓡 3) c q q (tangentCoordChange (𝓡 3) q c q v) = v := fun v =>
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hqs⟩, mem_extChartAt_source q⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source q))
  have h2 : ∀ v, tangentCoordChange (𝓡 3) q c q (tangentCoordChange (𝓡 3) c q q v) = v := fun v =>
    (tangentCoordChange_comp ⟨⟨hqs, mem_extChartAt_source q⟩, hqs⟩).trans
      (tangentCoordChange_self hqs)
  have e1 : (framingInverse τ c z).comp (framingInChart τ c z) =
      ContinuousLinearMap.id ℝ E₃ := ContinuousLinearMap.ext fun v => by
    show (τ q).symm (tangentCoordChange (𝓡 3) c q q
      (tangentCoordChange (𝓡 3) q c q (τ q v))) = v
    exact (congrArg (fun w : TangentSpace (𝓡 3) q => ((τ q).symm w : E₃)) (h1 _)).trans
      ((τ q).symm_apply_apply v)
  have e2 : (framingInChart τ c z).comp (framingInverse τ c z) =
      ContinuousLinearMap.id ℝ E₃ := ContinuousLinearMap.ext fun v => by
    show tangentCoordChange (𝓡 3) q c q
      (τ q ((τ q).symm (tangentCoordChange (𝓡 3) c q q v))) = v
    exact (congrArg (tangentCoordChange (𝓡 3) q c q) ((τ q).apply_symm_apply _)).trans (h2 v)
  exact ⟨⟨ContinuousLinearEquiv.equivOfInverse' _ _ e2 e1, rfl⟩,
    ContinuousLinearMap.inverse_eq e2 e1⟩

variable (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
  (fun i p => τ p (EuclideanSpace.single i 1)) univ)

include hτ in
/-- The framing in the chart is smooth. -/
theorem contDiffAt_framingInChart (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    ContDiffAt ℝ ∞ (framingInChart τ c) z := by
  have hcol : ∀ i, ContDiffAt ℝ ∞
      (fun y => framingInChart τ c y (EuclideanSpace.single i (1 : ℝ))) z := by
    intro i
    have hs : (extChartAt (𝓡 3) c).symm z ∈ (chartAt E₃ c).source := by
      simpa [extChartAt_source] using (extChartAt (𝓡 3) c).map_target hz
    have h := Manifold.leviCivita.contDiffAt_chartField
      (Y := fun p => τ p (EuclideanSpace.single i 1)) hs
      ((hτ.contMDiffOn i).contMDiffAt univ_mem)
    rw [show chartAt E₃ c ((extChartAt (𝓡 3) c).symm z) = z by
      simpa using (extChartAt (𝓡 3) c).right_inv hz] at h
    exact h
  have hx : framingInChart τ c = fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ E₃ E₃
      (EuclideanSpace.proj (𝕜 := ℝ) i) (framingInChart τ c y (EuclideanSpace.single i 1)) :=
    funext fun y => ContinuousLinearMap.ext fun x => by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr x, map_sum]
      simp
  rw [hx]
  exact ContDiffAt.sum fun i _ => (ContinuousLinearMap.smulRightL ℝ E₃ E₃
    (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff.contDiffAt.comp z (hcol i)

include hτ in
/-- The coefficients in the fields of the framing. -/
theorem coeff_framing (p : M) (k : Fin 3) (w : TangentSpace (𝓡 3) p) :
    hτ.coeff k p w = (τ p).symm w k := by
  have hb : ⇑(hτ.toBasisAt (mem_univ p)) =
      fun i => τ p (EuclideanSpace.single i 1) := funext fun i => hτ.toBasisAt_coe (mem_univ p) i
  have h : hτ.toBasisAt (mem_univ p) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (τ p) :=
    Basis.eq_of_apply_eq fun i => by simp [congrFun hb i]
  simp [IsLocalFrameOn.coeff, h]

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
  (fun x : M => TangentSpace (𝓡 3) x)}

include g in
/-- The bracket of two fields of the framing in the framing. -/
theorem structureFunction_framing (hz : z ∈ (extChartAt (𝓡 3) c).target) (i j k : Fin 3) :
    Manifold.structureFunction hτ i j k ((extChartAt (𝓡 3) c).symm z) =
      framingInverse τ c z
        (fderiv ℝ (framingInChart τ c) z (framingInChart τ c z (EuclideanSpace.single i 1))
            (EuclideanSpace.single j 1) -
          fderiv ℝ (framingInChart τ c) z (framingInChart τ c z (EuclideanSpace.single j 1))
            (EuclideanSpace.single i 1)) k := by
  set q := (extChartAt (𝓡 3) c).symm z with hq
  have hqs : q ∈ (chartAt E₃ c).source := by
    have h := (extChartAt (𝓡 3) c).map_target hz
    rwa [extChartAt_source] at h
  have hzq : chartAt E₃ c q = z := by simpa [hq] using (extChartAt (𝓡 3) c).right_inv hz
  have hd := (contDiffAt_framingInChart hτ hz).differentiableAt (by simp)
  set Y : Fin 3 → (p : M) → TangentSpace (𝓡 3) p := fun a p =>
    τ p (EuclideanSpace.single a 1) with hY
  have hfd : ∀ a v, fderiv ℝ (Manifold.leviCivita.chartField (Y a) c) z v =
      fderiv ℝ (framingInChart τ c) z v (EuclideanSpace.single a 1) := fun a v => by
    have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single a (1 : ℝ)) z)
    refine (congrArg (fun D => D v) h.fderiv).trans ?_
    simp
  have hbr : tangentCoordChange (𝓡 3) q c q
      (VectorField.mlieBracket (𝓡 3) (Y i) (Y j) q) =
      fderiv ℝ (framingInChart τ c) z (framingInChart τ c z (EuclideanSpace.single i 1))
          (EuclideanSpace.single j 1) -
        fderiv ℝ (framingInChart τ c) z (framingInChart τ c z (EuclideanSpace.single j 1))
          (EuclideanSpace.single i 1) := by
    rw [← Manifold.leviCivita_sub_leviCivita g (Y i) (Y j) q]
    refine (map_sub (tangentCoordChange (𝓡 3) q c q) _ _).trans ?_
    refine (congrArg₂ (fun a b : E₃ => a - b)
      (Manifold.leviCivita.chartField_apply_leviCivita (g := g) (Y := Y j) hqs
        ((hτ.contMDiffOn j).contMDiffAt univ_mem) (Y i q))
      (Manifold.leviCivita.chartField_apply_leviCivita (g := g) (Y := Y i) hqs
        ((hτ.contMDiffOn i).contMDiffAt univ_mem) (Y j q))).trans ?_
    rw [hzq, hfd, hfd, Riemannian.christoffel_comm
        (Manifold.leviCivita.chartMetric_symm g c) z
        (tangentCoordChange (𝓡 3) q c q (Y j q))]
    show fderiv ℝ (framingInChart τ c) z (framingInChart τ c z (EuclideanSpace.single i 1))
        (EuclideanSpace.single j 1) + _ -
      (fderiv ℝ (framingInChart τ c) z (framingInChart τ c z (EuclideanSpace.single j 1))
        (EuclideanSpace.single i 1) + _) = _
    abel
  rw [← hbr, Manifold.structureFunction, coeff_framing hτ]
  show _ = (τ q).symm (tangentCoordChange (𝓡 3) c q q _) k
  rw [show tangentCoordChange (𝓡 3) c q q (tangentCoordChange (𝓡 3) q c q
      (VectorField.mlieBracket (𝓡 3) (Y i) (Y j) q)) = VectorField.mlieBracket (𝓡 3) (Y i) (Y j) q
    from (tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, by rwa [extChartAt_source]⟩,
      mem_extChartAt_source q⟩).trans (tangentCoordChange_self (mem_extChartAt_source q))]

include g in
/-- **The framing in a chart**: its connection is the cross product with the connection
vector. -/
theorem exists_connection_framing (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    ∃ Ω Γ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3),
      (∀ v x y, ⟪Ω v x, y⟫ = -⟪x, Ω v y⟫) ∧ (∀ v w, Γ v w = Γ w v) ∧
      (∀ v x, fderiv ℝ (framingInChart τ c) z v x + Γ v (framingInChart τ c z x) =
        framingInChart τ c z (Ω v x)) ∧
      ∀ v x, Ω v x = WithLp.toLp 2 ((frameConnectionVector hτ ((extChartAt (𝓡 3) c).symm z)
        (tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z)
          ((extChartAt (𝓡 3) c).symm z) v)).ofLp ⨯₃ x.ofLp) := by
  set q := (extChartAt (𝓡 3) c).symm z with hq
  set L := framingInChart τ c z with hL
  obtain ⟨hi, hinv⟩ := inverse_framingInChart (τ := τ) hz
  obtain ⟨Ω, Γ, hskew, hsym, hrel, -⟩ := FormCoeff.exists_connection
    ((contDiffAt_framingInChart hτ hz).differentiableAt (by simp)) hi
  simp only [Parametrix.stdBasis_three] at hskew
  set e : Fin 3 → E₃ := fun i => EuclideanSpace.single i 1
  set w : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k => Ω (L (e i)) (e j) k with hw
  have hlin : ∀ (T : E₃ →L[ℝ] E₃) (x : E₃), T x = ∑ j, x j • T (e j) := fun T x => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr x, map_sum]
    simp [e]
  have hsf : ∀ i j k, Manifold.structureFunction hτ i j k q = w i j k - w j i k := by
    intro i j k
    rw [structureFunction_framing hτ (g := g) hz, eq_sub_of_add_eq (hrel _ _),
      eq_sub_of_add_eq (hrel _ _), hsym (L (e j)) (L (e i)), sub_sub_sub_cancel_right, ← map_sub,
      ← hinv, hi.inverse_apply_self]
    rfl
  have hsk : ∀ i j k, w i k j = -w i j k := fun i j k => hskew (L (e i)) k j
  have hentry : ∀ (v : E₃) (j k : Fin 3),
      Manifold.frameConnectionEntry hτ k j q ![tangentCoordChange (𝓡 3) c q q v] =
        Ω v (e j) k := by
    intro v j k
    have hc : ∀ i, hτ.coeff i q (tangentCoordChange (𝓡 3) c q q v) =
        framingInverse τ c z v i := fun i => coeff_framing hτ q i _
    have hv : v = ∑ i, framingInverse τ c z v i • L (e i) := by
      rw [← hlin L, ← hinv, hi.self_apply_inverse]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, sum_apply, smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    show (∑ i, Manifold.frameLeviCivitaCoeff hτ i j k q • hτ.coeff i q :
      TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ) (tangentCoordChange (𝓡 3) c q q v) = _
    refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (congrArg (Manifold.frameLeviCivitaCoeff hτ i j k q * ·) (hc i)).trans ?_
    rw [Manifold.frameLeviCivitaCoeff, hsf, hsf, hsf, mul_comm]
    show framingInverse τ c z v i * _ = framingInverse τ c z v i * w i j k
    rw [hsk j i k, hsk k i j, hsk i j k]
    ring
  refine ⟨Ω, Γ, fun v x y => ?_, hsym, hrel, fun v x => ?_⟩
  · rw [hlin (Ω v) x, hlin (Ω v) y]
    simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, e]
    linear_combination x 0 * y 0 * hskew v 0 0 + x 0 * y 1 * hskew v 0 1 + x 0 * y 2 * hskew v 0 2 +
      x 1 * y 0 * hskew v 1 0 + x 1 * y 1 * hskew v 1 1 + x 1 * y 2 * hskew v 1 2 +
      x 2 * y 0 * hskew v 2 0 + x 2 * y 1 * hskew v 2 1 + x 2 * y 2 * hskew v 2 2
  · have hA : ∀ i : Fin 3, frameConnectionVector hτ q (tangentCoordChange (𝓡 3) c q q v) i =
        Ω v (e (i + 1)) (i + 2) := fun i => by
      rw [← hentry]
      have h : ∀ (a : Fin 3 → E₃ →L[ℝ] ℝ) (u : E₃),
          (∑ k, (a k).smulRight (EuclideanSpace.single k (1 : ℝ))) u i = a i u := fun a u => by
        fin_cases i <;> simp [Fin.sum_univ_three]
      refine (h (fun k => (ContinuousAlternatingMap.ofSubsingleton ℝ E₃ ℝ (0 : Fin 1)).symm
        (show E₃ [⋀^Fin 1]→L[ℝ] ℝ from Manifold.frameConnectionEntry hτ (k + 2) (k + 1) q))
          (tangentCoordChange (𝓡 3) c q q v)).trans ?_
      exact congrArg (Manifold.frameConnectionEntry hτ (i + 2) (i + 1) q)
        (show (fun _ : Fin 1 => tangentCoordChange (𝓡 3) c q q v) =
          ![tangentCoordChange (𝓡 3) c q q v] from funext fun a => by fin_cases a; rfl)
    generalize frameConnectionVector hτ q (tangentCoordChange (𝓡 3) c q q v) = A at hA ⊢
    rw [hlin (Ω v) x]
    refine PiLp.ext fun m => ?_
    have h := fun i j => hskew v i j
    fin_cases m <;> simp [Fin.sum_univ_three, cross_apply, hA, e]
    · linear_combination (1 / 2 : ℝ) * x 0 * h 0 0 + x 1 * h 1 0
    · linear_combination (1 / 2 : ℝ) * x 1 * h 1 1 + x 2 * h 2 1
    · linear_combination (1 / 2 : ℝ) * x 2 * h 2 2 + x 0 * h 0 2

omit hτ

variable {o : Manifold.Orientation (𝓡 3) M}

/-- An orthonormal framing is at each point a positive orthonormal frame. -/
theorem IsOrthonormalFraming.isPosOrthoFrame (h : IsOrthonormalFraming g o τ) (p : M) :
    Manifold.IsPosOrthoFrame g o p (LinearMap.toContinuousLinearMap (τ p).toLinearMap) := by
  refine ⟨(FormCoeff.stdBasis 3).map (τ p), fun i => rfl, fun i j => ?_, ?_⟩
  · rw [Basis.map_apply, Basis.map_apply, h.inner, Parametrix.stdBasis_three,
      Parametrix.stdBasis_three]
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  · rw [← h.positive p]
    show _ = _root_.Orientation.map _ (τ p) (_root_.Orientation.reindex ℝ _
      (finCongr finrank_euclideanSpace_fin.symm) (FormCoeff.stdBasis 3).orientation)
    rw [← Basis.orientation_reindex, ← Basis.orientation_map]
    refine congrArg _ (Basis.eq_of_apply_eq fun i => ?_)
    simp

/-- **The frame of the chart and the framing differ by a rotation.** -/
theorem IsOrthonormalFraming.inverse_frame_eq (h : IsOrthonormalFraming g o τ)
    (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    (∀ a b, ⟪(Manifold.positiveFrameInChart g o c z).inverse a,
        (Manifold.positiveFrameInChart g o c z).inverse b⟫ =
      ⟪framingInverse τ c z a, framingInverse τ c z b⟫) ∧
    ∀ a b d, Manifold.spaceVolume ![(Manifold.positiveFrameInChart g o c z).inverse a,
        (Manifold.positiveFrameInChart g o c z).inverse b,
        (Manifold.positiveFrameInChart g o c z).inverse d] =
      Manifold.spaceVolume ![framingInverse τ c z a, framingInverse τ c z b,
        framingInverse τ c z d] := by
  set q := (extChartAt (𝓡 3) c).symm z with hq
  have hqs : q ∈ (extChartAt (𝓡 3) c).source := (extChartAt (𝓡 3) c).map_target hz
  have hP := Manifold.isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hqs
  obtain ⟨N, hN, hdet⟩ := hP.exists_det_eq_one (h.isPosOrthoFrame q)
  have hLN : ∀ x, Manifold.positiveFrameInChart g o c z (N x) = framingInChart τ c z x := fun x =>
    congrArg (tangentCoordChange (𝓡 3) q c q) (DFunLike.congr_fun hN x)
  have hiP := Manifold.isInvertible_positiveFrameInChart (g := g) (o := o) hz
  obtain ⟨hiτ, hinv⟩ := inverse_framingInChart (τ := τ) hz
  have hJ : ∀ a, (Manifold.positiveFrameInChart g o c z).inverse a =
      N (framingInverse τ c z a) := fun a => by
    conv_lhs => rw [← hiτ.self_apply_inverse a, hinv, ← hLN, hiP.inverse_apply_self]
  have hNi : ∀ x y, ⟪N x, N y⟫ = ⟪x, y⟫ := fun x y => by
    rw [← hP.inner_apply, ← h.inner q]
    exact congrArg₂ (fun u w => g.inner q u w) (DFunLike.congr_fun hN x) (DFunLike.congr_fun hN y)
  refine ⟨fun a b => by rw [hJ, hJ, hNi], fun a b d => ?_⟩
  rw [hJ, hJ, hJ]
  have h3 : Fact (finrank ℝ E₃ = 3) := ⟨finrank_euclideanSpace_fin⟩
  set e := (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hvol : ∀ w : Fin 3 → E₃, Manifold.spaceVolume w = e.toBasis.det w := fun w =>
    congrArg (fun f => f w) (e.toBasis.orientation.volumeForm_robust e rfl)
  simp only [hvol]
  rw [show ![N (framingInverse τ c z a), N (framingInverse τ c z b), N (framingInverse τ c z d)] =
    N.toLinearMap ∘ ![framingInverse τ c z a, framingInverse τ c z b, framingInverse τ c z d] from
      funext fun i => by fin_cases i <;> rfl, Basis.det_comp]
  rw [show LinearMap.det N.toLinearMap = 1 from hdet, one_mul]

/-- **The differential of the coordinates in the framing**, with the Christoffel symbols of the
frame of the chart. -/
theorem IsOrthonormalFraming.fderiv_framingInverse (h : IsOrthonormalFraming g o τ)
    (hz : z ∈ (extChartAt (𝓡 3) c).target)
    {Ω Γ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)}
    (hskew : ∀ v i j, Ω v (EuclideanSpace.single i 1) j = -Ω v (EuclideanSpace.single j 1) i)
    (hsym : ∀ v w, Γ v w = Γ w v)
    (hrel : ∀ v x, fderiv ℝ (Manifold.positiveFrameInChart g o c) z v x +
        Γ v (Manifold.positiveFrameInChart g o c z x) =
      Manifold.positiveFrameInChart g o c z (Ω v x))
    (v a : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (framingInverse τ c) z v a = framingInverse τ c z (Γ v a) -
      WithLp.toLp 2 ((frameConnectionVector h.smooth ((extChartAt (𝓡 3) c).symm z)
        (tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z)
          ((extChartAt (𝓡 3) c).symm z) v)).ofLp ⨯₃ (framingInverse τ c z a).ofLp) := by
  have hT := isOpen_extChartAt_target (I := 𝓡 3) c
  obtain ⟨Ω₁, Γ₁, hskew₁, hsym₁, hrel₁, hcross⟩ := exists_connection_framing h.smooth (g := g) hz
  have hd := (contDiffAt_framingInChart h.smooth hz).differentiableAt (by simp)
  obtain ⟨hi, hinv⟩ := inverse_framingInChart (τ := τ) hz
  have hsk : ∀ v x y, ⟪Ω v x, y⟫ = -⟪x, Ω v y⟫ := fun v x y => by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr x,
      ← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr y]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination x 0 * y 0 * hskew v 0 0 + x 0 * y 1 * hskew v 0 1 +
      x 0 * y 2 * hskew v 0 2 + x 1 * y 0 * hskew v 1 0 + x 1 * y 1 * hskew v 1 1 +
      x 1 * y 2 * hskew v 1 2 + x 2 * y 0 * hskew v 2 0 + x 2 * y 1 * hskew v 2 1 +
      x 2 * y 2 * hskew v 2 2
  have hΓ : Γ = Γ₁ := eq_of_inner_inverse_eq
    (((Manifold.contDiffOn_positiveFrameInChart c).contDiffAt
      (hT.mem_nhds hz)).differentiableAt (by simp))
    (Manifold.isInvertible_positiveFrameInChart hz) hd hi hsk hskew₁ hsym hsym₁ hrel hrel₁
    ((hT.eventually_mem hz).mono fun y hy a b => by
      rw [(inverse_framingInChart (τ := τ) hy).2]
      exact (h.inverse_frame_eq hy).1 a b)
  rw [hΓ, Filter.EventuallyEq.fderiv_eq (f := fun y => (framingInChart τ c y).inverse)
    ((hT.eventually_mem hz).mono fun y hy => (inverse_framingInChart (τ := τ) hy).2.symm),
    fderiv_inverse_frame hd hi hrel₁, hinv, hcross]

end Gauge.AxelrodSinger

end
