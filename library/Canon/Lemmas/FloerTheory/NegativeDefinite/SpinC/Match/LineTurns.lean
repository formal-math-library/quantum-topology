/-
The turns of a tangent field of a surface along a loop with a known velocity.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Value
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.IND.Field
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceSign
import Canon.Lemmas.FloerAnalysis.SpinClass.BandGraphs

/-!
# The turns of a tangent field along a line

A vector field of a surface in a three-manifold is read in the frame as a continuous map.  Against
spinors of a field transverse to the surface with sign `τ` it turns along a loop as the velocity
does, less `τ` times the turns of the velocity against it.

## Main definitions

* `FloerTheory.NegativeDefinite.tangentValue ι L Y`: the field read in the frame.

## Main results

* `FloerTheory.NegativeDefinite.continuousOn_tangentValue`: it is continuous.
* `FloerTheory.NegativeDefinite.winds_tangentValue`: its turns.
-/

open Set Function Bundle FloerAnalysis FloerAnalysis.SpinClass EulerVect PoleDegree HeegaardFloer
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {ι : S → M} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

variable (ι L) in
/-- The vector field `Y` of the surface read in the frame `L`. -/
def tangentValue (Y : S → ℂ) (p : S) : ℝ × ℂ :=
  L (ι p) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p (show TangentSpace 𝓘(ℝ, ℂ) p from Y p))

/-- **It is continuous where the field is.** -/
theorem continuousOn_tangentValue (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) {Y : S → ℂ} {O : Set S}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source ∩ O)) :
    ContinuousOn (tangentValue ι L Y) O := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hsec : ContinuousOn (fun p : S => (⟨p, Y p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) O := by
    intro x hx
    rw [FiberBundle.continuousWithinAt_totalSpace]
    refine ⟨continuousWithinAt_id, ?_⟩
    have hcoord : ∀ {p}, p ∈ (chartAt ℂ x).source →
        (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x (⟨p, Y p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)).2 =
          TransverseField.component Y (chartAt ℂ x) p := fun {p} hp => by
      have hd := ((ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas p)
        (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ p) hp).hasDerivAt.hasFDerivAt
        ).restrictScalars ℝ
      simp only [TangentBundle.trivializationAt_apply, OpenPartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
        range_id, fderivWithin_univ, OpenPartialHomeomorph.toFun_eq_coe,
        OpenPartialHomeomorph.coe_toPartialEquiv_symm]
      rw [hd.fderiv]
      simp [TransverseField.component, mul_comm]
    have hmem : (chartAt ℂ x).source ∈ 𝓝 x :=
      (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
    refine ((hY _ (IsManifold.chart_mem_maximalAtlas x)) x
      ⟨mem_chart_source ℂ x, hx⟩ |>.mono_of_mem_nhdsWithin
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hmem)
          self_mem_nhdsWithin)).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with p hp using hcoord hp
    · exact hcoord (mem_chart_source ℂ x)
  exact (hLc.comp (hι.continuous_tangentMap (by simp))).comp_continuousOn hsec

/-- **Its turns along a loop.**  Along a loop with velocity `v` in the charts at its points, where
the spinors lie over a field transverse with sign `τ`, it turns as the velocity does less `τ` times
the turns of `v` against it. -/
theorem winds_tangentValue (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    {w : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {γ : ℝ → S} (hγp : Periodic γ (2 * π)) {v : ℝ → ℂ} (hvp : Periodic v (2 * π))
    (hv0 : ∀ t, v t ≠ 0) {s : ℝ → ℂ × ℂ} (hs : Continuous s) (hsp : Periodic s (2 * π))
    (hsn : ∀ t, IsSpinor (L (ι (γ t)) (w (ι (γ t)))) (s t) ∧ s t ≠ 0)
    (hvel : Continuous fun t => L (ι (γ t)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (γ t) (v t)))
    (hvel' : Continuous fun t =>
      L (ι (γ t)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (γ t) (Complex.I * v t)))
    {Y : S → ℂ} (hY : Continuous fun t => v t / Y (γ t)) {T m : ℤ}
    (hT : Winds (fun t => v t / Y (γ t)) T)
    (hm : Winds (fun t => normal (s t) (L (ι (γ t)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (γ t) (v t)))) m) :
    Winds (fun t => normal (s t) (tangentValue ι L Y (γ t))) (m - τ * T) := by
  set K : ∀ p : S, ℂ →ₗ[ℝ] ℝ × ℂ := fun p =>
    (L (ι p)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p).toLinearMap with hK
  set y : ℝ → ℝ × ℂ := fun t => K (γ t) (v t) with hy
  set y' : ℝ → ℝ × ℂ := fun t => K (γ t) ((τ : ℂ) * (Complex.I * v t)) with hy'
  obtain ⟨l, hl, hle, hln⟩ := hT
  set b : ℝ → ℂ := fun t => if τ = 1 then Y (γ t) / v t else conj (Y (γ t) / v t) with hb
  have hY0 : ∀ t, Y (γ t) ≠ 0 := fun t e => Complex.exp_ne_zero (l t) ((hle t).trans (by simp [e]))
  have hinv : Winds (fun t => Y (γ t) / v t) (-T) :=
    ⟨fun t => -l t, hl.neg, fun t => by simp only [Complex.exp_neg, hle t, inv_div],
      by push_cast; linear_combination -hln⟩
  have hbc : Continuous fun t => Y (γ t) / v t := by
    refine (hY.inv₀ fun t => div_ne_zero (hv0 t) (hY0 t)).congr fun t => ?_
    simp [inv_div]
  have hbW : Winds b (-(τ * T)) := by
    rcases hτ with rfl | rfl
    · simpa [hb] using hinv
    · simpa [hb] using hinv.conj
  have hbc' : Continuous b := by
    rcases hτ with rfl | rfl
    · simpa [hb] using hbc
    · simpa [hb, Function.comp_def] using Complex.continuous_conj.comp hbc
  have hdec : ∀ t, tangentValue ι L Y (γ t) = (b t).re • y t + (b t).im • y' t := fun t => by
    have e : Y (γ t) = (b t).re • v t + (b t).im • ((τ : ℂ) * (Complex.I * v t)) := by
      have hv := hv0 t
      rcases hτ with rfl | rfl
      · simp only [hb, ↓reduceIte, Int.cast_one, one_mul, Complex.real_smul]
        conv_lhs => rw [show Y (γ t) = Y (γ t) / v t * v t by field_simp,
          ← Complex.re_add_im (Y (γ t) / v t)]
        ring
      · simp only [hb, show ((-1 : ℤ) = 1) = False by simp, ↓reduceIte, Complex.conj_re,
          Complex.conj_im, Complex.real_smul]
        conv_lhs => rw [show Y (γ t) = Y (γ t) / v t * v t by field_simp,
          ← Complex.re_add_im (Y (γ t) / v t)]
        push_cast
        ring
    show K (γ t) (Y (γ t)) = _
    rw [e, map_add, map_smul, map_smul]
  have hyc' : Continuous y' := by
    refine (hvel'.const_smul (τ : ℝ)).congr fun t => ?_
    show (τ : ℝ) • K (γ t) (Complex.I * v t) = _
    rw [← map_smul, hy', Complex.real_smul]
    simp
  have hKp : ∀ t, K (γ (t + 2 * π)) = K (γ t) := fun t => by rw [hγp t]
  have hpos : ∀ t, 0 < (normal (s t) (y' t) / normal (s t) (y t)).im := fun t => by
    set p := γ t
    have hu := mem_chart_target ℂ p
    have hsg := hsign p _ hu
    have hch : ∀ c, chartVel ι L (chartAt ℂ p) (chartAt ℂ p p) c = K p c := fun c =>
      chartVel_self ι L hι p c
    rw [surfaceTriple, hch, hch, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at hsg
    have htri : 0 < triple (L (ι p) (w (ι p))) (y t) (y' t) := by
      rw [hy, hy', triple_change]
      have hv := Complex.normSq_pos.2 (hv0 t)
      have e : (conj (v t) * ((τ : ℂ) * (Complex.I * v t))).im = τ * Complex.normSq (v t) := by
        rw [mul_left_comm, mul_left_comm (conj (v t)), ← Complex.normSq_eq_conj_mul_self]
        simp
      rw [e, mul_comm (τ : ℝ), mul_assoc]
      exact mul_pos hv hsg
    have hdet : det₃ (L (ι p) (w (ι p))) (y t) (y' t) =
        triple (L (ι p) (w (ι p))) (y t) (y' t) := by
      simp [det₃, triple, Complex.mul_im]
      ring
    obtain ⟨hsp', hs0⟩ := hsn t
    have hn0 : L (ι p) (w (ι p)) ≠ 0 := fun e => by simp [e, triple] at htri
    have hlen := len_pos hn0
    have hQ : spinorRotation (s t) (1, 0) = ((Complex.normSq (s t).1 + Complex.normSq (s t).2) /
        len (L (ι p) (w (ι p)))) • L (ι p) (w (ι p)) := by
      rw [div_eq_inv_mul, mul_smul, ← spinorRotation_north hsp', smul_smul,
        inv_mul_cancel₀ hlen.ne', one_smul]
    have him : 0 < (conj (normal (s t) (y t)) * normal (s t) (y' t)).im := by
      rw [im_conj_normal_mul_normal, hQ, det₃_smul, hdet]
      have := normSq_add_pos hs0
      positivity
    have hν : normal (s t) (y t) ≠ 0 := fun e => by simp [e] at him
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.2 hν)
    simp [Complex.mul_im] at him
    linarith
  have h := winds_normal_re_add_im hs hsp (y := y) hvel
    (fun t => by simp only [hy, hKp, hvp t]) hyc' (fun t => by simp only [hy', hKp, hvp t]) hbc'
    (fun t => by simp only [hb, hγp t, hvp t]) hpos hbW hm
  simp only [← hdec] at h
  convert h using 1
  ring

end FloerTheory.NegativeDefinite

end
