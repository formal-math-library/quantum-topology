/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays
import Canon.Lemmas.FurtherTheorems.SLnInjective.StarMaps

/-!
# Pictures in space are locally webs

A set of oriented framed points in space which is near a point a framed curve is a web there.

## Main results

* `FurtherTheorems.SLnInjective.isInnerWebAt_of_curve`: the web near a point of a curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The oriented framed points at `p` with the direction `d` and the framing `u`. -/
def frameRay (p d u : Space) : Set (TangentPair (𝓡 3) Space) :=
  {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = ⟨p, a • d, b • u + c • d⟩}

theorem fst_of_mem_frameRay {p d u : Space} {x : TangentPair (𝓡 3) Space} (h : x ∈ frameRay p d u) :
    x.1 = p := by
  obtain ⟨a, b, c, -, -, rfl⟩ := h
  rfl

section Curve

variable {γ ν : ℝ → Space} {s : Set ℝ} {t : ℝ}

/-- The velocity of a curve in space. -/
theorem curveVelocity_eq_deriv (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hγ : DifferentiableAt ℝ γ t) : @Eq Space
      (curveVelocity (fun t => (⟨γ t, ν t⟩ : TangentBundle (𝓡 3) Space)) s t) (deriv γ t) := by
  rw [← hγ.derivWithin (hs t ht), curveVelocity, mfderivWithin_eq_fderivWithin]
  rfl

/-- The oriented framed points of a curve in space at one time. -/
theorem framedPointsAt_eq_frameRay (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hγ : DifferentiableAt ℝ γ t) :
    framedPointsAt (fun t => (⟨γ t, ν t⟩ : TangentBundle (𝓡 3) Space)) s t =
      frameRay (γ t) (deriv γ t) (ν t) := by
  have h := curveVelocity_eq_deriv (ν := ν) hs ht hγ
  ext x
  constructor <;> rintro ⟨a, b, c, ha, hb, rfl⟩
  · exact ⟨a, b, c, ha, hb, tangentPair_ext rfl (congrArg (a • ·) h)
      (congrArg (b • ν t + c • ·) h)⟩
  · exact ⟨a, b, c, ha, hb, tangentPair_ext rfl (congrArg (a • ·) h.symm)
      (congrArg (b • ν t + c • ·) h.symm)⟩

/-- A smooth curve in space with a framing that is independent of its velocity is regular. -/
theorem isRegularCurve_space (hs : UniqueDiffOn ℝ s) (hγ : ContDiff ℝ ∞ γ) (hν : ContinuousOn ν s)
    (hli : ∀ t ∈ s, LinearIndependent ℝ ![deriv γ t, ν t]) :
    IsRegularCurve (fun t => (⟨γ t, ν t⟩ : TangentBundle (𝓡 3) Space)) s := by
  refine ⟨hγ.contMDiff.contMDiffOn, ?_, fun t ht => ?_⟩
  · exact (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp_continuousOn
      (hγ.continuous.continuousOn.prodMk hν)
  · have h := curveVelocity_eq_deriv (ν := ν) hs ht (hγ.differentiable (by simp) t)
    have key : ∀ v v' u : Space, v = v' → LinearIndependent ℝ ![v', u] →
        LinearIndependent ℝ ![v, u] := by
      rintro _ v' u rfl h
      exact h
    exact key _ _ _ h (hli t ht)

end Curve

variable {A : Set (TangentPair (𝓡 3) Space)} {V : Set Space} {n : ℕ} {γ ν : ℝ → Space} {t₀ ρ : ℝ}

/-- **A picture is a web near a point if it is a framed curve there.** -/
theorem isInnerWebAt_of_curve (hρ : 0 < ρ) (hγ : ContDiff ℝ ∞ γ) (hν : Continuous ν)
    (hli : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), LinearIndependent ℝ ![deriv γ t, ν t])
    (hinj : InjOn γ (Icc (t₀ - ρ) (t₀ + ρ)))
    (hA : ∀ᶠ q in 𝓝 (γ t₀), ∀ x : TangentPair (𝓡 3) Space, x.1 = q →
      (x ∈ A ↔ ∃ t ∈ Icc (t₀ - ρ) (t₀ + ρ), x ∈ frameRay (γ t) (deriv γ t) (ν t)))
    (hV : γ t₀ ∉ V) : IsInnerWebAt A n V (γ t₀) := by
  have hs : UniqueDiffOn ℝ (Icc (t₀ - ρ) (t₀ + ρ)) := uniqueDiffOn_Icc (by linarith)
  refine isInnerWebAt_of_strand (F := fun t => (⟨γ t, ν t⟩ : TangentBundle (𝓡 3) Space)) hρ
    (isRegularCurve_space hs hγ hν.continuousOn hli) subset_rfl hinj ?_ hV
  refine hA.mono fun q hq x hx => (hq x hx).trans (exists_congr fun t =>
    and_congr_right fun ht => ?_)
  rw [framedPointsAt_eq_frameRay hs ht (hγ.differentiable (by simp) t)]

/-! ### Graphs -/

/-- The oriented framed points at the place `t` of the graph of the function `g`, run through in
the direction of the first coordinate if `b`. -/
def graphRay (g : ℝ → ℝ) (b : Bool) (t : ℝ) : Set (TangentPair (𝓡 3) Space) :=
  upRay !₂[t, g t, 0] (dirSign b • !₂[1, deriv g t, 0])

theorem fst_of_mem_graphRay {g : ℝ → ℝ} {b : Bool} {t : ℝ} {x : TangentPair (𝓡 3) Space}
    (h : x ∈ graphRay g b t) : x.1 = !₂[t, g t, 0] :=
  fst_of_mem_upRay h

/-- The graph of the function `g`, run through from the place `m` on. -/
def graphCurve (g : ℝ → ℝ) (b : Bool) (m t : ℝ) : Space :=
  !₂[m + dirSign b * t, g (m + dirSign b * t), 0]

theorem dirSign_mul_self (b : Bool) : dirSign b * dirSign b = 1 := by
  cases b <;> simp [dirSign]

variable {g : ℝ → ℝ} {b : Bool} {m t : ℝ}

theorem contDiff_graphCurve (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (graphCurve g b m) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => m + dirSign b * t := by fun_prop
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h, hg.comp h, contDiff_const]

theorem deriv_graphCurve (hg : ContDiff ℝ ∞ g) :
    deriv (graphCurve g b m) t = dirSign b • !₂[1, deriv g (m + dirSign b * t), 0] := by
  have h : HasDerivAt (fun t : ℝ => m + dirSign b * t) (dirSign b) t := by
    simpa using ((hasDerivAt_id t).const_mul (dirSign b)).const_add m
  have h1 := EuclideanSurface.hasDerivAt_vec3 h
    ((hg.differentiable (by simp) (m + dirSign b * t)).hasDerivAt.comp t h) (hasDerivAt_const t 0)
  refine h1.deriv.trans ?_
  ext i
  fin_cases i <;> simp [mul_comm]

/-- The oriented framed points of a graph, by its place and by the time. -/
theorem graphRay_eq (hg : ContDiff ℝ ∞ g) : graphRay g b (m + dirSign b * t) =
    frameRay (graphCurve g b m t) (deriv (graphCurve g b m) t) upVector := by
  rw [deriv_graphCurve hg]
  rfl

/-- The direction of a graph is not vertical. -/
theorem linearIndependent_graphCurve (hg : ContDiff ℝ ∞ g) :
    LinearIndependent ℝ ![deriv (graphCurve g b m) t, upVector] := by
  rw [deriv_graphCurve hg, LinearIndependent.pair_iff]
  intro x y h
  have h0 := congrArg (fun v : Space => v 0) h
  have h2 := congrArg (fun v : Space => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h2
  simp at h0 h2
  refine ⟨h0.resolve_right fun h => ?_, h2⟩
  have := dirSign_mul_self b
  rw [h] at this
  norm_num at this

theorem graphCurve_injective : Function.Injective (graphCurve g b m) := fun t t' h => by
  have h0 : m + dirSign b * t = m + dirSign b * t' := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (dirSign b * ·) (add_left_cancel h0)
  simpa only [← mul_assoc, dirSign_mul_self, one_mul] using h1

/-- **A picture is a web near a point if it is a graph there.** -/
theorem isInnerWebAt_of_graph (hg : ContDiff ℝ ∞ g)
    (hA : ∀ᶠ q in 𝓝 (!₂[t, g t, 0] : Space), ∀ x : TangentPair (𝓡 3) Space, x.1 = q →
      (x ∈ A ↔ x ∈ graphRay g b (q 0)))
    (hV : !₂[t, g t, 0] ∉ V) : IsInnerWebAt A n V !₂[t, g t, 0] := by
  have h0 : graphCurve g b t 0 = !₂[t, g t, 0] := by simp [graphCurve]
  rw [← h0] at hA hV ⊢
  refine isInnerWebAt_of_curve one_pos (contDiff_graphCurve hg) continuous_const
    (fun r _ => linearIndependent_graphCurve hg) graphCurve_injective.injOn ?_ hV
  have hc : Continuous fun q : Space => q 0 :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have h1 : ∀ᶠ q in 𝓝 (graphCurve g b t 0), |q 0 - t| < 1 :=
    ((hc.sub continuous_const).abs.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp [h0])
  filter_upwards [hA, h1] with q hq hq1 x hx
  rw [hq x hx]
  constructor
  · intro h
    refine ⟨dirSign b * (q 0 - t), ?_, ?_⟩
    · obtain ⟨h2, h3⟩ := abs_lt.1 hq1
      cases b <;> constructor <;> simp only [dirSign, cond_true, cond_false] <;> linarith
    · rwa [← graphRay_eq hg, ← mul_assoc, dirSign_mul_self, one_mul, add_sub_cancel]
  · rintro ⟨r, -, h⟩
    rw [← graphRay_eq hg] at h
    rwa [← hx, fst_of_mem_graphRay h]

/-- **A picture is a web near a vertex if it is a fan there.** -/
theorem isInnerWebAt_of_fan {g : Fin n → ℝ → ℝ} {a : ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (ha : ∀ j, g j t = a) (hinj : ∀ i j, ∀ r ∈ Ioc t (t + 1), g i r = g j r → i = j)
    (hder : ∀ i j, deriv (g i) t = deriv (g j) t → i = j)
    (hA : ∀ᶠ q in 𝓝 (!₂[t, a, 0] : Space), ∀ x : TangentPair (𝓡 3) Space, x.1 = q →
      (x ∈ A ↔ t ≤ q 0 ∧ ∃ j, x ∈ graphRay (g j) b (q 0)))
    (hV : !₂[t, a, 0] ∈ V) : IsInnerWebAt A n V !₂[t, a, 0] := by
  set m : ℝ := if b then t else t + 1 with hm
  have hpos : m + dirSign b * endTime (!b) = t := by
    cases b <;> simp [hm, dirSign, endTime]
  have hrange : ∀ r ∈ Icc (0 : ℝ) 1, m + dirSign b * r ∈ Icc t (t + 1) := by
    rintro r ⟨h1, h2⟩
    cases b <;> simp only [hm, dirSign, cond_true, cond_false, if_true, Bool.false_eq_true,
      if_false] <;> constructor <;> linarith
  have hsurj : ∀ u ∈ Icc t (t + 1), ∃ r ∈ Icc (0 : ℝ) 1, m + dirSign b * r = u := by
    rintro u ⟨h1, h2⟩
    refine ⟨dirSign b * (u - m), ?_, by rw [← mul_assoc, dirSign_mul_self]; ring⟩
    cases b <;> simp only [hm, dirSign, cond_true, cond_false, if_true, Bool.false_eq_true,
      if_false] <;> constructor <;> linarith
  have hstart : ∀ k, graphCurve (g k) b m (endTime (!b)) = !₂[t, a, 0] := fun k => by
    rw [graphCurve, hpos, ha]
  have hs := uniqueDiffOn_Icc_zero_one
  have hfr : ∀ k, ∀ r ∈ Icc (0 : ℝ) 1, framedPointsAt
      (fun r => (⟨graphCurve (g k) b m r, upVector⟩ : TangentBundle (𝓡 3) Space)) (Icc 0 1) r =
        graphRay (g k) b (m + dirSign b * r) := fun k r hr => by
    rw [framedPointsAt_eq_frameRay hs hr ((contDiff_graphCurve (hg k)).differentiable (by simp) r),
      graphRay_eq (hg k)]
  let s : Star A !₂[t, a, 0] :=
    { num := n
      side := fun _ => !b
      arm := fun k r => ⟨graphCurve (g k) b m r, upVector⟩
      regular := fun k => isRegularCurve_space hs (contDiff_graphCurve (hg k)) continuousOn_const
        fun _ _ => linearIndependent_graphCurve (hg k)
      proj_end := hstart
      arm_end := fun k k' => congrArg (fun p : Space => (⟨p, upVector⟩ : TangentBundle (𝓡 3) Space))
        ((hstart k).trans (hstart k').symm)
      embedded := fun k k' r hr r' hr' he => by
        have he' : graphCurve (g k) b m r = graphCurve (g k') b m r' := he
        have h0 : m + dirSign b * r = m + dirSign b * r' := congrArg (fun v : Space => v 0) he'
        have h1 : g k (m + dirSign b * r) = g k' (m + dirSign b * r') :=
          congrArg (fun v : Space => v 1) he'
        have h2 : r = r' := by
          have h1 := congrArg (dirSign b * ·) (add_left_cancel h0)
          simpa only [← mul_assoc, dirSign_mul_self, one_mul] using h1
        subst h2
        rcases (hrange r hr).1.eq_or_lt with h3 | h3
        · have h4 : r = endTime (!b) := graphCurve_injective (g := g k) (b := b) (m := m) (by
            rw [hstart, graphCurve, ← h3, ha])
          exact Or.inr ⟨h4, h4⟩
        · exact Or.inl ⟨hinj k k' _ ⟨h3, (hrange r hr).2⟩ h1, rfl⟩
      near := by
        have hc : Continuous fun q : Space => q 0 :=
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
        have h1 : ∀ᶠ q in 𝓝 (!₂[t, a, 0] : Space), q 0 < t + 1 :=
          (hc.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp)
        filter_upwards [hA, h1] with q hq hq1 x hx
        rw [hq x hx, mem_iUnion, ← exists_and_left]
        refine exists_congr fun k => ?_
        constructor
        · rintro ⟨h2, h3⟩
          obtain ⟨r, hr, h4⟩ := hsurj (q 0) ⟨h2, hq1.le⟩
          exact ⟨r, hr, (hfr k r hr).symm.subset (h4 ▸ h3)⟩
        · rintro ⟨r, hr, h3⟩
          replace h3 := (hfr k r hr).subset h3
          have h4 : q 0 = m + dirSign b * r := by
            rw [← hx, fst_of_mem_graphRay h3]
            rfl
          rw [h4]
          exact ⟨(hrange r hr).1, h3⟩ }
  refine ⟨s, Or.inr ⟨hV, rfl, fun _ _ => rfl, fun k k' hk c r hc he => hk ?_⟩⟩
  have hv : ∀ k, s.velocity k = dirSign b • !₂[1, deriv (g k) t, 0] := fun k => by
    refine (curveVelocity_eq_deriv hs (endTime_mem_Icc _)
      ((contDiff_graphCurve (hg k)).differentiable (by simp) _)).trans ?_
    rw [deriv_graphCurve (hg k), hpos]
  have hf : ∀ k, s.framing k = upVector := fun k => rfl
  rw [hv, hv, hf] at he
  have h0 := congrArg (fun v : Space => v 0) he
  have h1 := congrArg (fun v : Space => v 1) he
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.single_apply, mul_one,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, if_false, mul_zero,
    add_zero] at h0 h1
  have hc1 := congrArg (· * dirSign b) h0
  simp only [mul_assoc, dirSign_mul_self, mul_one] at hc1
  rw [← hc1, one_mul] at h1
  have h2 := congrArg (dirSign b * ·) h1
  simp only [← mul_assoc, dirSign_mul_self, one_mul] at h2
  exact hder k k' h2

end FurtherTheorems.SLnInjective
