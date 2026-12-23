/-
The linearised equation of a disc over the planes has dense range in the planes.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Velocity
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Multipliers
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.PlaneFields
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Splitting

/-!
# The equation in the planes has dense range

The linearised equation along a disc between the lines and a shifted submanifold over the axes
covers the Cauchy-Riemann equation in the planes.  The velocity of translation of the disc is a
solution.  Where the disc moves in a plane, the part of this solution in the plane is a holomorphic
function that extends to a section.  Where it rests, an exponential function does.

## Main results

* `SymplecticKhovanov.IsResolved.exists_isFibred`: the dense range.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FarFloer.Signs FloerAnalysis
open SeidelSmith FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {L₀ : Set M} {L : (Fin N → Bool) → Set M}
  {V : Set (M × (Fin N → ℂ))} {x y : M × (Fin N → ℂ)}

/-- The velocity of the part of a strip in the planes. -/
theorem hasDerivAt_snd_map {Tα Tβ : Set (M × (Fin N → ℂ))} {φ : WhitneyClass Tα Tβ x y}
    {r : StripRep (d + N) (M × (Fin N → ℂ))} (hr : r.IsOver φ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (t : ℝ) : HasDerivAt (fun τ => (r.map (c, τ)).2)
      (planeProj r (c, t) (stripVelocity r (c, t))) t := by
  have hz := mem_extChartAt_source (I := 𝓘(ℝ, Fin (d + N) → ℂ)) (r.map (c, t))
  have h := (joinSplitting d N).snd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_chart_map hr hc hz)
  rw [← frameInChart_stripVelocity hr ⟨hc, mem_univ t⟩ hz] at h
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun τ => ?_)
  · refine (congrArg (fun A : (Fin (d + N) → ℂ) →L[ℝ] Fin (d + N) → ℂ => (joinSplitting d N).snd
      (A (r.frame (c, t) (stripVelocity r (c, t))))) (chartDeriv_planes hz)).trans ?_
    exact snd_blockMap (joinSplitting d N) _ 1 _
  · exact (congrArg Prod.snd ((joinEquiv d N).symm_apply_apply
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map (c, t)).1 (r.map (c, τ)).1, (r.map (c, τ)).2))).symm

/-- A holomorphic function that is tangent to an axis on one edge and to the line on the other. -/
theorem exists_isMultiplier {v : ℂ} (hv : v = 1 - Complex.I ∨ v = -1 + Complex.I) :
    ∃ φ, IsMultiplier φ ∧ (∀ t, ∃ a : ℝ, φ (0, t) = a * (v + (1 + Complex.I))) ∧
      ∀ t, (φ (1, t)).re + (φ (1, t)).im = 0 := by
  have h0 (t : ℝ) : -(Real.pi / 4 * Complex.I * (t * Complex.I)) = (Real.pi / 4 * t : ℝ) := by
    push_cast
    linear_combination -(Real.pi / 4 * t : ℂ) * Complex.I_sq
  have h0' (t : ℝ) : Real.pi / 4 * Complex.I * (t * Complex.I) = (-(Real.pi / 4 * t) : ℝ) := by
    push_cast
    linear_combination (Real.pi / 4 * t : ℂ) * Complex.I_sq
  obtain rfl | rfl := hv
  · refine ⟨_, isMultiplier_exp (-1) one_ne_zero, fun t => ⟨Real.exp (Real.pi / 4 * t) / 2, ?_⟩,
      fun t => ?_⟩
    · simp [h0]
      ring
    · simp [Complex.exp_re, Complex.exp_im]
  · refine ⟨_, isMultiplier_exp 1 Complex.I_ne_zero,
      fun t => ⟨Real.exp (-(Real.pi / 4 * t)) / 2, ?_⟩, fun t => ?_⟩
    · simp [h0']
      ring
    · simp [Complex.exp_re, Complex.exp_im]

/-- **The linearised equation has dense range in the planes.** -/
theorem IsResolved.exists_isFibred {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    (hV : IsResolved (d := d) L V) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {O : Set (M × (Fin N → ℂ))} {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
    (hA : IsSheared (fun _ => J) O A) {u : C(closedBall (0 : ℂ) 1, M × (Fin N → ℂ))}
    (hu : IsDiscBetween (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A x y u)
    {φ : WhitneyClass (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) x y}
    {r : StripRep (d + N) (M × (Fin N → ℂ))} (hr : r.IsOver φ)
    (hm : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) (hl : r.IsLinearization A) :
    ∃ (Q : ℝ × ℝ → (Fin (d + N) → ℂ) →L[ℝ] (Fin N → ℂ))
      (E : ℝ × ℝ → (Fin N → ℂ) →L[ℝ] (Fin (d + N) → ℂ)), IsFibred p (r.operator A) Q E ∧
        ∀ q ∈ strip, ∀ v, Q q v = 0 ↔ ((joinEquiv d N).symm (r.frame q v)).2 = 0 := by
  obtain ⟨hQ, hE⟩ := hasBoundedDeriv_planeProj hr
  refine ⟨planeProj r, planeIncl r, isFibred_of_isMultiplier hp' hQ hE
    (fun q hq v => planeProj_planeIncl hr hq v)
    (fun ξ hξ q hq => planeProj_operator hA hu.isHolomorphicDisk hr hm hl hξ hq) fun k => ?_,
      fun q _ v => Iff.rfl⟩
  have h0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ strip := fun t => ⟨⟨le_rfl, zero_le_one⟩, mem_univ t⟩
  have h1 : ∀ t : ℝ, ((1 : ℝ), t) ∈ strip := fun t => ⟨⟨zero_le_one, le_rfl⟩, mem_univ t⟩
  have hη := stripVelocity_mem_stripSections hr
  have hψ := field_apply_mem_stripTargets hQ hη.1
  set ψ : ℝ × ℝ → Fin N → ℂ := fun q => planeProj r q (stripVelocity r q) with hψd
  by_cases hk : ∃ q ∈ openStrip, ψ q k ≠ 0
  · -- the strip moves in the plane
    obtain ⟨P, hPs, hP⟩ := hV.exists_splitting k
    have hφ : IsMultiplier fun q => ψ q k := by
      refine isMultiplier_apply hψ (fun q hq => ?_) hk
      rw [← planeProj_operator hA hu.isHolomorphicDisk hr hm hl hη hq,
        (isTranslationVelocity_stripVelocity hr hA.isAlmostComplexPath hu.isHolomorphicDisk hm
          hl).2]
      exact map_zero _
    refine ⟨_, fun q => r.coframe q (joinEquiv d N (shiftedPart 1 P (r.map q) (r.frame q
      ((1 - q.1) • stripVelocity r q)), 0)) + planeIncl r q (Pi.single k (ψ q k)), hφ, ?_, ?_, ?_⟩
    · exact (contDiffOn_shiftedPart hr hPs 1 ((contDiffOn_const.sub contDiff_fst.contDiffOn).smul
        hη.1.2.1)).add (hE.1.clm_apply ((ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ)
          k).contDiff.comp_contDiffOn hφ.contDiffOn))
    · refine fun t => ⟨?_, ?_⟩
      · have hw := mem_image_of_mem (r.frame (0, t)) (hη.2 t).1
        rw [(hr.2.2.2.2.1 t).2] at hw
        have h2 := coframe_mem_realVectors (hr.2.1 _ (h0 t)).2 (hr.2.2.2.2.1 t).2
          (join_shiftedPart_mem_tangentVectors hP hw)
        refine (congrArg (· ∈ realVectors (d + N)) ?_).mp h2
        beta_reduce
        rw [sub_zero, one_smul]
        refine Eq.trans (congrArg (r.coframe (0, t)) ?_) (map_add (r.coframe (0, t)) _ _)
        exact (congrArg (joinEquiv d N) (Prod.ext (add_zero _).symm (zero_add _).symm)).trans
          (map_add (joinEquiv d N) (_, 0) (0, _))
      · have hw := mem_image_of_mem (r.frame (1, t)) (hη.2 t).2
        rw [(hr.2.2.2.2.1 t).1] at hw
        have h2 := coframe_mem_realVectors (hr.2.1 _ (h1 t)).2 (hr.2.2.2.2.1 t).1
          (single_mem_tangentVectors_antidiagonal
            (map_mem_of_image_realVectors (hr.2.2.2.2.1 t).1) k
            (re_add_im_of_mem_tangentVectors hw k))
        refine (congrArg (· ∈ realVectors (d + N)) ?_).mp h2
        beta_reduce
        rw [sub_self, zero_smul, map_zero, map_zero]
        refine (zero_add _).symm.trans (congrArg (· + _) ?_)
        exact ((congrArg (r.coframe (1, t)) (map_zero (joinEquiv d N))).trans (map_zero _)).symm
    · intro q hq
      rw [map_add, planeProj_planeIncl hr hq]
      refine (congrArg (· + _) ?_).trans (zero_add _)
      exact (congrArg (joinSplitting d N).snd (DFunLike.congr_fun (hr.2.1 q hq).1 _)).trans
        (congrArg Prod.snd ((joinEquiv d N).symm_apply_apply (_, 0)))
  · -- the strip rests in the plane
    push Not at hk
    have hv : y.2 k = 1 - Complex.I ∨ y.2 k = -1 + Complex.I := by
      obtain ⟨p, hp, h⟩ := hu.right_mem.2
      exact eq_of_mem_cross (hu.right_mem.1.2 k)
        ⟨p.2 k, hV.mem_cross p hp k, congrFun (congrArg Prod.snd h) k⟩
    obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_isMultiplier hv
    have hc : ∀ t, (r.map (0, t)).2 k = y.2 k := fun t => by
      have hd : ∀ τ, HasDerivAt (fun τ => (r.map (0, τ)).2 k) 0 τ := fun τ => by
        refine (hasDerivAt_pi.1 (hasDerivAt_snd_map hr ⟨le_rfl, zero_le_one⟩ τ) k).congr_deriv ?_
        exact EqOn.of_subset_closure (s := openStrip) (g := fun _ => (0 : ℂ)) (fun q hq => hk q hq)
          (contDiffOn_pi.1 hψ.2.1 k).continuousOn continuousOn_const TR.openStrip_subset_strip
          strip_subset_closure_interior (h0 τ)
      by_contra hne
      obtain ⟨R, hR⟩ := exists_mem_of_hasEnd hr hr.2.2.2.2.2.2
        (U := {ζ | ζ.2 k ≠ (r.map (0, t)).2 k})
        (((continuous_apply k).comp continuous_snd).continuousAt.eventually_ne (Ne.symm hne))
      refine hR (0, R) (h0 R) (by simp) ?_
      exact is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) R t
    refine ⟨φ, fun q => planeIncl r q (Pi.single k (φ q)), hφ, hE.1.clm_apply
      ((ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) k).contDiff.comp_contDiffOn
        hφ.contDiffOn), fun t => ⟨?_, ?_⟩, fun q hq => planeProj_planeIncl hr hq _⟩
    · obtain ⟨a, ha⟩ := hφ0 t
      have h2 := hV.single_mem_tangentVectors (map_mem_of_image_realVectors (hr.2.2.2.2.1 t).2)
        (k := k) (by rwa [hc]) a
      rw [hc, ← ha] at h2
      exact coframe_mem_realVectors (hr.2.1 _ (h0 t)).2 (hr.2.2.2.2.1 t).2 h2
    · exact coframe_mem_realVectors (hr.2.1 _ (h1 t)).2 (hr.2.2.2.2.1 t).1
        (single_mem_tangentVectors_antidiagonal (map_mem_of_image_realVectors (hr.2.2.2.2.1 t).1) k
          (hφ1 t))

end SymplecticKhovanov
