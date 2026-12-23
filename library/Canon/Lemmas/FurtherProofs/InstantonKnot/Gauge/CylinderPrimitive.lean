/-
Primitives of one-forms on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CylinderForm

/-!
# Primitives on a cylinder

Let `F` be a bundle over a manifold `N`, and let `a` be a one-form on the cylinder over `N` with
values in `F` whose exterior derivative vanishes in the direction of the line.  If `a` vanishes at
early times, then its integral from there on is a section with the covariant derivative `a`.  The
bundle need not be flat.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_gradient_cylinder_eq`: the primitive.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {n : ℕ} {T : MetricFrame I N n} {F : MetricBundle T ℍ[ℝ]}

/-- A smooth section over a cylinder is a derivative in the direction of the line. -/
theorem exists_hasDerivAt_line {g : ℝ × N → ℍ[ℝ]} (hg : F.cylinder.IsSmooth g) :
    ∃ G : ℝ × N → ℍ[ℝ], F.cylinder.IsSmooth G ∧
      ∀ p, HasDerivAt (fun t => G (t, p.2)) (g p) p.1 := by
  have hc (y : N) : Continuous fun t => g (t, y) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_cylinder (hg.isDiffAt (t, y))).continuousAt
  refine ⟨fun p => ∫ s in (0 : ℝ)..p.1, g (s, p.2), isSmooth_iff.2 fun p => ?_,
    fun p => ((hc p.2).integral_hasStrictDerivAt 0 p.1).hasDerivAt⟩
  set k := T.index p.2
  have hk : p.2 ∈ T.source k := T.mem_source_index p.2
  have := Manifold.locallyCompact_of_finiteDimensional I (M := N)
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) I
    (T.isOpen_source k).isClosed_compl isClosed_singleton
      (disjoint_singleton_right.2 fun h => h hk)
  have h2 : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun q : ℝ × N => χ q.2 • F.turn k q.2 (g q) := fun q => by
    by_cases hq : q.2 ∈ T.source k
    · exact (χ.contMDiff.comp contMDiff_snd).contMDiffAt.smul
        ((hg k).contMDiffAt ((T.cylinder.isOpen_source k).mem_nhds hq))
    · refine contMDiffAt_const (c := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (h0.filter_mono (nhds_le_nhdsSet hq))] with r hr
      rw [hr, zero_smul]
  refine (isSmoothAt_iff (F := F.cylinder) (k := k) hk).2
    ((PropertyP.contMDiff_integral_time h2 p).congr_of_eventuallyEq ?_)
  rw [nhdsSet_singleton] at h1
  filter_upwards [continuousAt_snd.eventually h1] with q hq
  simp only [hq, one_smul]
  exact ((F.turn k q.2).toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
    ((hc q.2).intervalIntegrable 0 q.1)).symm

/-- **Primitives on a cylinder.**  A one-form which is closed in the direction of the line and
vanishes over a connected open set `O` with all early times is the covariant derivative of a section
which vanishes over `O`. -/
theorem exists_gradient_cylinder_eq {a : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
    (ha : F.cylinder.forms.IsSmooth a) (hd : ∀ p (i : Fin n), F.cylinder.extDeriv a 0 i.succ p = 0)
    {O : Set (ℝ × N)} (hO : IsOpen O) (hOc : IsPreconnected O) (h0 : ∀ p ∈ O, a p = 0) {R : ℝ}
    (hR : ∀ t < R, ∀ y, (t, y) ∈ O) :
    ∃ s, F.cylinder.IsSmooth s ∧ F.cylinder.gradient s = a ∧ ∀ p ∈ O, s p = 0 := by
  obtain ⟨G, hG, hGa⟩ := exists_hasDerivAt_line (isSmooth_forms_cylinder_iff.1 ha).1
  let s (p : ℝ × N) : ℍ[ℝ] := G p - G (R - 1, p.2)
  have hs : F.cylinder.IsSmooth s := hG.sub (hG.slice (R - 1)).comp_snd
  have hsa (p : ℝ × N) : HasDerivAt (fun t => s (t, p.2)) (a p 0) p.1 :=
    (hGa p).sub_const (G (R - 1, p.2))
  have hs0 (p : ℝ × N) : F.cylinder.gradient s p 0 = a p 0 :=
    (cylinder_deriv_zero (hs.isDiffAt p)).trans (hsa p).deriv
  -- the components along the slices have the same derivative in time
  have h1 {b : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (hb : F.cylinder.forms.IsSmooth b)
      (hbd : ∀ p (i : Fin n), F.cylinder.extDeriv b 0 i.succ p = 0) (hb0 : ∀ p, b p 0 = a p 0)
      (p : ℝ × N) (i : Fin n) : HasDerivAt (fun t => b (t, p.2) i.succ)
        (F.cylinder.deriv i.succ (fun q => a q 0) p) p.1 := by
    have hbp := hb.isDiffAt p
    refine ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_cylinder (isDiffAt_forms_cylinder hbp).2)).congr_deriv ?_
    refine (deriv_forms_cylinder_right hbp 0 i).symm.trans ?_
    rw [← funext hb0, ← deriv_forms_cylinder_left hbp]
    exact sub_eq_zero.1 (hbd p i)
  have h2 : F.cylinder.gradient s = a := by
    refine funext fun p => PiLp.ext fun i => Fin.cases (hs0 p) (fun i => ?_) i
    have h3 (t : ℝ) : HasDerivAt (fun t => F.cylinder.gradient s (t, p.2) i.succ -
        a (t, p.2) i.succ) 0 t := ((h1 (isSmooth_gradient hs) (fun p i => by
      rw [extDeriv_gradient (hs.isSmoothAt p), curvatureMap_cylinder_zero, zero_apply]) hs0
        (t, p.2) i).sub (h1 ha hd (fun _ => rfl) (t, p.2) i)).congr_deriv (sub_self _)
    have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv)
      p.1 (R - 1)
    have h5 : F.cylinder.gradient s (R - 1, p.2) i.succ = 0 := by
      refine (cylinder_deriv_succ (hs.isDiffAt (R - 1, p.2)) i).trans ?_
      simp only [s, sub_self]
      exact deriv_eq_zero_of_notMem_tsupport i (by simp [tsupport])
    have h6 : a (R - 1, p.2) = 0 := h0 _ (hR _ (sub_one_lt R) _)
    rw [h5, h6, PiLp.zero_apply, sub_zero] at h4
    exact sub_eq_zero.1 h4
  refine ⟨s, hs, h2, fun p hp => norm_eq_zero.1 ?_⟩
  rw [norm_eq_of_deriv_eq_zero hO hOc (fun p _ => hs.isDiffAt p) (fun p hp i => ?_) hp
    (hR (R - 1) (sub_one_lt R) p.2)]
  · simp [s]
  · rw [← gradient_apply, h2, h0 p hp, PiLp.zero_apply]

end FurtherProofs.InstantonKnot.MetricBundle
