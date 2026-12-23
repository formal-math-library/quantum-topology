/-
Smooth one-forms on the double covers of a cobordism as one-forms over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PullBack
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.LinearSystem
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMetric
import Canon.Lemmas.FurtherProofs.SingularCobordism.CoverMetric
import Canon.Lemmas.FurtherProofs.SingularCobordism.Derivatives
import Canon.Lemmas.FurtherProofs.SingularCobordism.Extension

/-!
# Smooth one-forms over a cobordism

The one-forms among which the solutions over a cobordism of links are found are smooth on the double
covers which are branched along local equations of the surface, also where the sheet is.  These are
the smooth one-forms over the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsStructureOf.exists_orderSize_le`: the covariant derivatives of such a
  form are bounded.
* `FurtherProofs.Orbifold.IsStructureOf.exists_isConnection_of_isCoverAt`: the form over an
  orbifold which is given in any way.
* `FurtherProofs.Orbifold.IsStructureOf.exists_isConnection`: the form over the orbifold.
-/

open scoped ContDiff Quaternion Topology NNReal
open SingularInstanton Manifold
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath readPath_apply_eq_formValue)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold

attribute [local instance] fact_finrank_four

variable {S : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {W : ℝ → Set ℍ[ℝ]} {A₀ u : PairPath}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

section

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {p : N → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Off the surface a branched double cover is an immersion. -/
private theorem eq_zero_of_mfderiv_eq_zero {y : N} (h : D.IsCoverAt I p y) (h0 : p y ∉ D.zeros)
    {v : TangentSpace I y} (hv : mfderiv I (𝓘(ℝ, ℝ).prod (𝓡 3)) p y v = 0) : v = 0 := by
  obtain ⟨k, w, hk, hw⟩ := h
  have h1 : w y ≠ 0 := fun h1 => h0 ((D.isEquationSystem.eq_zero_iff hk).1
    (by rw [← hw.eventually_sq.self_of_nhds, h1, zero_pow two_ne_zero]))
  exact hw.eq_zero v hv ((mul_eq_zero.1 (hw.two_mul_eq
    ((D.eventually_contMDiffAt hk).self_of_nhds.mdifferentiableAt (by simp)) (d := 0) rfl
      ((congrArg (mfderiv _ 𝓘(ℝ, ℂ) (D.equation k) (p y)) hv).trans (map_zero _)))).resolve_left
        (by simpa))

variable [IsManifold I ∞ N] [FiniteDimensional ℝ E] [T2Space N]
  {T : InstantonKnot.MetricFrame I N 4} {F : InstantonKnot.QuaternionBundle T}

/-- Near each point the manifold over the orbifold maps to the double covers of `ℝ × S³` on which
the metric is smooth. -/
theorem IsStructureOf.exists_coverMap (hD : IsStructureOf D S G) (hp : ∀ y, D.IsCoverAt I p y)
    (h : InstantonKnot.IsCobordismReading W G A₀ R F (cylinderPoint ∘ p))
    (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S) {U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}
    (hζ : IsSurfaceFunctionOn S U ζ) (hG : IsSmoothOnCover G U ζ) {y₀ : N}
    (hU : cylinderPoint (p y₀) ∈ U) :
    ∃ (P : N → ℝ × ℍ[ℝ] × ℂ) (O : Set N), ContMDiff I 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) ∞ P ∧ IsOpen O ∧ y₀ ∈ O ∧
      ∀ y ∈ O, toQuaternion (p y).2 ∈ W (p y).1 →
        ∃ w : ℂ, P y = ((p y).1, toQuaternion (p y).2, w) ∧
          P y ∈ doubleCover U ζ ∧ ∀ μ, Manifold.frameDeriv T.frame μ P y =
            liftVector (toQuaternion (p y).2) (R (p y).1 (toQuaternion (p y).2) μ)
              (surfaceDeriv ζ ((p y).1, toQuaternion (p y).2)
                (R (p y).1 (toQuaternion (p y).2) μ) / (2 * w)) := by
  obtain ⟨Q, hQ, hQ1, hQ2, hQ3⟩ := hG
  obtain ⟨w, hw⟩ : ∃ w, IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p (onCylinder ζ) w y₀ := by
    have hG : IsCoverMetric G U ζ Q := ⟨hQ, hQ1, fun {t x w} c hx hw => hQ2 t x w hx hw c,
      fun {t x w c z} hx => hQ3 t x w hx c z⟩
    obtain ⟨k, w, hk, hw⟩ := hp y₀
    obtain ⟨U', ζ', Q', h1, h2, h3, h4⟩ := hD.exists_isCoverMetric hk
    have h5 : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p (onCylinder ζ') w y₀ := { hw with
      eventually_sq := (hw.eventually_sq.and (hw.eventually_contMDiffAt_proj.self_of_nhds
        |>.continuousAt.eventually h4)).mono fun v hv => hv.1.trans hv.2 }
    exact h5.exists_of_isConformalAt (h3.isConformalAt hG h2 hζ h1 hU)
  have hP0 : ∀ᶠ y in 𝓝 y₀, ContMDiffAt I 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) ∞ (rootPoint p w) y := by
    filter_upwards [hw.eventually_contMDiffAt_proj, hw.eventually_contMDiffAt] with y h1 h2
      using contMDiffAt_rootPoint h1 h2
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) y₀).mem_iff.1 hP0
  have hPw : (fun y => χ y • rootPoint p w y) =ᶠ[𝓝 y₀] rootPoint p w := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 (hPw.eventuallyEq_nhds.and
    (hw.eventually_contMDiffAt_proj.eventually_nhds.and
      (hw.eventually_contMDiffAt.eventually_nhds.and (hw.eventually_sq.eventually_nhds.and
        (hw.eventually_contMDiffAt_proj.self_of_nhds.continuousAt.eventually
          (eventually_cylinderPoint_mem hζ.1 hU))))))
  refine ⟨fun y => χ y • rootPoint p w y, O, contMDiff_of_tsupport fun y hy =>
    χ.contMDiff.contMDiffAt.smul (hχ (tsupport_smul_subset_left _ _ hy)), hOo, hyO,
      fun y hy hyW => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := hO y hy
  have h5 : cylinderPoint (p y) ∉ S := hW _ _ hyW
  have h6 : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p (onCylinder ζ) w y := ⟨h1, h2, h3, fun v hv _ =>
    eq_zero_of_mfderiv_eq_zero (hp y) (mt (hD.mem_zeros_iff _).1 h5) hv⟩
  refine ⟨w y, h0.self_of_nhds, ?_, fun μ => ?_⟩
  · rw [h0.self_of_nhds]
    exact ⟨norm_toQuaternion_coe _, h4, h3.self_of_nhds⟩
  · rw [Manifold.frameDeriv, h0.mfderiv_eq]
    exact frameDeriv_rootPoint h hyW hζ h4 h6 (fun h7 => h5
      ((hζ.2.2.1 _ _ (norm_toQuaternion_coe _) h4).1 (h3.self_of_nhds.symm.trans (by simp [h7])))) μ

/-- Near each point the derivatives of a smooth form are bounded. -/
theorem IsStructureOf.exists_orderSize_le (hD : IsStructureOf D S G) (hp : ∀ y, D.IsCoverAt I p y)
    (h : InstantonKnot.IsCobordismReading W G A₀ R F (cylinderPoint ∘ p))
    (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S) (hu : IsOrbifoldForm S W G A₀ u) (m : ℕ) (y₀ : N) :
    ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 y₀, toQuaternion (p y).2 ∈ W (p y).1 →
      F.forms.orderSize m (readPath R (cylinderPoint ∘ p) u) y ≤ C := by
  obtain ⟨U, ζ, l, n, Λ, Ω, hU, hζ, hG, hΛ, hΩ, H⟩ :=
    hu (p y₀).1 (toQuaternion (p y₀).2) (norm_toQuaternion_coe _)
  obtain ⟨P, O, hP, hOo, hyO, hO⟩ := hD.exists_coverMap hp h hW hζ hG hU
  set V := O ∩ {y | toQuaternion (p y).2 ∈ W (p y).1}
  have hV : IsOpen V := by
    refine hOo.inter ?_
    convert h.isOpen.preimage h.contMDiff.continuous using 1
    ext y
    simp [cylinderPoint, norm_toQuaternion_coe]
  have hn {y} (hy : y ∈ V) (i : Fin l) : ‖n i (P y)‖ ≤ 1 ∧ F.IsDiffAt (n i ∘ P) y ∧
      ∀ μ, F.deriv μ (n i ∘ P) y =
        ∑ j, Ω i j (P y) (Manifold.frameDeriv T.frame μ P y) • n j (P y) := by
    obtain ⟨w, h1, h2, h3⟩ := hO y hy.1 hy.2
    rw [h1] at h2
    have h4 := H _ _ w h2 hy.2
    have h5 : DifferentiableAt ℝ (n i) (P y) := h1 ▸ (h4.1 i).2.2
    have h6 := hP.mdifferentiableAt (x := y) (by simp)
    obtain ⟨h7, h8⟩ := h.isDiffAt_and_deriv_eq hy.2 (h5.mdifferentiableAt.comp y h6)
    refine ⟨h1 ▸ (h4.1 i).1.le, h7, fun μ => (h8 μ).trans ?_⟩
    rw [readPath_apply_eq_formValue, Manifold.frameDeriv, mfderiv_comp y h5.mdifferentiableAt h6,
      mfderiv_eq_fderiv]
    change fderiv ℝ (n i) (P y) (Manifold.frameDeriv T.frame μ P y) + ⁅_, n i (P y)⁆ = _
    rw [h3, h1]
    exact (h4.2 _).2 i
  have := Manifold.locallyCompact_of_finiteDimensional I (M := N)
  obtain ⟨K, hK, hyK, -⟩ := exists_compact_subset hOo hyO
  obtain ⟨C, hC⟩ := InstantonKnot.MetricBundle.exists_orderSize_sum_le
    (F := F.toMetricBundle) (s := fun i => n i ∘ P) hV hK (fun i y hy => (hn hy i).1)
    (fun i y hy => (hn hy i).2.1)
    (fun i j => InstantonKnot.MetricBundle.isSmooth_pullForm hP (hΩ i j))
    (fun i μ y hy => (hn hy i).2.2 μ) F.isParallelPairing_smul.flip.forms.flip
    (fun i => InstantonKnot.MetricBundle.isSmooth_pullForm hP (hΛ i)) m
  refine ⟨C, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hyK, hOo.mem_nhds hyO] with y hyK hyO' hyW
  refine le_of_eq_of_le (InstantonKnot.MetricBundle.orderSize_congr_of_eventuallyEq m ?_)
    (hC y hyK ⟨hyO', hyW⟩)
  filter_upwards [hV.mem_nhds ⟨hyO', hyW⟩] with z hz
  obtain ⟨w, h1, h2, h3⟩ := hO z hz.1 hz.2
  rw [h1] at h2
  refine PiLp.ext fun μ => (readPath_apply_eq_formValue _ _ _ _ _).trans
    (((H _ _ w h2 hz.2).2 _).1.trans ?_)
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = Λ i (P z) (Manifold.frameDeriv T.frame μ P z) • n i (P z)
  rw [h3, h1]
  rfl

end

/-- **Smooth forms on the double covers** of `ℝ × S³` are smooth forms over an orbifold which is
`ℝ × S³` with the cone angle `π` along the surface. -/
theorem IsStructureOf.exists_isConnection_of_isCoverAt [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {T : MetricFrame I X 4} {F : QuaternionBundle T}
    {j : X → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hD : IsStructureOf D S G)
    (hj : ∀ y : Cover I X, D.IsCoverAt I (j ∘ proj) y)
    (h : IsCobordism W G A₀ R F (cylinderPoint ∘ j)) (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S)
    (hu : IsOrbifoldForm S W G A₀ u) (hs : ∀ μ, IsSmoothOver W (component u μ)) :
    ∃ a, F.IsConnection a ∧ ∀ x, toQuaternion (j x).2 ∈ W (j x).1 →
      a x = readPath R (cylinderPoint ∘ j) u x := by
  refine h.exists_isConnection hs (fun μ t x hx => ?_) fun m K hK => ?_
  · obtain ⟨q, hq⟩ := h.mem_range hx
    have h1 : ‖x‖ = 1 :=
      (congrArg (fun q => ‖q.2‖) hq).symm.trans (norm_toQuaternion_coe (j q).2)
    obtain ⟨U, ζ, l, n, Λ, Ω, hU, hζ, -, -, -, H⟩ := hu t x h1
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (ζ t x) two_pos
    obtain ⟨h2, h3⟩ := H t x w ⟨h1, hU, hw⟩ hx
    have h4 : component u μ t x = formValue u t x (Pi.single μ 1) := by
      refine Eq.trans ?_
        (Fin.sum_univ_succ fun ν => (Pi.single μ 1 : Fin 4 → ℝ) ν • component u ν t x)
      simp [Pi.single_apply]
    rw [h4, (h3 _).1]
    exact InstantonKnot.imaginary.sum_mem fun i _ => InstantonKnot.imaginary.smul_mem _ (h2 i).2.1
  · refine hK.induction_on (p := fun K => ∃ C : ℝ≥0, ∀ y ∈ K,
      toQuaternion (j (proj y)).2 ∈ W (j (proj y)).1 →
        F.onCover.forms.orderSize m (readPath R (cylinderPoint ∘ j ∘ proj) u) y ≤ C)
      ⟨0, fun y hy => hy.elim⟩ (fun s t hst ⟨C, hC⟩ => ⟨C, fun y hy => hC y (hst hy)⟩)
      (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun y hy hyW => hy.elim (fun hy => ?_) fun hy => ?_⟩)
      fun y _ => ?_
    · exact (hC y hy hyW).trans (by simp)
    · exact (hC' y hy hyW).trans (by simp)
    · obtain ⟨C, hC⟩ := hD.exists_orderSize_le hj h.isReading hW hu m y
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun z hz => hz⟩

/-- **Smooth forms on the double covers** of `ℝ × S³` are smooth forms over the orbifold. -/
theorem IsStructureOf.exists_isConnection
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
    (hD : IsStructureOf D S G)
    (h : IsCobordism W G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S)
    (hu : IsOrbifoldForm S W G A₀ u) (hs : ∀ μ, IsSmoothOver W (component u μ)) :
    ∃ a, F.IsConnection a ∧ ∀ q : ConeManifold D, toQuaternion q.2 ∈ W q.1 →
      a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) u q :=
  hD.exists_isConnection_of_isCoverAt (X := ConeManifold D) (j := id) isCoverAt h hW hu hs

end FurtherProofs.Orbifold
