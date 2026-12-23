/-
Sections and connections from periodic functions and forms in the coordinates of a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeForm

/-!
# Sections and connections from the coordinates of a flat tube

A function of the coordinates of a flat tube which has the period of the tube is a section of a
bundle over the tube, and a form with this period is a connection there.  With a cut-off function
they extend to the manifold.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.exists_form_eq`: connections from periodic forms.
* `FurtherProofs.InstantonKnot.FlatTube.exists_read_eq`: sections from periodic functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth function on three-space which is one at the distances from `r'` to `R'` and vanishes
near the distances up to `r` and from `R`. -/
theorem exists_radialCutoff {r r' R' R : ℝ} (hr : r < r') (hR : R' < R) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ y, r' ≤ ‖y‖ → ‖y‖ ≤ R' → χ y = 1) ∧
        ∀ y, ‖y‖ ≤ (r + r') / 2 ∨ (R' + R) / 2 ≤ ‖y‖ → χ y = 0 := by
  have h0 : IsClosed {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ ≤ (r + r') / 2 ∨ (R' + R) / 2 ≤ ‖y‖} :=
    (isClosed_le continuous_norm continuous_const).union
      (isClosed_le continuous_const continuous_norm)
  have h1 : IsClosed {y : EuclideanSpace ℝ (Fin 3) | r' ≤ ‖y‖ ∧ ‖y‖ ≤ R'} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  obtain ⟨χ, h2, h3, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) h0 h1 (disjoint_left.2 fun y hy hy' => by
      rcases hy with hy | hy
      · linarith [hy'.1]
      · linarith [hy'.2])
  exact ⟨χ, χ.contMDiff.contDiff, fun y h h' => h3 ⟨h, h'⟩, fun y hy => h2 hy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {T : MetricFrame I M 4}
  {ℓ c σ ρ r R r' R' : ℝ}

namespace FlatTube

variable (U : FlatTube T ℓ c σ ρ)

/-- **Sections from periodic functions** on a part of the tube, with a cut-off. -/
theorem exists_read_map_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : MetricBundle T V) (hℓ : 0 < ℓ) (hσ : σ ≤ r) (hr : r < r')
    (hR' : R' < R) (hR : R ≤ ρ) {g : ℝ × EuclideanSpace ℝ (Fin 3) → V}
    (hg : ContDiffOn ℝ ∞ g (tubeDomain r R)) (hp : ∀ v ∈ tubeDomain r R, g (v.1 + ℓ, v.2) = g v) :
    ∃ w, F.IsSmooth w ∧ (∀ v ∈ tubeDomain r' R', F.read U.gauge w (U.map v) = g v) ∧
      ∀ x, w x = 0 ∨ ∃ v ∈ tubeDomain r R, U.map v = x ∧ ∃ t : ℝ, F.read U.gauge w x = t • g v := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_radialCutoff hr hR'
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {y | (r + r') / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ (R' + R) / 2}
  have hSr (y) (hy : y ∈ S) : r < ‖y‖ ∧ ‖y‖ < R := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hD {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain r R) : v ∈ tubeDomain σ ρ :=
    ⟨hσ.trans_lt hv.1, hv.2.trans_le hR⟩
  have hSc : IsCompact S := (isCompact_closedBall 0 ((R' + R) / 2)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun y hy => by simpa using hy.2
  set C : Set M := U.map '' {v | v.2 ∈ S}
  have hC : IsClosed C := by
    have h : C = U.map '' (Icc 0 ℓ ×ˢ S) := subset_antisymm ((U.image_slices hℓ
      fun y hy => hD (v := (0, y)) (hSr y hy)).subset.trans
        (image_mono (prod_mono_left Ico_subset_Icc_self))) (image_mono fun v hv => hv.2)
    rw [h]
    exact ((isCompact_Icc.prod hSc).image_of_continuousOn
      (U.contMDiffOn_map.continuousOn.mono fun v hv => hD (hSr _ hv.2))).isClosed
  let f : M → V := C.indicator fun x => χ (U.coord x).2 • g (U.coord x)
  have hf {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain r R) :
      f (U.map v) = χ v.2 • g v := by
    obtain ⟨-, -, h2, n, h1⟩ := U.coord_map (hD hv)
    by_cases hx : U.map v ∈ C
    · have h3 : Function.Periodic (fun s => g (s, v.2)) ℓ := fun s => hp (s, v.2) hv
      have h4 : U.coord (U.map v) = (v.1 + n * ℓ, v.2) := Prod.ext h1 h2
      refine (indicator_of_mem hx _).trans ?_
      rw [h4]
      exact congrArg (χ v.2 • ·) (h3.int_mul n v.1)
    · rw [hχ0, zero_smul]
      · exact indicator_of_notMem hx _
      · by_contra h
        push Not at h
        exact hx ⟨v, ⟨h.1.le, h.2.le⟩, rfl⟩
  have hCs : C ⊆ T.source U.gauge := by
    rintro _ ⟨v, hv, rfl⟩
    exact U.map_mem (hD (hSr _ hv))
  have hfr {x : M} : F.read U.gauge (F.ofGauge U.gauge C f) x = f x :=
    F.read_ofGauge fun hx => indicator_of_notMem hx _
  refine ⟨F.ofGauge U.gauge C f, F.isSmooth_ofGauge hC hCs (fun x hx =>
    ContMDiffAt.contMDiffWithinAt ?_) fun x _ hx => indicator_of_notMem hx _, fun v hv => ?_,
      fun x => ?_⟩
  · by_cases hxC : x ∈ C
    · obtain ⟨v, hv, rfl⟩ := hxC
      have hv' := (isOpen_tubeDomain r R).mem_nhds (hSr _ hv)
      exact U.contMDiffAt_of_comp_map hℓ (hD (hSr _ hv)) (((hχ.comp
        contDiff_snd).contDiffAt.smul (hg.contDiffAt hv')).congr_of_eventuallyEq
          (eventually_of_mem hv' fun w hw => hf hw))
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
      exact indicator_of_notMem hy _
  · rw [hfr, hf ⟨by linarith [hv.1], by linarith [hv.2]⟩, hχ1 _ hv.1.le hv.2.le, one_smul]
  · by_cases hxC : x ∈ C
    · obtain ⟨v, hv, rfl⟩ := hxC
      exact .inr ⟨v, hSr _ hv, rfl, _, hfr.trans (hf (hSr _ hv))⟩
    · exact .inl (indicator_of_notMem hxC _)

variable {F : QuaternionBundle T}

/-- **Sections from periodic functions.** -/
theorem exists_read_eq (hℓ : 0 < ℓ) (hσ : σ ≤ r) (hr : r < r') (hR' : R' < R) (hR : R ≤ ρ)
    {v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} (hv : ContDiffOn ℝ ∞ v (tubePoint ⁻¹' tubeDomain r R))
    (hp : ∀ x, tubePoint x ∈ tubeDomain r R → v (x + EuclideanSpace.single 0 ℓ) = v x) :
    ∃ w, F.IsSmooth w ∧ ∀ x, tubePoint x ∈ tubeDomain r' R' →
      F.read U.gauge w (U.map (tubePoint x)) = v x := by
  have h (y) (hy : y ∈ tubeDomain r R) : tubePoint (tubeEquiv.symm y) ∈ tubeDomain r R := by
    rwa [tubePoint_tubeEquiv_symm]
  obtain ⟨w, hw, hwv, -⟩ := U.exists_read_map_eq F.toMetricBundle hℓ hσ hr hR' hR
    (g := fun y => v (tubeEquiv.symm y)) (hv.comp tubeEquiv.symm.contDiff.contDiffOn h)
    fun y hy => by rw [tubeEquiv_symm_add, hp _ (h y hy)]
  exact ⟨w, hw, fun x hx => (hwv _ hx).trans (congrArg v (tubeEquiv.symm_apply_apply x))⟩

/-- **Connections from periodic forms.** -/
theorem exists_form_eq (U : FlatTube T ℓ c (-1) ρ) (hℓ : 0 < ℓ) (hrR : r < R) (hR : R ≤ ρ)
    {β : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    (hβ : IsConnectionOn β (tubePoint ⁻¹' tubeDomain (-1) R))
    (hp : ∀ x, tubePoint x ∈ tubeDomain (-1) R → β (x + EuclideanSpace.single 0 ℓ) = β x) :
    ∃ B, F.IsConnection B ∧ ∀ x, tubePoint x ∈ tubeDomain (-1) r → U.form F B x = β x := by
  have h (y) (hy : y ∈ tubeDomain (-1) R) : tubePoint (tubeEquiv.symm y) ∈ tubeDomain (-1) R := by
    rwa [tubePoint_tubeEquiv_symm]
  have hD {y : ℝ × EuclideanSpace ℝ (Fin 3)} (hy : y ∈ tubeDomain (-1) R) : y ∈ tubeDomain (-1) ρ :=
    ⟨hy.1, hy.2.trans_le hR⟩
  let P (i : Fin 4) (x : M) : ℍ[ℝ] := ∑ j, T.turn U.gauge x i j • F.potential U.gauge j x
  let g (v : ℝ × EuclideanSpace ℝ (Fin 3)) : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := WithLp.toLp 2 fun i =>
    c⁻¹ • β (tubeEquiv.symm v) (EuclideanSpace.single i 1) - P i (U.map v)
  have hg : ContDiffOn ℝ ∞ g (tubeDomain (-1) R) := by
    refine (PiLp.contDiff_toLp (n := ∞)).comp_contDiffOn (contDiffOn_pi.2 fun i => ?_)
    refine (((ContinuousLinearMap.apply ℝ ℍ[ℝ] (EuclideanSpace.single i 1)).contDiff.comp_contDiffOn
      (hβ.contDiffOn.comp tubeEquiv.symm.contDiff.contDiffOn h)).const_smul c⁻¹).sub ?_
    exact contMDiffOn_iff_contDiffOn.1 ((F.contMDiffOn_potential U.gauge i).comp
      (U.contMDiffOn_map.mono fun v => hD) fun v hv => U.map_mem (hD hv))
  obtain ⟨B, hB, hBg, hB0⟩ := U.exists_read_map_eq F.forms hℓ le_rfl
    (by norm_num : (-1 : ℝ) < -1 / 2) hrR hR hg fun v hv => by
      have h1 := U.map_add_period (hD hv) 1
      rw [Int.cast_one, one_mul] at h1
      simp only [g, tubeEquiv_symm_add, hp _ (h v hv), h1]
  refine ⟨B, ⟨hB, fun x => ?_⟩, fun x hx => clm_ext_single fun i => ?_⟩
  · rcases hB0 x with h1 | ⟨v, hv, rfl, t, h1⟩
    · simp [h1]
    · refine (QuaternionBundle.forall_re_localForm_iff (F := F)
        (x := ⟨_, U.map_mem (hD hv)⟩)).1 fun i => ?_
      have h2 : (β (tubeEquiv.symm v) (EuclideanSpace.single i 1)).re = 0 := hβ.re _ _ (h v hv)
      have h3 : (P i (U.map v)).re = 0 := by simp [P, Fin.sum_univ_four]
      have h4 : (t • g v i + P i (U.map v)).re = 0 := by simp [g, h2, h3]
      rw [QuaternionBundle.localForm_eq, h1]
      exact h4
  · have hx' : tubePoint x ∈ tubeDomain (-1) ρ := hD ⟨hx.1, hx.2.trans hrR⟩
    have h1 : g (tubePoint x) i + P i (U.map (tubePoint x)) =
        c⁻¹ • β x (EuclideanSpace.single i 1) := by
      simp only [g, sub_add_cancel, ← tubeEquiv_apply, tubeEquiv.symm_apply_apply]
    rw [U.form_single hx', QuaternionBundle.localForm_eq,
      hBg _ ⟨by linarith [norm_nonneg (tubePoint x).2], hx.2⟩]
    refine (congrArg (c • ·) h1).trans ?_
    exact smul_inv_smul₀ (U.scale_ne_zero hℓ hx') _

end FlatTube

end FurtherProofs.InstantonKnot
