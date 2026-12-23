/-
Reducible connections with the curvature of a line bundle.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.PureGauge

/-!
# Splittings

Let `L` be a line bundle and `A` a connection on the bundle `ℂ + L j` of quaternion algebras, with a
parallel section `σ` of norm one, so that the curvature of `A` is the multiple of `σ` which the
curvature of `L` is of the imaginary unit.  Then `A` and `σ` are locally the transforms of the
connection of `L` and of the imaginary unit by a section of norm one, which is unique up to complex
numbers; and over a simply connected covering space there is one such section.

## Main definition

* `FurtherProofs.InstantonKnot.LineBundle.IsSplitting`: these sections.

## Main results

* `FurtherProofs.InstantonKnot.LineBundle.exists_isSplitting`: existence near a point.
* `FurtherProofs.InstantonKnot.LineBundle.IsSplitting.exists_eventually_eq_mul`: uniqueness.
* `FurtherProofs.InstantonKnot.LineBundle.exists_continuation`: existence over coverings.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (IsPureGauge exists_isPureGauge mem_unitary_of_norm conjugation)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The norm of a complex number as a quaternion. -/
theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ[ℝ])‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- Imaginary quaternions of norm one are conjugate. -/
private theorem exists_mul_eq_mul_I {c : ℍ[ℝ]} (h1 : ‖c‖ = 1) (h0 : c.re = 0) :
    ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ c * p = p * (Complex.I : ℂ) := by
  have hc : c * c = -1 := by
    have h := Quaternion.self_mul_star c
    rw [Quaternion.star_eq_neg.2 h0, Quaternion.normSq_eq_norm_mul_self, h1] at h
    simpa [neg_eq_iff_eq_neg] using h
  have hI : ((Complex.I : ℂ) : ℍ[ℝ]) * (Complex.I : ℂ) = -1 := by
    ext <;> simp
  by_cases h : c + (Complex.I : ℂ) = 0
  · refine ⟨ofPair 0 1, by simp [norm_ofPair_zero], ?_⟩
    rw [eq_neg_of_add_eq_zero_left h]
    ext <;> simp
  · refine ⟨‖c + (Complex.I : ℂ)‖⁻¹ • (c + (Complex.I : ℂ)), norm_smul_inv_norm (𝕜 := ℝ) h, ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hc, hI, add_comm (-1 : ℍ[ℝ])]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Framed

variable {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {A : ι → M → ℍ[ℝ]} {b : ι → M → ℝ} {s : M → ℍ[ℝ]} {x : M}

/-- The curvature of a connection to which a multiple of a parallel section is added. -/
private theorem curvature_add_smul_eq_zero {i j : ι}
    (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x)
    (hb : ∀ i, MDifferentiableAt I 𝓘(ℝ) (b i) x) (hs : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) s x)
    (hd : ∀ i, frameDeriv e i s x + ⁅A i x, s x⁆ = 0)
    (hc : PropertyP.curvature he A i j x + (frameDeriv e i (b j) x - frameDeriv e j (b i) x -
      ∑ k, structureFunction he i j k x * b k x) • s x = 0) :
    PropertyP.curvature he (fun i y => A i y + b i y • s y) i j x = 0 := by
  have h1 (i j : ι) : frameDeriv e i (fun y => A j y + b j y • s y) x =
      frameDeriv e i (A j) x + (frameDeriv e i (b j) x • s x - b j x • ⁅A i x, s x⁆) := by
    refine (frameDeriv_fun_add e i (hA j) ((hb j).smul hs)).trans (congrArg _ ?_)
    refine (frameDeriv_fun_smul e i (hb j) hs).trans ?_
    rw [eq_neg_of_add_eq_zero_left (hd i), smul_neg, neg_add_eq_sub]
  simp only [PropertyP.curvature, PropertyP.extDeriv] at hc ⊢
  rw [h1, h1]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, smul_smul, sub_smul, Finset.sum_smul,
    Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at hc ⊢
  linear_combination (norm := module) hc

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- Near each point there are parallel sections which carry the imaginary unit to `s`. -/
private theorem exists_parallel (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hb : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (b i))
    (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs1 : ∀ x, ‖s x‖ = 1 ∧ (s x).re = 0)
    (hd : ∀ i x, frameDeriv e i s x + ⁅A i x, s x⁆ = 0)
    (hc : ∀ i j x, PropertyP.curvature he A i j x + (frameDeriv e i (b j) x -
      frameDeriv e j (b i) x - ∑ k, structureFunction he i j k x * b k x) • s x = 0) (x₀ : M) :
    ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ ∃ u : M → ℍ[ℝ], ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u V ∧
      (∀ x ∈ V, ‖u x‖ = 1 ∧ s x * u x = u x * (Complex.I : ℂ)) ∧
      ∀ i, ∀ x ∈ V, frameDeriv e i u x = -(A i x * u x) - b i x • (u x * (Complex.I : ℂ)) := by
  have hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => A i y + b i y • s y := fun i =>
    (hA i).add ((hb i).smul hs)
  have hB0 : ∀ i x, (A i x + b i x • s x).re = 0 := fun i x => by simp [hA0, (hs1 x).2]
  have hd' {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x := (hf x).mdifferentiableAt (by simp)
  obtain ⟨V, h, -, hV, hxV, -, hh⟩ := exists_isPureGauge (he := he) hB hB0 (x₀ := x₀) univ_mem
    fun x _ i j => curvature_add_smul_eq_zero (fun i => hd' (hA i) x)
      (fun i => (hb i x).mdifferentiableAt (by simp)) (hd' hs x) (hd · x) (hc i j x)
  have hss (x : M) : s x * s x = -1 := by
    have h := Quaternion.self_mul_star (s x)
    rw [Quaternion.star_eq_neg.2 (hs1 x).2, Quaternion.normSq_eq_norm_mul_self, (hs1 x).1] at h
    simpa [neg_eq_iff_eq_neg] using h
  -- the section `s` in the pure gauge is constant
  let h' : M → unitary ℍ[ℝ] := fun x => h x * ⟨s x, mem_unitary_of_norm (hs1 x).1⟩
  have hh' : IsPureGauge I e (fun i y => A i y + b i y • s y) V h' := by
    refine ⟨?_, fun i x hx => ?_⟩
    · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff.comp_contMDiffOn
        (hh.contMDiffOn.prodMk_space hs.contMDiffOn)
    · refine (frameDeriv_fun_mul e i (hh.mdifferentiableAt hV hx) (hd' hs x)).trans ?_
      rw [hh.frameDeriv_eq i x hx, eq_neg_of_add_eq_zero_left (hd i x)]
      simp only [h', Submonoid.coe_mul, Ring.lie_def]
      noncomm_ring
  have hev := hh.eventually_eq he hB0 hV hV hh' ⟨hxV, hxV⟩
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem hev (hV.mem_nhds hxV))
  set c : ℍ[ℝ] := ((h' x₀ * (h x₀)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) with hc'
  have hn (x : M) : ‖(h x : ℍ[ℝ])‖ = 1 := CStarRing.norm_coe_unitary _
  have hc0 : c = h x₀ * s x₀ * star (h x₀ : ℍ[ℝ]) := rfl
  obtain ⟨p, hp1, hp⟩ := exists_mul_eq_mul_I (c := c) (CStarRing.norm_coe_unitary _) (by
    rw [← Quaternion.star_eq_neg, hc0]
    simp [mul_assoc, Quaternion.star_eq_neg.2 (hs1 x₀).2])
  have hsu : ∀ x ∈ W, s x * (star (h x : ℍ[ℝ]) * p) = star (h x : ℍ[ℝ]) * p * (Complex.I : ℂ) :=
    fun x hx => by
      have h1 : (h x : ℍ[ℝ]) * s x * star (h x : ℍ[ℝ]) = c := congrArg Subtype.val (hW hx).1
      have h2 : star (h x : ℍ[ℝ]) * h x = 1 := Unitary.coe_star_mul_self (h x)
      rw [mul_assoc, ← hp, ← h1]
      simp only [← mul_assoc, h2, one_mul]
  refine ⟨W, hWo, hxW, fun y => star (h y : ℍ[ℝ]) * p, ?_, fun x hx => ⟨?_, hsu x hx⟩,
    fun i x hx => ?_⟩
  · exact (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p).contDiff.comp
      conjugation.contDiff).contMDiff.comp_contMDiffOn (hh.contMDiffOn.mono fun x hx => (hW hx).2)
  · rw [norm_mul, norm_star, hn, hp1, mul_one]
  · have h1 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => star (h y : ℍ[ℝ])) x :=
      conjugation.mdifferentiableAt.comp (I' := 𝓘(ℝ, ℍ[ℝ])) x (hh.mdifferentiableAt hV (hW hx).2)
    refine (frameDeriv_clm_apply e i ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p) h1).trans ?_
    rw [hh.frameDeriv_star hV hB0 i (hW hx).2, ← hsu x hx]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', add_mul, neg_mul,
      smul_mul_assoc, mul_assoc]
    abel

end Framed

namespace LineBundle

variable {n : ℕ} {T : MetricFrame I M n} (L : LineBundle T)

/-- The gauges of a line bundle fix the complex numbers. -/
theorem turn_coe (k : T.Index) (x : M) (z : ℂ) : L.toQuaternionBundle.turn k x z = (z : ℍ[ℝ]) := by
  show lineTurn _ _ = _
  ext <;> simp [lineTurn_apply]

/-- Complex functions are sections. -/
theorem isParallel_ofComplex : IsParallel (MetricBundle.trivial T ℂ)
    L.toQuaternionBundle.toMetricBundle Quaternion.ofComplex.toLinearMap where
  turn _ z := L.turn_coe _ _ z
  form _ i z := by
    ext <;> simp [toQuaternionBundle, partJ, timesJ]

theorem potential_toQuaternionBundle (k : T.Index) (i : Fin n) (x : M) :
    L.toQuaternionBundle.potential k i x = (L.rate k i x / 2) • ((Complex.I : ℂ) : ℍ[ℝ]) := by
  refine sub_eq_zero.1 (QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, Quaternion.re_smul]
    simp
  · have h : ⁅L.toQuaternionBundle.potential k i x, v⁆ =
      L.rate k i x • timesJ (Complex.I * partJ v) := (L.toQuaternionBundle.form_apply k i x v).symm
    have h1 (p q : ℍ[ℝ]) (r : ℝ) : ⁅p - r • q, v⁆ = ⁅p, v⁆ - r • ⁅q, v⁆ := by
      simp only [Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    have h2 : ⁅((Complex.I : ℂ) : ℍ[ℝ]), v⁆ = (2 : ℝ) • timesJ (Complex.I * partJ v) := by
      ext <;> simp [Ring.lie_def, timesJ, partJ] <;> ring
    rw [h1, h, h2, smul_smul, div_mul_cancel₀ _ two_ne_zero, sub_self]

/-- The potential of a line bundle, as a linear function of its reading in a gauge. -/
private def rateMap : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ :=
  (-(1 / 2 : ℝ)) • Complex.imCLM ∘L ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)

private theorem rateMap_apply (φ : ℂ →L[ℝ] ℂ) : rateMap φ = -(1 / 2) * (φ 1).im := rfl

private theorem gaugeForm_toMetricBundle (k : T.Index) (i : Fin n) (x : M) :
    L.toMetricBundle.gaugeForm k i x =
      (∑ j, T.turn k x i j * L.rate k j x) • ContinuousLinearMap.mul ℝ ℂ Complex.I := by
  ext p
  rw [MetricBundle.gaugeForm_apply]
  simp [toMetricBundle, Finset.sum_mul, mul_assoc]

variable [FiniteDimensional ℝ E]

/-- The exterior derivative of the potential is the curvature. -/
private theorem extDeriv_rateMap {k : T.Index} (x : T.piece k) (i j : Fin n) :
    frameDeriv (T.gaugeFrame k) i (fun y => rateMap (L.toMetricBundle.gaugeForm k j y)) x -
      frameDeriv (T.gaugeFrame k) j (fun y => rateMap (L.toMetricBundle.gaugeForm k i y)) x -
      ∑ m, structureFunction (T.isLocalFrameOn_gaugeFrame k) i j m x *
        rateMap (L.toMetricBundle.gaugeForm k m x) =
      rateMap (L.toMetricBundle.gaugeCurvature k i j x) := by
  have hd (i : Fin n) : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] ℂ) (L.toMetricBundle.gaugeForm k i) x :=
    (L.toMetricBundle.contMDiffAt_gaugeForm x.2 i).mdifferentiableAt (by simp)
  have h1 (i j : Fin n) : frameDeriv (T.gaugeFrame k) i
      (fun y => rateMap (L.toMetricBundle.gaugeForm k j y)) x =
        rateMap (frameDeriv (T.gauge k) i (L.toMetricBundle.gaugeForm k j) x) :=
    (MetricFrame.frameDeriv_gaugeFrame_eq (x := x)
      (f := fun y => rateMap (L.toMetricBundle.gaugeForm k j y))
      (rateMap.mdifferentiableAt.comp (x : M) (hd j)) i).trans
        (frameDeriv_clm_apply _ i rateMap (hd j))
  have h2 : ⁅L.toMetricBundle.gaugeForm k i x, L.toMetricBundle.gaugeForm k j x⁆ = 0 := by
    rw [gaugeForm_toMetricBundle, gaugeForm_toMetricBundle, Ring.lie_def]
    ext
    simp
    ring
  rw [h1, h1, MetricBundle.gaugeCurvature, h2, add_zero, map_sub, map_sub, map_sum]
  simp only [T.structureFunction_gaugeFrame, map_smul, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- On the set `V` the section `u` carries the connection `A` to that of the line bundle and the
section `σ` to the imaginary unit. -/
structure IsSplitting (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (σ : M → ℍ[ℝ]) (V : Set M)
    (u : M → ℍ[ℝ]) : Prop where
  isSmoothAt (x : M) : x ∈ V → L.toQuaternionBundle.IsSmoothAt u x
  norm_eq_one (x : M) : x ∈ V → ‖u x‖ = 1
  mul_eq (x : M) : x ∈ V → σ x * u x = u x * (Complex.I : ℂ)
  deriv_eq (i : Fin n) (x : M) : x ∈ V → L.toQuaternionBundle.deriv i u x = -(A x i * u x)

variable {L} [I.Boundaryless] {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {σ : M → ℍ[ℝ]}

/-- **Reducible connections with the curvature of a line bundle** are locally its connection. -/
theorem exists_isSplitting (hA : L.toQuaternionBundle.IsConnection A)
    (hσ : L.toQuaternionBundle.IsSmooth σ) (h1 : ∀ x, ‖σ x‖ = 1 ∧ (σ x).re = 0)
    (hd : ∀ i x, L.toQuaternionBundle.deriv i σ x + ⁅A x i, σ x⁆ = 0)
    (hc : ∀ k (x : T.piece k) i j, PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
      (L.toQuaternionBundle.localForm k A) i j x =
        ((L.toMetricBundle.gaugeCurvature k i j x 1).im / 2) • L.toQuaternionBundle.read k σ x)
    (x₀ : M) : ∃ V, IsOpen V ∧ x₀ ∈ V ∧ ∃ u, L.IsSplitting A σ V u := by
  set F := L.toQuaternionBundle with hF
  set k := T.index x₀ with hk
  have hx₀ : x₀ ∈ T.source k := T.mem_source_index x₀
  obtain ⟨V, hV, hxV, v, hv, hv1, hv2⟩ := exists_parallel (he := T.isLocalFrameOn_gaugeFrame k)
    (A := F.localForm k A) (b := fun i y => rateMap (L.toMetricBundle.gaugeForm k i y))
    (s := fun y => F.read k σ y)
    (fun i y => QuaternionBundle.isSmoothAt_forms_iff.1 (hA.1.isSmoothAt y) i)
    (fun i y => QuaternionBundle.re_localForm hA.2 i y)
    (fun i y => rateMap.contMDiff.contMDiffAt.comp y
      ((L.toMetricBundle.contMDiffAt_gaugeForm y.2 i).comp y (contMDiff_subtype_val y)))
    (fun y => (hσ.contMDiffAt y.2).comp y (contMDiff_subtype_val y))
    (fun y => ⟨((F.turn k y).norm_map _).trans (h1 y).1, (F.re_turn k y _).trans (h1 y).2⟩)
    (fun i y => by
      have h2 := QuaternionBundle.forms_read_covForm (F := F) A y.2 (hσ.isDiffAt (y : M)) i
      have h3 : F.covForm A σ y = 0 := PiLp.ext fun i => hd i y
      have h4 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.read k σ) (y : M) :=
        (MetricBundle.isDiffAt_iff y.2).1 (hσ.isDiffAt (y : M))
      rw [MetricFrame.frameDeriv_gaugeFrame_eq h4]
      exact h2.symm.trans (by rw [MetricBundle.read, h3, map_zero]; rfl))
    (fun i j y => by
      rw [hc, extDeriv_rateMap, rateMap_apply]
      module) ⟨x₀, hx₀⟩
  let u : M → ℍ[ℝ] := fun x => open Classical in
    if hx : x ∈ T.piece k then (F.turn k x).symm (v ⟨x, hx⟩) else 1
  have hu (x : T.piece k) : F.read k u x = v x := by
    simp only [MetricBundle.read, u]
    rw [dif_pos x.2, LinearIsometryEquiv.apply_symm_apply]
  have hs {x : T.piece k} (hx : x ∈ V) : F.IsSmoothAt u x :=
    (MetricBundle.isSmoothAt_iff x.2).2 (contMDiffAt_subtype_iff.1
      ((hv.contMDiffAt (hV.mem_nhds hx)).congr_of_eventuallyEq (.of_forall hu)))
  refine ⟨Subtype.val '' V, (T.isOpen_source k).isOpenEmbedding_subtypeVal.isOpenMap V hV,
    ⟨_, hxV, rfl⟩, u, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hs hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [← (F.turn k x).norm_map]
    exact (congrArg norm (hu x)).trans (hv1 x hx).1
  · rintro _ ⟨x, hx, rfl⟩
    apply (F.turn k x).injective
    rw [F.turn_mul, F.turn_mul, L.turn_coe]
    have h2 := (hv1 x hx).2
    rwa [← hu x] at h2
  · rintro i _ ⟨x, hx, rfl⟩
    let w : PiLp 2 fun _ : Fin n => ℍ[ℝ] := WithLp.toLp 2 fun i => A x i * u x
    suffices h : F.gradient u x + w = 0 from
      eq_neg_of_add_eq_zero_left (congrArg (fun v : PiLp 2 fun _ : Fin n => ℍ[ℝ] => v i) h)
    apply (F.forms.turn k x).injective
    rw [map_add, map_zero]
    refine PiLp.ext fun i => ?_
    have h2 : F.forms.turn k x (F.gradient u x) i = _ :=
      MetricBundle.forms_read_gradient x.2 (hs hx).isDiffAt i
    have h3 : frameDeriv (T.gauge k) i (F.read k u) x = frameDeriv (T.gaugeFrame k) i v x := by
      rw [← MetricFrame.frameDeriv_gaugeFrame_eq
        ((MetricBundle.isDiffAt_iff x.2).1 (hs hx).isDiffAt)]
      exact congrArg (frameDeriv (T.gaugeFrame k) i · x) (funext hu)
    have h4 : F.forms.turn k x w i = (∑ j, T.turn k x i j • F.turn k x (A x j)) * v x := by
      rw [MetricBundle.forms_turn_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, ← hu x]
      exact congrArg _ (F.turn_mul k x _ _)
    have h5 : ∑ j, T.turn k x i j • F.potential k j x =
        -(rateMap (L.toMetricBundle.gaugeForm k i x) • ((Complex.I : ℂ) : ℍ[ℝ])) := by
      rw [gaugeForm_toMetricBundle, rateMap_apply, ← neg_smul]
      simp only [hF, potential_toQuaternionBundle, smul_smul, ← Finset.sum_smul]
      congr 1
      simp [← mul_div_assoc, ← Finset.sum_div]
      ring
    have h6 : F.gaugeForm k i x (v x) = (∑ j, T.turn k x i j • F.potential k j x) * v x -
        v x * ∑ j, T.turn k x i j • F.potential k j x := by
      simp only [MetricBundle.gaugeForm_apply, F.form_apply, Ring.lie_def, smul_sub,
        Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    show F.forms.turn k x (F.gradient u x) i + F.forms.turn k x w i = 0
    rw [h2, h3, h4, hv2 i x hx, hu, h6, QuaternionBundle.localForm]
    simp only [smul_add, Finset.sum_add_distrib, h5, add_mul, mul_neg, mul_smul_comm]
    abel

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The quotient of two such sections is a complex number. -/
private theorem IsSplitting.exists_circle {V V' : Set M} {u u' : M → ℍ[ℝ]}
    (hu : L.IsSplitting A σ V u) (hu' : L.IsSplitting A σ V' u') {x : M} (hx : x ∈ V)
    (hx' : x ∈ V') : ∃ c : Circle, u' x = u x * ((c : ℂ) : ℍ[ℝ]) := by
  have hs : u x * star (u x) = 1 ∧ star (u x) * u x = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      hu.norm_eq_one x hx]
    simp
  set w : ℍ[ℝ] := star (u x) * u' x with hw
  have h1 : star (u x) * σ x = (Complex.I : ℂ) * star (u x) := by
    rw [← mul_one (star (u x) * σ x), ← hs.1, mul_assoc, ← mul_assoc (σ x), hu.mul_eq x hx,
      ← mul_assoc, ← mul_assoc, hs.2, one_mul]
  have h2 : w * (Complex.I : ℂ) = (Complex.I : ℂ) * w := by
    rw [hw, mul_assoc, ← hu'.mul_eq x hx', ← mul_assoc, h1, mul_assoc]
  have h3 : w.imJ = 0 := by
    have h := congrArg QuaternionAlgebra.imK h2
    simp at h
    linarith
  have h4 : w.imK = 0 := by
    have h := congrArg QuaternionAlgebra.imJ h2
    simp at h
    linarith
  have h5 : w = ((⟨w.re, w.imI⟩ : ℂ) : ℍ[ℝ]) := by
    ext <;> simp [h3, h4]
  have h6 : ‖(⟨w.re, w.imI⟩ : ℂ)‖ = 1 := by
    rw [← norm_coeComplex, ← h5, hw, norm_mul, norm_star, hu.norm_eq_one x hx,
      hu'.norm_eq_one x hx', one_mul]
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 h6⟩, ?_⟩
  show u' x = u x * ((⟨w.re, w.imI⟩ : ℂ) : ℍ[ℝ])
  rw [← h5, hw, ← mul_assoc, hs.1, one_mul]

/-- **Uniqueness**: two such sections differ by a locally constant complex number. -/
theorem IsSplitting.exists_eventually_eq_mul {V V' : Set M} {u u' : M → ℍ[ℝ]}
    (hA : ∀ x i, (A x i).re = 0) (hu : L.IsSplitting A σ V u) (hV : IsOpen V)
    (hu' : L.IsSplitting A σ V' u') (hV' : IsOpen V') {x : M} (hx : x ∈ V ∩ V') :
    ∃ c : Circle, ∀ᶠ y in 𝓝 x, u' y = u y * ((c : ℂ) : ℍ[ℝ]) := by
  set F := L.toQuaternionBundle with hF
  set k := T.index x with hk
  let w : M → ℍ[ℝ] := fun y => star (u y) * u' y
  have hw {y : M} (hy : y ∈ V ∩ V') (c : ℍ[ℝ]) (h : u' y = u y * c) : w y = c := by
    show star (u y) * u' y = c
    rw [h, ← mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      hu.norm_eq_one y hy.1]
    simp
  have hsm {y : M} (hy : y ∈ V ∩ V') : F.IsDiffAt w y :=
    QuaternionBundle.isDiffAt_mul (QuaternionBundle.isDiffAt_star (hu.isSmoothAt y hy.1).isDiffAt)
      (hu'.isSmoothAt y hy.2).isDiffAt
  have hd {y : M} (hy : y ∈ V ∩ V') : F.gradient w y = 0 := PiLp.ext fun i => by
    have h1 := QuaternionBundle.deriv_mul (i := i)
      (QuaternionBundle.isDiffAt_star (hu.isSmoothAt y hy.1).isDiffAt)
      (hu'.isSmoothAt y hy.2).isDiffAt
    rw [QuaternionBundle.deriv_star (hu.isSmoothAt y hy.1).isDiffAt, hu.deriv_eq i y hy.1,
      hu'.deriv_eq i y hy.2, star_neg, star_mul, Quaternion.star_eq_neg.2 (hA y i)] at h1
    refine h1.trans ?_
    simp [mul_assoc]
  have hr {y : M} (hy : y ∈ V ∩ V') : F.read k w y = w y := by
    obtain ⟨c, hc⟩ := hu.exists_circle hu' hy.1 hy.2
    rw [MetricBundle.read, hw hy _ hc]
    exact L.turn_coe k y c
  obtain ⟨N, K, C, hN, hxN, hNK, hKU, -, hC, h⟩ := exists_norm_sub_le_of_frameDeriv
    (T.isLocalFrameOn_gaugeFrame k) (U := Subtype.val ⁻¹' (V ∩ V'))
    ((hV.inter hV').preimage continuous_subtype_val) (x₀ := ⟨x, T.mem_source_index x⟩) hx
  have h1 := h (fun y => F.read k w y) 0 le_rfl (fun y hy => ?_) fun y hy i => ?_
  · obtain ⟨c, hc⟩ := hu.exists_circle hu' hx.1 hx.2
    refine ⟨c, ?_⟩
    filter_upwards [(T.isOpen_source k).isOpenEmbedding_subtypeVal.image_mem_nhds.2
      (hN.mem_nhds hxN)]
    rintro _ ⟨y, hy, rfl⟩
    have hy' : (y : M) ∈ V ∩ V' := hKU (hNK hy)
    have h2 := h1 y hy _ hxN
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero, hr hy', hr hx, hw hx _ hc] at h2
    obtain ⟨c', hc'⟩ := hu.exists_circle hu' hy'.1 hy'.2
    rw [hc', ← hw hy' _ hc', h2]
  · exact ((MetricBundle.isDiffAt_iff y.2).1 (hsm (hKU hy))).comp y
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · have h2 := MetricBundle.forms_read_gradient y.2 (hsm (hKU hy)) i
    have h3 : F.gaugeForm k i y (F.read k w y) = 0 := by
      obtain ⟨c, hc⟩ := hu.exists_circle hu' (hKU hy).1 (hKU hy).2
      rw [hr (hKU hy), hw (hKU hy) _ hc, MetricBundle.gaugeForm_apply]
      exact Finset.sum_eq_zero fun j _ =>
        (congrArg _ ((L.isParallel_ofComplex.form y.2 j c).trans (map_zero _))).trans (smul_zero _)
    rw [h3, add_zero, MetricBundle.read, hd (hKU hy), map_zero] at h2
    rw [MetricFrame.frameDeriv_gaugeFrame_eq ((MetricBundle.isDiffAt_iff y.2).1 (hsm (hKU hy))),
      ← h2]
    exact norm_zero.le

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The circle acts on the quaternions by products from the right. -/
private abbrev circleAction : MulAction Circle ℍ[ℝ] where
  smul c q := q * ((c : ℂ) : ℍ[ℝ])
  one_smul q := by
    show q * (((1 : Circle) : ℂ) : ℍ[ℝ]) = q
    simp
  mul_smul c d q := by
    show q * (((c * d : Circle) : ℂ) : ℍ[ℝ]) = q * ((d : ℂ) : ℍ[ℝ]) * ((c : ℂ) : ℍ[ℝ])
    rw [mul_assoc, ← Quaternion.coeComplex_mul, ← Circle.coe_mul, mul_comm c d]

/-- **Continuation**: over a simply connected space the local sections are the parts of one
section, and the covering transformations multiply it by complex numbers. -/
theorem exists_continuation {B : Type*} [TopologicalSpace B] [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] {p : B → M} (hp : Continuous p) (hA : ∀ x i, (A x i).re = 0)
    (h : ∀ x, ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ u, L.IsSplitting A σ V u) :
    ∃ w : B → ℍ[ℝ], (∀ b, ∃ V u, IsOpen V ∧ p b ∈ V ∧ L.IsSplitting A σ V u ∧
      ∃ c : Circle, ∀ᶠ b' in 𝓝 b, w b' = u (p b') * ((c : ℂ) : ℍ[ℝ])) ∧
      ∀ t : B → B, Continuous t → (∀ b, p (t b) = p b) →
        ∃ c : Circle, ∀ b, w (t b) = w b * ((c : ℂ) : ℍ[ℝ]) := by
  choose V hV hxV u hu using h
  let _ : MulAction Circle ℍ[ℝ] := circleAction
  have hU (x : M) : IsOpen (p ⁻¹' V x) := (hV x).preimage hp
  have hcov (b : B) : ∃ x, b ∈ p ⁻¹' V x := ⟨p b, hxV _⟩
  have hrigid (x : M) : ∀ b ∈ p ⁻¹' V x, ∀ c : Circle,
      (∀ᶠ b' in 𝓝 b, c • u x (p b') = u x (p b')) → c = 1 := fun b hb c hc => by
    have h1 : u x (p b) * ((c : ℂ) : ℍ[ℝ]) = u x (p b) := hc.self_of_nhds
    have h2 : ((c : ℂ) : ℍ[ℝ]) = 1 :=
      (mul_eq_left₀ (norm_ne_zero_iff.1 (by simp [(hu x).norm_eq_one _ hb]))).1 h1
    exact Circle.ext (Complex.ext (congrArg QuaternionAlgebra.re h2)
      (congrArg QuaternionAlgebra.imI h2))
  have hcompat (x x' : M) : ∀ b ∈ p ⁻¹' V x ∩ p ⁻¹' V x', ∃ c : Circle,
      ∀ᶠ b' in 𝓝 b, u x' (p b') = c • u x (p b') := fun b hb => by
    obtain ⟨c, hc⟩ := (hu x).exists_eventually_eq_mul hA (hV x) (hu x') (hV x') hb
    exact ⟨c, hp.continuousAt.eventually hc⟩
  obtain ⟨w, hw⟩ := exists_forall_eventually_eq_smul hU hcov hcompat hrigid
  refine ⟨w, fun b => ?_, fun t ht hpt => ?_⟩
  · obtain ⟨c, hc⟩ := hw (p b) b (hxV _)
    exact ⟨V (p b), u (p b), hV _, hxV _, hu _, c, hc⟩
  · refine exists_forall_eq_smul_of_eventually_eq_smul hcov hrigid hw (dev' := w ∘ t)
      fun x b hb => ?_
    obtain ⟨c, hc⟩ := hw x (t b) (by
      show p (t b) ∈ V x
      rwa [hpt])
    refine ⟨c, ?_⟩
    filter_upwards [ht.continuousAt.eventually hc] with b' hb'
    rw [Function.comp_apply, hb', hpt]

end LineBundle

end FurtherProofs.InstantonKnot
