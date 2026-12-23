/-
Gauge transformations over a cobordism as gauge transformations over an orbifold.
-/
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.ThinComplement
import Canon.Lemmas.FurtherProofs.SingularCobordism.Derivatives
import Canon.Lemmas.FurtherProofs.SingularCobordism.Extension
import Canon.Lemmas.FurtherProofs.SingularCobordism.PathForm

/-!
# Gauge transformations over a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  Gauge
transformations over the complement of the surface and a sheet which carry one connection of the
orbifold to another are the gauge transformations over the orbifold.

## Main results

* `SingularInstanton.cobordismGaugeOrbit_eq_iff`: the orbits of connections are classes.
* `FurtherProofs.Orbifold.IsCobordism.deriv_eq`: covariant derivatives over the complement.
* `FurtherProofs.Orbifold.IsCobordism.eq_of_gaugeTransform_eq`: gauge transforms over the
  complement, at one point.
* `FurtherProofs.Orbifold.IsCobordism.mem_cobordismGaugeOrbit_iff`: gauge equivalence over the
  complement.
* `FurtherProofs.Orbifold.IsCobordism.isGaugeEquivalent_iff`: gauge equivalence.
* `FurtherProofs.Orbifold.IsCobordism.cobordismGaugeOrbit_eq_iff`: the orbits of connections are
  the classes over the orbifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Filter
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath surfaceDeriv_single_zero
  surfaceDeriv_single_succ surfaceDeriv_eq_sum)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace SingularInstanton

variable {W : ℝ → Set ℍ[ℝ]} {A A' : PairPath}

/-- **The orbits of connections** over a cobordism are classes. -/
theorem cobordismGaugeOrbit_eq_iff (hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    (h1 : ∀ t, ∀ x ∈ W t, ‖x‖ = 1) :
    cobordismGaugeOrbit W A = cobordismGaugeOrbit W A' ↔ A' ∈ cobordismGaugeOrbit W A := by
  have hU (t : ℝ) : IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ W t} :=
    hW.preimage (continuous_const.prodMk continuous_id)
  have hV (t : ℝ) : W t = {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ W t} ∩ Metric.sphere 0 1 :=
    Set.ext fun x => ⟨fun hx => ⟨by simpa [h1 t x hx] using hx, by simp [h1 t x hx]⟩, fun hx => by
      simpa [mem_sphere_zero_iff_norm.1 hx.2] using hx.1⟩
  have hg {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hg : IsSmoothOver W g) (h : ∀ t, ∀ x ∈ W t, ‖g t x‖ = 1)
      (t : ℝ) : g t ∈ gaugeGroup (W t) :=
    ⟨hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => hx, h t⟩
  have hd {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hg : IsSmoothOver W g) {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) :
      DifferentiableAt ℝ (fun s => g s x) t := by
    have h2 : ((t, x) : ℝ × ℍ[ℝ]) ∈ {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1} := by
      simpa [h1 t x hx] using hx
    have h3 := ((hg _ h2).contDiffAt (hW.mem_nhds h2)).differentiableAt (by simp)
    simpa [Function.comp_def, h1 t x hx] using
      h3.comp t (f := fun s => (s, x)) (differentiableAt_id.prodMk (differentiableAt_const x))
  have key {A A' : PairPath} (h : A' ∈ cobordismGaugeOrbit W A) :
      cobordismGaugeOrbit W A' ⊆ cobordismGaugeOrbit W A := by
    obtain ⟨g, hgs, hg1, h⟩ := h
    rintro B ⟨k, hks, hk1, hB⟩
    refine ⟨fun t x => g t x * k t x, hgs.mul hks, fun t x hx => by
      rw [norm_mul, hg1 t x hx, hk1 t x hx, mul_one], fun t x hx => ⟨?_, fun a => ?_⟩⟩
    · have h0 : g t x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1 t x hx])
      rw [(hB t x hx).1, (h t x hx).1, deriv_fun_mul (hd hgs hx) (hd hks hx)]
      simp only [mul_inv_rev, mul_add, add_mul, mul_assoc, inv_mul_cancel_left₀ h0, add_assoc]
    · rw [(hB t x hx).2 a, gaugeTransform_congr ((h t x hx).2 a),
        gaugeTransform_mul (hU t) (hV t) (hg hgs hg1 t) (hg hks hk1 t) _ a hx]
  refine ⟨fun h => h ▸ ⟨fun _ _ => 1, contDiffOn_const, fun _ _ _ => norm_one, fun t x hx =>
    ⟨by simp, fun a => (gaugeTransform_of_eq_one (hU t) (hV t) (fun _ _ => rfl) _ a hx).symm⟩⟩,
    fun h => (key ?_).antisymm (key h)⟩
  obtain ⟨g, hgs, hg1, h⟩ := h
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  have hs : IsSmoothOver W fun t x => star (g t x) :=
    (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn hgs
  refine ⟨fun t x => star (g t x), hs, fun t x hx => (norm_star _).trans (hg1 t x hx),
    fun t x hx => ⟨?_, fun a => ?_⟩⟩
  · have h0 : g t x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1 t x hx])
    have h2 : star (g t x) = (g t x)⁻¹ :=
      eq_inv_of_mul_eq_one_right (mul_star_of_norm_eq_one (hg1 t x hx))
    have h3 : deriv (fun s => g s x * star (g s x)) t = 0 := by
      refine (EventuallyEq.deriv_eq ?_).trans (deriv_const t (1 : ℍ[ℝ]))
      have h3 := hW.preimage (continuous_id.prodMk continuous_const : Continuous fun s => (s, x))
      filter_upwards [h3.mem_nhds (show _ ∈ W t by rwa [h1 t x hx, inv_one, one_smul])] with s hs
      exact mul_star_of_norm_eq_one (hg1 s x (by simpa [h1 t x hx] using hs))
    rw [deriv_fun_mul (hd hgs hx) (hd hs hx), h2] at h3
    simp only [h2, (h t x hx).1, inv_inv, mul_add, add_mul, mul_assoc, mul_inv_cancel_left₀ h0,
      mul_inv_cancel₀ h0, mul_one, add_assoc, h3, add_zero]
  · rw [gaugeTransform_congr ((h t x hx).2 a),
      gaugeTransform_star_gaugeTransform (hU t) (hV t) (hg hgs hg1 t) _ a hx]

end SingularInstanton

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The connection `A` in the gauge of `g`. -/
private def transform (g : ℝ → ℍ[ℝ] → ℍ[ℝ]) (A : PairPath) : PairPath := fun t =>
  (fun x => (g t x)⁻¹ * (A t).1 x * g t x + (g t x)⁻¹ * deriv (fun s => g s x) t,
    gaugeTransform (g t) (A t).2)

private theorem component_sub (u v : PairPath) (ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
    component (u - v) ν t x = component u ν t x - component v ν t x := by
  refine Fin.cases ?_ (fun k => ?_) ν <;> rfl

private theorem component_transform (g : ℝ → ℍ[ℝ] → ℍ[ℝ]) (A : PairPath) (ν : Fin 4) (t : ℝ)
    (x : ℍ[ℝ]) : component (transform g A) ν t x = (g t x)⁻¹ * component A ν t x * g t x +
      (g t x)⁻¹ * surfaceDeriv g (t, x) (Pi.single ν 1) := by
  refine Fin.cases ?_ (fun k => ?_) ν
  · rw [surfaceDeriv_single_zero]
    rfl
  · rw [surfaceDeriv_single_succ]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ A A' : PairPath} {F : QuaternionBundle T}
  {r : X → ℝ × ℍ[ℝ]} {a a' : X → FormSpace} {x : X} {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} {u : X → ℍ[ℝ]}

namespace IsCobordism

variable (h : IsCobordism W G A₀ R F r)
include h

omit [I.Boundaryless] in
/-- Functions over the complement are smooth over the orbifold. -/
private theorem isSmoothAt (hg : IsSmoothOver W g) (hx : (r x).2 ∈ W (r x).1) :
    F.IsSmoothAt (fun z => g (r z).1 (r z).2) x := by
  have hy : (r (proj (lift x : Cover I X))).2 ∈ W (r (proj (lift x : Cover I X))).1 := by
    rwa [proj_lift]
  obtain ⟨k, hk, h2⟩ := h.isReading.exists_gauge hy
  refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
    ((h.isReading.contMDiffAt_comp hg hy).congr_of_eventuallyEq ?_)
  filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz using (h2 z hz).2.2.1 _

/-- **Covariant derivatives over the complement.** -/
theorem deriv_eq (hx : (r x).2 ∈ W (r x).1)
    (hg : F.IsSmoothAt (fun z => g (r z).1 (r z).2) x) (μ : Fin 4) :
    F.deriv μ (fun z => g (r z).1 (r z).2) x = ∑ ν, R (r x).1 (r x).2 μ ν •
      (surfaceDeriv g (r x) (Pi.single ν 1) +
        ⁅component A₀ ν (r x).1 (r x).2, g (r x).1 (r x).2⁆) := by
  have hy : ((r ∘ proj) (lift x : Cover I X)).2 ∈ W ((r ∘ proj) (lift x : Cover I X)).1 := by
    rwa [Function.comp_apply, proj_lift]
  have h1 := h.isReading.contDiffAt_of_isSmoothAt hy hg (q := (r ∘ proj) (lift x : Cover I X))
    (by rw [h.isReading.norm_eq_one, inv_one, one_smul])
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
      (fun z : Cover I X => g ((r ∘ proj) z).1 ((r ∘ proj) z).2) (lift x) := by
    refine ((h1.comp_contMDiffAt h.isReading.contMDiff.contMDiffAt).mdifferentiableAt
      (by simp)).congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp only [Function.comp_apply (f := fun q : ℝ × ℍ[ℝ] => g q.1 (‖q.2‖⁻¹ • q.2)),
      h.isReading.norm_eq_one, inv_one, one_smul]
  refine ((h.isReading.isDiffAt_and_deriv_eq hy h2).2 μ).trans ?_
  rw [h.isReading.frameDeriv_comp_of_differentiableAt (h1.differentiableAt (by simp)) hy,
    surfaceDeriv_eq_sum]
  simp only [Function.comp_apply, proj_lift, readPath, smul_add, Finset.sum_add_distrib,
    Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub,
    Finset.sum_sub_distrib]

/-- Gauge transforms over the complement. -/
private theorem gaugeTransform_eq (hx : (r x).2 ∈ W (r x).1)
    (hg : F.IsSmoothAt (fun z => g (r z).1 (r z).2) x) (h0 : g (r x).1 (r x).2 ≠ 0)
    (hA : a x = readPath R r (A - A₀) x) :
    F.gaugeTransform (fun z => g (r z).1 (r z).2) a x = readPath R r (transform g A - A₀) x := by
  refine PiLp.ext fun μ => ?_
  rw [QuaternionBundle.gaugeTransform_apply, h.deriv_eq hx hg, hA]
  simp only [readPath, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun ν _ => congrArg (R (r x).1 (r x).2 μ ν • ·) ?_
  rw [component_sub, component_sub, component_transform, Ring.lie_def, mul_sub, sub_mul, mul_add,
    mul_sub, inv_mul_cancel_left₀ h0, mul_assoc _ (component A₀ ν (r x).1 (r x).2)]
  abel

/-- **Gauge transforms over the complement** in the frame `(∂/∂t, e₁, e₂, e₃)`. -/
theorem eq_of_gaugeTransform_eq (hx : (r x).2 ∈ W (r x).1)
    (hg : F.IsSmoothAt (fun z => g (r z).1 (r z).2) x) (h0 : g (r x).1 (r x).2 ≠ 0)
    (hA : a x = readPath R r (A - A₀) x)
    (e : F.gaugeTransform (fun z => g (r z).1 (r z).2) a x = readPath R r (A' - A₀) x) :
    (A' (r x).1).1 (r x).2 = (g (r x).1 (r x).2)⁻¹ * (A (r x).1).1 (r x).2 * g (r x).1 (r x).2 +
        (g (r x).1 (r x).2)⁻¹ * deriv (fun s => g s (r x).2) (r x).1 ∧
      ∀ k, (A' (r x).1).2 k (r x).2 = gaugeTransform (g (r x).1) (A (r x).1).2 k (r x).2 := by
  have h1 := h.component_eq hx (e.symm.trans (h.gaugeTransform_eq hx hg h0 hA))
  simp only [component_sub, sub_left_inj] at h1
  exact ⟨h1 0, fun k => h1 k.succ⟩

/-- **Sections which are smooth over the complement** are gauge transformations there. -/
theorem exists_isSmoothOver (hA : ∀ x, (r x).2 ∈ W (r x).1 → a x = readPath R r (A - A₀) x)
    (hu : ∀ x, (r x).2 ∈ W (r x).1 →
      (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ F.gaugeTransform u a x = readPath R r (A' - A₀) x) :
    ∃ g : ℝ → ℍ[ℝ] → ℍ[ℝ], IsSmoothOver W g ∧ (∀ x, g (r x).1 (r x).2 = u x) ∧
      (∀ t, ∀ q ∈ W t, ‖g t q‖ = 1) ∧ ∀ t, ∀ q ∈ W t,
        (A' t).1 q = (g t q)⁻¹ * (A t).1 q * g t q + (g t q)⁻¹ * deriv (fun s => g s q) t ∧
          ∀ k, (A' t).2 k q = gaugeTransform (g t) (A t).2 k q := by
  obtain ⟨g, rfl⟩ : ∃ g : ℝ → ℍ[ℝ] → ℍ[ℝ], u = fun x => g (r x).1 (r x).2 :=
    ⟨fun t q => Function.extend r u 1 (t, q),
      funext fun x => (h.injective.extend_apply u 1 x).symm⟩
  refine ⟨g, h.isReading.isSmoothOver_of_isSmoothAt (fun t q hq => ?_) fun y hy =>
    MetricBundle.isSmoothAt_proj.1 (hu _ hy).1.1, fun _ => rfl, fun t q hq => ?_, fun t q hq => ?_⟩
  all_goals obtain ⟨x, hx⟩ := h.mem_range hq
  · exact ⟨lift x, (congrArg r (proj_lift x)).trans hx⟩
  all_goals obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
  · exact (hu x hq).1.2
  · exact h.eq_of_gaugeTransform_eq hq (hu x hq).1.1
      (norm_ne_zero_iff.1 (by simp [(hu x hq).1.2])) (hA x hq) (hu x hq).2

/-- **Gauge equivalence** over the complement, by sections which are smooth there. -/
theorem mem_cobordismGaugeOrbit_iff
    (hA : ∀ x, (r x).2 ∈ W (r x).1 → a x = readPath R r (A - A₀) x) :
    A' ∈ cobordismGaugeOrbit W A ↔ ∃ u, ∀ x, (r x).2 ∈ W (r x).1 →
      (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ F.gaugeTransform u a x = readPath R r (A' - A₀) x := by
  constructor
  · rintro ⟨g, hg, h1, e⟩
    have e1 (ν : Fin 4) (t : ℝ) (q : ℍ[ℝ]) (hq : q ∈ W t) :
        component A' ν t q = component (transform g A) ν t q :=
      ν.cases (e t q hq).1 (e t q hq).2
    refine ⟨fun x => g (r x).1 (r x).2, fun x hx => ⟨⟨h.isSmoothAt hg hx, h1 _ _ hx⟩,
      (h.gaugeTransform_eq hx (h.isSmoothAt hg hx) (norm_ne_zero_iff.1 (by simp [h1 _ _ hx]))
        (hA x hx)).trans (PiLp.ext fun μ => ?_)⟩⟩
    simp only [readPath, component_sub, e1 _ _ _ hx]
  · rintro ⟨u, hu⟩
    obtain ⟨g, hg, -, h1, h2⟩ := h.exists_isSmoothOver hA hu
    exact ⟨g, hg, h1, h2⟩

/-- **Gauge equivalence** over the complement is gauge equivalence over the orbifold. -/
theorem isGaugeEquivalent_iff (ha : F.IsConnection a) (ha' : F.IsConnection a')
    (hA : ∀ x, (r x).2 ∈ W (r x).1 → a x = readPath R r (A - A₀) x)
    (hA' : ∀ x, (r x).2 ∈ W (r x).1 → a' x = readPath R r (A' - A₀) x) :
    F.IsGaugeEquivalent a a' ↔ A' ∈ cobordismGaugeOrbit W A := by
  rw [h.mem_cobordismGaugeOrbit_iff hA]
  constructor
  · rintro ⟨u, hu, e⟩
    exact ⟨u, fun x hx => ⟨⟨hu.1.isSmoothAt x, hu.2 x⟩, (congrFun e x).trans (hA' x hx)⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu, -, e⟩ := QuaternionBundle.exists_mem_gaugeGroup_of_isThin
      (D := {x | (r x).2 ∈ W (r x).1}) h.isThin_complement ha ha' (fun x hx => (hv x hx).1.1)
      (fun x hx => (hv x hx).1.2) fun i x hx => by
        have h0 : v x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hv x hx).1.2])
        rw [hA' x hx, ← (hv x hx).2, QuaternionBundle.gaugeTransform_apply]
        simp [mul_add, mul_assoc, h0]
    exact ⟨u, hu, e⟩

/-- **The orbits of connections** over the complement are the classes over the orbifold. -/
theorem cobordismGaugeOrbit_eq_iff (ha : F.IsConnection a) (ha' : F.IsConnection a')
    (hA : ∀ x, (r x).2 ∈ W (r x).1 → a x = readPath R r (A - A₀) x)
    (hA' : ∀ x, (r x).2 ∈ W (r x).1 → a' x = readPath R r (A' - A₀) x) :
    cobordismGaugeOrbit W A = cobordismGaugeOrbit W A' ↔ F.IsGaugeEquivalent a a' := by
  refine (SingularInstanton.cobordismGaugeOrbit_eq_iff h.isReading.isOpen fun t q hq => ?_).trans
    (h.isGaugeEquivalent_iff ha ha' hA hA').symm
  obtain ⟨x, hx⟩ := h.mem_range hq
  simpa [hx] using h.norm_eq_one x

end IsCobordism

end FurtherProofs.Orbifold
