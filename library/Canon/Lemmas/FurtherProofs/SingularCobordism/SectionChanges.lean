/-
Model connections over a cobordism that are changed by sections of the bundle near the surface.
-/
import Canon.Lemmas.InstantonFloer.ChangedModel
import Canon.Lemmas.Quaternion.FourRotation
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Limits
import Canon.Lemmas.FurtherProofs.SingularCobordism.Gauge

/-!
# Changes of a model connection by sections of the bundle

A model connection of singular bundle data over `ℝ × S³` gives a bundle over the orbifold of the
cobordism.  A section of norm one of this bundle changes the connection by a gauge transformation,
and a part of this change is a real one-form if the section is a combination of one and a parallel
section.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isTransformOn`: gauge transforms.
* `FurtherProofs.Orbifold.IsCobordism.isSumOn`: combinations of one and a parallel section.
-/

open scoped ContDiff Quaternion Topology
open SingularInstanton
open FurtherProofs.InstantonKnot (component readPath readPath_add surfaceDeriv_single_zero
  surfaceDeriv_single_succ)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Gauge transforms by a combination of one and a parallel section. -/
private theorem transform_eq {m a m' : ℍ[ℝ]} {α β α' β' : ℝ} (h0 : m.re = 0) (h1 : ‖m‖ = 1)
    (hm : m' + ⁅a, m⁆ = 0) (h : α ^ 2 + β ^ 2 = 1) (h' : α * α' + β * β' = 0) :
    (α • 1 - β • m)⁻¹ * a * (α • 1 - β • m) + (α • 1 - β • m)⁻¹ * (α' • 1 - (β' • m + β • m')) =
      a + (β * α' - α * β') • m := by
  have hi : m * m = -1 := Quaternion.mul_self_eq_neg_one h0 h1
  have h2 : (α • 1 - β • m) * (α • 1 + β • m) = 1 := by
    have h2 : (α • 1 - β • m) * (α • 1 + β • m) = (α ^ 2 + β ^ 2) • 1 := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hi]
      module
    rw [h2, h, one_smul]
  have h3 : α • 1 - β • m ≠ 0 := fun h3 => by simp [h3] at h2
  have e1 : α' = β * (β * α' - α * β') := by linear_combination (-α') * h + α * h'
  have e2 : β' = -(α * (β * α' - α * β')) := by linear_combination (-β') * h + β * h'
  set c := β * α' - α * β'
  rw [mul_assoc, ← mul_add, inv_mul_eq_iff_eq_mul₀ h3, eq_neg_of_add_eq_zero_left hm, Ring.lie_def,
    e1, e2]
  simp only [sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hi]
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {S P U : Set (ℝ × ℍ[ℝ])} {G R : Gram4}
  {A A' : PairPath} {r : X → ℝ × ℍ[ℝ]} {n : ℝ → ℍ[ℝ] → ℍ[ℝ]} {v : X → ℍ[ℝ]}

namespace IsCobordism

variable (h : IsCobordism (sliceComplement S P) G A R F r)
include h

/-- Sections which are smooth over the complement as functions there. -/
private theorem contDiffOn_of_isSmoothAt {g : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hg : ∀ x, r x ∈ U → (r x).2 ∈ sliceComplement S P (r x).1 →
      F.IsSmoothAt (fun y => g (r y).1 (r y).2) x) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => g q.1 (‖q.2‖⁻¹ • q.2))
      {q | (q.1, ‖q.2‖⁻¹ • q.2) ∈ U ∧ ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1} := fun q hq => by
  obtain ⟨x, hx⟩ := h.mem_range hq.2
  have hx' : (r x).2 ∈ sliceComplement S P (r x).1 := by
    rw [hx]
    exact hq.2
  have hy : ((r ∘ proj) (lift x : Cover I X)).2 ∈
      sliceComplement S P ((r ∘ proj) (lift x : Cover I X)).1 := by
    rwa [Function.comp_apply, proj_lift]
  exact (h.isReading.contDiffAt_of_isSmoothAt hy (hg x (hx ▸ hq.1) hx')
    (hx.symm.trans (congrArg r (proj_lift x).symm))).contDiffWithinAt

/-- **Gauge transforms** of a model connection by a section. -/
theorem isTransformOn (hv : ∀ x, r x ∈ U → (r x).2 ∈ sliceComplement S P (r x).1 →
      F.IsSmoothAt v x ∧ ‖v x‖ = 1 ∧ readPath R r (A' - A) x = F.gaugeTransform v 0 x) :
    IsTransformOn S P U A A' := by
  obtain ⟨g, rfl⟩ : ∃ g : ℝ → ℍ[ℝ] → ℍ[ℝ], v = fun x => g (r x).1 (r x).2 :=
    ⟨fun t q => Function.extend r v 1 (t, q),
      funext fun x => (h.injective.extend_apply v 1 x).symm⟩
  refine ⟨g, h.contDiffOn_of_isSmoothAt fun x hx hx' => (hv x hx hx').1, fun t q hq hqU => ?_⟩
  obtain ⟨x, hx⟩ := h.mem_range hq
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
  obtain ⟨h1, h2, h3⟩ := hv x hqU hq
  have h4 : readPath R r 0 x = 0 := by simpa using readPath_add R r 0 0 x
  exact ⟨h2, h.eq_of_gaugeTransform_eq hq h1 (norm_ne_zero_iff.1 (by simp [h2]))
    (by rw [sub_self, h4, Pi.zero_apply]) h3.symm⟩

/-- **Gauge transforms** of a model connection by a combination of one and a parallel section, times
a function. -/
theorem isSumOn (hU : IsOpen U) (hn : IsReducedOn S P U A n) {φ α β : ℝ × ℍ[ℝ] → ℝ}
    (hs : ∀ p ∈ U, ‖p.2‖ = 1 → ContDiffAt ℝ ∞ φ p ∧ ContDiffAt ℝ ∞ α p ∧ ContDiffAt ℝ ∞ β p)
    (hv : ∀ x, r x ∈ U → (r x).2 ∈ sliceComplement S P (r x).1 → F.IsSmoothAt v x ∧
      α (r x) ^ 2 + β (r x) ^ 2 = 1 ∧ v x = α (r x) + β (r x) • n (r x).1 (r x).2 ∧
        readPath R r (A' - A) x = φ (r x) • F.gaugeTransform (fun y => (v y)⁻¹) 0 x) :
    IsSumOn S P U n A A' := by
  have hrad {f : ℝ × ℍ[ℝ] → ℝ} (hf : ∀ p ∈ U, ‖p.2‖ = 1 → ContDiffAt ℝ ∞ f p) :
      ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f (q.1, ‖q.2‖⁻¹ • q.2)) (overCylinder U) :=
    fun q hq => (((hf _ hq.2 (norm_toCylinder hq.1)).comp q ((contDiffOn_toCylinder q
      hq.1).contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds hq.1)))).contDiffWithinAt
  have hα := hrad fun p hp hp' => (hs p hp hp').2.1
  have hβ := hrad fun p hp hp' => (hs p hp hp').2.2
  have hφ := hrad fun p hp hp' => (hs p hp hp').1
  refine ⟨fun μ t x => φ (t, x) * (β (t, x) * surfaceDeriv (fun t x => α (t, x)) (t, x)
    (Pi.single μ 1) - α (t, x) * surfaceDeriv (fun t x => β (t, x)) (t, x) (Pi.single μ 1)),
    fun μ => ?_, fun t q hq hqU => ?_⟩
  · exact hφ.mul ((hβ.mul (contDiffOn_surfaceDeriv hU hα contDiffOn_const)).sub
      (hα.mul (contDiffOn_surfaceDeriv hU hβ contDiffOn_const)))
  obtain ⟨x, hx⟩ := h.mem_range hq
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
  set p := r x with hp
  obtain ⟨h1, h2, h3, h4⟩ := hv x hqU hq
  obtain ⟨hn1, _, _, -, hn2⟩ := hn
  obtain ⟨hn0, hn3, -, hn4, hn5⟩ := hn2 _ _ hq hqU
  have hp1 : ‖p.2‖ = 1 := hq.1
  -- the inverse section near `x`
  let g (t : ℝ) (q : ℍ[ℝ]) : ℍ[ℝ] := α (t, q) • 1 - β (t, q) • n t q
  have hcoe (c : ℝ) : (c : ℍ[ℝ]) = c • 1 := by simp [← Quaternion.coe_mul_eq_smul]
  have hvg {y : X} (hyU : r y ∈ U) (hy : (r y).2 ∈ sliceComplement S P (r y).1) :
      v y * g (r y).1 (r y).2 = 1 := by
    obtain ⟨-, h5, h6, -⟩ := hv y hyU hy
    obtain ⟨h7, h8, -⟩ := hn2 _ _ hy hyU
    have h9 : v y * g (r y).1 (r y).2 = (α (r y) ^ 2 + β (r y) ^ 2) • 1 := by
      rw [h6, hcoe]
      simp only [g, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        Quaternion.mul_self_eq_neg_one h7 h8]
      module
    rw [h9, h5, one_smul]
  have hO : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1} := h.isReading.isOpen
  have hg : (fun y => (v y)⁻¹) =ᶠ[𝓝 x] fun y => g (r y).1 (r y).2 := by
    filter_upwards [(h.continuous.continuousAt.eventually (hU.mem_nhds hqU)),
      h.continuous.continuousAt.eventually (hO.mem_nhds (by simpa [← hp, hp1] using hq))] with
      y hy hy'
    exact inv_eq_of_mul_eq_one_right (hvg hy (by simpa [h.norm_eq_one] using hy'))
  have hv0 : v x ≠ 0 := left_ne_zero_of_mul_eq_one (hvg hqU hq)
  have hg1 : F.IsSmoothAt (fun y => g (r y).1 (r y).2) x :=
    (QuaternionBundle.isSmoothAt_inv h1 hv0).congr_of_eventuallyEq hg.symm
  have hr0 : readPath R r 0 x = 0 := by simpa using readPath_add R r 0 0 x
  set B := A + ofPath (sliceComplement S P) R r (F.gaugeTransform (fun y => (v y)⁻¹) 0)
  have h5 := h.eq_of_gaugeTransform_eq hq hg1 (right_ne_zero_of_mul_eq_one (hvg hqU hq)) (a := 0)
    (A := A) (A' := B) (by rw [sub_self, hr0, Pi.zero_apply]) (by
      rw [← h.eq_readPath_ofPath _ x hq, QuaternionBundle.gaugeTransform_congr hg])
  have hB (ν : Fin 4) : component B ν p.1 p.2 = (g p.1 p.2)⁻¹ * component A ν p.1 p.2 * g p.1 p.2 +
      (g p.1 p.2)⁻¹ * surfaceDeriv g p (Pi.single ν 1) := by
    refine ν.cases (h5.1.trans ?_) fun k => (h5.2 k).trans ?_
    · rw [surfaceDeriv_single_zero]
      rfl
    · rw [surfaceDeriv_single_succ]
      rfl
  have hn' (ν : Fin 4) : surfaceDeriv n p (Pi.single ν 1) +
      ⁅component A ν p.1 p.2, n p.1 p.2⁆ = 0 := by
    refine ν.cases ?_ fun k => ?_
    · rw [surfaceDeriv_single_zero]
      exact hn4
    · rw [surfaceDeriv_single_succ]
      exact hn5 k
  -- the derivatives of the coefficients
  have hpU : p ∈ overCylinder U := ⟨norm_ne_zero_iff.1 (by simp [hp1]), by
    rwa [toCylinder_of_norm_eq_one hp1]⟩
  have hdiff {f : ℝ × ℍ[ℝ] → ℝ} (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f (q.1, ‖q.2‖⁻¹ • q.2))
      (overCylinder U)) : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => f (q.1, ‖q.2‖⁻¹ • q.2)) p :=
    (hf.contDiffAt ((isOpen_overCylinder hU).mem_nhds hpU)).differentiableAt (by simp)
  have hpO : ∀ᶠ q in 𝓝 p, (q.1, ‖q.2‖⁻¹ • q.2) ∈ U ∧ ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1 := by
    filter_upwards [(isOpen_overCylinder hU).mem_nhds hpU, hO.mem_nhds
      (show ‖p.2‖⁻¹ • p.2 ∈ sliceComplement S P p.1 by simpa [hp1] using hq)] with q h6 h7
      using ⟨h6.2, h7⟩
  have hnd : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => n q.1 (‖q.2‖⁻¹ • q.2)) p :=
    (hn1.contDiffAt hpO).differentiableAt (by simp)
  have hd (c : Fin 4 → ℝ) : surfaceDeriv g p c = surfaceDeriv (fun t x => α (t, x)) p c • 1 -
      (surfaceDeriv (fun t x => β (t, x)) p c • n p.1 p.2 + β p • surfaceDeriv n p c) := by
    have h6 := ((hdiff hα).hasFDerivAt.smul_const (1 : ℍ[ℝ])).sub
      ((hdiff hβ).hasFDerivAt.smul hnd.hasFDerivAt)
    rw [surfaceDeriv_eq_fderiv hp1 h6.differentiableAt, surfaceDeriv_eq_fderiv hp1 (hdiff hα),
      surfaceDeriv_eq_fderiv hp1 (hdiff hβ), surfaceDeriv_eq_fderiv hp1 hnd]
    refine (congrArg (fun L : ℝ × ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L (ofComponents p c)) h6.fderiv).trans ?_
    simp [hp1, add_comm]
  have hαβ (c : Fin 4 → ℝ) : α p * surfaceDeriv (fun t x => α (t, x)) p c +
      β p * surfaceDeriv (fun t x => β (t, x)) p c = 0 := by
    have h6 := ((hdiff hα).hasFDerivAt.mul (hdiff hα).hasFDerivAt).add
      ((hdiff hβ).hasFDerivAt.mul (hdiff hβ).hasFDerivAt)
    have h7 := h6.unique ((hasFDerivAt_const 1 p).congr_of_eventuallyEq ?_)
    · have h8 := congrArg (fun L : ℝ × ℍ[ℝ] →L[ℝ] ℝ => L (ofComponents p c)) h7
      rw [surfaceDeriv_eq_fderiv hp1 (hdiff hα), surfaceDeriv_eq_fderiv hp1 (hdiff hβ)]
      simp [hp1] at h8
      linarith
    · filter_upwards [hpO] with q hq'
      obtain ⟨y, hy⟩ := h.mem_range hq'.2
      have h8 := (hv y (hy ▸ hq'.1) (by rw [hy]; exact hq'.2)).2.1
      rwa [hy, sq, sq] at h8
  have key (ν : Fin 4) : component A' ν p.1 p.2 = component A ν p.1 p.2 + (φ p *
      (β p * surfaceDeriv (fun t x => α (t, x)) p (Pi.single ν 1) -
        α p * surfaceDeriv (fun t x => β (t, x)) p (Pi.single ν 1))) • n p.1 p.2 := by
    have h6 : component (A' - A) ν p.1 p.2 = component (φ p • (B - A)) ν p.1 p.2 := by
      refine h.component_eq hq (h4.trans (PiLp.ext fun μ => ?_)) ν
      rw [PiLp.smul_apply, h.eq_readPath_ofPath (F.gaugeTransform (fun y => (v y)⁻¹) 0) x hq]
      simp only [readPath, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => (smul_comm _ _ _).trans (congrArg _ ?_)
      exact μ.cases rfl fun _ => rfl
    have h7 : component A' ν p.1 p.2 - component A ν p.1 p.2 =
        φ p • (component B ν p.1 p.2 - component A ν p.1 p.2) :=
      ν.cases (fun h => h) (fun _ h => h) h6
    rw [sub_eq_iff_eq_add'.1 h7, hB, hd, transform_eq hn0 hn3 (hn' ν) h2 (hαβ _),
      add_sub_cancel_left, smul_smul]
  exact ⟨key 0, fun k => key k.succ⟩

end IsCobordism

end FurtherProofs.Orbifold
