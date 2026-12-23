/-
Connections which come from another bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DefectMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FixedSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SecondFactor

/-!
# Connections which come from another bundle

Isomorphisms of the fibres along a map carry parallel sections of a bundle `G` to sections which are
parallel for a connection `A`.  If `G` has twisted parallel sections, then `A` has them, too, it is
flat, and the isomorphisms determine it.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsPulledBack hA G j W`: the connection `A` comes
  from the bundle `G` along the map `j` and the isomorphisms `W`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isPulledBack`: isomorphisms of bundles give
  such connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsPulledBack.isTwistedAlong`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsPulledBack.curvature_eq_zero`: twisted sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsPulledBack.eq_liftForm`: uniqueness at an end.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Imaginary quaternions which commute with a square root of `-1` are its multiples. -/
private theorem exists_eq_smul {a p : ℍ[ℝ]} (ha : a.re = 0) (hp : p * p = -1) (h : ⁅a, p⁆ = 0) :
    ∃ r : ℝ, a = r • p := by
  have hp0 : p.re = 0 := by
    have h1 : Quaternion.normSq p = 1 := by
      have h2 := congrArg Quaternion.normSq hp
      rw [map_mul, Quaternion.normSq_neg, map_one] at h2
      nlinarith [Quaternion.normSq_nonneg (a := p)]
    rw [← Quaternion.sq_eq_neg_normSq, sq, hp, h1]
    rfl
  have h1 : a * p = (a * p).re := by
    rw [← Quaternion.star_eq_self, star_mul, Quaternion.star_eq_neg.2 hp0,
      Quaternion.star_eq_neg.2 ha, neg_mul_neg]
    exact (sub_eq_zero.1 h).symm
  refine ⟨-(a * p).re, ?_⟩
  rw [neg_smul, ← Quaternion.coe_mul_eq_smul, ← h1, mul_assoc, hp, mul_neg_one, neg_neg]

/-- An imaginary quaternion which commutes with two anticommuting square roots of `-1` is zero. -/
theorem eq_zero_of_lie_eq_zero {a p q : ℍ[ℝ]} (ha : a.re = 0) (hp : p * p = -1) (hq : q * q = -1)
    (hqp : q * p = -(p * q)) (h : ⁅a, p⁆ = 0) (h' : ⁅a, q⁆ = 0) : a = 0 := by
  obtain ⟨r, hr⟩ := exists_eq_smul ha hp h
  obtain ⟨s, hs⟩ := exists_eq_smul ha hq h'
  have h1 : a * a = -(a * a) := by
    nth_rw 1 4 [hs]
    rw [hr, smul_mul_smul_comm, smul_mul_smul_comm, hqp, smul_neg, mul_comm s]
  have h2 : (2 : ℝ) • (a * a) = 0 := by rwa [two_smul, ← eq_neg_iff_add_eq_zero]
  exact mul_self_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {m n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {hA : F.IsConnection A} {X : Type*} [TopologicalSpace X]
  {f : X → M} {τ τ' : X → X} {p q : X → ℍ[ℝ]}

/-- The curvature commutes with parallel sections. -/
private theorem lie_curvature_eq_zero [I.Boundaryless] {s : M → ℍ[ℝ]} {y : M}
    (hs : ∀ᶠ z in 𝓝 y, (F.recentre hA.1).IsParallelAt s z) (i j : Fin n) :
    ⁅F.curvature A i j y, s y⁆ = 0 := by
  have h0 : y ∉ tsupport ((F.recentre hA.1).gradient s) :=
    notMem_tsupport_iff_eventuallyEq.2 (hs.mono fun _ h => h.2)
  rw [← curvatureMap_recentre hA.1, ← MetricBundle.extDeriv_gradient hs.self_of_nhds.1,
    MetricBundle.extDeriv, MetricBundle.deriv_eq_zero_of_notMem_tsupport i h0,
    MetricBundle.deriv_eq_zero_of_notMem_tsupport j h0]
  exact sub_zero 0

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N m} {G : QuaternionBundle T'} {j : M → N}
  {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

variable (hA) in
/-- The connection `A` comes from the bundle `G` along the map `j`: the isomorphisms `W y` from the
fibre over `y` to that of `G` over `j y` carry parallel sections to parallel sections. -/
structure IsPulledBack (G : QuaternionBundle T') (j : M → N) (W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    Prop where
  map_mul (y : M) (p q : ℍ[ℝ]) : W y (p * q) = W y p * W y q
  isParallelAt {s : N → ℍ[ℝ]} {y : M} : G.IsParallelAt s (j y) →
    (F.recentre hA.1).IsParallelAt (fun z => (W z).symm (s (j z))) y

/-- **Isomorphisms of bundles** carry connections. -/
theorem exists_isPulledBack [FiniteDimensional ℝ E'] {T' : MetricFrame I' N n}
    {G : QuaternionBundle T'} {j : OpenPartialHomeomorph M N}
    (hU : F.IsCovered G.toMetricBundle j W) (hj : T.IsPositive T' j) (hs : j.source = univ)
    (hmul : ∀ y p q, W y (p * q) = W y p * W y q) :
    ∃ (A : _) (hA : F.IsConnection A), IsPulledBack hA G j W := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨B, b, h1⟩ := exists_isBundleMap hj hmul hU
  have hx (x : M) : x ∈ j.source := hs ▸ mem_univ x
  have hb : F.IsConnection b :=
    ⟨MetricBundle.isSmooth_iff.2 fun x => h1.isSmoothAt_shift (hx x), h1.re_eq_zero⟩
  refine ⟨b, hb, hmul, fun {s y} h => ⟨h1.isSmoothAt_comp (hx y) h.1, PiLp.ext fun i => ?_⟩⟩
  have h3 (i : Fin n) : G.deriv i s (j y) = 0 :=
    congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) h.2
  refine (deriv_recentre hb.1 i _ y).trans ?_
  rw [h1.deriv_comp i (hx y) h.1.isDiffAt]
  simp [h3]

/-- Connections which come from a bundle over the second factor of a product. -/
theorem IsPulledBack.snd {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {B : Type*}
    [TopologicalSpace B] [ChartedSpace H'' B] [IsManifold I'' ∞ B] {k : ℕ}
    {T₁ : MetricFrame I'' B k} {j : M → B × N} (h : IsPulledBack hA (G.ofSnd T₁) j W) :
    IsPulledBack hA G (fun y => (j y).2) W where
  map_mul := h.map_mul
  isParallelAt hs := h.isParallelAt (MetricBundle.IsParallelAt.ofSnd hs)

private theorem IsPulledBack.symm_mul (h : IsPulledBack hA G j W) (y : M) (v w : ℍ[ℝ]) :
    (W y).symm v * (W y).symm w = (W y).symm (v * w) := (W y).injective (by simp [h.map_mul])

private theorem IsPulledBack.symm_neg_one (h : IsPulledBack hA G j W) (y : M) :
    (W y).symm (-1) = -1 := by
  have h1 : (W y).symm 1 = 1 :=
    (mul_eq_left₀ (show (W y).symm 1 ≠ 0 by simp)).1 (by rw [h.symm_mul, mul_one])
  rw [map_neg, h1]

/-- **Twisted parallel sections** come from such sections. -/
theorem IsPulledBack.isTwistedAlong (h : IsPulledBack hA G j W) (hj : Continuous j)
    (hp : G.IsTwistedAlong (j ∘ f) τ τ' p q) (hτ : ∀ x, f (τ x) = f x)
    (hτ' : ∀ x, f (τ' x) = f x) : (F.recentre hA.1).IsTwistedAlong f τ τ'
      (fun x => (W (f x)).symm (p x)) fun x => (W (f x)).symm (q x) := by
  have h2 {u : X → ℍ[ℝ]} (hu : G.IsParallelAlong (j ∘ f) u) :
      (F.recentre hA.1).IsParallelAlong f fun x => (W (f x)).symm (u x) := fun x => by
    obtain ⟨s, hs, hus⟩ := hu x
    exact ⟨fun y => (W y).symm (s (j y)), (hj.continuousAt.eventually hs).mono
      fun y hy => h.isParallelAt hy, hus.mono fun y hy => congrArg (W (f y)).symm hy⟩
  exact ⟨h2 hp.isParallelAlong_left, h2 hp.isParallelAlong_right,
    fun x => by rw [h.symm_mul, hp.left_mul_left, h.symm_neg_one],
    fun x => by rw [h.symm_mul, hp.right_mul_right, h.symm_neg_one],
    fun x => by rw [h.symm_mul, h.symm_mul, hp.right_mul_left, map_neg],
    fun x => by rw [hτ, hp.left_apply], fun x => by rw [hτ, hp.right_apply, map_neg],
    fun x => by rw [hτ', hp.left_apply', map_neg], fun x => by rw [hτ', hp.right_apply']⟩

/-- Imaginary quaternions which commute with the values of twisted sections are zero. -/
private theorem IsPulledBack.eq_zero (h : IsPulledBack hA G j W) {f : X → N}
    (hp : G.IsTwistedAlong f τ τ' p q) {a : ℍ[ℝ]} (ha : a.re = 0) (x : X) (y : M)
    (h1 : ∀ {u : X → ℍ[ℝ]}, G.IsParallelAlong f u → ⁅a, (W y).symm (u x)⁆ = 0) : a = 0 :=
  eq_zero_of_lie_eq_zero ha (by rw [h.symm_mul, hp.left_mul_left, h.symm_neg_one])
    (by rw [h.symm_mul, hp.right_mul_right, h.symm_neg_one])
    (by rw [h.symm_mul, h.symm_mul, hp.right_mul_left, map_neg])
    (h1 hp.isParallelAlong_left) (h1 hp.isParallelAlong_right)

/-- **Flat connections** come from bundles with twisted parallel sections. -/
theorem IsPulledBack.curvature_eq_zero [I.Boundaryless] (h : IsPulledBack hA G j W)
    (hj : Continuous j) {f : X → N} (hf : Function.Surjective f) (hp : G.IsTwistedAlong f τ τ' p q)
    (i k : Fin n) (y : M) : F.curvature A i k y = 0 := by
  obtain ⟨x, hx⟩ := hf (j y)
  refine h.eq_zero hp (re_curvature hA.2 (hA.1.isDiffAt _) _ _) x y fun hu => ?_
  obtain ⟨s, hs, hus⟩ := hu x
  rw [hus.self_of_nhds, hx]
  rw [hx] at hs
  exact lie_curvature_eq_zero (hA := hA)
    ((hj.continuousAt.eventually hs).mono fun z hz => h.isParallelAt hz) i k

section Cylinder

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {K : Type*}
  [TopologicalSpace K] [ChartedSpace H'' K] [IsManifold I'' ∞ K] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A : M → FormSpace} {hA : F.IsConnection A} {T₀ : MetricFrame I'' K 3}
  {F₀ : QuaternionBundle T₀} {a : K → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {ha : F₀.IsConnection a}
  {e : OpenPartialHomeomorph (ℝ × K) M} {z : ℝ × K}

/-- The defect of a parallel section is zero. -/
private theorem defect_eq_zero {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
    [IsManifold I ∞ B] {T : MetricFrame I B n} {F : QuaternionBundle T}
    {A : B → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A) {s : B → ℍ[ℝ]} {y : B}
    (hs : (F.recentre hA).IsParallelAt s y) : F.defect A A s y = 0 := by
  refine PiLp.ext fun i => ?_
  have h1 := congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) hs.2
  rw [gradient_recentre] at h1
  rw [defect_apply, ← h1, covForm_apply, Ring.lie_def, add_sub_assoc]

/-- A parallel section which is constant in time. -/
private theorem lie_eq_zero (he : F₀.toMetricBundle.cylinder.IsIdentification F.toMetricBundle e)
    (hz : z ∈ e.source) {s : M → ℍ[ℝ]} {s₀ : K → ℍ[ℝ]}
    (hs : (F.recentre hA.1).IsParallelAt s (e z)) (hs₀ : (F₀.recentre ha.1).IsParallelAt s₀ z.2)
    (h : ∀ᶠ w in 𝓝 z, s (e w) = s₀ w.2) (i : Fin 4) :
    ⁅A (e z) i - liftForm (a z.2) i, s₀ z.2⁆ = 0 := by
  have h1 := defect_comp (F' := F₀.cylinder) he hz hs.1.isDiffAt (A := A) (B := A)
  have h2 := defect_liftForm (F := F₀) (A := a) (B := a) hs₀.1
  have h3 : liftForm 0 = 0 := PiLp.ext (Fin.cases rfl fun _ => rfl)
  rw [defect_eq_zero ha.1 hs₀, h3, ← defect_eq_zero hA.1 hs, ← h1] at h2
  have h4 := congrArg (fun a : FormSpace => a i) h2
  simp only [defect_apply] at h4
  rw [show F₀.cylinder.deriv i (s ∘ e) z = _ from MetricBundle.deriv_congr_of_eventuallyEq h i,
    show (s ∘ e) z = s₀ z.2 from h.self_of_nhds] at h4
  simp only [Ring.lie_def, Function.comp_apply] at h4 ⊢
  linear_combination (norm := noncomm_ring) -h4

/-- **Near an end** a connection is constant in time if it comes from the same bundle as a
connection on the slice. -/
theorem IsPulledBack.eq_liftForm (h : IsPulledBack hA G j W) {j₀ : K → N}
    {W₀ : K → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h₀ : IsPulledBack ha G j₀ W₀)
    (he : F₀.toMetricBundle.cylinder.IsIdentification F.toMetricBundle e)
    (hj : ∀ z ∈ e.source, j (e z) = j₀ z.2) (hW : ∀ z ∈ e.source, W (e z) = W₀ z.2)
    {f : X → N} (hf : Function.Surjective f) (hp : G.IsTwistedAlong f τ τ' p q)
    (hz : z ∈ e.source) : A (e z) = liftForm (a z.2) := by
  obtain ⟨x, hx⟩ := hf (j₀ z.2)
  refine PiLp.ext fun i => sub_eq_zero.1 (h₀.eq_zero hp ?_ x z.2 fun hu => ?_)
  · rw [Quaternion.re_sub, hA.2, zero_sub, neg_eq_zero]
    exact i.cases rfl (ha.2 z.2)
  · obtain ⟨s, hs, hus⟩ := hu x
    rw [hus.self_of_nhds, hx]
    rw [hx] at hs
    refine lie_eq_zero (hA := hA) (ha := ha) he hz
      (h.isParallelAt ((hj z hz).symm ▸ hs.self_of_nhds)) (h₀.isParallelAt hs.self_of_nhds) ?_ i
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    rw [hj w hw, hW w hw]

end Cylinder

end QuaternionBundle

end FurtherProofs.InstantonKnot
