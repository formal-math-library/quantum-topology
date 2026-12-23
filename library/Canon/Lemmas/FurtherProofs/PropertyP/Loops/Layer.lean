/-
Layers of closed loops in a framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Path

/-!
# Layers of loops

A layer is an open part of the manifold with a motion which preserves the frame and is tangent to
one of its fields, such that all points return, up to the group of the covering, after the time one.
The orbits are the loops of the layer, and each has a weight.  A connection has a holonomy round
the loop through each point of the layer.

## Main definitions

* `FurtherProofs.PropertyP.LoopLayer he q`: a layer.
* `FurtherProofs.PropertyP.LoopLayer.along`: a form on the velocity of the loop through a point.
* `FurtherProofs.PropertyP.LoopLayer.holonomy`: the holonomy round the loop through a point.

## Main results

* `FurtherProofs.PropertyP.LoopLayer.hasDerivAt_comp_flow`: derivatives along the loops.
* `FurtherProofs.PropertyP.LoopLayer.map_flow`: the motion preserves the volume.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {G : Type*} [Group G] [MulAction G N]

omit [IsManifold I ∞ N] in
/-- The velocity of a curve with another speed. -/
theorem mfderiv_comp_mul {γ : ℝ → N} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0) (r : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => γ (r * s)) 0 (1 : ℝ) = r • (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) := by
  have h0 : r * 0 = 0 := mul_zero _
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (r * 0) := by rwa [h0]
  have h2 : HasFDerivAt (fun s : ℝ => r * s) (r • ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).const_mul r
  have h3 := (h1.hasMFDerivAt.comp (0 : ℝ) h2.hasMFDerivAt).mfderiv
  refine (congrArg (fun T : ℝ →L[ℝ] E => T 1) h3).trans ?_
  exact (congrArg (fun t : ℝ => (mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ → E) (r • (1 : ℝ))) h0).trans
    (map_smul (mfderiv 𝓘(ℝ, ℝ) I γ 0) r (1 : ℝ))

/-! ### Elements which do not turn the fibres -/

section Twist

variable {q : G → ℍ[ℝ]} (ht : IsTwist e q)
include ht

omit [IsManifold I ∞ N] in
theorem IsTwist.commute_one (y : ℍ[ℝ]) : Commute (q 1) y := by
  have h := ht.mul 1 1
  rw [mul_one] at h
  rcases h with h | h
  · rw [(mul_eq_left₀ (ht.ne_zero 1)).1 h.symm]
    exact Commute.one_left y
  · rw [← mul_neg] at h
    rw [neg_eq_iff_eq_neg.1 ((mul_eq_left₀ (ht.ne_zero 1)).1 h.symm)]
    exact (Commute.one_left y).neg_left

omit [IsManifold I ∞ N] in
theorem IsTwist.commute_mul {g h : G} (hg : ∀ y : ℍ[ℝ], Commute (q g) y)
    (hh : ∀ y : ℍ[ℝ], Commute (q h) y) (y : ℍ[ℝ]) : Commute (q (g * h)) y := by
  rcases ht.mul g h with e | e <;> rw [e]
  · exact (hg y).mul_left (hh y)
  · exact ((hg y).mul_left (hh y)).neg_left

omit [IsManifold I ∞ N] in
theorem IsTwist.commute_conj {h : G} (hh : ∀ y : ℍ[ℝ], Commute (q h) y) (g : G) (y : ℍ[ℝ]) :
    Commute (q (g * h * g⁻¹)) y := by
  have h1 : Commute (q g * q g⁻¹) y := by
    rcases ht.mul g g⁻¹ with e | e <;> rw [mul_inv_cancel] at e
    · rw [← e]
      exact ht.commute_one y
    · rw [← neg_eq_iff_eq_neg.2 e]
      exact (ht.commute_one y).neg_left
  have h2 : Commute (q g * q h * q g⁻¹) y := by
    rw [← (hh (q g)).eq, mul_assoc]
    exact (hh y).mul_left h1
  rcases ht.mul (g * h) g⁻¹ with e | e <;> rcases ht.mul g h with e' | e' <;> rw [e, e']
  · exact h2
  · rw [neg_mul]
    exact h2.neg_left
  · exact h2.neg_left
  · rw [neg_mul, neg_neg]
    exact h2

end Twist

/-- A layer of closed loops. -/
structure LoopLayer (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) where
  /-- The points on the loops. -/
  region : Set N
  /-- The motion along the loops. -/
  flow : ℝ → N → N
  /-- The field of the frame which is tangent to the loops. -/
  direction : Fin 3
  /-- The speed of the motion. -/
  speed : ℝ
  /-- The weight of the loop through a point. -/
  weight : N → ℝ
  isOpen_region : IsOpen region
  contMDiffOn_flow :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × N => flow z.1 z.2) (univ ×ˢ region)
  flow_mem (s : ℝ) {x : N} : x ∈ region → flow s x ∈ region
  flow_zero {x : N} : x ∈ region → flow 0 x = x
  flow_add (s t : ℝ) {x : N} : x ∈ region → flow (s + t) x = flow s (flow t x)
  exists_flow_one {x : N} : x ∈ region → ∃ g : G, flow 1 x = g • x ∧ ∀ y : ℍ[ℝ], Commute (q g) y
  smul_mem (g : G) {x : N} : x ∈ region → g • x ∈ region
  flow_smul (g : G) (s : ℝ) {x : N} : x ∈ region → flow s (g • x) = g • flow s x
  mfderiv_flow (s : ℝ) (i : Fin 3) {x : N} : x ∈ region →
    mfderiv I I (flow s) x (e i x) = e i (flow s x)
  mfderiv_time {x : N} : x ∈ region →
    mfderiv 𝓘(ℝ, ℝ) I (fun s => flow s x) 0 (1 : ℝ) = speed • e direction x
  frameDivergence_eq_zero {x : N} : x ∈ region → frameDivergence he direction x = 0
  contMDiff_weight : ContMDiff I 𝓘(ℝ, ℝ) ∞ weight
  tsupport_weight_subset : tsupport weight ⊆ region
  weight_flow (s : ℝ) {x : N} : x ∈ region → weight (flow s x) = weight x
  weight_smul (g : G) (x : N) : weight (g • x) = weight x

namespace LoopLayer

variable {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]} (L : LoopLayer he q) {x : N}

theorem contMDiffAt_flow (s : ℝ) (hx : x ∈ L.region) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × N => L.flow z.1 z.2) (s, x) :=
  L.contMDiffOn_flow.contMDiffAt ((isOpen_univ.prod L.isOpen_region).mem_nhds ⟨mem_univ _, hx⟩)

theorem contMDiffAt_flow_apply (s : ℝ) (hx : x ∈ L.region) : ContMDiffAt I I ∞ (L.flow s) x :=
  (L.contMDiffAt_flow s hx).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

theorem continuous_flow (hx : x ∈ L.region) : Continuous fun s => L.flow s x :=
  continuous_iff_continuousAt.2 fun s =>
    (L.contMDiffAt_flow s hx).continuousAt.comp (f := fun s => (s, x)) (by fun_prop)

/-- **Derivatives along the loops.** -/
theorem hasDerivAt_comp_flow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V}
    (hx : x ∈ L.region) (s : ℝ) (hf : MDifferentiableAt I 𝓘(ℝ, V) f (L.flow s x)) :
    HasDerivAt (fun s => f (L.flow s x)) (L.speed • frameDeriv e L.direction f (L.flow s x)) s := by
  set y := L.flow s x
  have hy : y ∈ L.region := L.flow_mem s hx
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r => L.flow r y) 0 :=
    ((L.contMDiffAt_flow 0 hy).comp (0 : ℝ) (f := fun r : ℝ => (r, y))
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt I 𝓘(ℝ, V) f (L.flow 0 y) := by rwa [L.flow_zero hy]
  have h2 : HasDerivAt (fun r => f (L.flow r y)) (L.speed • frameDeriv e L.direction f y) 0 := by
    have h := (hf'.hasMFDerivAt.comp (0 : ℝ) h1.hasMFDerivAt).mfderiv
    have hd : DifferentiableAt ℝ (fun r => f (L.flow r y)) 0 :=
      (hf'.comp (0 : ℝ) h1).differentiableAt
    refine hd.hasDerivAt.congr_deriv ?_
    have h' : deriv (fun r => f (L.flow r y)) 0 = mfderiv I 𝓘(ℝ, V) f (L.flow 0 y)
        (mfderiv 𝓘(ℝ, ℝ) I (fun r => L.flow r y) 0 (1 : ℝ)) := by
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      exact congrArg (fun T : ℝ →L[ℝ] V => T 1) h
    rw [h', L.mfderiv_time hy]
    refine (congrArg (fun z => (mfderiv I 𝓘(ℝ, V) f z : E → V) (L.speed • e L.direction y))
      (L.flow_zero hy)).trans ?_
    exact map_smul (mfderiv I 𝓘(ℝ, V) f y) _ _
  have h3 : ∀ t, f (L.flow t x) = f (L.flow (t - s) y) := fun t => by
    rw [← L.flow_add _ _ hx, sub_add_cancel]
  simp only [h3]
  exact HasDerivAt.comp_sub_const s s (by rwa [sub_self])

/-- The motion as an identification of the layer with itself. -/
def flowHomeomorph (s : ℝ) : OpenPartialHomeomorph N N where
  toFun := L.flow s
  invFun := L.flow (-s)
  source := L.region
  target := L.region
  map_source' _ hx := L.flow_mem s hx
  map_target' _ hx := L.flow_mem (-s) hx
  left_inv' _ hx := by rw [← L.flow_add _ _ hx, neg_add_cancel, L.flow_zero hx]
  right_inv' _ hx := by rw [← L.flow_add _ _ hx, add_neg_cancel, L.flow_zero hx]
  open_source := L.isOpen_region
  open_target := L.isOpen_region
  continuousOn_toFun _ hx := (L.contMDiffAt_flow_apply s hx).continuousAt.continuousWithinAt
  continuousOn_invFun _ hx := (L.contMDiffAt_flow_apply (-s) hx).continuousAt.continuousWithinAt

theorem isFrameIdentification_flow (s : ℝ) :
    IsFrameIdentification e e (L.flowHomeomorph s) where
  contMDiffOn _ hx := (L.contMDiffAt_flow_apply s hx).contMDiffWithinAt
  contMDiffOn_symm _ hx := (L.contMDiffAt_flow_apply (-s) hx).contMDiffWithinAt
  mfderiv_eq _ hx i := L.mfderiv_flow s i hx

/-- **The motion preserves the volume.** -/
theorem map_flow [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
    [BorelSpace N] [SigmaCompactSpace N] [BoundarylessManifold I N] (s : ℝ) :
    ((frameVolume e).restrict L.region).map (L.flow s) = (frameVolume e).restrict L.region :=
  (L.isFrameIdentification_flow s).map_restrict

/-! ### The holonomy -/

/-- The value of the one-form `A` on the velocity of the loop through `x`. -/
def along (A : Fin 3 → N → ℍ[ℝ]) (x : N) (s : ℝ) : ℍ[ℝ] :=
  L.speed • A L.direction (L.flow s x)

/-- The holonomy round the loop through `x`. -/
def holonomy (A : Fin 3 → N → ℍ[ℝ]) (x : N) : ℍ[ℝ] :=
  transport (L.along A x) 1

variable {A a : Fin 3 → N → ℍ[ℝ]}

theorem along_add : L.along (A + a) x = L.along A x + L.along a x :=
  funext fun s => by simp only [along, Pi.add_apply, smul_add]

theorem along_smul (c : ℝ) : L.along (c • A) x = c • L.along A x :=
  funext fun s => by simp only [along, Pi.smul_apply, smul_comm c]

variable {L}

theorem along_flow (hx : x ∈ L.region) (s : ℝ) :
    L.along A (L.flow s x) = fun r => L.along A x (s + r) :=
  funext fun r => by rw [along, along, ← L.flow_add _ _ hx, add_comm]

theorem isImaginaryPath_along (hA : IsConnection I q A) (hx : x ∈ L.region) :
    IsImaginaryPath (L.along A x) :=
  ⟨((hA L.direction).1.continuous.comp (L.continuous_flow hx)).const_smul L.speed, fun s => by
    simp [along, (hA L.direction).2.1]⟩

theorem along_smul_point (hA : IsConnection I q A) (hx : x ∈ L.region) (g : G) :
    L.along A (g • x) = fun s => q g * L.along A x s * (q g)⁻¹ := funext fun s => by
  rw [along, along, L.flow_smul g s hx, (hA _).2.2 g, mul_smul_comm, smul_mul_assoc]

/-- The value of `a` in the first variation of the holonomy round the loop through `x`. -/
def holonomyDeriv (L : LoopLayer he q) (A a : Fin 3 → N → ℍ[ℝ]) (x : N) : ℍ[ℝ] :=
  transportDeriv (L.along A x) (L.along a x)

theorem holonomyDeriv_add {b : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection I q A)
    (ha : IsConnection I q a) (hb : IsConnection I q b) (hx : x ∈ L.region) :
    L.holonomyDeriv A (a + b) x = L.holonomyDeriv A a x + L.holonomyDeriv A b x := by
  rw [holonomyDeriv, along_add]
  exact (isImaginaryPath_along hA hx).transportDeriv_add (isImaginaryPath_along ha hx)
    (isImaginaryPath_along hb hx)

theorem holonomyDeriv_smul (c : ℝ) : L.holonomyDeriv A (c • a) x = c • L.holonomyDeriv A a x := by
  rw [holonomyDeriv, along_smul, transportDeriv_smul]
  rfl

variable (hq : ∀ g, q g ≠ 0) (hA : IsConnection I q A) (ha : IsConnection I q a)
  (hx : x ∈ L.region)
include hq hA hx

theorem holonomy_smul_point (g : G) :
    L.holonomy A (g • x) = q g * L.holonomy A x * (q g)⁻¹ := by
  rw [holonomy, along_smul_point hA hx, (isImaginaryPath_along hA hx).transport_conj (hq g)]
  rfl

include ha in
theorem holonomyDeriv_smul_point (g : G) :
    L.holonomyDeriv A a (g • x) = q g * L.holonomyDeriv A a x * (q g)⁻¹ := by
  rw [holonomyDeriv, along_smul_point hA hx, along_smul_point ha hx,
    (isImaginaryPath_along hA hx).transportDeriv_conj (isImaginaryPath_along ha hx) (hq g)]
  rfl

theorem periodic_along : Periodic (L.along A x) 1 := fun s => by
  obtain ⟨g, hg, hc⟩ := L.exists_flow_one hx
  have h1 : L.along A x (s + 1) = L.along A (g • x) s := by
    rw [along, along, L.flow_add _ _ hx, hg]
  rw [h1, along_smul_point hA hx]
  beta_reduce
  rw [(hc _).eq, mul_assoc, mul_inv_cancel₀ (hq g), mul_one]

/-- **The holonomy is parallel along the loops.** -/
theorem speed_smul_frameDeriv_holonomy (hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (L.holonomy A) x) :
    L.speed • (frameDeriv e L.direction (L.holonomy A) x +
      ⁅A L.direction x, L.holonomy A x⁆) = 0 := by
  have h1 := L.hasDerivAt_comp_flow hx 0 (f := L.holonomy A) (by rwa [L.flow_zero hx])
  have hb := isImaginaryPath_along hA hx
  have h2 := hb.hasDerivAt_transport_comp_add (periodic_along hq hA hx) 0
  have h3 : (fun s => L.holonomy A (L.flow s x)) =
      fun s => transport (fun r => L.along A x (s + r)) 1 :=
    funext fun s => by rw [holonomy, along_flow hx]
  rw [h3] at h1
  have h4 := h1.unique h2
  simp only [zero_add, L.flow_zero hx] at h4
  rw [smul_add, h4, along, L.flow_zero hx, Ring.lie_def, holonomy, smul_sub, mul_smul_comm,
    smul_mul_assoc]
  abel

end LoopLayer

end FurtherProofs.PropertyP
