/-
Changes of trivialisation in coordinates and their action on connections.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.LieFrame
import Canon.Lemmas.Gauge.CylinderDecay.Model

/-!
# Changes of trivialisation in coordinates

A change of trivialisation on an open set of coordinate three-space is a map `g` into the group
with inverse `h`.  It carries the component `A` of a connection in the direction `i` to
`h A g + h ∂ᵢg`.  In the fibre this is the law of a frame given by the conjugation by `g`.

## Main definitions and results

* `Gauge.CylinderDecay.IsGaugePair`: a map into the group with its inverse.
* `Gauge.CylinderDecay.transport`: its action on the components of a connection.
* `Gauge.CylinderDecay.IsGaugePair.frame_identity`,
  `Gauge.CylinderDecay.IsGaugePair.transport_eq_of_frame_identity`: the two laws are equivalent.
* `Gauge.CylinderDecay.IsGaugePair.transport_transport`: the action of a product.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set

noncomputable section

namespace Gauge.CylinderDecay

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A continuous linear map commutes with partial derivatives. -/
theorem pd_clm_comp (T : V →L[ℝ] W) {f : Coord → V} {x : Coord} (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) : pd i (fun y => T (f y)) x = T (pd i f x) := by
  have h : HasFDerivAt (fun y => T (f y)) (T ∘L fderiv ℝ f x) x :=
    T.hasFDerivAt.comp x hf.hasFDerivAt
  rw [pd, h.fderiv]
  rfl

/-- The partial derivative of a product in a normed algebra. -/
theorem pd_mul_alg {f f' : Coord → 𝔸} {x : Coord} (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ f' x) (i : Fin 3) :
    pd i (fun y => f y * f' y) x = pd i f x * f' x + f x * pd i f' x := by
  simp [pd, fderiv_fun_mul' hf hf', add_comm]

/-- A map on an open set with values in the group, and its inverse. -/
structure IsGaugePair (G : Submonoid 𝔸) (g h : Coord → 𝔸) (s : Set Coord) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen s
  /-- The map is smooth. -/
  smooth : ContDiffOn ℝ ∞ g s
  /-- The inverse is smooth. -/
  smooth_inv : ContDiffOn ℝ ∞ h s
  /-- The values lie in the group. -/
  mem : ∀ x ∈ s, g x ∈ G
  /-- The values of the inverse lie in the group. -/
  mem_inv : ∀ x ∈ s, h x ∈ G
  /-- The inverse is a right inverse. -/
  mul_inv : ∀ x ∈ s, g x * h x = 1
  /-- The inverse is a left inverse. -/
  inv_mul : ∀ x ∈ s, h x * g x = 1

/-- The component in the direction `i` of a connection after the change of trivialisation `g`,
with inverse `h`, if it was `A` before. -/
def transport (g h : Coord → 𝔸) (A : 𝔸) (i : Fin 3) (x : Coord) : 𝔸 :=
  h x * A * g x + h x * pd i g x

/-- The action does not change when the maps are changed off a neighbourhood of the point. -/
theorem transport_congr {g h g' h' : Coord → 𝔸} {x : Coord} (hg : g =ᶠ[𝓝 x] g')
    (hh : h x = h' x) (A : 𝔸) (i : Fin 3) :
    transport g h A i x = transport g' h' A i x := by
  rw [transport, transport, pd_congr hg, hg.eq_of_nhds, hh]

namespace IsGaugePair

variable {g h g' h' : Coord → 𝔸} {s s' : Set Coord} {x : Coord}

/-- The inverse is a change of trivialisation. -/
theorem symm (hp : IsGaugePair G g h s) : IsGaugePair G h g s :=
  ⟨hp.isOpen, hp.smooth_inv, hp.smooth, hp.mem_inv, hp.mem, hp.inv_mul, hp.mul_inv⟩

/-- A change of trivialisation on a smaller open set. -/
theorem mono (hp : IsGaugePair G g h s) (hs' : IsOpen s') (hss : s' ⊆ s) :
    IsGaugePair G g h s' :=
  ⟨hs', hp.smooth.mono hss, hp.smooth_inv.mono hss, fun x hx => hp.mem x (hss hx),
    fun x hx => hp.mem_inv x (hss hx), fun x hx => hp.mul_inv x (hss hx),
    fun x hx => hp.inv_mul x (hss hx)⟩

/-- The map is differentiable at the points of the domain. -/
theorem differentiableAt (hp : IsGaugePair G g h s) (hx : x ∈ s) : DifferentiableAt ℝ g x :=
  differentiableAt_of_contDiffOn hp.isOpen hp.smooth hx

/-- The derivative of the inverse. -/
theorem pd_inv (hp : IsGaugePair G g h s) (hx : x ∈ s) (i : Fin 3) :
    pd i h x = -(h x * pd i g x * h x) := by
  have h1 : pd i (fun y => g y * h y) x = 0 := by
    rw [pd_congr (f' := fun _ => (1 : 𝔸))
      (Filter.eventuallyEq_of_mem (hp.isOpen.mem_nhds hx) hp.mul_inv)]
    simp [pd]
  rw [pd_mul_alg (hp.differentiableAt hx) (hp.symm.differentiableAt hx)] at h1
  have h2 := congrArg (fun u => h x * u) (eq_neg_of_add_eq_zero_right h1)
  simpa [← mul_assoc, hp.inv_mul x hx] using h2

/-- The logarithmic derivatives lie in the Lie algebra. -/
theorem logDeriv_mem (hp : IsGaugePair G g h s) (L : LieFrame G) (hx : x ∈ s) (i : Fin 3) :
    h x * pd i g x ∈ lieAlgebra G := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hp.isOpen.mem_nhds hx)
  have hmem : ∀ r : ℝ, x + ((δ / 2) * Real.sin (r / (δ / 2))) • Pi.single i (1 : ℝ) ∈ s := by
    intro r
    refine hball (mem_ball_iff_norm.2 ?_)
    rw [add_sub_cancel_left, norm_smul, norm_mul, Real.norm_eq_abs (δ / 2),
      abs_of_pos (half_pos hδ)]
    have h1 : ‖(Pi.single i (1 : ℝ) : Coord)‖ ≤ 1 := by rw [Pi.norm_single, norm_one]
    calc δ / 2 * ‖Real.sin (r / (δ / 2))‖ * ‖(Pi.single i (1 : ℝ) : Coord)‖
        ≤ δ / 2 * 1 * 1 := by
          gcongr
          exact Real.abs_sin_le_one _
      _ < δ := by linarith
  have hr : HasDerivAt (fun r : ℝ => x + ((δ / 2) * Real.sin (r / (δ / 2))) • Pi.single i (1 : ℝ))
      (Pi.single i (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => (δ / 2) * Real.sin (r / (δ / 2))) 1 0 := by
      have h0 := ((hasDerivAt_id (0 : ℝ)).div_const (δ / 2)).sin.const_mul (δ / 2)
      refine h0.congr_deriv ?_
      simp [hδ.ne']
    simpa using (h1.smul_const (Pi.single i (1 : ℝ) : Coord)).const_add x
  have hc := (hp.differentiableAt hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr (by simp)
  refine L.logDeriv_mem _ 0 _ _ (fun r => hp.mem _ (hmem r)) hc (hp.mem_inv x hx) ?_
  simpa using hp.inv_mul x hx

variable [CompleteSpace 𝔸] (L : LieFrame G)

include L in
/-- The action preserves the Lie algebra. -/
theorem transport_mem (hp : IsGaugePair G g h s) {A : 𝔸} (hA : A ∈ lieAlgebra G) (hx : x ∈ s)
    (i : Fin 3) : transport g h A i x ∈ lieAlgebra G := by
  refine L.mem_lieAlgebra_of_mem_span (Submodule.add_mem _ (Submodule.subset_span ?_)
    (Submodule.subset_span (hp.logDeriv_mem L hx i)))
  exact LieFrame.conj_mem (hp.mem_inv x hx) (hp.mem x hx) (hp.inv_mul x hx) (hp.mul_inv x hx) hA

/-- The element of a conjugated vector. -/
theorem toAlg_adjoint (hp : IsGaugePair G g h s) (hx : x ∈ s) (v : Fib) :
    L.toAlg (L.adjoint (g x) (h x) v) = g x * L.toAlg v * h x :=
  L.toAlg_adjoint (hp.mem x hx) (hp.mem_inv x hx) (hp.mul_inv x hx) (hp.inv_mul x hx) v

/-- The conjugations are rotations. -/
theorem isRot_adjoint (hp : IsGaugePair G g h s) (hx : x ∈ s) :
    IsRot (L.adjoint (g x) (h x)) :=
  L.isRot_adjoint (hp.mem x hx) (hp.mem_inv x hx) (hp.mul_inv x hx) (hp.inv_mul x hx)

omit [CompleteSpace 𝔸] in
/-- The conjugations depend smoothly on the point. -/
theorem contDiffOn_adjoint (hp : IsGaugePair G g h s) :
    ContDiffOn ℝ ∞ (fun y => L.adjoint (g y) (h y)) s := by
  have h1 : ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.mulLeftRight ℝ 𝔸 (g y) (h y)) s :=
    (contDiffOn_const.clm_apply hp.smooth).clm_apply hp.smooth_inv
  exact contDiffOn_const.clm_comp (h1.clm_comp contDiffOn_const)

/-- The partial derivative of a conjugated vector. -/
theorem toAlg_pd_adjoint (hp : IsGaugePair G g h s) (hx : x ∈ s) (i : Fin 3) (v : Fib) :
    L.toAlg (pd i (fun y => L.adjoint (g y) (h y)) x v) =
      pd i g x * L.toAlg v * h x - g x * L.toAlg v * (h x * pd i g x * h x) := by
  have hd := differentiableAt_of_contDiffOn hp.isOpen (hp.contDiffOn_adjoint L) hx
  have h1 := pd_clm_comp (L.toAlg ∘L ContinuousLinearMap.apply ℝ Fib v) hd i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h1
  rw [← h1, pd_congr (f' := fun y => g y * L.toAlg v * h y)
    (Filter.eventuallyEq_of_mem (hp.isOpen.mem_nhds hx) fun y hy => hp.toAlg_adjoint L hy v),
    pd_mul_alg ((hp.differentiableAt hx).mul_const _) (hp.symm.differentiableAt hx),
    pd_mul_alg (hp.differentiableAt hx) (differentiableAt_const _), hp.pd_inv hx]
  simp [pd, sub_eq_add_neg]

/-- **The law of a connection as the law of a frame.** -/
theorem frame_identity (hp : IsGaugePair G g h s) (hx : x ∈ s) (i : Fin 3) {a a' : Fib}
    (ha : L.toAlg a' = transport g h (L.toAlg a) i x) (v : Fib) :
    pd i (fun y => L.adjoint (g y) (h y)) x v + br a (L.adjoint (g x) (h x) v) =
      L.adjoint (g x) (h x) (br a' v) := by
  refine L.toAlg_injective ?_
  rw [map_add, hp.toAlg_pd_adjoint L hx, L.toAlg_br, hp.toAlg_adjoint L hx,
    hp.toAlg_adjoint L hx, L.toAlg_br, ha, transport]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  simp only [← mul_assoc (g x) (h x), hp.mul_inv x hx, one_mul, mul_one]
  abel

/-- The law of a frame gives that of a connection. -/
theorem transport_eq_of_frame_identity (hp : IsGaugePair G g h s) (hx : x ∈ s) (i : Fin 3)
    {a a' : Fib}
    (ha : ∀ v, pd i (fun y => L.adjoint (g y) (h y)) x v + br a (L.adjoint (g x) (h x) v) =
      L.adjoint (g x) (h x) (br a' v)) :
    transport g h (L.toAlg a) i x = L.toAlg a' := by
  have hT := hp.transport_mem L (L.toAlg_mem a) hx i
  have hC := hp.frame_identity L hx i (L.toAlg_coord hT)
  rw [← L.toAlg_coord hT]
  exact congrArg L.toAlg
    (eq_of_br_eq fun v => (hp.isRot_adjoint L hx).injective ((hC v).symm.trans (ha v)))

omit [CompleteSpace 𝔸] in
/-- The action of a product is the composite of the actions. -/
theorem transport_transport (hp : IsGaugePair G g h s) (hp' : IsGaugePair G g' h' s')
    (hx : x ∈ s) (hx' : x ∈ s') (A : 𝔸) (i : Fin 3) :
    transport g' h' (transport g h A i x) i x =
      transport (fun y => g y * g' y) (fun y => h' y * h y) A i x := by
  simp only [transport, pd_mul_alg (hp.differentiableAt hx) (hp'.differentiableAt hx'), mul_add,
    add_mul, mul_assoc]
  simp only [← mul_assoc (h x) (g x), hp.inv_mul x hx, one_mul]
  abel

omit [CompleteSpace 𝔸] in
/-- The action of the constant one is trivial. -/
theorem transport_of_eq_one (hp : IsGaugePair G g h s) (hx : x ∈ s) (h1 : ∀ y ∈ s, g y = 1)
    (A : 𝔸) (i : Fin 3) : transport g h A i x = A := by
  have h2 : h x = 1 := by simpa [h1 x hx] using hp.inv_mul x hx
  rw [transport, pd_congr (f' := fun _ => (1 : 𝔸))
    (Filter.eventuallyEq_of_mem (hp.isOpen.mem_nhds hx) h1), h1 x hx, h2]
  simp [pd]

end IsGaugePair

end Gauge.CylinderDecay

end
