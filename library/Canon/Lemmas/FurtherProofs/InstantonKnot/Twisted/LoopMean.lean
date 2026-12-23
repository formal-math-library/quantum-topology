/-
Means of the holonomy on a covering as official perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CylinderFunctions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LoopSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.LoopGauge
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Cylinder

/-!
# Layers of loops on a covering as perturbations

Let the bundle of quaternions of a bifold bundle be the quotient of a trivial bundle over a
covering.  If the lift of the bundle has trivial holonomy round the loops of a layer on the
covering, official cylinder functions give the mean of the real part of the holonomy over the layer.

## Main definitions

* `FurtherProofs.InstantonKnot.perturbationFunctions`: the functions of official perturbations.
* `FurtherProofs.InstantonKnot.TwistedCover.discDatum`: the loops through a disc.

## Main results

* `FurtherProofs.InstantonKnot.TwistedCover.value_discDatum`: the values of cylinder functions.
* `FurtherProofs.InstantonKnot.TwistedCover.mem_perturbationFunctions`: the mean over a layer.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame (unit_mul_star)
open FurtherProofs.PropertyP (LoopLayer IsDiscDensity loopDatum)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The functions of official perturbations on a family of connections. -/
def perturbationFunctions {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
    (L : SpinLift P (U \ (S ∪ w))) {X : Type*} (B : X → FrameOneForm A) :
    Submodule ℝ (X → ℝ) where
  carrier := {F | ∃ π : Perturbation A U w, ∀ x, π.eval L (B x) = F x}
  zero_mem' := ⟨[], fun _ => rfl⟩
  add_mem' := by
    rintro F F' ⟨π, h⟩ ⟨π', h'⟩
    refine ⟨List.append π π', fun x => ?_⟩
    rw [Pi.add_apply, ← h, ← h']
    exact (congrArg List.sum List.map_append).trans List.sum_append
  smul_mem' := by
    rintro c F ⟨π, h⟩
    refine ⟨List.map (fun t => (c * t.1, t.2)) π, fun x => ?_⟩
    rw [Pi.smul_apply, ← h, smul_eq_mul]
    refine (congrArg List.sum List.map_map).trans (Eq.trans ?_ (List.sum_map_mul_left _ _ c))
    simp only [Function.comp_def, mul_assoc]

namespace TwistedCover

open Official

section LocalDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {G : Type*} [Group G]
  [MulAction G N] {e : Fin n → (x : N) → TangentSpace I' x} {F : QuaternionBundle T}
  {he : IsLocalFrameOn I' E' ∞ e univ} {q : G → ℍ[ℝ]} (C : TwistedCover F he q)

/-- The covering is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toFun : IsLocalDiffeomorph I' I ∞ C.toFun := fun x => by
  obtain ⟨j, hx, hj, h⟩ := C.exists_isBundleMap x
  exact hj ▸ isLocalDiffeomorphAt_of_symm_contMDiffOn j h.contMDiffOn h.contMDiffOn_symm hx

end LocalDiffeomorph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {P : BifoldBundle A}
  {B : FrameOneForm A} {hB : P.IsConnection B} {w : Set M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {G : Type*} [Group G] [MulAction G N]
  {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {q : G → ℍ[ℝ]}
  (C : TwistedCover (quaternionBundle (I := 𝓡 3) g ho hA hB) he q) {Λ : LoopLayer he q}
  {p : EuclideanSpace ℝ (Fin 2) → N} {μ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The images of the loops of a layer through the points of a disc. -/
def discDatum (hp : Λ.IsDisc p) (hμ : IsDiscDensity μ) : InstantonFloer.Closed.CylinderData M :=
  loopDatum (c := fun τ y => C.toFun (Λ.flow ((2 * Real.pi)⁻¹ * τ) (p y)))
    (fun t => IsLocalDiffeomorphAt.comp (hf := hp.isLocalDiffeomorph t)
      (hg := C.isLocalDiffeomorph_toFun _)) (fun y τ => by
      obtain ⟨g, hg, -⟩ := Λ.exists_flow_one (hp.mem_region y)
      beta_reduce
      rw [mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne', Λ.flow_add _ _ (hp.mem_region y), hg,
        Λ.flow_smul _ _ (hp.mem_region y), C.toFun_smul]) hμ

variable {C} {b : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hw : ∀ x ∈ Λ.region, C.toFun x ∉ w)
  {L : SpinLift P (univ \ (∅ ∪ w))} (hL : ∀ x ∈ Λ.region, ∃ o ∈ L.pieces, ∃ z ∈ o.2,
    A.chart o.1 z = C.toFun x ∧
      IsSpinHolonomy L B (fun τ => C.toFun (Λ.flow ((2 * Real.pi)⁻¹ * τ) x)) o z 1)
include hL

/-- **The value of a cylinder function** is the real part of the holonomy. -/
theorem value_discDatum (hp : Λ.IsDisc p) (hμ : IsDiscDensity μ)
    (hb : (quaternionBundle g ho hA hB).IsConnection b) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ < 1) :
    (markedDatum A (C.discDatum hp hμ) fun _ _ _ _ => hw _ (Λ.flow_mem _ (hp.mem_region _))).value
      L (B + ofForm g ho hA P b) y = (Λ.holonomy (C.pullForm b) (p y)).re := by
  set D := markedDatum A (C.discDatum hp hμ) fun _ _ _ _ =>
    hw _ (Λ.flow_mem _ (hp.mem_region _))
  have hπ := Real.two_pi_pos
  obtain ⟨h⟩ := exists_holonomyFamily (D := D) (L := L) (Z := ℝ) (Bf := fun _ => B)
    (fun _ => hB) (fun i μ => (hB.1 i μ).comp contDiffOn_snd fun r hr => hr.2) 0 hy one_pos
  have hs (k : Fin D.l) : h.spin k (0, y) = 1 := by
    obtain ⟨o, ho, z, hz, hoz, h1⟩ := hL _ (hp.mem_region y)
    have h2 := h.piece_mem _ h.mem_dom ⟨k, rfl⟩
    have h0 : A.chart o.1 z = D.q k 0 y := by
      rw [hoz]
      show _ = C.toFun (Λ.flow (_ * 0) (p y))
      rw [mul_zero, Λ.flow_zero (hp.mem_region y)]
    have h3 := h.chart_base _ h.mem_dom k
    rw [isSpinHolonomy_eq_conj D L hB rfl hy.le ho h2.1 hz h2.2 h0 h3 h1
      ((h.isSpin k _ h.mem_dom).1 rfl), mul_one]
    exact (unit_mul_star (L.liftsRotation o ho _ h2.1 z hz _ h2.2 (h0.trans h3.symm)).1).1
  set ζ : ℝ × EuclideanSpace ℝ (Fin 2) → N := fun t => Λ.flow ((2 * Real.pi)⁻¹ * t.1) (p t.2)
  have hζ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ ζ :=
    hp.isLocalDiffeomorph.contMDiff
  set K := fun k : Fin D.l => loopGauge h k g ho hA hB
  set U := fun k : Fin D.l => (C.fibre (ζ (0, y))).trans ((K k).turn (0, y))
  have hU (k : Fin D.l) (u v : ℍ[ℝ]) : U k (u * v) = U k u * U k v := by
    show (K k).turn (0, y) (C.fibre _ (u * v)) = _
    rw [C.fibre_mul, (K k).turn_mul]
    rfl
  have ha := LoopLayer.isImaginaryPath_along (L := Λ) (C.isConnection_pullForm_iff.2 hb)
    (hp.mem_region y)
  have hv (t : ℝ) : velocity (𝓡 3) ζ (t, y) =
      ((2 * Real.pi)⁻¹ * Λ.speed) • e Λ.direction (ζ (t, y)) := by
    refine Eq.trans ?_ (Λ.mfderiv_flow_mul (hp.mem_region y) (2 * Real.pi)⁻¹ t)
    exact (congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T 1) (HasMFDerivAt.comp t
      (f := fun s : ℝ => (s, y)) (hζ.mdifferentiableAt (by simp)).hasMFDerivAt
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)).hasMFDerivAt).mfderiv).symm
  refine (value_eq_quaternionFunction h g ho hA hB hb h.mem_dom
    (ρ := fun k t => U k (PropertyP.transport (Λ.along (C.pullForm b) (p y))
      ((2 * Real.pi)⁻¹ * t))) (fun k t ht => ?_) (fun k => ?_) (fun k => ?_)
    (m := fun k => h.spin k (0, y)) fun k => ⟨h.liftsRotation_pair (fun _ => hB) rfl h.mem_dom,
      fun _ => rfl⟩).trans ?_
  · have h1 := ((PropertyP.hasDerivAt_transport ha.continuous ((2 * Real.pi)⁻¹ * t)).scomp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi)⁻¹))
    have h2 := (U k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    have h3 : (K k).along b (t, y) =
        U k ((2 * Real.pi)⁻¹ • Λ.along (C.pullForm b) (p y) ((2 * Real.pi)⁻¹ * t)) :=
      (C.along_eq (K k) hζ (fun s hs => ⟨⟨h.a_neg.trans_le hs.1, hs.2.trans_lt h.lt_b⟩,
        h.mem_dom⟩) ht (hv t) b).trans (congrArg (U k) (mul_smul _ _ _))
    rw [h3]
    show U k _ = _
    rw [mul_one, ← hU, smul_mul_assoc, smul_neg, map_neg]
  · show U k (PropertyP.transport _ (_ * 0)) = 1
    rw [mul_zero, PropertyP.transport_zero ha.continuous]
    exact (mul_eq_left₀ (show U k 1 ≠ 0 by simp)).1 (by rw [← hU, mul_one])
  · rw [LinearIsometryEquiv.norm_map, ha.norm_transport]
  · simp only [hs, one_mul, inv_mul_cancel₀ hπ.ne']
    exact re_apply_of_map_mul (hU ⟨0, one_pos⟩) _

/-- The mean over a disc. -/
theorem eval_discDatum (hp : Λ.IsDisc p) (hμ : IsDiscDensity μ)
    (hb : (quaternionBundle g ho hA hB).IsConnection b) :
    (markedDatum A (C.discDatum hp hμ) fun _ _ _ _ => hw _ (Λ.flow_mem _ (hp.mem_region _))).eval
      L (B + ofForm g ho hA P b) = ∫ y, (Λ.holonomy (C.pullForm b) (p y)).re * μ y := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : ‖y‖ < 1
  · exact congrArg (· * μ y) (value_discDatum hw hL hp hμ hb hy)
  · obtain ⟨r, hr, h⟩ := hμ.exists_eq_zero
    have h1 : μ y = 0 := h y (hr.le.trans (not_lt.1 hy))
    show _ * μ y = _ * μ y
    rw [h1, mul_zero, mul_zero]

include hw in
/-- **The mean of the holonomy** over a layer is an official perturbation. -/
theorem mem_perturbationFunctions [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
    (hs : Λ.speed ≠ 0) :
    (fun b => ∫ y, Λ.weight y * (Λ.holonomy (C.pullForm b.1) y).re ∂frameVolume e) ∈
      perturbationFunctions L (X := {b // (quaternionBundle g ho hA hB).IsConnection b})
        fun b => B + ofForm g ho hA P b.1 := by
  obtain ⟨o, f, rfl⟩ := PropertyP.exists_orientedFrame he
  have h1 (b : {b // (quaternionBundle g ho hA hB).IsConnection b}) :
      PropertyP.IsConnection (𝓡 3) q (C.pullForm b.1) := C.isConnection_pullForm_iff.2 b.2
  refine LoopLayer.integral_weight_mul_mem (fun b => LoopLayer.continuousOn_re_holonomy (h1 b))
    (fun p μ hp hμ => ?_) (fun b s x hx => LoopLayer.re_holonomy_flow C.isTwist.ne_zero (h1 b) hx s)
      hs
  exact ⟨[(1, markedDatum A (C.discDatum hp hμ) fun _ _ _ _ =>
    hw _ (Λ.flow_mem _ (hp.mem_region _)))], fun b =>
      (add_zero _).trans ((one_mul _).trans (eval_discDatum hw hL hp hμ b.2))⟩

end TwistedCover

end FurtherProofs.InstantonKnot
