/-
The frame of a bundle under a frame of its lift.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.Stabiliser
import Canon.Lemmas.GaugeAnalysis.WebSpinHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LiftForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SmoothLift

/-!
# The frame of a bundle under a frame of its lift

A frame of the lift of a bundle to unit quaternions gives a frame of the bundle: in each chart a
smooth field of rotations.  The forms which a one-form and a connection become in the frame of the
lift are their readings in this frame.

## Main definitions

* `FurtherProofs.InstantonKnot.LiftFrame.turn`: the frame of the bundle in the charts.

## Main results

* `FurtherProofs.InstantonKnot.LiftFrame.transition_mul_turn`: the frames in two charts.
* `FurtherProofs.InstantonKnot.LiftFrame.turn_mul_skewOf_read`: the reading of a one-form.
* `FurtherProofs.InstantonKnot.LiftFrame.fderiv_turn`: the reading of a connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb InstantonWeb.FlatModel InstantonFloer.Closed GaugeAnalysis
open FarTopology.Excision.ParallelFrame FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] starModule_quaternion_real

/-- The derivative of the conjugations by a family of unit quaternions. -/
theorem fderiv_conjTurn {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Z → ℍ[ℝ]} {z : Z}
    (hg : DifferentiableAt ℝ g z) {v : Z} {α β : ℍ[ℝ]} (hα : α.re = 0) (hβ : β.re = 0)
    (hd : fderiv ℝ g z v = g z * α - β * g z) :
    fderiv ℝ (fun r => conjTurn (g r)) z v =
      conjTurn (g z) * skewOf α - skewOf β * conjTurn (g z) := by
  refine ContinuousLinearMap.ext fun w => imQuaternion_injective ?_
  have hev : ∀ q : ℍ[ℝ], ∀ u, imQuaternion (conjTurn q u) = q * imQuaternion u * star q :=
    fun q u => by rw [conjTurn_apply, imQuaternion_vecPart (re_conj q u)]
  have hR : DifferentiableAt ℝ (fun r => conjTurn (g r)) z :=
    (contDiff_conjTurn.differentiable (by simp) (g z)).comp z hg
  have eL : HasFDerivAt (fun r => imQuaternion (conjTurn (g r) w))
      (imQuaternionCLM.comp ((fderiv ℝ (fun r => conjTurn (g r)) z).flip w)) z :=
    imQuaternionCLM.hasFDerivAt.comp z
      ((hR.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).congr_fderiv (by simp))
  have eR := (hg.hasFDerivAt.mul_const' (imQuaternion w)).mul' hg.hasFDerivAt.star
  simp only [hev] at eL
  have h := congrArg (fun T : Z →L[ℝ] ℍ[ℝ] => T v) (eL.unique eR)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    _root_.add_apply, _root_.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    smul_eq_mul] at h
  change imQuaternion (fderiv ℝ (fun r => conjTurn (g r)) z v w) =
    g z * imQuaternion w * star (fderiv ℝ g z v) + fderiv ℝ g z v * imQuaternion w * star (g z) at h
  rw [h, hd, show (conjTurn (g z) * skewOf α - skewOf β * conjTurn (g z)) w =
    conjTurn (g z) (skewOf α w) - skewOf β (conjTurn (g z) w) from rfl,
    show ∀ u v, imQuaternion (u - v) = imQuaternion u - imQuaternion v from
      map_sub imQuaternionCLM, hev, imQuaternion_skewOf, imQuaternion_skewOf, hev, star_sub,
    star_mul, star_mul, Quaternion.star_eq_neg.2 hα, Quaternion.star_eq_neg.2 hβ]
  noncomm_ring

/-- The derivative of a family of unit quaternions, turned to one, is imaginary. -/
theorem re_star_mul_fderiv {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Z → ℍ[ℝ]}
    {z : Z} (hg : DifferentiableAt ℝ g z) (h1 : ∀ᶠ r in 𝓝 z, ‖g r‖ = 1) (v : Z) :
    (star (g z) * fderiv ℝ g z v).re = 0 := by
  have h := (hg.hasFDerivAt.norm_sq).unique
    ((hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq (h1.mono fun r hr => by simp [hr]))
  have h2 := congrArg (fun T : Z →L[ℝ] ℝ => T v) h
  simp [Quaternion.inner_def, Quaternion.re_mul] at h2
  simp [Quaternion.re_mul]
  linarith

/-- The value of a form with skew coefficients, read in a frame of unit quaternions. -/
theorem conjTurn_mul_skewOf_sum {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (c : Coord 3) {β : Fin 3 → End3}
    (hβ : ∀ μ, star (β μ) = -β μ) :
    conjTurn q * skewOf (star q * (∑ μ, c μ • spinValue (β μ)) * q) =
      (∑ μ, c μ • β μ) * conjTurn q := by
  have hs : star (∑ μ, c μ • β μ) = -∑ μ, c μ • β μ := by
    rw [star_sum_end3, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [star_smul_end3, hβ, smul_neg]
  have h : ∑ μ, c μ • spinValue (β μ) = spinValue (∑ μ, c μ • β μ) := by
    rw [← spinCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun μ _ => (map_smul spinCLM _ _).symm
  rw [h, ← skewOf_conj (liftsRotation_conjTurn hq), mul_assoc, mul_assoc, (unit_mul_star hq).1,
    mul_one, ← mul_assoc, (unit_mul_star hq).1, one_mul, skewOf_spinValue hs]

/-- The derivative along a vector is a combination of partial derivatives. -/
theorem fderiv_eq_sum_pderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Coord 3 → F) (x c : Coord 3) : fderiv ℝ f x c = ∑ μ, c μ • pderiv μ f x := by
  have hc : c = ∑ μ, c μ • EuclideanSpace.single μ (1 : ℝ) := coord_ext fun j => by
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp [pderiv]

/-- The value of a form on the image of a vector. -/
theorem sum_fderiv_smul (ψ : Coord 3 → Coord 3) (x c : Coord 3) (β : Fin 3 → End3) :
    ∑ ν, fderiv ℝ ψ x c ν • β ν = ∑ μ, c μ • ∑ ν, jacobian ψ x ν μ • β ν := by
  have h : ∀ ν, fderiv ℝ ψ x c ν = ∑ μ, c μ * jacobian ψ x ν μ := fun ν => by
    simp [fderiv_eq_sum_pderiv ψ x c, jacobian, pderiv]
  simp only [h, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

namespace LiftFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {U : Opens M} {L : SpinLift P U}
  (σ : LiftFrame L)

open scoped Classical in
/-- The frame of the bundle under a frame of its lift, in the chart `i`; one off the open set. -/
def turn (i : A.Index) (x : Coord 3) : End3 :=
  if h : A.chart i x ∈ U then
    star (P.transition i (piece L ⟨_, h⟩).1 x (point L ⟨_, h⟩)) *
      conjTurn (σ.toFun (piece L ⟨_, h⟩) (point L ⟨_, h⟩))
  else 1

variable {i j : A.Index} {x y : Coord 3} {p : A.Index × Set (Coord 3)}

/-- The frame is read in any piece of the lift. -/
theorem turn_eq (hx : x ∈ A.domain i) (hp : p ∈ L.pieces) (hy : y ∈ p.2)
    (he : A.chart i x = A.chart p.1 y) :
    σ.turn i x = star (P.transition i p.1 x y) * conjTurn (σ.toFun p y) := by
  have hU : A.chart i x ∈ U := he ▸ ((L.isOpen_piece p hp).2 y hy).2
  obtain ⟨hq, hz, hqz⟩ := piece_mem L ⟨_, hU⟩
  rw [turn, dif_pos hU]
  generalize piece L ⟨_, hU⟩ = q, point L ⟨_, hU⟩ = z at *
  have hry := ((L.isOpen_piece p hp).2 y hy).1
  have hrz := ((L.isOpen_piece q hq).2 z hz).1
  have hrx := isRegularPoint_of_mem hx
  have hl := L.liftsRotation q hq p hp z hz y hy (hqz.trans he)
  have h1 : conjTurn (σ.toFun p y) = P.transition q.1 p.1 z y * conjTurn (σ.toFun q z) :=
    eq_of_lifts (liftsRotation_conjTurn (σ.norm_eq_one p hp y hy)) (by
      rw [← σ.lift_mul q hq p hp z hz y hy (hqz.trans he)]
      exact lifts_mul hl (liftsRotation_conjTurn (σ.norm_eq_one q hq z hz)))
  have h2 := P.transition_comp i q.1 p.1 x z y hrx hrz hry hqz.symm (hqz.trans he)
  rw [h1, ← h2, star_mul, mul_assoc, ← mul_assoc (star (P.transition q.1 p.1 z y)),
    star_mul_self_of_lifts hl, one_mul]

/-- The frame consists of rotations. -/
theorem exists_lifts_turn (hx : x ∈ A.domain i) : ∃ q, LiftsRotation q (σ.turn i x) := by
  by_cases hU : A.chart i x ∈ U
  · obtain ⟨p, hp, y, hy, he⟩ := L.exists_piece _ hU
    obtain ⟨q, hq⟩ := exists_lifts (P.isRotation i p.1 x y (isRegularPoint_of_mem hx)
      ((L.isOpen_piece p hp).2 y hy).1 he.symm)
    rw [σ.turn_eq hx hp hy he.symm]
    exact ⟨_, lifts_mul (lifts_star hq).1 (liftsRotation_conjTurn (σ.norm_eq_one p hp y hy))⟩
  · rw [turn, dif_neg hU]
    exact ⟨1, FlatModel.liftsRotation_one⟩

/-- The frames in two charts. -/
theorem transition_mul_turn (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
    (he : A.chart i x = A.chart j y) (hU : A.chart i x ∈ U) :
    P.transition i j x y * σ.turn i x = σ.turn j y := by
  obtain ⟨p, hp, z, hz, hez⟩ := L.exists_piece _ hU
  have hrx := isRegularPoint_of_mem hx
  have hry := isRegularPoint_of_mem hy
  obtain ⟨q, hq⟩ := exists_lifts (P.isRotation i j x y hrx hry he)
  rw [σ.turn_eq hx hp hz hez.symm, σ.turn_eq hy hp hz (he.symm.trans hez.symm),
    ← P.transition_comp i j p.1 x y z hrx hry ((L.isOpen_piece p hp).2 z hz).1 he
      (he.symm.trans hez.symm), star_mul, ← mul_assoc, ← mul_assoc, (lifts_star hq).2, one_mul]

/-- The frame near a point, read in a piece of the lift. -/
theorem exists_turn_eventuallyEq (hx : x ∈ A.domain i) (hp : p ∈ L.pieces) (hy : y ∈ p.2)
    (he : A.chart i x = A.chart p.1 y) : ∃ (V : Set (Coord 3)) (ψ : Coord 3 → Coord 3)
      (h : Coord 3 → End3), A.IsLift i p.1 V ψ ∧ x ∈ V ∧ ψ x = y ∧ ContDiffAt ℝ ∞ h x ∧
        (∀ᶠ r in 𝓝 x, r ∈ V ∧ IsFree (A.axes i) r ∧ h r = P.transition i p.1 r (ψ r)) ∧
          σ.turn i =ᶠ[𝓝 x] fun r => star (h r) * conjTurn (σ.toFun p (ψ r)) := by
  obtain ⟨hpo, hpm⟩ := L.isOpen_piece p hp
  obtain ⟨V, ψ, hV, hxV, hVi, hψx, hψj, hψ, hch⟩ := A.exists_lift i p.1 x hx y (hpm y hy).1.1 he
  have hl : A.IsLift i p.1 V ψ := ⟨hV, hVi, hψj, hψ, hch⟩
  obtain ⟨h, hh, hhe⟩ := exists_frameChange P hl hxV (isRegularPoint_of_mem hx).2
  refine ⟨V, ψ, h, hl, hxV, hψx, hh, hhe, ?_⟩
  have hψc : ContinuousAt ψ x := hψ.continuousOn.continuousAt (hV.mem_nhds hxV)
  filter_upwards [hhe, hψc.preimage_mem_nhds (hpo.mem_nhds (hψx.symm ▸ hy))] with r hr hrp
  rw [hr.2.2, σ.turn_eq (hVi hr.1) hp hrp (hch r hr.1).symm]

/-- The frame is smooth. -/
theorem contDiffAt_turn (hx : x ∈ A.domain i) (hU : A.chart i x ∈ U) :
    ContDiffAt ℝ ∞ (σ.turn i) x := by
  obtain ⟨p, hp, y, hy, he⟩ := L.exists_piece _ hU
  obtain ⟨V, ψ, h, hl, hxV, hψx, hh, -, heq⟩ := σ.exists_turn_eventuallyEq hx hp hy he.symm
  have hσ : ContDiffAt ℝ ∞ (σ.toFun p) (ψ x) :=
    (σ.contDiffOn_toFun p hp).contDiffAt ((L.isOpen_piece p hp).1.mem_nhds (hψx.symm ▸ hy))
  have hs : ContDiffAt ℝ ∞ (fun r => star (h r)) x :=
    (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contDiffAt.comp x hh
  exact (hs.mul (contDiff_conjTurn.contDiffAt.comp x (hσ.comp x
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hxV))))).congr_of_eventuallyEq heq

/-- The components of a tangent vector in two charts. -/
theorem components_of_isLift {V : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j V ψ)
    (hx : x ∈ V) (v : TangentSpace (𝓡 3) (A.chart i x)) :
    components A j (ψ x) v = fderiv ℝ ψ x (components A i x v) :=
  components_change (isRegularPoint_of_mem (hl.2.1 hx)) (isRegularPoint_of_mem (hl.2.2.1 hx))
    ((hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hx)).differentiableAt (by simp)) rfl
    (eventually_of_mem (hl.1.mem_nhds hx) fun r hr => hl.2.2.2.2 r hr) v

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {B b : FrameOneForm A}

/-- **The reading of a one-form.** -/
theorem turn_mul_skewOf_read (hb : P.IsOneForm b) (hx : x ∈ A.domain i) (hU : A.chart i x ∈ U)
    (a : Fin 3) : σ.turn i x * skewOf (σ.read e b a ⟨A.chart i x, hU⟩) =
      (∑ μ, components A i x (e.toFun a (A.chart i x)) μ • b i x μ) * σ.turn i x := by
  obtain ⟨hp, hy, he⟩ := piece_mem L ⟨_, hU⟩
  unfold read
  generalize piece L ⟨_, hU⟩ = p, point L ⟨_, hU⟩ = y at *
  obtain ⟨V, ψ, h, hl, hxV, rfl, -, hh, -⟩ := σ.exists_turn_eventuallyEq hx hp hy he.symm
  obtain ⟨-, hf, hhx⟩ := hh.self_of_nhds
  obtain ⟨q, hq⟩ := exists_lifts (hhx ▸ isRotation_lift P hl hxV hf)
  have hv : components A p.1 (ψ x) (e.toFun a (A.chart p.1 (ψ x))) =
      fderiv ℝ ψ x (components A i x (e.toFun a (A.chart i x))) :=
    (congrArg (fun m => components A p.1 (ψ x) (e.toFun a m)) he).trans
      (components_of_isLift hl hxV _)
  rw [hv]
  set c := components A i x (e.toFun a (A.chart i x))
  have hlaw : (∑ ν, fderiv ℝ ψ x c ν • b p.1 (ψ x) ν) * h x = h x * ∑ μ, c μ • b i x μ := by
    rw [sum_fderiv_smul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, hhx, hb.2.2.2 _ _ _ _ hl x hxV hf]
  rw [σ.turn_eq hx hp hy he.symm, ← hhx, mul_assoc, conjTurn_mul_skewOf_sum
    (σ.norm_eq_one p hp _ hy) _ (hb.2.2.1 _ _), ← mul_assoc, ← mul_assoc,
    ← mul_one (∑ ν, fderiv ℝ ψ x c ν • b p.1 (ψ x) ν), ← (lifts_star hq).2, ← mul_assoc _ (h x),
    hlaw, ← mul_assoc, ← mul_assoc, star_mul_self_of_lifts hq, one_mul]

/-- **The reading of a connection.** -/
theorem fderiv_turn (hB : P.IsConnection B) (hx : x ∈ A.domain i) (hU : A.chart i x ∈ U)
    (a : Fin 3) : fderiv ℝ (σ.turn i) x (components A i x (e.toFun a (A.chart i x))) =
      σ.turn i x * skewOf (σ.form e B a ⟨A.chart i x, hU⟩) -
        (∑ μ, components A i x (e.toFun a (A.chart i x)) μ • B i x μ) * σ.turn i x := by
  obtain ⟨hp, hy, he⟩ := piece_mem L ⟨_, hU⟩
  unfold form read
  generalize piece L ⟨_, hU⟩ = p, point L ⟨_, hU⟩ = y at *
  obtain ⟨V, ψ, h, hl, hxV, rfl, hhd, hh, heq⟩ := σ.exists_turn_eventuallyEq hx hp hy he.symm
  obtain ⟨-, hf, hhx⟩ := hh.self_of_nhds
  have hv : components A p.1 (ψ x) (e.toFun a (A.chart p.1 (ψ x))) =
      fderiv ℝ ψ x (components A i x (e.toFun a (A.chart i x))) :=
    (congrArg (fun m => components A p.1 (ψ x) (e.toFun a m)) he).trans
      (components_of_isLift hl hxV _)
  rw [hv]
  set c := components A i x (e.toFun a (A.chart i x))
  have hpo := (L.isOpen_piece p hp).1.mem_nhds hy
  have hσ : DifferentiableAt ℝ (σ.toFun p) (ψ x) :=
    ((σ.contDiffOn_toFun p hp).contDiffAt hpo).differentiableAt (by simp)
  have hψ : DifferentiableAt ℝ ψ x :=
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hxV)).differentiableAt (by simp)
  have hu := unit_mul_star (σ.norm_eq_one p hp _ hy)
  have hre := re_star_mul_fderiv hσ (eventually_of_mem hpo (σ.norm_eq_one p hp)) (fderiv ℝ ψ x c)
  have hR := fderiv_conjTurn (g := fun r => σ.toFun p (ψ r)) (hσ.comp x hψ) (v := c) hre
    (β := 0) rfl (by
      rw [← mul_assoc, hu.1, one_mul, zero_mul, sub_zero]
      exact congrArg (fun T : Coord 3 →L[ℝ] ℍ[ℝ] => T c) (fderiv_comp x hσ hψ))
  rw [map_zero, zero_mul, sub_zero] at hR
  have hlaw : (∑ ν, fderiv ℝ ψ x c ν • B p.1 (ψ x) ν) * h x =
      h x * (∑ μ, c μ • B i x μ) - fderiv ℝ h x c := by
    rw [sum_fderiv_smul, Finset.sum_mul, Finset.mul_sum, fderiv_eq_sum_pderiv,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_mul_assoc, connection_law hB hl hh, mul_smul_comm, smul_sub]
  have hd : fderiv ℝ (σ.turn i) x c = star (h x) * (conjTurn (σ.toFun p (ψ x)) *
      skewOf (star (σ.toFun p (ψ x)) * fderiv ℝ (σ.toFun p) (ψ x) (fderiv ℝ ψ x c))) +
        star (fderiv ℝ h x c) * conjTurn (σ.toFun p (ψ x)) := by
    have h1 := ((starL' ℝ : End3 ≃L[ℝ] End3).hasFDerivAt (x := h x)).comp x
      (hhd.differentiableAt (by simp)).hasFDerivAt
    have h2 : DifferentiableAt ℝ (fun r => conjTurn (σ.toFun p (ψ r))) x :=
      (contDiff_conjTurn.differentiable (by simp) _).comp x (hσ.comp x hψ)
    have h3 := heq.fderiv_eq.trans (h1.mul' h2.hasFDerivAt).fderiv
    rw [h3, ← hR]
    rfl
  have hD : fderiv ℝ h x c = h x * (∑ μ, c μ • B i x μ) -
      (∑ ν, fderiv ℝ ψ x c ν • B p.1 (ψ x) ν) * h x := by rw [hlaw, sub_sub_cancel]
  have hsk : ∀ (j : A.Index) (z c : Coord 3), star (∑ μ, c μ • B j z μ) = -∑ μ, c μ • B j z μ :=
    fun j z c => by
      rw [star_sum_end3, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun μ _ => by rw [star_smul_end3, hB.2.2.1, smul_neg]
  rw [hd, map_add, σ.turn_eq hx hp hy he.symm, ← hhx, hD, star_sub_end3, star_mul, star_mul, hsk,
    hsk, mul_add, mul_assoc (star (h x)) (conjTurn _) (skewOf (_ * _ * _)),
    conjTurn_mul_skewOf_sum (σ.norm_eq_one p hp _ hy) _ (hB.2.2.1 _ _)]
  noncomm_ring

end LiftFrame

end FurtherProofs.InstantonKnot
