/-
Gauge transformations and automorphisms of bifold bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Automorphism
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Forms

/-!
# Gauge equivalent connections

Gauge equivalent connections of a bifold bundle are isomorphic, by an automorphism of the bundle
which lifts to determinant one everywhere.  The square of every automorphism is of this kind.

## Main definitions

* `IsUnitSection P q`: unit quaternions in the charts, which the changes of frames carry to each
  other.
* `toGauge q`: the section of the bundle of quaternion algebras which belongs to them.

## Main results

* `IsUnitSection.isBundleIso`, `IsUnitSection.isCompatible`: the rotations under a unit section are
  an automorphism, which extends to every lift.
* `IsUnitSection.gaugeTransform_toGauge`: it acts by a gauge transformation.
* `exists_isUnitSection_of_isGaugeEquivalent`: gauge equivalent connections correspond under unit
  sections.
* `exists_isBundleIso_of_isGaugeEquivalent`: so they are isomorphic.
* `isGaugeEquivalent_of_carries`: the square of an automorphism is a gauge transformation.
-/

open scoped Manifold ContDiff Topology Quaternion
open Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (contDiff_conjTurn exists_contDiff_quaternionTurn
  imAction_apply imAction_coe isRotation_of_lifts liftsRotation_quaternionTurn quaternionTurn
  quaternionTurn_eq quaternionTurn_mul quaternionTurn_of_lifts quaternionTurn_spinValue_of_mul
  re_add_imQuaternion_vecPart)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- Unit quaternions in the charts, which the changes of frames carry to each other. -/
structure IsUnitSection (P : BifoldBundle A) (q : A.Index → Coord n → ℍ[ℝ]) : Prop where
  contDiffOn (i : A.Index) : ContDiffOn ℝ ∞ (q i) (A.domain i)
  norm_eq {i : A.Index} {x : Coord n} : x ∈ A.domain i → ‖q i x‖ = 1
  turn_eq {i j : A.Index} {x y : Coord n} : A.IsRegularPoint i x → A.IsRegularPoint j y →
    A.chart i x = A.chart j y → quaternionTurn (P.transition i j x y) (q i x) = q j y

/-- The section of the bundle of quaternion algebras which belongs to quaternions in the charts. -/
def toGauge [LindelofSpace M] [T2Space M] (q : A.Index → Coord n → ℍ[ℝ]) (p : Bifold A) : ℍ[ℝ] :=
  q (Over.index (lift p : Over A)) (Over.coord (lift p : Over A))

namespace IsUnitSection

variable {q : A.Index → Coord n → ℍ[ℝ]} (h : IsUnitSection P q)
include h

theorem liftsRotation {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    LiftsRotation (q i x) (conjTurn (q i x)) :=
  liftsRotation_conjTurn (h.norm_eq hx)

/-- The rotations under a section are an automorphism. -/
theorem isBundleIso : P.IsBundleIso P fun i x => conjTurn (q i x) := by
  refine ⟨fun i => contDiff_conjTurn.comp_contDiffOn (h.contDiffOn i),
    fun i x hx => isRotation_of_lifts (h.liftsRotation hx), fun i j x y hx hy e => ?_⟩
  have h1 := P.isRotation i j x y hx hy e
  have h2 := liftsRotation_quaternionTurn h1 (h.liftsRotation hx.1)
  rw [h.turn_eq hx hy e] at h2
  beta_reduce
  rw [eq_of_lifts (h.liftsRotation hy.1) h2, mul_assoc, h1.1, mul_one]

/-- It extends to every lift. -/
theorem isCompatible {R : Set M} (L : SpinLift P R) (T : Set M) :
    L.IsCompatible L T fun i x => conjTurn (q i x) := by
  have hd {p : A.Index × Set (Coord n)} (hp : p ∈ L.pieces) {x : Coord n} (hx : x ∈ p.2) :=
    ((L.isOpen_piece p hp).2 x hx).1
  refine ⟨fun p o x y => L.lift p o x y * q p.1 x,
    fun p hp o ho x hx y hy e _ =>
      lifts_mul (L.liftsRotation p hp o ho x hx y hy e) (h.liftsRotation (hd hp hx).1),
    fun p hp p' hp' o ho o' ho' x hx x' hx' y hy y' hy' e e₁ e₂ _ => ?_,
    fun p hp o ho V ψ hψ => ((L.continuousOn_lift p hp o ho V ψ hψ).mono
      fun z hz => ⟨hz.1, hz.2.1⟩).mul ((h.contDiffOn p.1).continuousOn.mono
        fun r hr => (hd hp hr.1.2).1)⟩
  have h1 := L.liftsRotation p hp p' hp' x hx x' hx' e
  have h2 := h.turn_eq (hd hp hx) (hd hp' hx') e
  rw [quaternionTurn_of_lifts (P.isRotation _ _ _ _ (hd hp hx) (hd hp' hx') e) h1] at h2
  beta_reduce
  rw [← h2, mul_assoc (L.lift p' o' x' y'), mul_assoc _ (star _), (unit_mul_star h1.1).2,
    mul_one, ← mul_assoc, ← mul_assoc,
    L.lift_comp p hp p' hp' o' ho' x hx x' hx' y' hy' e (e.symm.trans e₂),
    L.lift_comp p hp o ho o' ho' x hx y hy y' hy' e₁ (e₁.symm.trans e₂)]

/-- The changes of frames at singular points. -/
theorem turn_of_isFrameChange {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    {k : Coord n → End3} (H : IsFrameChange P i j U ψ k) {r : Coord n} (hr : r ∈ U) :
    quaternionTurn (k r) (q i r) = q j (ψ r) := by
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  rw [← hΛ' _ (H.isRotation hr)]
  refine eqOn_of_isFree (T := A.axes i) (f := fun x => Λ (k x) (q i x)) (g := fun x => q j (ψ x))
    H.isLift.1 ((hΛ.continuous.comp_continuousOn H.contDiffOn.continuousOn).clm_apply
      ((h.contDiffOn i).continuousOn.mono H.isLift.2.1)) ((h.contDiffOn j).continuousOn.comp
        H.isLift.2.2.2.1.continuousOn H.isLift.2.2.1) (fun x hx hf => ?_) hr
  rw [hΛ' _ (H.isRotation hx), H.apply_eq hx hf]
  exact h.turn_eq ⟨H.isLift.2.1 hx, hf⟩ ⟨H.isLift.2.2.1 hx, (isFree_iff_of_isLift H.isLift hx).2 hf⟩
    (H.isLift.2.2.2.2 x hx).symm

section Bifold

variable [LindelofSpace M] [T2Space M]

/-- The section on the manifold over the bifold. -/
theorem pullSection_toGauge (y : Over A) :
    pullSection (fun m y => quaternionTurn (rotation P m y)) (toGauge q) y =
      q y.index y.coord := by
  obtain ⟨U, ψ, k, hk, hU, hψ, hr, -⟩ :=
    exists_isFrameChange_move P (lift_mem_source y) (move_base y)
  rw [pullSection, ← hr, ← hψ]
  exact h.turn_of_isFrameChange hk hU

theorem contMDiff_over :
    ContMDiff 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y : Over A => q y.index y.coord := fun y => by
  refine (((h.contDiffOn y.index).contDiffAt ((A.isOpen_domain _).mem_nhds
    y.coord_mem)).contMDiffAt.comp y Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl] with z hz
  exact congrArg (fun i : charts A => q i z.coord) hz

end Bifold

end IsUnitSection

/-- **The squares of automorphisms** are given by unit sections. -/
theorem exists_isUnitSection_of_isBundleIso {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ) :
    ∃ q, IsUnitSection P q ∧ ∀ i, ∀ x ∈ A.domain i, conjTurn (q i x) = τ i x * τ i x := by
  let e (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k 1
  let σ (T : End3) : ℍ[ℝ] :=
    (2⁻¹ : ℝ) • (1 + ∑ k, imQuaternionCLM (T (e k)) * star (imQuaternion (e k))) - 1
  have hσ : ContDiff ℝ ∞ σ := ((contDiff_const.add (ContDiff.sum fun k _ =>
    ((imQuaternionCLM.comp (ContinuousLinearMap.apply ℝ _ (e k))).contDiff.mul
      contDiff_const))).const_smul _).sub contDiff_const
  have hσ' {p : ℍ[ℝ]} {T : End3} (h : LiftsRotation p T) : σ T = p * p := by
    have hn : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, h.1, one_mul]
    have h1 (k : Fin 3) : imQuaternionCLM (T (e k)) = p * imQuaternion (e k) * star p := h.2 _
    simp only [σ, h1]
    ext
    · simp [e, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, im_re, im_imI, im_imJ, im_imK]
      linear_combination (2⁻¹ : ℝ) * hn
    all_goals
      simp [e, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, im_re, im_imI, im_imJ, im_imK]
      ring
  refine ⟨fun i x => σ (τ i x), ⟨fun i => hσ.comp_contDiffOn (hτ.1 i), fun {i x} hx => ?_,
    fun {i j x y} hx hy e => ?_⟩, fun i x hx => ?_⟩
  · obtain ⟨p, hp⟩ := exists_lifts (hτ.2.1 i x hx)
    rw [hσ' hp, norm_mul, hp.1, one_mul]
  · obtain ⟨p, hp⟩ := exists_lifts (hτ.2.1 i x hx.1)
    have hT := P.isRotation i j x y hx hy e
    have h1 := liftsRotation_quaternionTurn hT hp
    rw [hτ.2.2 i j x y hx hy e, mul_assoc, mul_star_of_isRotation hT, mul_one] at h1
    rw [hσ' hp, hσ' h1, quaternionTurn_mul]
  · obtain ⟨p, hp⟩ := exists_lifts (hτ.2.1 i x hx)
    beta_reduce
    rw [hσ' hp]
    exact eq_of_lifts (liftsRotation_conjTurn (by rw [norm_mul, hp.1, one_mul])) (lifts_mul hp hp)

section Bifold

variable [LindelofSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B C C' C'' : FrameOneForm A} (hB : P.IsConnection B)
  {q : A.Index → Coord n → ℍ[ℝ]} {u : Bifold A → ℍ[ℝ]}

private theorem read_over (k : (overFrame g hA).Index) (f : Over A → ℍ[ℝ]) :
    (overQuaternions g hA hB).read k f = f :=
  funext fun y => congrArg (fun e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => e (f y)) (turn_overQuaternions g hA hB k y)

/-- The smooth sections on the manifold over the bifold are the smooth functions. -/
theorem isSmooth_overQuaternions_iff {f : Over A → ℍ[ℝ]} :
    (overQuaternions g hA hB).IsSmooth f ↔ ContMDiff 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ]) ∞ f := by
  refine InstantonKnot.MetricBundle.isSmooth_iff.trans (forall_congr' fun y => ?_)
  rw [InstantonKnot.MetricBundle.isSmoothAt_iff ((overFrame g hA).mem_source_index y),
    read_over]

namespace IsUnitSection

variable (h : IsUnitSection P q)
include h

theorem toGauge_mem_gaugeGroup : toGauge q ∈ (quaternionBundle g ho hA hB).gaugeGroup := by
  refine ⟨((isInvariant_overQuaternions g ho hA hB).isSmooth_quaternionBundle _).2 ?_,
    fun p => h.norm_eq (Over.coord_mem _)⟩
  rw [isSmooth_overQuaternions_iff, funext h.pullSection_toGauge]
  exact h.contMDiff_over

/-- **Unit sections act by gauge transformations.** -/
theorem gaugeTransform_toGauge (hC : P.IsConnection C) (hC' : P.IsConnection C')
    (hc : Carries (fun i x => conjTurn (q i x)) C C') :
    (quaternionBundle g ho hA hB).gaugeTransform (toGauge q) (toForm g hA (C' - B)) =
      toForm g hA (C - B) := by
  have hu := h.toGauge_mem_gaugeGroup g ho hA hB
  funext p
  refine ((isInvariant_overQuaternions g ho hA hB).gaugeTransform_quaternionBundle _ hu.1
    (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu p) _).trans ?_
  rw [funext h.pullSection_toGauge, pullForm_toForm g ho hA (isOneForm_sub hC' hB)]
  refine congrFun (InstantonKnot.Official.gaugeTransform_toForm (I := 𝓘(ℝ, Coord n)) (overMetric g)
    (isOriented_overAtlas A) (fun i => hA i.1) (isConnection_overForm hB) (isConnection_overForm hC)
      (isConnection_overForm hC') (τ := fun i x => conjTurn (q i.1 x)) (fun i => hc i.1)
        ((isSmooth_overQuaternions_iff g hA hB).2 h.contMDiff_over) fun k y hy => ?_) (lift p)
  have h1 := ConvexCharts.inv_spec hy
  have h2 : y.index = k.1 := (congrArg Over.index h1.2).symm.trans (Over.index_mk _ _)
  have h3 : y.coord = ConvexCharts.inv (overAtlas A) k.1 y :=
    (congrArg Over.coord h1.2).symm.trans (Over.coord_mk h1.1)
  have h4 := congrFun (read_over g hA hB k fun y => q y.index y.coord) y
  exact Eq.subst (motive := fun p => LiftsRotation p _) h4.symm (Eq.subst
    (motive := LiftsRotation _) (congrArg₂ (fun (i : charts A) x => conjTurn (q i x)) h2 h3)
      (h.liftsRotation y.coord_mem))

end IsUnitSection

/-- **Gauge transformations** are unit sections. -/
theorem exists_isUnitSection_of_mem_gaugeGroup
    (hu : u ∈ (quaternionBundle g ho hA hB).gaugeGroup) :
    ∃ q, IsUnitSection P q ∧ toGauge q = u := by
  have ha := isZeroForm_ofSection g ho hA hB hu.1
  have hre (h : End3) (p : ℍ[ℝ]) : (quaternionTurn h p).re = p.re := by
    by_cases hh : IsRotation h
    · rw [quaternionTurn_eq hh, imAction_apply, Quaternion.re_add, im_re, add_zero]
      rfl
    · rw [quaternionTurn, dif_neg hh]
      rfl
  have hcoe {h : End3} (hh : IsRotation h) (c : ℝ) : quaternionTurn h (c : ℍ[ℝ]) = c := by
    rw [quaternionTurn_eq hh, imAction_coe, add_zero]
    rfl
  have hc (i : A.Index) : ContDiffOn ℝ ∞ (fun x => ((u (A.chart i x)).re : ℍ[ℝ])) (A.domain i) := by
    intro x hx
    obtain ⟨V, t, ht, hV, -, -⟩ := exists_isFrameChange_toChosen P hx
    have h1 := (isSmooth_overQuaternions_iff g hA hB).1
      (((isInvariant_overQuaternions g ho hA hB).isSmooth_quaternionBundle _).1 hu.1)
    have h2 := (h1.contMDiffAt.comp x (((Over.contMDiffOn_mk (chosen i x).index).contMDiffAt
      ((A.isOpen_domain _).mem_nhds (ht.isLift.2.2.1 hV))).comp x
        (ht.contDiffAt hV).contMDiffAt)).contDiffAt
    refine ((h2.sub ((imQuaternionCLM.comp vecPartCLM).contDiff.contDiffAt.comp x
      h2)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [ht.isLift.1.mem_nhds hV] with y hy
    have h3 : (pullSection (fun m y => quaternionTurn (rotation P m y)) u
        (Over.mk (chosen i x).index (toChosen i x y))).re = (u (A.chart i y)).re :=
      (hre _ _).trans (congrArg (fun p => (u p).re) (proj_mk_of_isLift ht.isLift hy))
    rw [← h3]
    exact eq_sub_of_add_eq (re_add_imQuaternion_vecPart _)
  refine ⟨fun i x => (u (A.chart i x)).re + spinValue (ofSection P u i x),
    ⟨fun i => (hc i).add (spinCLM.contDiff.comp_contDiffOn (ha.1 i)), fun {i x} hx => ?_,
      fun {i j x y} hx hy e => ?_⟩, funext fun p => ?_⟩
  · obtain ⟨V, t, ht, hV, htx, htc⟩ := exists_isFrameChange_toChosen P hx
    have hT := htc ▸ ht.isRotation hV
    have h1 : skewOf (u (A.chart i x)) * turnChosen P i x =
        turnChosen P i x * ofSection P u i x := by
      rw [ofSection, if_pos hx, ← mul_assoc, ← mul_assoc, mul_star_of_isRotation hT, one_mul]
    rw [← (quaternionTurn (turnChosen P i x)).norm_map, map_add, hcoe hT,
      quaternionTurn_spinValue_of_mul hT (ha.2.2.1 i x) h1, spinValue_skewOf,
      re_add_imQuaternion_vecPart]
    exact hu.2 _
  · obtain ⟨U, ψ, hU, hxU, hUd, hψ, hm, hs, hp⟩ := A.exists_lift i j x hx.1 y hy.1 e
    have h1 := ha.2.2.2 i j U ψ ⟨hU, hUd, hm, hs, hp⟩ x hxU hx.2
    have hT := P.isRotation i j x y hx hy e
    rw [hψ] at h1
    rw [map_add, hcoe hT, quaternionTurn_spinValue_of_mul hT (ha.2.2.1 i x) h1, e]
  · rw [toGauge, ofSection, if_pos (Over.coord_mem _), turnChosen_index_coord, star_one, one_mul,
      mul_one, spinValue_skewOf, chart_coord, proj_lift, re_add_imQuaternion_vecPart]

/-- **Gauge equivalent connections** correspond under a unit section. -/
theorem exists_isUnitSection_of_isGaugeEquivalent (hC : P.IsConnection C)
    (hC' : P.IsConnection C') (h : (quaternionBundle g ho hA hB).IsGaugeEquivalent
      (toForm g hA (C - B)) (toForm g hA (C' - B))) :
    ∃ q, IsUnitSection P q ∧ Carries (fun i x => conjTurn (q i x)) C C' := by
  obtain ⟨u, hu, hu'⟩ := h.symm
  obtain ⟨q, hq, rfl⟩ := exists_isUnitSection_of_mem_gaugeGroup g ho hA hB hu
  have h1 := carries_carriedForm (B := C) hq.isBundleIso
  have h2 := isConnection_carriedForm hq.isBundleIso hC
  refine ⟨q, hq, ?_⟩
  have h3 : toForm g hA (carriedForm (fun i x => conjTurn (q i x)) C - B) =
      toForm g hA (C' - B) := by
    funext p
    ext i : 1
    have hp := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu p
    have h4 := congrArg (fun a : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ] => a p i)
      ((hq.gaugeTransform_toGauge g ho hA hB hC h2 h1).trans hu'.symm)
    simp only [QuaternionBundle.gaugeTransform_apply, add_left_inj] at h4
    exact mul_left_cancel₀ (inv_ne_zero hp) (mul_right_cancel₀ hp h4)
  have h4 := congrArg (ofForm g hA P) h3
  rw [ofForm_toForm g hA (isOneForm_sub h2 hB), ofForm_toForm g hA (isOneForm_sub hC' hB),
    sub_left_inj] at h4
  exact h4 ▸ h1

/-- **Gauge equivalent connections** are isomorphic, by an automorphism which lifts to determinant
one.  All connections which it carries to each other are gauge equivalent. -/
theorem exists_isBundleIso_of_isGaugeEquivalent (hC : P.IsConnection C)
    (hC' : P.IsConnection C') (h : (quaternionBundle g ho hA hB).IsGaugeEquivalent
      (toForm g hA (C - B)) (toForm g hA (C' - B))) :
    ∃ τ, P.IsBundleIso P τ ∧ Carries τ C C' ∧
      (∀ (R T : Set M) (L : SpinLift P R), L.IsCompatible L T τ) ∧
      ∀ D D', P.IsConnection D → P.IsConnection D' → Carries τ D D' →
        (quaternionBundle g ho hA hB).IsGaugeEquivalent
          (toForm g hA (D - B)) (toForm g hA (D' - B)) := by
  obtain ⟨q, hq, hc⟩ := exists_isUnitSection_of_isGaugeEquivalent g ho hA hB hC hC' h
  exact ⟨_, hq.isBundleIso, hc, fun R T L => hq.isCompatible L T, fun D D' hD hD' hc =>
    .symm ⟨_, hq.toGauge_mem_gaugeGroup g ho hA hB,
      hq.gaugeTransform_toGauge g ho hA hB hD hD' hc⟩⟩

/-- **The square of an automorphism** is a gauge transformation. -/
theorem isGaugeEquivalent_of_carries {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ)
    (hC : P.IsConnection C) (hC'' : P.IsConnection C'') (h : Carries τ C C')
    (h' : Carries τ C' C'') :
    (quaternionBundle g ho hA hB).IsGaugeEquivalent
      (toForm g hA (C - B)) (toForm g hA (C'' - B)) := by
  obtain ⟨q, hq, hqτ⟩ := exists_isUnitSection_of_isBundleIso hτ
  refine .symm ⟨_, hq.toGauge_mem_gaugeGroup g ho hA hB,
    hq.gaugeTransform_toGauge g ho hA hB hC hC'' fun i x hx μ => ?_⟩
  have h1 : (fun x => conjTurn (q i x)) =ᶠ[𝓝 x] fun x => τ i x * τ i x :=
    eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) (hqτ i)
  beta_reduce
  rw [pderiv, h1.fderiv_eq, hqτ i x hx]
  exact BifoldConnection.carries_trans hτ.1 hτ.1 h h' i x hx μ

end Bifold

end FurtherProofs.Orbifold.Official
