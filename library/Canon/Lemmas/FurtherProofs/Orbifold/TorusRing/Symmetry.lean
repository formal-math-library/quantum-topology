/-
Symmetries of the product of an odd torus and the circle.
-/
import Canon.Lemmas.Manifold.TorusDeRham
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.ChangedTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Slices
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Inner
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SliceAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.FlatConnections

/-!
# Symmetries of the product of an odd torus and the circle

The automorphisms of the bundle which are gauge transformations over both halves of the circle act
on the flat connections.  They act freely, up to gauge transformations, and there is one orbit.

## Main definitions

* `FurtherProofs.Orbifold.TorusRing.slice`: the three-torus as an orbifold.
* `FurtherProofs.Orbifold.TorusRing.angle`: its projection to the circle.
* `FurtherProofs.Orbifold.TorusRing.group`: these automorphisms.

## Main results

* `FurtherProofs.Orbifold.TorusRing.isSymmetryGroup_group`: the action is free.
* `FurtherProofs.Orbifold.TorusRing.nonempty_unique_orbit`: there is one orbit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj isLocalHomeomorph_proj)

noncomputable section

namespace FurtherProofs.Orbifold.TorusRing

attribute [local instance] plainSpace

/-- The three-torus as an orbifold. -/
abbrev slice : SliceDatum (𝓡 3) := plainSlice datum

/-- The projection of the three-torus to the circle, which turns the first direction round. -/
def angle (x : FlatTorus 3) : Circle := (AddCircle.toCircle (x 0 : AddCircle (1 : ℝ)))⁻¹

theorem angle_proj (y : EuclideanSpace ℝ (Fin 3)) :
    angle (proj y) = Circle.exp (-(2 * Real.pi * y 0)) := by
  rw [Circle.exp_neg, angle]
  congr 1
  refine (AddCircle.toCircle_apply_mk (y 0)).trans ?_
  rw [div_one]

/-- The automorphisms which are gauge transformations over both halves of the circle. -/
def group : Subgroup (slice.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
  slice.bundle.innerOver {x | (angle x : ℂ).re ≠ 0}

private theorem re_angle_pos {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 ∈ Ioo (-4⁻¹ : ℝ) 4⁻¹) :
    0 < (angle (proj y) : ℂ).re := by
  rw [angle_proj, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have h1 := mul_lt_mul_of_pos_left hy.1 Real.pi_pos
  have h2 := mul_lt_mul_of_pos_left hy.2 Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- **The automorphisms act freely** on the flat connections, up to gauge transformations. -/
theorem isSymmetryGroup_group : slice.IsSymmetryGroup group where
  le_automorphisms _ hU := hU.1
  innerAutomorphisms_le := by
    rintro K ⟨v, hv, hK⟩
    exact ⟨slice.bundle.innerAutomorphisms_le ⟨v, hv, hK⟩, v, fun x _ =>
      ⟨hv.1.isSmoothAt x, hv.2 x, hK x⟩⟩
  isFreeSymmetry {U c} h hU := by
    refine ⟨fun A _ x => ?_, fun {B} hB he => ?_⟩
    · rw [isPlain_plainSlice.ofTerm_toFun, isPlain_plainSlice.ofTerm_toFun]
      exact (map_zero _).symm
    · obtain ⟨hU, v, hv⟩ := hU
      have h1 := isCritical_plainSlice.1 hB
      let R : Set slice.Slice :=
        proj '' {y : EuclideanSpace ℝ (Fin 3) | y 0 ∈ Ioo (-4⁻¹ : ℝ) 4⁻¹}
      refine h.isInner_of_isGaugeEquivalent (R := R) ?_ ?_ ⟨hU, v, ?_⟩ hB.1 ?_ he
      · exact Manifold.FlatTorus.isOpenQuotientMap_proj.isOpenMap _
          (isOpen_Ioo.preimage (by fun_prop))
      · exact ⟨_, 0, by norm_num, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hv _ (re_angle_pos hy).ne'
      · rintro f hf _ ⟨y, hy, rfl⟩
        exact eq_zero_of_covForm h1.1 (fun i j x => h1.curvature_eq_zero rfl i j)
          (fun y hy => hf _ ⟨y, hy, rfl⟩) hy

/-- A function which the periods keep up to a sign, made periodic.  It jumps where the first
coordinate is `-1/4`. -/
private theorem exists_section {u : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} (hu : ∀ y, ‖u y‖ = 1)
    (h1 : ∀ y, u (y + EuclideanSpace.single 1 1) = u y)
    (h2 : ∀ y, u (y + EuclideanSpace.single 2 1) = u y)
    (h0 : (∀ y, u (y + EuclideanSpace.single 0 1) = u y) ∨
      ∀ y, u (y + EuclideanSpace.single 0 1) = -u y) :
    ∃ v : FlatTorus 3 → ℍ[ℝ], (∀ x, ‖v x‖ = 1) ∧ (∀ y, v (proj y) = u y ∨ v (proj y) = -u y) ∧
      ∀ y, (angle (proj y) : ℂ).re ≠ 0 →
        (∀ᶠ z in 𝓝 y, v (proj z) = u z) ∨ ∀ᶠ z in 𝓝 y, v (proj z) = -u z := by
  obtain ⟨ε, h0⟩ : ∃ ε : ℤˣ, ∀ y, u (y + EuclideanSpace.single 0 1) = (ε : ℤ) • u y :=
    h0.elim (fun h => ⟨1, by simp [h]⟩) fun h => ⟨-1, by simp [h]⟩
  let n (y : EuclideanSpace ℝ (Fin 3)) : ℤ := ⌊y 0 + 4⁻¹⌋
  let w (y : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] := ((ε ^ n y : ℤˣ) : ℤ) • u y
  have hw (y) : w y = u y ∨ w y = -u y :=
    (Int.units_eq_one_or (ε ^ n y)).imp (fun h => by simp [w, h]) fun h => by simp [w, h]
  have hp (k : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
      w (y + EuclideanSpace.single k 1) = w y := by
    obtain rfl | hk := eq_or_ne k 0
    · have h3 : n (y + EuclideanSpace.single 0 1) = n y + 1 := by
        simp only [n]
        rw [← Int.floor_add_one]
        congr 1
        simp [add_right_comm]
      simp only [w]
      rw [h3, h0, smul_smul, ← Units.val_mul, zpow_add_one, mul_assoc, Int.units_mul_self, mul_one]
    · have h3 : n (y + EuclideanSpace.single k 1) = n y := by simp [n, hk.symm]
      have h4 : u (y + EuclideanSpace.single k 1) = u y := by
        fin_cases k
        exacts [(hk rfl).elim, h1 y, h2 y]
      simp only [w, h3, h4]
  have hv (y) : w (Manifold.FlatTorus.lift (proj y)) = w y :=
    Manifold.FlatTorus.eq_of_proj_eq_of_forall_add_single hp (Manifold.FlatTorus.proj_lift _)
  refine ⟨fun q => w (Manifold.FlatTorus.lift q), fun x => ?_,
    fun y => by simpa only [hv] using hw y, fun y hy => ?_⟩
  · rcases hw (Manifold.FlatTorus.lift x) with h | h <;> simp [h, hu]
  · have h3 : ∀ᶠ z in 𝓝 y, n z = n y := by
      have h4 : y 0 + 4⁻¹ ≠ n y := fun h => by
        have h5 : -(2 * Real.pi * y 0) = Real.pi / 2 - n y * (2 * Real.pi) := by
          rw [← h]
          ring
        refine hy ?_
        rw [angle_proj, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h5,
          Real.cos_sub_int_mul_two_pi, Real.cos_pi_div_two]
      have h5 : y 0 + 4⁻¹ ∈ Ioo (n y : ℝ) (n y + 1) :=
        ⟨(Int.floor_le _).lt_of_ne h4.symm, Int.lt_floor_add_one _⟩
      have h6 : Continuous fun z : EuclideanSpace ℝ (Fin 3) => z 0 + 4⁻¹ := by fun_prop
      filter_upwards [h6.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds h5)] with z hz
      exact Int.floor_eq_iff.2 ⟨hz.1.le, hz.2⟩
    simp only [hv]
    exact (Int.units_eq_one_or (ε ^ n y)).imp (fun h => h3.mono fun z hz => by simp [w, hz, h])
      fun h => h3.mono fun z hz => by simp [w, hz, h]

/-- **Each flat connection** has parallel sections near each point so that the conjugations by them
are an automorphism of the group. -/
theorem exists_mem_group {B : FlatTorus 3 → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : datum.term.IsCritical B) : ∃ U ∈ group, ∀ x, ∃ s : FlatTorus 3 → ℍ[ℝ], ∀ᶠ q in 𝓝 x,
      isHolonomy_holonomy.bundle.IsSmoothAt s q ∧ ‖s q‖ = 1 ∧
        (∀ p, U q p = s q * p * (s q)⁻¹) ∧
          ∀ i, isHolonomy_holonomy.bundle.deriv i s q + B q i * s q = 0 := by
  obtain ⟨u, hu, hu0⟩ := exists_isFixedAlong hB.1 fun i j x => hB.curvature_eq_zero rfl i j
  obtain ⟨v, hv1, hv, hvr⟩ := exists_section hu.norm_eq hu.apply_left hu.apply_right hu0
  choose U hU using fun x => exists_forall_eq_mul_mul_inv (hv1 x)
  have hUu (y p) : U (proj y) p = u y * p * (u y)⁻¹ := by
    rw [hU]
    rcases hv y with h | h <;> simp [h]
  have h1 (y : EuclideanSpace ℝ (Fin 3)) : ∃ s : FlatTorus 3 → ℍ[ℝ],
      (∀ᶠ z in 𝓝 y, u z = s (proj z)) ∧ ∀ᶠ q in 𝓝 (proj y),
        isHolonomy_holonomy.bundle.IsSmoothAt s q ∧ ‖s q‖ = 1 ∧
          (∀ p, U q p = s q * p * (s q)⁻¹) ∧
            ∀ i, isHolonomy_holonomy.bundle.deriv i s q + B q i * s q = 0 := by
    obtain ⟨s, hs, hus⟩ := hu.isParallelAlong y
    refine ⟨s, hus, ?_⟩
    rw [← Manifold.FlatTorus.isOpenQuotientMap_proj.map_nhds_eq, eventually_map]
    filter_upwards [hus, Manifold.FlatTorus.continuous_proj.continuousAt.eventually hs]
      with z h3 h4
    refine ⟨h4.1, h3 ▸ hu.norm_eq z, h3 ▸ hUu z, fun i => ?_⟩
    have h5 : isHolonomy_holonomy.bundle.deriv i s (proj z) + B (proj z) i * s (proj z) -
        s (proj z) * 0 = 0 := (InstantonKnot.QuaternionBundle.deriv_between hB.1
      isHolonomy_holonomy.bundle.isConnection_zero i s (proj z)).symm.trans
        (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h4.2)
    rwa [mul_zero, sub_zero] at h5
  refine ⟨U, ⟨QuaternionBundle.exists_isBundleMap_of_conj fun x => ?_, v, fun x hx =>
    ⟨?_, hv1 x, hU x⟩⟩, fun x => ?_⟩
  all_goals obtain ⟨y, rfl⟩ := Manifold.FlatTorus.proj_surjective x
  all_goals obtain ⟨s, hus, hs⟩ := h1 y
  · exact ⟨s, hs.mono fun q hq => ⟨hq.1, norm_ne_zero_iff.1 (by simp [hq.2.1]), hq.2.2.1⟩⟩
  · have h2 : (v =ᶠ[𝓝 (proj y)] s) ∨ v =ᶠ[𝓝 (proj y)] fun q => (-1 : ℝ) • s q := by
      rw [EventuallyEq, EventuallyEq, ← Manifold.FlatTorus.isOpenQuotientMap_proj.map_nhds_eq,
        eventually_map, eventually_map]
      refine (hvr y hx).imp (fun h => ?_) fun h => ?_
      · filter_upwards [h, hus] with z h3 h4 using h3.trans h4
      · filter_upwards [h, hus] with z h3 h4
        rw [h3, h4, neg_one_smul]
    rcases h2 with h2 | h2
    · exact hs.self_of_nhds.1.congr_of_eventuallyEq h2
    · exact (InstantonKnot.MetricBundle.IsSmoothAt.smul contMDiffAt_const
        hs.self_of_nhds.1).congr_of_eventuallyEq h2
  · exact ⟨s, hs⟩

/-- **Each flat connection** is carried to the connection zero by an automorphism of the group. -/
theorem exists_carry_eq_zero {B : slice.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : slice.term.IsCritical B) : ∃ U ∈ group, ∃ c, ∃ h : slice.bundle.IsTurn slice.bundle U c,
      h.carry B = 0 := by
  obtain ⟨U, hU, h1⟩ := exists_mem_group (isCritical_plainSlice.1 hB)
  obtain ⟨b, hb⟩ := hU.1
  refine ⟨U, hU, b, hb.isTurn, funext fun x => ?_⟩
  obtain ⟨s, hs⟩ := h1 x
  refine (hb.isTurn.carry_eq_gaugeTransform
    (hs.mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩)).trans (PiLp.ext fun i => ?_)
  show (s x)⁻¹ * B x i * s x + (s x)⁻¹ * isHolonomy_holonomy.bundle.deriv i s x = 0
  rw [mul_assoc, ← mul_add, add_comm, hs.self_of_nhds.2.2.2 i, mul_zero]

/-- The connection zero is flat. -/
theorem isCritical_zero : slice.term.IsCritical 0 :=
  isCritical_plainSlice.2 ⟨isHolonomy_holonomy.bundle.isConnection_zero, fun _ x =>
    (add_zero _).trans (InstantonKnot.QuaternionBundle.curvature_zero_of_form_eq_zero
      (F := isHolonomy_holonomy.bundle) (fun _ _ _ => rfl) _ _ x)⟩

/-- **The flat connections are one orbit.** -/
theorem nonempty_unique_orbit : Nonempty (Unique (slice.Orbit group)) := by
  refine ⟨⟨SliceDatum.orbit group ⟦⟨0, isCritical_zero⟩⟧⟩, fun s => ?_⟩
  obtain ⟨x, rfl⟩ := Quot.exists_rep s
  obtain ⟨B, rfl⟩ := x.exists_rep
  obtain ⟨U, hU, c, h, hB⟩ := exists_carry_eq_zero B.2
  exact Quot.sound ⟨U, hU, c, h, B, ⟨0, isCritical_zero⟩, rfl, rfl, hB⟩

end FurtherProofs.Orbifold.TorusRing
