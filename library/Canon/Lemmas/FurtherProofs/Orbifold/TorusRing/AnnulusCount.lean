/-
The number of flat connections over annuli over odd tori.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DefectMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.CylindricalZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.RegularFlat
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Collared
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ParallelForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ComplexSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Static
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricFields
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.UnperturbedCounts
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.Annulus

/-!
# Counts on annuli

Over the product of an odd torus and an annulus each anti-self-dual connection which is isolated is
flat.  The flat connections are one orbit of the automorphisms which are gauge transformations over
both halves of the circle.  So there is one, and its sign is one, because the linearised equation is
complex linear for the area form of the torus.

## Main result

* `FurtherProofs.Orbifold.TorusRing.exists_isOrbitCount_annulus`: **the number of solutions** on
  the annulus is one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter
open Manifold (FlatTorus)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.TorusRing

open InstantonKnot (fieldForm pathForm turnForm)
open Join (areaForm noSymmetry)

/-- Sections which do not depend on the time. -/
private theorem deriv_comp_snd {s : FlatTorus 3 → ℍ[ℝ]} {p : ℝ × FlatTorus 3}
    (hs : isHolonomy_holonomy.bundle.IsSmoothAt s p.2) (i : Fin 4) :
    bentBundle.deriv i (fun q => s q.2) p =
      ∑ j : Fin 3, bend p i j.succ • isHolonomy_holonomy.bundle.deriv j s p.2 := by
  have h1 := (InstantonKnot.QuaternionBundle.isSmoothAt_comp_snd hs).isDiffAt
  rw [deriv_bentBundle, Fin.sum_univ_succ,
    show isHolonomy_holonomy.bundle.cylinder.deriv 0 _ p = 0 from
      (InstantonKnot.MetricBundle.cylinder_deriv_zero h1).trans (deriv_const p.1 (s p.2)),
    smul_zero, zero_add]
  exact Finset.sum_congr rfl fun j _ => congrArg (bend p i j.succ • ·)
    (InstantonKnot.MetricBundle.cylinder_deriv_succ h1 j)

/-- The components of one-forms in the turned frames. -/
private abbrev bent (A : ℝ × FlatTorus 3 → FormSpace) : ℝ × FlatTorus 3 → FormSpace :=
  turnForm bend (fun _ => .refl ℝ ℍ[ℝ]) A

private theorem bent_apply (A : ℝ × FlatTorus 3 → FormSpace) (p : ℝ × FlatTorus 3) (i : Fin 4) :
    bent A p i = ∑ l, bend p i l • A p l := rfl

private theorem exists_signs (p : ℝ × FlatTorus 3) :
    ∃ ε : Fin 4 → ℝ, (∀ i, ε i * ε i = 1) ∧ bend p = Matrix.diagonal ε := by
  obtain ⟨ε, h, h1⟩ := exists_bend_eq p
  exact ⟨_, fun i => by fin_cases i <;> simp [h], h1⟩

private theorem bent_bent (A : ℝ × FlatTorus 3 → FormSpace) : bent (bent A) = A := by
  funext p
  refine PiLp.ext fun i => ?_
  obtain ⟨ε, h1, h2⟩ := exists_signs p
  simp [bent_apply, h2, Matrix.diagonal_apply, smul_smul, h1]

/-- **Flat connections over the bent cylinder** do not depend on the time, up to a gauge
transformation. -/
private theorem exists_isGaugeEquivalent_bent {A : ℝ × FlatTorus 3 → FormSpace}
    (hA : bentBundle.IsConnection A) (h0 : ∀ i j p, bentBundle.curvature A i j p = 0) :
    ∃ B, datum.term.IsCritical B ∧
      bentBundle.IsGaugeEquivalent A (bent (pathForm fun _ => B)) := by
  have h1 : isHolonomy_holonomy.bundle.cylinder.IsConnection (bent A) := by
    have h1 : bentBundle.IsConnection (bent (bent A)) :=
      (congrArg bentBundle.IsConnection (bent_bent A)).mpr hA
    refine InstantonKnot.QuaternionBundle.isConnection_iff.2 fun k => ?_
    rw [← isHolonomy_holonomy.bundle.cylinder.localForm_regauge bend_mem measurable_bend
      (fun _ => .refl ℝ ℍ[ℝ]) isHolonomy_holonomy.bundle.cylinder.measurable_turn
        (fun _ _ _ => rfl) (bent A) k]
    exact InstantonKnot.QuaternionBundle.isConnection_iff.1 h1 k
  have h2 (i j : Fin 4) (p : ℝ × FlatTorus 3) :
      isHolonomy_holonomy.bundle.cylinder.curvature (bent A) i j p = 0 := by
    obtain ⟨ε, h2, h3⟩ := exists_signs p
    have h4 := (isHolonomy_holonomy.bundle.cylinder.curvature_regauge bend_mem measurable_bend
      (fun _ => .refl ℝ ℍ[ℝ]) isHolonomy_holonomy.bundle.cylinder.measurable_turn
        (fun _ _ _ => rfl) (bent A) i j p).symm.trans
          ((congrArg (fun A => bentBundle.curvature A i j p) (bent_bent A)).trans (h0 i j p))
    have h5 : (ε i * ε j) • isHolonomy_holonomy.bundle.cylinder.curvature (bent A) i j p = 0 := by
      simpa [h3, Matrix.diagonal_apply] using h4
    exact (smul_eq_zero.1 h5).resolve_left (mul_ne_zero (left_ne_zero_of_mul_eq_one (h2 i))
      (left_ne_zero_of_mul_eq_one (h2 j)))
  have h3 : isHolonomy_holonomy.bundle.sliceEnergy (bent A) = 0 := by
    funext t
    simp [InstantonKnot.QuaternionBundle.sliceEnergy, h2]
  have h4 : (0 : InstantonKnot.SliceTerm isHolonomy_holonomy.bundle).IsInstanton (bent A) :=
    ⟨⟨h1, fun t _ y i => (add_zero _).trans (by
      simp [InstantonKnot.QuaternionBundle.selfDualCurvature, PropertyP.selfDual, h2])⟩, by
        rw [h3]
        exact MeasureTheory.integrable_zero _ _ _⟩
  obtain ⟨B, hB, u, hu, h5⟩ := h4.exists_constant (by simp [h3])
  refine ⟨B, hB, u, hu, funext fun p => PiLp.ext fun i => ?_⟩
  rw [InstantonKnot.QuaternionBundle.gaugeTransform_apply, deriv_bentBundle, bent_apply, ← h5,
    show A p i = ∑ l, bend p i l • bent A p l from
      (congrArg (fun A : ℝ × FlatTorus 3 → FormSpace => A p i) (bent_bent A)).symm]
  simp only [InstantonKnot.QuaternionBundle.gaugeTransform_apply, smul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- The product as a manifold. -/
local instance : OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × FlatTorus 3) := plainSpace _ _

local instance : MeasurableSpace (ℝ × FlatTorus 3) := borel _

local instance : BorelSpace (ℝ × FlatTorus 3) := ⟨rfl⟩

private theorem re_angle_mirror (x : FlatTorus 3) :
    (angle (mirror x) : ℂ).re = -(angle x : ℂ).re := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
  rw [mirror_proj, angle_proj, angle_proj, Circle.coe_exp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_neg,
    ← Real.cos_pi_sub]
  congr 1
  simp
  ring

/-- The ends. -/
private abbrev ends : (plainQuaternions bentBundle).Ends (Bordism.slice ringSlices noSlices)
    (Bordism.endSign (Empty ⊕ (Unit ⊕ Unit)) (Empty ⊕ Empty)) :=
  annulusModel.ends

/-- The symmetries at the ends. -/
abbrev ringSymmetries : ∀ i, (ringSlices i).Symmetry :=
  Sum.rec noSymmetry (Sum.rec (fun _ => symmetry) fun _ => symmetry)

/-- There are no outgoing ends. -/
abbrev noSymmetries : ∀ k, (noSlices k).Symmetry := Sum.rec noSymmetry noSymmetry

/-- The groups at the ends. -/
private abbrev endGroups :
    ∀ e, Subgroup ((Bordism.slice ringSlices noSlices e).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
  Bordism.groups ringSymmetries noSymmetries

private theorem isSmoothAt_comp_snd {s : FlatTorus 3 → ℍ[ℝ]} {p : ℝ × FlatTorus 3}
    (hs : isHolonomy_holonomy.bundle.IsSmoothAt s p.2) :
    (plainQuaternions bentBundle).IsSmoothAt (fun q => s q.2) p :=
  InstantonKnot.QuaternionBundle.isSmoothAt_comp_snd hs

attribute [local instance] plainSpace in
/-- The slices of an automorphism of the group which is turned round are in the group. -/
private theorem comp_mirror_mem {U : FlatTorus 3 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ group)
    (h : ∀ x, ∃ s : FlatTorus 3 → ℍ[ℝ], ∀ᶠ q in 𝓝 x, isHolonomy_holonomy.bundle.IsSmoothAt s q ∧
      ‖s q‖ = 1 ∧ ∀ v, U q v = s q * v * (s q)⁻¹) : (fun x => U (mirror x)) ∈ group := by
  obtain ⟨-, v, hv⟩ := hU
  refine ⟨QuaternionBundle.exists_isBundleMap_of_conj fun x => ?_, fun x => v (mirror x),
    fun x hx => ?_⟩
  · obtain ⟨s, hs⟩ := h (mirror x)
    exact ⟨fun q => s (mirror q), (mirror.continuous.continuousAt.eventually hs).mono fun q hq =>
      ⟨(isSmoothAt_comp_mirror hq.1).1, norm_ne_zero_iff.1 (by simp [hq.2.1]), hq.2.2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hv (mirror x)
      ((congrArg (· ≠ 0) (re_angle_mirror x)).mpr (neg_ne_zero.2 hx))
    exact ⟨(isSmoothAt_comp_mirror h1).1, h2, h3⟩

private theorem mem_staticSymmetries {U : FlatTorus 3 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ group)
    (h : ∀ x, ∃ s : FlatTorus 3 → ℍ[ℝ], ∀ᶠ q in 𝓝 x, isHolonomy_holonomy.bundle.IsSmoothAt s q ∧
      ‖s q‖ = 1 ∧ ∀ v, U q v = s q * v * (s q)⁻¹) :
    (fun p : ℝ × FlatTorus 3 => U p.2) ∈ ends.staticSymmetries endGroups := by
  refine ⟨⟨QuaternionBundle.exists_isBundleMap_of_conj fun p => ?_, 0, ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := h p.2
    exact ⟨fun q => s q.2, (continuousAt_snd.eventually hs).mono fun q hq =>
      ⟨isSmoothAt_comp_snd hq.1, norm_ne_zero_iff.1 (by simp [hq.2.1]), hq.2.2⟩⟩
  · have h1 : symmetry.group = group := group_symmetry
    rintro ((⟨⟨⟩⟩ | _ | _) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) t -
    · show U ∈ symmetry.group
      rw [h1]
      exact hU
    · show (fun x => U (mirror x)) ∈ symmetry.group
      rw [h1]
      exact comp_mirror_mem hU h
  · rintro ((⟨⟨⟩⟩ | _ | _) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) t t' y - -
    · rfl
    · rfl

private theorem gaugeTransform_comp_snd {s : FlatTorus 3 → ℍ[ℝ]} {p : ℝ × FlatTorus 3}
    (hs : isHolonomy_holonomy.bundle.IsSmoothAt s p.2) (A : ℝ × FlatTorus 3 → FormSpace)
    (i : Fin 4) : (plainQuaternions bentBundle).gaugeTransform (fun q => s q.2) A p i =
      (s p.2)⁻¹ * A p i * s p.2 +
        (s p.2)⁻¹ * ∑ j : Fin 3, bend p i j.succ • isHolonomy_holonomy.bundle.deriv j s p.2 :=
  congrArg (fun q => (s p.2)⁻¹ * A p i * s p.2 + (s p.2)⁻¹ * q) (deriv_comp_snd hs i)

private theorem gaugeTransform_bent_eq_zero {B : FlatTorus 3 → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {s : FlatTorus 3 → ℍ[ℝ]} {p : ℝ × FlatTorus 3}
    (hs : isHolonomy_holonomy.bundle.IsSmoothAt s p.2)
    (h : ∀ i, isHolonomy_holonomy.bundle.deriv i s p.2 + B p.2 i * s p.2 = 0) :
    (plainQuaternions bentBundle).gaugeTransform (fun q => s q.2) (bent (pathForm fun _ => B)) p =
      0 := by
  refine PiLp.ext fun i => (gaugeTransform_comp_snd hs _ i).trans ?_
  rw [bent_apply, Fin.sum_univ_succ, mul_assoc, ← mul_add]
  show (s p.2)⁻¹ * ((bend p i 0 • (0 : ℍ[ℝ]) + ∑ j : Fin 3, bend p i j.succ • B p.2 j) * s p.2 +
    ∑ j : Fin 3, bend p i j.succ • isHolonomy_holonomy.bundle.deriv j s p.2) = 0
  rw [smul_zero, zero_add, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_eq_zero, mul_zero]
  intro j _
  rw [smul_mul_assoc, ← smul_add, add_comm, h j, smul_zero]

/-- **Flat connections which do not depend on the time** are carried to the connection zero. -/
private theorem areSymmetric_bent {B : FlatTorus 3 → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : datum.term.IsCritical B) : (plainQuaternions bentBundle).AreSymmetric
      (ends.symmetries endGroups) (bent (pathForm fun _ => B)) 0 := by
  obtain ⟨U, hU, h1⟩ := exists_mem_group hB
  have h2 := mem_staticSymmetries hU fun x => (h1 x).imp fun s hs => hs.mono fun q hq =>
    ⟨hq.1, hq.2.1, hq.2.2.1⟩
  obtain ⟨b, hb⟩ := ends.exists_isTurn h2
  refine ⟨_, h2.1, b, hb, funext fun p => ?_⟩
  obtain ⟨s, hs⟩ := h1 p.2
  have h3 : ∀ᶠ q in 𝓝 p, (plainQuaternions bentBundle).IsSmoothAt (fun q => s q.2) q ∧
      ‖s q.2‖ = 1 ∧ ∀ v, U q.2 v = s q.2 * v * (s q.2)⁻¹ :=
    (continuousAt_snd.eventually hs).mono fun q hq =>
      ⟨isSmoothAt_comp_snd hq.1, hq.2.1, hq.2.2.1⟩
  exact (hb.carry_eq_gaugeTransform h3).trans
    (gaugeTransform_bent_eq_zero hs.self_of_nhds.1 hs.self_of_nhds.2.2.2)

private theorem isPlain_bentBundle :
    (plainQuaternions bentBundle).toMetricBundle.IsPlain bentBundle.toMetricBundle :=
  isPlain_plainBundle bentBundle.toMetricBundle

private theorem isField_zero : (plainQuaternions bentBundle).theory.IsField 0 :=
  ⟨QuaternionBundle.isConnection_zero, 0, by simp⟩

/-- **Flat connections over the annulus** correspond under the automorphisms. -/
private theorem areSymmetric_zero {A : ℝ × FlatTorus 3 → FormSpace}
    (hA : (plainQuaternions bentBundle).theory.IsField A)
    (h0 : ∀ i j p, bentBundle.curvature A i j p = 0) :
    (plainQuaternions bentBundle).AreSymmetric (ends.symmetries endGroups) 0 A := by
  obtain ⟨B, hB, h1⟩ :=
    exists_isGaugeEquivalent_bent (isPlain_bentBundle.isConnection_iff.1 hA.1) h0
  have h2 := areSymmetric_bent hB
  have h3 : (plainQuaternions bentBundle).theory.IsField (bent (pathForm fun _ => B)) := by
    obtain ⟨U, -, b, hb, h3⟩ := h2
    exact hb.isField_carry.1 (h3 ▸ isField_zero)
  have h4 := QuaternionBundle.innerAutomorphisms_le_symmetries (W := ends) (G := endGroups) (by
    rintro ((⟨⟨⟩⟩ | _ | _) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> exact symmetry.isSymmetryGroup.innerAutomorphisms_le)
  exact ((QuaternionBundle.areSymmetric_of_isGaugeEquivalent h4 hA h3
    (isPlain_bentBundle.isGaugeEquivalent_iff.2 h1)).trans h2).symm

/-- The ends over the manifold. -/
private abbrev plainEnds : bentBundle.Ends (fun _ => datum)
    (Bordism.endSign (Empty ⊕ (Unit ⊕ Unit)) (Empty ⊕ Empty)) :=
  bentEnds side

/-- **All solutions over the annulus are regular.** -/
private theorem isRegularUpTo_plainEnds (d : ℤ) : plainEnds.IsRegularUpTo 0 d :=
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace datum.Slice)
  plainEnds.isRegularUpTo_of_hasOddOrbits hasPlaneFactor_bentFrame (fun _ _ => rfl)
    (plainEnds.isCylindrical_zero fun _ => rfl) (fun _ => isRegular_datum) (fun _ _ _ => rfl)
    (fun _ => hasOddOrbits_datum) d

/-- The equation without perturbations. -/
private def family : Family (plainQuaternions bentBundle) Unit :=
  isPlain_bentBundle.family ((0 : InstantonKnot.Perturbation bentBundle).family Unit)

private theorem isPlain_family : (family.problem fun _ _ => ()).IsPlain
    (0 : InstantonKnot.Perturbation bentBundle).problem :=
  isPlain_bentBundle.isPlain_family fun _ => rfl

private theorem plainSlice_eq : ∀ e : (Empty ⊕ (Unit ⊕ Unit)) ⊕ (Empty ⊕ Empty),
    slice = Bordism.slice ringSlices noSlices e := by
  rintro ((⟨⟨⟩⟩ | _ | _) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> rfl

private theorem isPlain_ends : ends.IsPlain plainEnds :=
  isPlain_bentBundle.isPlain_ends plainEnds plainSlice_eq

private theorem isCylindrical_family : family.IsCylindrical ends :=
  isPlain_bentBundle.isCylindrical_family plainSlice_eq
    (isRegularUpTo_plainEnds 0).isCylindrical

private theorem isRegularTo_family (x) :
    (family.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ ends.withLimits x} 1 := by
  rw [isPlain_ends.withLimits_eq isPlain_bentBundle]
  exact isPlain_family.isRegularTo isPlain_bentBundle ((isRegularUpTo_plainEnds 1).isRegularTo _)

/-- **Regular solutions are flat.** -/
private theorem curvature_eq_zero {A : ℝ × FlatTorus 3 → FormSpace} {x}
    (hA : (family.problem fun _ _ => ()).IsSolution ((), A))
    (hR : (family.problem fun _ _ => ()).IsRegular ((), A)) (hx : A ∈ ends.withLimits x)
    (i j : Fin 4) (p : ℝ × FlatTorus 3) : bentBundle.curvature A i j p = 0 := by
  rw [isPlain_ends.withLimits_eq isPlain_bentBundle] at hx
  refine InstantonKnot.QuaternionBundle.Ends.curvature_eq_zero
    (hasPlaneFactor_bentFrame.isParallelVector le_rfl) (isRegularUpTo_plainEnds 0)
      ⟨(isPlain_family.isSolution_iff isPlain_bentBundle).1 hA, hx,
        ((isPlain_family.isRegular_iff isPlain_bentBundle hA.isField.1).1 hR).hasDimension⟩ i j p

/-- The connection zero on the slices. -/
private def zeroLimit : ∀ e, {B // (Bordism.slice ringSlices noSlices e).term.IsCritical B} :=
  Sum.rec (Sum.rec (fun i => i.elim) (Sum.rec (fun _ => ⟨0, isCritical_zero⟩)
    fun _ => ⟨0, isCritical_zero⟩)) (Sum.rec (fun k => k.elim) fun k => k.elim)

private theorem liftForm_zero : liftForm (0 : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) = 0 :=
  PiLp.ext (Fin.cases rfl fun _ => rfl)

private theorem zero_mem_near : (0 : ℝ × FlatTorus 3 → FormSpace) ∈ ends.near zeroLimit :=
  ⟨0, 0, QuaternionBundle.isConnection_zero, .refl _ _, by
    rintro ((⟨⟨⟩⟩ | _ | _) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) t y - <;> exact liftForm_zero.symm⟩

private theorem curvature_zero (i j : Fin 4) (p : ℝ × FlatTorus 3) :
    bentBundle.curvature 0 i j p = 0 := by
  refine InstantonKnot.QuaternionBundle.curvature_zero_of_form_eq_zero (fun k i x => ?_) i j p
  show ∑ j, bend x i j • isHolonomy_holonomy.bundle.cylinder.form k j x = 0
  exact Finset.sum_eq_zero fun j _ => (congrArg (bend x i j • ·)
    (Fin.cases rfl (fun _ => rfl) j : isHolonomy_holonomy.bundle.cylinder.form k j x = 0)).trans
      (smul_zero _)

/-- **The connection zero** is a regular solution. -/
private theorem isRegular_zero : (family.problem fun _ _ => ()).IsSolution ((), 0) ∧
    (family.problem fun _ _ => ()).IsRegular ((), 0) := by
  have h1 := ends.near_subset _ zero_mem_near
  rw [isPlain_ends.withLimits_eq isPlain_bentBundle] at h1
  have h2 := plainEnds.isRegular_of_curvature_eq_zero hasPlaneFactor_bentFrame
    (fun _ => isParallel_cubeTorus 3) isRegularUpTo_plainEnds
      (isPlain_bentBundle.isField_iff.1 isField_zero) h1 curvature_zero
  have h3 : (plainQuaternions bentBundle).IsConnection
      (((), 0) : Unit × (ℝ × FlatTorus 3 → FormSpace)).2 := isField_zero.1
  exact ⟨(isPlain_family.isSolution_iff isPlain_bentBundle).2 h2.1,
    (isPlain_family.isRegular_iff isPlain_bentBundle h3).2 h2.2⟩

/-- The area form of the torus is parallel. -/
private theorem gradient_areaForm (hs : (MetricBundle.trivial (plainFrame bentFrame)
    ℝ).values.IsSmooth fun _ : ℝ × FlatTorus 3 => fieldForm (-PiLp.single 2 0 1)) :
    (MetricBundle.trivial (plainFrame bentFrame) ℝ).values.gradient
      (fun _ => fieldForm (-PiLp.single 2 0 1)) = 0 := by
  refine ((isPlain_bentBundle.trivial ℝ).values.gradient_eq hs).trans (funext fun p =>
    PiLp.ext fun i => (isParallel_cubeTorus 3).cylinder.deriv_values_regauge bend_mem
      measurable_bend (fun x i => ?_) i p)
  obtain ⟨ε, h1, h2⟩ := exists_bend_eq x
  have h3 : fieldForm (-PiLp.single 2 0 1) = PiLp.single 2 1 (-1) := by
    refine PiLp.ext (Fin.cases rfl fun k => ?_)
    show (-PiLp.single 2 0 1 : PiLp 2 fun _ : Fin 3 => ℝ) k = _
    fin_cases k <;> simp
  have h4 (k : Fin 3) : PropertyP.selfDualTurn (Matrix.diagonal ![ε, ε, 1, 1]) k 0 =
      if k = 0 then 1 else 0 := by
    fin_cases k <;> simp [PropertyP.selfDualTurn, PropertyP.minor, Matrix.diagonal_apply, h1]
  rw [h2, Matrix.diagonal_transpose, h3]
  simp only [PiLp.single_apply, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  refine Fin.cases neg_zero (fun k => (congrArg Neg.neg (h4 k)).trans ?_) i
  fin_cases k <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S]
  [OrbifoldSpace J S] {T : MetricFrame J S 2}

/-- **The number of solutions** on the annulus is one. -/
theorem exists_isOrbitCount_annulus {j : OpenPartialHomeomorph annulus.Space (ℝ × ℝ × S)}
    (hj : annulus.frame.IsPositive T.cylinder.cylinder j) (hs : j.source = univ)
    (h : ∀ p, IsPulledBackAt annulus.frame T.cylinder.cylinder j (fun _ => areaForm) p areaForm)
    {a : annulus.OrientingForm ringSymmetries noSymmetries}
    (ha : a.IsFrom T.cylinder.cylinder j fun _ => areaForm) {r : Empty ⊕ (Unit ⊕ Unit) → ℕ}
    {r' : Empty ⊕ Empty → ℕ} (hr : Injective r) :
    ∃ c, annulus.IsOrbitCount r r' a c ∧ ∀ s t, c s t = 1 := by
  obtain ⟨w, o, c, hw, ho, hc, h0⟩ := Bordism.exists_isOrbitCount_of_term_eq_zero
    (m := annulusModel) (P := family) rfl rfl
      ((0 : InstantonKnot.Perturbation bentBundle).family_term ()) isCylindrical_family
        isRegularTo_family a hr (r' := r') (injective_of_subsingleton r')
  have h1 (x : ℝ × FlatTorus 3) : w.toFun x = -PiLp.single 2 0 1 := by
    obtain ⟨b, hb, h1⟩ := hw.trans ha x ⟨trivial, hs.ge trivial⟩
    rw [OpenPartialHomeomorph.refl_trans] at hb
    exact hb.eq_of_norm_eq_one (h x) hj Join.isOrientingForm_areaForm (w.norm_eq_one x) (by simp)
      h1 fun i => by fin_cases i <;> simp [areaForm, PropertyP.selfDual]
  refine ⟨c, hc, fun s t => (h0 s t 0 isRegular_zero.1 isRegular_zero.2
    ⟨_, ?_, ends.near_subset _ zero_mem_near⟩ fun A hA hs hR => ?_).trans ?_⟩
  · rintro ((⟨⟨⟩⟩ | _ | _) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> exact Subsingleton.elim (α := symmetry.Orbit) _ _
  · obtain ⟨x, -, hx⟩ := hA
    exact areSymmetric_zero hs.isField (curvature_eq_zero hs hR hx)
  · obtain ⟨C, hC⟩ := exists_complexTerm ⟨0, isCritical_zero⟩
    obtain ⟨K, hK⟩ := ends.exists_isEmbedded
    have h3 := hw.isSmooth a.isOrientingForm annulusModel.agreesAlong.isPositive.symm rfl
    have h4 : (fun x => fieldForm (w.toFun x)) = fun _ : ℝ × FlatTorus 3 =>
        fieldForm (-PiLp.single 2 0 1) := funext fun x => congrArg fieldForm (h1 x)
    refine (Bordism.solutionSign_eq_prod isCylindrical_family rfl ho isField_zero isRegular_zero.2
      zero_mem_near (C := Sum.rec (Sum.rec (fun i => i.elim) (Sum.rec (fun _ => C) fun _ => C))
        (Sum.rec (fun k => k.elim) fun k => k.elim)) (by
          rintro ((⟨⟨⟩⟩ | _ | _) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> exact hC)
        (family.operator_comp_jetStructure rfl
          ((0 : InstantonKnot.Perturbation bentBundle).family_term ()) isField_zero hK h3
            (h4 ▸ gradient_areaForm (h4 ▸ h3)))).trans ?_
    simp only [Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul, mul_one]
    exact SliceDatum.NormalSigns.relativeSign_mul_self hC

end FurtherProofs.Orbifold.TorusRing
