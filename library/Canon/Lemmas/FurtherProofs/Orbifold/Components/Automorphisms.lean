/-
Automorphisms of the bundle over a slice which consists of parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LocalAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits

/-!
# Automorphisms over the parts of a slice

A slice is the disjoint union of parts.  The automorphisms of its bundle are the families of
automorphisms over the parts, and so are those which are gauge transformations over a set.  So the
orbits of critical connections are the families of orbits over the parts.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.AreParts.mem_gaugeGroup_iff`: gauge transformations.
* `FurtherProofs.Orbifold.SliceDatum.AreParts.mem_innerOver_iff`: automorphisms.
* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.orbit_eq_iff`: **orbits**.
-/

open scoped Manifold Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : SliceDatum J} {ι : Type*} {P : ι → SliceDatum J}
  {j : ∀ i, OpenPartialHomeomorph (P i).Slice N.Slice}

namespace AreParts

variable (h : AreParts P (fun _ : Fin 1 => N) (fun _ => 0) j)
include h

/-- Each point lies in a part. -/
theorem exists_eq (y : N.Slice) : ∃ i z, j i z = y := by
  obtain ⟨⟨i, z⟩, h1⟩ := h.bijective.2 ⟨0, y⟩
  exact ⟨i, z, eq_of_heq (Sigma.mk.inj_iff.1 h1).2⟩

/-- Functions may be given on the parts. -/
theorem exists_comp_eq {Z : Type*} (g : ∀ i, (P i).Slice → Z) : ∃ f : N.Slice → Z, ∀ i,
    f ∘ j i = g i := by
  let e := (Equiv.ofBijective _ h.bijective).symm
  refine ⟨fun y => g (e ⟨0, y⟩).1 (e ⟨0, y⟩).2, fun i => funext fun z => ?_⟩
  have h1 : e ⟨0, j i z⟩ = ⟨i, z⟩ := (Equiv.ofBijective _ h.bijective).symm_apply_apply ⟨i, z⟩
  rw [comp_apply, h1]

variable [J.Boundaryless]

/-- **Gauge transformations** may be given on the parts. -/
theorem mem_gaugeGroup_iff {v : N.Slice → ℍ[ℝ]} :
    v ∈ N.bundle.gaugeGroup ↔ ∀ i, v ∘ j i ∈ (P i).bundle.gaugeGroup := by
  refine ⟨fun hv i => (h.isClopenPart i).comp_mem_gaugeGroup hv, fun hv =>
    ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y => ?_⟩⟩
  all_goals obtain ⟨i, z, rfl⟩ := h.exists_eq y
  · exact ((h.isClopenPart i).isIdentification.isSmoothAt_comp_iff
      ((h.isClopenPart i).mem_source z)).1 ((hv i).1.isSmoothAt z)
  · exact (hv i).2 z

/-- **Automorphisms** may be given on the parts. -/
theorem mem_innerOver_iff {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {O : Set N.Slice} :
    U ∈ N.bundle.innerOver O ↔ ∀ i, U ∘ j i ∈ (P i).bundle.innerOver {y | j i y ∈ O} := by
  have hj (i : ι) (z : (P i).Slice) := (h.isClopenPart i).mem_source z
  have h1 (i : ι) := (h.isClopenPart i).isIdentification
  refine ⟨fun ⟨hU, v, hv⟩ i => ⟨QuaternionBundle.mem_automorphisms_iff.2 fun z =>
    (QuaternionBundle.isAutomorphismAt_comp_iff (h1 i) (hj i z)).2
      (QuaternionBundle.mem_automorphisms_iff.1 hU _), v ∘ j i, fun z hz => ?_⟩, fun hU => ?_⟩
  · obtain ⟨h2, h3⟩ := hv _ hz
    exact ⟨((h1 i).isSmoothAt_comp_iff (hj i z)).2 h2, h3⟩
  · choose h2 v hv using hU
    obtain ⟨w, hw⟩ := h.exists_comp_eq v
    refine ⟨QuaternionBundle.mem_automorphisms_iff.2 fun y => ?_, w, fun y hy => ?_⟩
    all_goals obtain ⟨i, z, rfl⟩ := h.exists_eq y
    · exact (QuaternionBundle.isAutomorphismAt_comp_iff (h1 i) (hj i z)).1
        (QuaternionBundle.mem_automorphisms_iff.1 (h2 i) z)
    · obtain ⟨h3, h4⟩ := hv i z hy
      rw [← hw i] at h3 h4
      exact ⟨((h1 i).isSmoothAt_comp_iff (hj i z)).1 h3, h4⟩

/-- The actions on connections. -/
theorem carry_comp {i : ι} {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hU : N.bundle.IsTurn N.bundle U c)
    {d : (P i).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hu : (P i).bundle.IsTurn (P i).bundle (U ∘ j i) d)
    (A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : hU.carry A ∘ j i = hu.carry (A ∘ j i) :=
  funext fun z => hU.carry_comp (h.isClopenPart i).isIdentification hu
    ((h.isClopenPart i).mem_source z) (.of_forall fun _ => rfl) A

end AreParts

namespace AreLocalParts

variable [J.Boundaryless] (h : AreLocalParts P (fun _ : Fin 1 => N) (fun _ => 0) j)
  {x y : N.CriticalClass}
include h

/-- Critical connections are equivalent if they are so on all parts. -/
theorem eq_of_restrictClass_eq (hxy : ∀ i, h.restrictClass i x = h.restrictClass i y) : x = y := by
  induction x using Quotient.inductionOn with | _ A
  induction y using Quotient.inductionOn with | _ B
  choose v hv hAB using fun i => Quotient.exact (hxy i)
  obtain ⟨w, hw⟩ := h.exists_comp_eq v
  have hw' : w ∈ N.bundle.gaugeGroup := h.mem_gaugeGroup_iff.2 fun i => (hw i).symm ▸ hv i
  refine Quotient.sound ⟨w, hw', funext fun y => ?_⟩
  obtain ⟨i, z, rfl⟩ := h.exists_eq y
  have h1 := (h.isClopenPart i).gaugeTransform_comp hw' A.1
  rw [hw] at h1
  exact congrFun (h1.trans (hAB i)) z

/-- **Orbits** of critical connections may be given on the parts. -/
theorem orbit_eq_iff {O : Set N.Slice} (hN : N.IsSymmetryGroup (N.bundle.innerOver O))
    {G : ∀ i, Subgroup ((P i).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : ∀ i, G i = (P i).bundle.innerOver {y | j i y ∈ O})
    (hP : ∀ i, (P i).IsSymmetryGroup (G i)) :
    orbit (N.bundle.innerOver O) x = orbit (N.bundle.innerOver O) y ↔
      ∀ i, orbit (G i) (h.restrictClass i x) = orbit (G i) (h.restrictClass i y) := by
  obtain rfl := funext hG
  refine ⟨fun h1 i => ?_, fun h1 => ?_⟩
  · obtain ⟨p, ⟨U, hU, c, hc, hp⟩, rfl⟩ := hN.orbit_eq_iff.1 h1
    obtain ⟨A, B, rfl, hB, hAB⟩ := hp x
    have hu := h.mem_innerOver_iff.1 hU i
    obtain ⟨d, hd⟩ := (P i).bundle.exists_isTurn hu.1
    exact Quot.sound ⟨_, hu, d, hd, h.restrict i A, h.restrict i B, rfl,
      congrArg (h.restrictClass i) hB, (h.carry_comp hc hd A.1).symm.trans
        (congrArg (· ∘ j i) hAB)⟩
  · obtain ⟨A, rfl⟩ := x.exists_rep
    choose p hp hpy using fun i => (hP i).orbit_eq_iff.1 (h1 i)
    choose u hu d hd hp using hp
    choose C hC hAC using fun i =>
      (hp i (h.restrictClass i ⟦A⟧)).exists_eq (A := h.restrict i A) rfl
    obtain ⟨U, hU⟩ := h.exists_comp_eq u
    obtain rfl : u = fun i => U ∘ j i := funext fun i => (hU i).symm
    have hU' : U ∈ N.bundle.innerOver O := h.mem_innerOver_iff.2 hu
    obtain ⟨c, hc⟩ := N.bundle.exists_isTurn hU'.1
    refine Quot.sound ⟨U, hU', c, hc, A, ⟨_, (hN.isFreeSymmetry hc hU').isCritical_carry.2 A.2⟩,
      rfl, h.eq_of_restrictClass_eq fun i => Eq.trans ?_ (hpy i), rfl⟩
    rw [← hC]
    exact congrArg _ (Subtype.ext ((h.carry_comp hc (hd i) A.1).trans (hAC i)))

end AreLocalParts

end FurtherProofs.Orbifold.SliceDatum
