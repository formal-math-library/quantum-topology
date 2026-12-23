/-
Symmetries of the parts of a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Automorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Components.SliceParts

/-!
# Symmetries of the parts of a slice

A closed three-orbifold is a disjoint union of parts, and a perturbation does not mix them.
Automorphisms of the bundle over a part are extended by the identity.  So the automorphisms which
are inner over a set are symmetries of the orbifold if and only if they are so over the parts.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.isSymmetryGroup`,
  `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.isSymmetryGroup_part`: parts.
* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup.component`: components.
-/

open scoped Manifold Quaternion
open Function

noncomputable section

namespace FurtherProofs.Orbifold

theorem QuaternionBundle.innerAutomorphisms_le_innerOver {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} (F : QuaternionBundle T) (R : Set X) :
    F.innerAutomorphisms ≤ F.innerOver R := fun _ hU =>
  ⟨F.innerAutomorphisms_le hU, hU.imp fun _ hv x _ => ⟨hv.1.1.isSmoothAt x, hv.1.2 x, hv.2 x⟩⟩

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {O : Set N.Slice}

namespace AreLocalParts

variable {ι : Type*} {P : ι → SliceDatum J} {j : ∀ i, OpenPartialHomeomorph (P i).Slice N.Slice}
  (h : AreLocalParts P (fun _ : Fin 1 => N) (fun _ => 0) j)
include h

/-- **Symmetries of all parts** are symmetries of the whole slice. -/
theorem isSymmetryGroup
    (hP : ∀ i, (P i).IsSymmetryGroup ((P i).bundle.innerOver {y | j i y ∈ O})) :
    N.IsSymmetryGroup (N.bundle.innerOver O) where
  le_automorphisms _ hU := hU.1
  innerAutomorphisms_le := QuaternionBundle.innerAutomorphisms_le_innerOver _ _
  isFreeSymmetry {U c} hc hU := by
    have hu := h.mem_innerOver_iff.1 hU
    choose d hd using fun i => (P i).bundle.exists_isTurn (hu i).1
    have hs (i) := (hP i).isFreeSymmetry (hd i) (hu i)
    refine ⟨fun A hA x => ?_, fun {B} hB hBU => ?_⟩
    · obtain ⟨i, y, rfl⟩ := h.exists_eq x
      have h1 := (hs i).keeps (A ∘ j i) ((h.isClopenPart i).isConnection_comp hA) y
      rwa [← h.carry_comp hc, h.toFun_comp i hA, h.toFun_comp i (hc.isConnection_carry.2 hA)] at h1
    obtain ⟨u, hu, huB⟩ := hBU
    have h1 (i) : (hd i).IsInner := (hs i).isInner (h.restrict i ⟨B, hB⟩).2
      ⟨u ∘ j i, (h.isClopenPart i).comp_mem_gaugeGroup hu,
        (congrArg _ (h.carry_comp hc _ B).symm).trans
          (((h.isClopenPart i).gaugeTransform_comp hu _).symm.trans (congrArg (· ∘ j i) huB))⟩
    choose v hv hvU using h1
    obtain ⟨w, hw⟩ := h.exists_comp_eq v
    refine ⟨w, h.mem_gaugeGroup_iff.2 fun i => (hw i).symm ▸ hv i, fun x q => ?_⟩
    obtain ⟨i, y, rfl⟩ := h.exists_eq x
    have h2 := hvU i y q
    rwa [← hw] at h2

/-- **Symmetries of the whole slice** are symmetries of each part. -/
theorem isSymmetryGroup_part (hN : N.IsSymmetryGroup (N.bundle.innerOver O)) {i : ι}
    (hi : Nonempty (P i).CriticalClass → Nonempty N.CriticalClass) :
    (P i).IsSymmetryGroup ((P i).bundle.innerOver {y | j i y ∈ O}) where
  le_automorphisms _ hu := hu.1
  innerAutomorphisms_le := QuaternionBundle.innerAutomorphisms_le_innerOver _ _
  isFreeSymmetry {u c} hc hu := by
    classical
    -- the extension by the identity
    obtain ⟨U, hU⟩ := h.exists_comp_eq (update (fun _ => 1) i u)
    have hU1 {l} (hl : l ≠ i) : U ∘ j l = 1 := (hU l).trans (update_of_ne hl ..)
    obtain rfl : u = U ∘ j i := ((hU i).trans (update_self ..)).symm
    have hU' : U ∈ N.bundle.innerOver O := h.mem_innerOver_iff.2 fun l => by
      rcases eq_or_ne l i with rfl | hl
      · exact hu
      · exact hU1 hl ▸ one_mem _
    obtain ⟨C, hC⟩ := N.bundle.exists_isTurn hU'.1
    have hs := hN.isFreeSymmetry hC hU'
    have hj := h.isClopenPart i
    refine ⟨fun A hA y => ?_, fun {B} hB hBU => ?_⟩
    · have hA' := hj.isConnection_extend hA
      have h1 : extend (j i) A 0 ∘ j i = A := extend_comp hj.injective _ _
      have h2 := hs.keeps _ hA' (j i y)
      have h3 := congrFun (h.toFun_comp i hA') y
      have h4 := congrFun (h.toFun_comp i (hC.isConnection_carry.2 hA')) y
      rw [h1] at h3
      rw [h.carry_comp hC hc, h1] at h4
      exact h4.trans (h2.trans (congrArg _ h3.symm))
    -- a critical connection which is `B` on the part
    obtain ⟨A, -⟩ := (hi ⟨⟦⟨B, hB⟩⟧⟩).some.exists_rep
    obtain ⟨D, hD⟩ := h.exists_restrict_eq (update (fun l => h.restrict l A) i ⟨B, hB⟩)
    have h1 : D.1 ∘ j i = B := congrArg Subtype.val ((hD i).trans (update_self ..))
    have h2 : (⟦⟨_, hs.isCritical_carry.2 D.2⟩⟧ : N.CriticalClass) = ⟦D⟧ :=
      h.eq_of_restrictClass_eq fun l => Quotient.sound <| by
        show (P l).bundle.IsGaugeEquivalent (hC.carry D.1 ∘ j l) (D.1 ∘ j l)
        rcases eq_or_ne l i with rfl | hl
        · rwa [h.carry_comp hC hc, h1]
        obtain ⟨d, hd⟩ := (P l).bundle.exists_isTurn (h.mem_innerOver_iff.1 hU' l).1
        rw [h.carry_comp hC hd]
        refine (QuaternionBundle.IsTurn.IsInner.isGaugeEquivalent (h := hd) ⟨1, one_mem _,
          fun x q => ?_⟩ (h.restrict l D).2.1).symm
        have h3 : U (j l x) = 1 := congrFun (hU1 hl) x
        simp [h3, LinearIsometryEquiv.symm_apply_eq]
    obtain ⟨v, hv, hvU⟩ := hs.isInner D.2 (Quotient.exact h2)
    exact ⟨v ∘ j i, hj.comp_mem_gaugeGroup hv, fun y => hvU (j i y)⟩

end AreLocalParts

/-- **Symmetries of the components.** -/
theorem IsSymmetryGroup.component (h : N.IsSymmetryGroup (N.bundle.innerOver O))
    (hl : N.term.IsLocal) {k : ConnectedComponents N.Slice}
    (hk : Nonempty (N.component k).CriticalClass → Nonempty N.CriticalClass) :
    (N.component k).IsSymmetryGroup
      ((N.component k).bundle.innerOver {y | N.inclusion k y ∈ O}) :=
  (areLocalParts_inclusion hl).isSymmetryGroup_part h hk

end SliceDatum

end FurtherProofs.Orbifold
