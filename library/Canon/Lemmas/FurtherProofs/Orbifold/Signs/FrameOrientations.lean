/-
Signs over orbifolds in other frames are carried over with the sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FrameSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameSystems

/-!
# Orientations over orbifolds in other frames

The signs of the linearised equations near connections with given limits are carried over to the
frames of another metric, together with the sections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.isCarried_stretch`: **signs in the
  frames of a metric**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.IsInFrames.isCarried`: systems of
  signs in other frames.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem

open OrbifoldSpace
open InstantonKnot (ImaginaryForm Orientation carried isInvertible_carried)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs} {Λ : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {G : T.Stretch}

section

variable (σ : W.SignSystem Q r d o₀) (hP : P.IsOver W Q) {K : Set M} (hK : IsCompact K)
  (hG : ∀ x ∉ K, G.toFun x = 1) (hW : ∀ x, 0 < W.time x → G.toFun x = 1) (U : Set Λ)
  (B : ∀ k, {B // (N k).term.IsCritical B})

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [J.Boundaryless] in
private theorem map_eq (k : κ) (t : ℝ) (y : (N k).Slice) (_ : 0 < ε k * t) :
    OpenPartialHomeomorph.refl M (((W.stretch le_rfl hW).endAt k).map (t, y)) =
      (W.endAt k).map (t, y) :=
  (W.stretch_map le_rfl hW k (t, y)).trans (by rw [mul_zero, add_zero])

omit [J.Boundaryless] in
/-- Connections near one with given limits are so in other frames. -/
private theorem carry_mem_near {A : M → FormSpace} (hA : A ∈ W.near B) :
    (F.isEquivalence_stretch hK hG).carry A ∈ (W.stretch le_rfl hW).near B := by
  have h := F.isEquivalence_stretch hK hG
  obtain ⟨r, hr⟩ := h.exists_carry_map_eq (map_eq hW)
  obtain ⟨A₀, R₀, hA₀, hA, hB⟩ := hA
  refine ⟨h.carry A₀, max R₀ r, h.isConnection_carry.2 hA₀, h.isNear_carry.2 hA,
    fun k t y ht => ?_⟩
  obtain ⟨ht, ht'⟩ := max_lt_iff.1 ht
  exact (hr A₀ k t y ht').trans (hB k t y ht)

/-- The signs in the given frames are those in the frames of the metric `G`. -/
theorem isCarried_stretch_symm :
    ((W.stretch le_rfl hW).nearSigns (σ.stretch hP hK hG hW) U B).IsCarried
      (W.nearSigns (σ.signs hP) U B) (P.frameJets hK hG).symm (P.frameValues hK hG).symm :=
  fun z => by
  have h1 := (P.isImage_stretch hK hG).isMatching_symm (W := W) (W' := W.stretch le_rfl hW)
    (map_eq hW) (fun l l' x hx => (P.turn_stretch hK hG l hx).trans
      (P.turn_stretch hK hG l' hx).symm) 0
  exact ⟨⟨(z.1.1, (F.isEquivalence_stretch hK hG).carry.symm z.1.2), z.2.1, h1.mem_near z.2.2⟩,
    h1.fieldOperator_apply z.1, fun _ _ _ _ _ => rfl⟩

/-- **The signs in the frames of the metric `G`** are those in the given frames. -/
theorem isCarried_stretch : (W.nearSigns (σ.signs hP) U B).IsCarried
    ((W.stretch le_rfl hW).nearSigns (σ.stretch hP hK hG hW) U B) (P.frameJets hK hG)
      (P.frameValues hK hG) := fun z => by
  have h := F.isEquivalence_stretch hK hG
  have h1 := (P.isImage_stretch hK hG).isMatching_symm (W := W) (W' := W.stretch le_rfl hW)
    (map_eq hW) (fun l l' x hx => (P.turn_stretch hK hG l hx).trans
      (P.turn_stretch hK hG l' hx).symm) 0
  have h2 {p q : ℕ} (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)) :
      carried (P.frameJets hK hG).symm (P.frameValues hK hG).symm
        (carried (P.frameJets hK hG) (P.frameValues hK hG) S) = S := by
    ext x <;> simp [carried]
  have h3 : (z.1.1, h.carry.symm (h.carry z.1.2)) = z.1 :=
    Prod.ext rfl (h.carry.symm_apply_apply z.1.2)
  have h4 : h.carry.symm (h.carry z.1.2) ∈ W.withLimits fun k => ⟦B k⟧ :=
    (h.carry.symm_apply_apply z.1.2).symm ▸ W.near_subset B z.2.2
  refine ⟨⟨(z.1.1, h.carry z.1.2), z.2.1, carry_mem_near hK hG hW B z.2.2⟩, fun u => ?_,
    fun p q S _ _ => ?_⟩
  · have h5 := h1.fieldOperator_apply (z.1.1, h.carry z.1.2) (P.frameJets hK hG u)
    refine ((P.frameValues hK hG).eq_symm_apply.1 (Eq.trans ?_ h5)).symm
    exact (congrArg₂ (fun z u => (P.problem fun _ _ => ()).fieldOperator z u) h3
      ((P.frameJets hK hG).symm_apply_apply u)).symm
  · show (σ.signs hP fun k => ⟦B k⟧).sign ⟨z.1, W.near_subset B z.2.2⟩ S =
      (σ.signs hP fun k => ⟦B k⟧).sign ⟨(z.1.1, h.carry.symm (h.carry z.1.2)), h4⟩
        (carried (P.frameJets hK hG).symm (P.frameValues hK hG).symm
          (carried (P.frameJets hK hG) (P.frameValues hK hG) S))
    exact congrArg₂ (fun z S => (σ.signs hP fun k => ⟦B k⟧).sign z S) (Subtype.ext h3.symm)
      (h2 S).symm

end

variable {hG : ∀ x, 0 < W.time x → G.toFun x = 1}
  {σ' : (W.inFrames hG).SignSystem (Q.inFrames W hG) r d o₀} {σ : W.SignSystem Q r d o₀}
  (h : σ'.IsInFrames hG σ) (hP : P.IsOver W Q)
  (hP' : (P.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG)) (hPG : P.IsStraightFrom G)
  (U : Set Λ) (B : ∀ k, {B // (N k).term.IsCritical B})
include h hPG

/-- **Systems of signs in other frames** have the signs of the given frames. -/
theorem IsInFrames.isCarried : (W.nearSigns (σ.signs hP) U B).IsCarried
    ((W.inFrames hG).nearSigns (σ'.signs hP') U B)
      (P.frameJets (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx))
      (P.frameValues (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx)) := fun z => by
  have hK := W.isEndSystem.isCompact_le 0
  have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
  obtain ⟨z', h1, h2⟩ := σ.isCarried_stretch hP hK hG' hG U B z
  refine ⟨z', h1, fun p q S hS hi => ?_⟩
  have h3 := h hP hP' hPG (fun k => ⟦B k⟧) ⟨z'.1, (W.inFrames hG).near_subset B z'.2.2⟩
    (Orientation.corner_carried_eq h1 hS) (isInvertible_carried hi)
  rw [Units.val_one, one_mul] at h3
  exact (h2 hS hi).trans h3.symm

/-- The signs in the given frames are those of a system in other frames. -/
theorem IsInFrames.isCarried_symm : ((W.inFrames hG).nearSigns (σ'.signs hP') U B).IsCarried
    (W.nearSigns (σ.signs hP) U B)
      (P.frameJets (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx)).symm
      (P.frameValues (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx)).symm :=
  fun z => by
  have hK := W.isEndSystem.isCompact_le 0
  have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
  obtain ⟨z', h1, h2⟩ := σ.isCarried_stretch_symm hP hK hG' hG U B z
  refine ⟨z', h1, fun p q S hS hi => ?_⟩
  have h3 := h hP hP' hPG (fun k => ⟦B k⟧) ⟨z.1, (W.inFrames hG).near_subset B z.2.2⟩ hS hi
  rw [Units.val_one, one_mul] at h3
  exact h3.trans (h2 hS hi)

end FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem
