/-
Signs which belong to homotopic self-dual two-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovingStructures
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StaticForms

/-!
# Signs which belong to homotopic two-forms

The signs of operators over a four-orbifold with ends which belong to a self-dual two-form of length
one do not change if the two-form moves, as long as it stays what it is at the ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns.of_continuous`: **signs which belong
  to a two-form** belong to all two-forms of a path.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns.of_add_ne_zero`: signs which belong
  to smooth two-forms which are nowhere opposite.
-/

open scoped Manifold NNReal
open Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsThin fieldForm headForm
  norm_headForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace (proj)
open SliceDatum (Label)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ}
  {σ : (∀ k, Label (D k).unitForm) → T.Metric →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}

/-- **Signs which belong to a two-form** belong to all two-forms of a path. -/
theorem AreFormSigns.of_continuous {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {f : Z → F.TwoForm} (hf : ∀ z, W.IsAtEnds (fun k => (D k).unitForm) (f z))
    (hc : Continuous fun z => (f z).jetStructure) (hc' : Continuous fun z => (f z).lpStructure)
    (hN : ∀ k, (N k).term.IsRegular) {z z' : Z} (h : W.AreFormSigns D r (f z) σ) :
    W.AreFormSigns D r (f z') σ := by
  refine { h with isMultiple_complexSigns := fun C p q S hS i => ?_ }
  have h1 := ((W.hasEnds_isMoving (v := fun k => (D k).unitForm) hN).1 1).isOperatorClass
    fun k => .inr (C k)
  exact (h1.isMultiple_complexSigns_of_continuous (fun z => (f z).jetStructure_comp_self)
    (fun z => (f z).lpStructure_comp_self) hc hc' (fun z L hL => (hf z).isAlmostComplex
      (labelClass_one (W := W) (fun k => .inr (C k)) ▸ hL) fun k => (C k).2.2) z z' S hS i).trans
        ((one_mul _).trans (h.isMultiple_complexSigns C S hS i))

/-- Signs which belong to a two-form belong to all two-forms which are nowhere opposite. -/
theorem AreFormSigns.of_le_norm_add {S : Set M}
    (hS : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) {C : ℝ≥0} {w w' : F.TwoForm}
    (hw : T.IsRoughTwoForm S C w.toFun) (hw' : T.IsRoughTwoForm S C w'.toFun)
    (hW : W.IsAtEnds (fun k => (D k).unitForm) w) (hW' : W.IsAtEnds (fun k => (D k).unitForm) w')
    {c : ℝ} (hc : 0 < c) (h0 : ∀ x, c ≤ ‖w.toFun x + w'.toFun x‖)
    (hN : ∀ k, (N k).term.IsRegular) (h : W.AreFormSigns D r w σ) : W.AreFormSigns D r w' σ := by
  obtain ⟨f, rfl, rfl, hf, h1, -, h2⟩ := F.exists_twoForm_path hS hw hw' hc h0
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  refine h.of_continuous (fun z => ?_) h2 h1 hN
  obtain ⟨R, hR⟩ := hW
  obtain ⟨R', hR'⟩ := hW'
  refine ⟨max R R', fun k p hp => ?_⟩
  have h3 := hR k p ((le_max_left _ _).trans_lt hp)
  exact (hf z _ (h3.trans (hR' k p ((le_max_right _ _).trans_lt hp)).symm)).trans h3

/-- Signs which belong to a smooth two-form belong to all smooth two-forms which are nowhere
opposite. -/
theorem AreFormSigns.of_add_ne_zero {w w' : F.TwoForm}
    (hw : (MetricBundle.trivial T ℝ).values.IsSmooth fun x => fieldForm (w.toFun x))
    (hw' : (MetricBundle.trivial T ℝ).values.IsSmooth fun x => fieldForm (w'.toFun x))
    (hW : W.IsAtEnds (fun k => (D k).unitForm) w) (hW' : W.IsAtEnds (fun k => (D k).unitForm) w')
    (h0 : ∀ x, w.toFun x + w'.toFun x ≠ 0) (hN : ∀ k, (N k).term.IsRegular)
    (h : W.AreFormSigns D r w σ) : W.AreFormSigns D r w' σ := by
  obtain ⟨R, hR⟩ := id hW
  obtain ⟨R', hR'⟩ := id hW'
  obtain ⟨C, hC⟩ := W.exists_isRoughTwoForm_of_isSmooth hw hR
  obtain ⟨C', hC'⟩ := W.exists_isRoughTwoForm_of_isSmooth hw' hR'
  have h1 : Continuous fun x => ‖w.toFun x + w'.toFun x‖ := by
    refine (hw.add hw').continuous_norm.congr fun x => ?_
    exact (congrArg norm (map_add (headForm 3 ℝ) _ _)).symm.trans (norm_headForm _)
  obtain ⟨c, hc, h2⟩ := (W.isEndSystem.isCompact_le (max (max R R') 0)).exists_forall_le'
    h1.continuousOn fun x _ => norm_pos_iff.2 (h0 x)
  refine h.of_le_norm_add (S := ∅) (C := max C C') (c := min c 2)
    (fun K _ => by simpa using isThin_empty _)
    ⟨hC.isSmoothAt, fun hx => (hC.norm_gradient_le hx).trans (le_max_left _ _)⟩
    ⟨hC'.isSmoothAt, fun hx => (hC'.norm_gradient_le hx).trans (le_max_right _ _)⟩ hW hW'
    (lt_min hc two_pos) (fun x => ?_) hN
  rcases le_or_gt (W.time x) (max (max R R') 0) with hx | hx
  · exact (min_le_left _ _).trans (h2 x hx)
  have h3 : w'.toFun x = w.toFun x := by
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_right _ _).trans_lt hx)
    have h3 : max (max R R') 0 < ε k * p.1 := hx.trans_eq (W.isEndSystem.apply_map k p hp)
    simp only [max_lt_iff] at h3
    exact (hR' k p h3.1.2).trans (hR k p h3.1.1).symm
  rw [h3, ← two_smul ℝ, norm_smul, w.norm_eq_one, mul_one, Real.norm_two]
  exact min_le_right c 2

end FurtherProofs.Orbifold.QuaternionBundle.Ends
