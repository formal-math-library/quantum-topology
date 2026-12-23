/-
Coherent signs of families of equations over orbifolds are unique.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedSwap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniqueOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoincidingSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueSigns

/-!
# Coherent signs of families are unique

Coherent orientations of a family of equations on a four-orbifold with ends give coherent
orientations for each parameter.  These are unique up to a sign, and the sign is the same for all
parameters.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.exists_isMultiple_family`: **coherent
  orientations of a family are unique** up to one common sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm Orientation corner)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ}

/-- The linearised equation for one parameter. -/
private theorem fieldOperator_single (W : F.Ends N ε) (l : Λ) (z : Unit × (M → FormSpace)) :
    ((P.single l).problem fun _ _ => ()).fieldOperator z =
      (P.problem fun _ _ => ()).fieldOperator (l, z.2) := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  exact (P.agreesAt_comp contDiff_const z.1).coincidesAt.operator_eq hC z.2

/-- The orientations for one parameter. -/
private def signsAt (W : F.Ends N ε) {S : Set (M → FormSpace)} (o : P.Signs S) (l : Λ) :
    (P.single l).Signs S :=
  (o.comap (f := fun z : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S} =>
    ⟨(l, z.1.2), z.2⟩) (LipschitzWith.continuous (K := 1) fun z w => by
      rw [ENNReal.coe_one, one_mul]
      exact max_le ((edist_self l).trans_le zero_le) (le_max_right _ _))).congr
        fun z => fieldOperator_single W l z.1

variable {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
  {o o' : ∀ x, P.Signs (W.withLimits x)}

open Classical in
/-- Coherent orientations for one parameter. -/
private theorem IsCoherent.single (h : W.IsCoherent r d o₀ P o) (l : Λ) :
    W.IsCoherent r d o₀ (P.single l) fun x => signsAt W (o x) l := by
  refine ⟨fun x g z z' hz hz' p q L hL hi => ?_, fun m B k C hk => ?_, fun m B k C hk => ?_⟩
  · exact h.isInvariant x g ⟨(l, z.1.2), z.2⟩ ⟨(l, z'.1.2), z'.2⟩ hz
      (congrArg (fun z : Unit × (M → FormSpace) => (l, z.2)) hz')
      (hL.trans (fieldOperator_single W l z.1)) hi
  · obtain ⟨U, hU, h2⟩ := h.incoming l B C hk
    have hl := mem_of_mem_nhds hU
    refine ⟨univ, univ_mem, h2.comap (φ := id) (f := fun _ z => ⟨(l, z.1.2), hl, z.2.2⟩)
      (f₁ := fun z => ⟨(l, z.1.2), hl, z.2.2⟩) (f₂ := id) tendsto_id ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact fun _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun _ z => fieldOperator_single W l z.1
    · exact fun z => fieldOperator_single W l z.1
    · exact fun _ => rfl
    · exact fun _ _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl
  · obtain ⟨U, hU, h2⟩ := h.outgoing l B C hk
    have hl := mem_of_mem_nhds hU
    refine ⟨univ, univ_mem, h2.comap (φ := id) (f := fun _ z => ⟨(l, z.1.2), hl, z.2.2⟩)
      (f₁ := id) (f₂ := fun z => ⟨(l, z.1.2), hl, z.2.2⟩) tendsto_id ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact fun _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun _ z => fieldOperator_single W l z.1
    · exact fun _ => rfl
    · exact fun z => fieldOperator_single W l z.1
    · exact fun _ _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl

/-- The orientation of a family at one connection. -/
private def orientationAt {S : Set (M → FormSpace)} (o : P.Signs S) {A : M → FormSpace}
    (hA : A ∈ S) : Orientation fun l => P.operator l A :=
  o.comap (f := fun l => ⟨(l, A), hA⟩) <| Isometry.continuous fun _ _ =>
    (congrArg (max _) (T.sectionDist_self A)).trans (max_eq_left zero_le)

/-- **Coherent orientations of a family are unique** up to one common sign. -/
theorem IsCoherent.exists_isMultiple_family (ho : W.IsCoherent r d o₀ P o)
    (ho' : W.IsCoherent r d o₀ P o') (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular) :
    ∃ e : ℤˣ, ∀ x, (o x).IsMultiple e (o' x) := by
  have := Fintype.ofFinite κ
  obtain ⟨e, he⟩ := (ho.single 0).exists_isMultiple (ho'.single 0)
    ⟨fun _ => hP.isStraight 0, hP.isAdapted, hP.exists_isLocalOver⟩ hN
  refine ⟨e, fun x ⟨⟨l, A⟩, hx⟩ p q S hS hi => ?_⟩
  have hA := P.isField_of_isInvertible hS hi
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  exact Orientation.isMultiple_of_preconnectedSpace (o := orientationAt (o x) hx)
    (o' := orientationAt (o' x) hx) (P.continuous_operator hA hC)
    (fun s => isFredholm_operator_of_mem_withLimits hP hN (hP.isStraight s) hA hx) (z₀ := 0)
    (fun p q S hS hi => he x ⟨((), A), hx⟩ (hS.trans (fieldOperator_single W 0 ((), A)).symm) hi)
    l hS hi

end FurtherProofs.Orbifold.QuaternionBundle.Ends
