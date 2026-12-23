/-
The numbers of solutions on a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderModel
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ConstantSign
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylinderData

/-!
# The numbers of solutions on a cylinder over an orbifold

On the cylinder over a slice there is the equation which is the same at all times.  Its solutions
are constant, so their numbers are the unit matrix.  All other data on a cylinder give the same
numbers, up to homotopy and a sign.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.isHomotopic_one`: **the numbers of solutions on a
  cylinder** are homotopic to the unit matrix.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (headForm timeSlice)

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

private theorem changeSign_of_injective [J.Boundaryless] (hε : Injective ε) (r : κ → ℕ)
    {d : ∀ k, (N k).CriticalClass → ZMod 2} {x k s} : W.changeSign r d x k s = 1 := by
  have h1 (j) : ¬(ε j = ε k ∧ r k < r j) := fun h => (hε h.1 ▸ h.2).false
  simp [changeSign, h1]

variable [J.Boundaryless] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] [T2Space M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- With one end on each side the signs do not depend on the order of the ends. -/
theorem IsCoherent.of_injective {r r' : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
    {o₀ : ∀ k, (N k).Signs} {o : ∀ x, P.Signs (W.withLimits x)} (h : W.IsCoherent r d o₀ P o)
    (hε : Injective ε) : W.IsCoherent r' d o₀ P o := by
  refine ⟨h.isInvariant, fun l B k C hk => ?_, fun l B k C hk => ?_⟩
  · obtain ⟨U, hU, h1⟩ := h.incoming l B C hk
    refine ⟨U, hU, ?_⟩
    simpa only [changeSign_of_injective hε] using h1
  · obtain ⟨U, hU, h1⟩ := h.outgoing l B C hk
    refine ⟨U, hU, ?_⟩
    simpa only [changeSign_of_injective hε] using h1

end QuaternionBundle.Ends

namespace Bordism

variable {N : FloerSlice} {r r' : Unit → ℕ}

/-- The ends of the cylinder over a slice. -/
private abbrev lineEnds (N : FloerSlice) : N.datum.bundle.cylinder.Ends
    (slice (fun _ : Unit => N) fun _ : Unit => N) (endSign Unit Unit) :=
  QuaternionBundle.Ends.ofCobordism (K := N) (K' := N) N.datum.cylinder

/-- The ends of the cylinder move in time. -/
private theorem endAt_eq (k : Unit ⊕ Unit) :
    (∀ p, (((lineEnds N).endAt k).map p).1 = p.1 + endSign Unit Unit k) ∧
      ∀ x, 0 < endSign Unit Unit k * (x.1 - endSign Unit Unit k) →
        x ∈ ((lineEnds N).endAt k).map.target := by
  rcases k with k | k
  · exact ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩
  · exact ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩

/-- The numbers of solutions of the equation which is the same at all times. -/
private theorem exists_entries_eq_one [mM : MeasurableSpace (ℝ × N.datum.Slice)]
    [hM : BorelSpace (ℝ × N.datum.Slice)] :
    ∃ (P : Family N.datum.bundle.cylinder Unit) (o : ∀ x, P.Signs ((lineEnds N).withLimits x)),
      P.IsCylindrical (lineEnds N) ∧
      (∃ R, ∀ l, (P.metric l, P.term l) ∈ (lineEnds N).continuationData R) ∧
      (∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ (lineEnds N).withLimits x} 0) ∧
      IsCoherent r r' P o ∧ (fun x y => (1 : Matrix N.Generator N.Generator ℤ) (x ()) (y ())) =
        entries o (P.problem fun _ _ => ()) univ := by
  obtain rfl : mM = Prod.instMeasurableSpace := hM.measurable_eq.trans BorelSpace.measurable_eq.symm
  have hW := QuaternionBundle.Ends.isReindexed_ofCobordism (K := N) (K' := N) N.datum.cylinder
  refine ⟨N.datum.family Unit, hW.signs N.signs,
    hW.isCylindrical (N.datum.isCylindrical_family Unit), ⟨1, fun l =>
      QuaternionBundle.Ends.mem_continuationData_of_dependsOn (.inr ()) endAt_eq le_rfl one_pos
        (fun _ _ => rfl) fun A B x _ _ hAB => ?_⟩, fun x => ?_, ?_, ?_⟩
  · have h1 (A : ℝ × N.datum.Slice → FormSpace) : (N.datum.family Unit).term l A x =
        headForm 3 ℍ[ℝ] (N.datum.term.toFun (timeSlice A x.1) x.2) :=
      (congrFun (congrFun (N.datum.perturbation.family_term l) A) x).trans (one_smul ℝ _)
    have h2 : timeSlice A x.1 = timeSlice B x.1 := funext fun y => by
      rw [timeSlice, timeSlice, hAB (x.1, y) rfl]
    exact (h1 A).trans ((congrArg (fun b => headForm 3 ℍ[ℝ] (N.datum.term.toFun b x.2)) h2).trans
      (h1 B).symm)
  · rw [hW.withLimits_eq (hW.heq_limits x)]
    exact fun z hz L hL hF hk => N.isRegularUpTo.isRegularTo _ z hz L hL hF (hk.trans (by norm_num))
  · refine (hW.isCoherent (r' := fun _ => 0) (fun _ => rfl) (fun k => ?_) (fun k => ?_)
      N.isCoherent).of_injective ?_
    · rcases k with k | k <;> rfl
    · rcases k with k | k <;> rfl
    · rintro (i | i) (j | j) h
      · rfl
      · exact absurd h (by norm_num [endSign])
      · exact absurd h (by norm_num [endSign])
      · rfl
  · classical
    funext x y
    have h1 := hW.number_signs (o := N.signs) (c := fun _ _ => ()) (U := univ)
      (x := SliceDatum.limits (x ()) (y ()))
      (x' := limits x y) fun k => by rcases k with k | k <;> rfl
    have h2 := N.isCoherent.number_eq (fun b v => N.isRegular b.1 b.2 v) (x ()) (y ())
    have h3 {S : Set (ℝ × N.datum.Slice → FormSpace)} :
        {z : Unit × (ℝ × N.datum.Slice → FormSpace) | z.2 ∈ S ∧ z.1 ∈ univ} = {z | z.2 ∈ S} :=
      ext fun z => and_iff_left trivial
    refine Eq.symm ((h1.trans ((congrArg (((N.datum.family Unit).problem
      fun _ _ => ()).number · _) h3).trans h2)).trans ?_)
    simp [Matrix.one_apply]

/-- **The numbers of solutions on a cylinder** are homotopic to the unit matrix, up to a sign. -/
theorem IsIsomorphism.isHomotopic_one {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} {j U}
    (hj : (SliceType.line N N.isLocallyDouble.hasIndexStep).IsIsomorphism X j U)
    {c : Entries (fun _ : Unit => N) fun _ : Unit => N}
    (hc : IsCount X r r' c) :
    Entries.IsHomotopic r r' (fun x y => (1 : Matrix N.Generator N.Generator ℤ) (x ()) (y ()))
      c := by
  let L := SliceType.line N N.isLocallyDouble.hasIndexStep
  let l := SliceType.lineModel N N.isLocallyDouble.hasIndexStep
  obtain ⟨m, hm⟩ := hc.exists_model
  obtain ⟨c₀, ⟨P, o, h1, ⟨R, h2⟩, h3⟩, h4⟩ := hj.exists_isCount l m hc.1 hc.2.1
  have hM : @BorelSpace (ℝ × N.datum.Slice) _ (borel _) := @BorelSpace.mk _ _ (borel _) rfl
  have hM' (U : Set L.Space) (hU : IsClopen U) :=
    l.exists_time_pos (isClopenOnStrata hU)
  have h5 : l.IsCount l.ends.continuationData r r'
      fun x y => (1 : Matrix N.Generator N.Generator ℤ) (x ()) (y ()) :=
    @exists_entries_eq_one N r r' (borel _) hM
  have h6 : l.IsCount l.ends.continuationData r r' c₀ :=
    ⟨P, o, h1, ⟨R, fun l => QuaternionBundle.Ends.slicedData_subset hM' (h2 l)⟩, h3⟩
  refine (Model.IsCount.isHomotopic (c := Bool.rec _ c₀) (Bool.rec h5 h6)
    (fun _ _ => QuaternionBundle.Ends.continuationData_mono)
    QuaternionBundle.Ends.mem_continuationData_congr hc.1 hc.2.1 fun hQ σ =>
      comparisonLaws_of_isContinuationClass σ N.isLocallyDouble.prod.hasIndexStep (by norm_num)
        (fun _ => l.exists_time_pos)
          QuaternionBundle.Ends.isContinuationClass_continuationData
            (QuaternionBundle.Ends.isPathClosed_continuationData hM' hQ)).trans ?_
  exact Model.IsCount.isHomotopic (c := Bool.rec c₀ c) (Bool.rec h4 hm)
    (fun _ _ => QuaternionBundle.Ends.slicedData_mono)
    QuaternionBundle.Ends.mem_slicedData_congr hc.1 hc.2.1 Model.comparisonLaws

end Bordism

end FurtherProofs.Orbifold
