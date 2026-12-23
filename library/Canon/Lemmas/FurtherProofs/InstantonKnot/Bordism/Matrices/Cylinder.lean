/-
The matrix of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CylinderModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Homotopic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ConstantSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CylinderData

/-!
# The matrix of a cylinder

On the cylinder over a slice there is the equation which is the same at all times.  Its solutions
are constant, so their numbers are the unit matrix.  All other data on a cylinder give the same
numbers, up to homotopy and a factor.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.IsMatrix.isNullHomotopic_of_isCylinder`: **the matrix of a
  cylinder** is homotopic to a multiple of the unit matrix.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

private theorem changeSign_of_injective (hε : Injective ε) (r : κ → ℕ)
    {d : ∀ k, (N k).CriticalClass → ZMod 2} {x k s} : W.changeSign r d x k s = 1 := by
  have h1 (j) : ¬(ε j = ε k ∧ r k < r j) := fun h => (hε h.1 ▸ h.2).false
  simp [changeSign, h1]

variable [J.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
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

variable {N : FloerSlice} {W : N.datum.bundle.cylinder.Ends
    (slice (fun _ : Unit => N) fun _ : Unit => N) (endSign Unit Unit)}
  (hW : W.IsReindexed N.datum.cylinder
    ((Equiv.ofUnique Unit (Fin 1)).sumCongr (Equiv.ofUnique Unit (Fin 1))))
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ}
include hW

/-- The ends of the cylinder move in time. -/
private theorem endAt_eq (k : Unit ⊕ Unit) :
    (∀ p, ((W.endAt k).map p).1 = p.1 + endSign Unit Unit k) ∧
      ∀ x, 0 < endSign Unit Unit k * (x.1 - endSign Unit Unit k) → x ∈ (W.endAt k).map.target := by
  rcases k with k | k
  · rw [eq_of_heq (hW.endAt_heq (.inl ()))]
    exact ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩
  · rw [eq_of_heq (hW.endAt_heq (.inr ()))]
    exact ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩

/-- The numbers of solutions of the equation which is the same at all times. -/
private theorem exists_entries_eq_one [mM : MeasurableSpace (ℝ × N.datum.Slice)]
    [hM : BorelSpace (ℝ × N.datum.Slice)]
    (ho : SliceDatum.IsCoherent (N := N.datum) N.degree (o₀ N)) :
    ∃ (P : Family N.datum.bundle.cylinder Unit) (o : ∀ x, P.Signs (W.withLimits x)),
      P.IsCylindrical W ∧ (∃ R, ∀ l, (P.metric l, P.term l) ∈ W.continuationData R) ∧
      (∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) ∧
      IsCoherent o₀ r r' P o ∧ (fun x y => (1 : Matrix N.Generator N.Generator ℂ) (x ()) (y ())) =
        entries o (P.problem fun _ _ => ()) univ := by
  obtain rfl : mM = Prod.instMeasurableSpace := hM.measurable_eq.trans BorelSpace.measurable_eq.symm
  refine ⟨N.datum.family Unit, hW.signs (o₀ N),
    hW.isCylindrical (N.datum.isCylindrical_family Unit), ⟨1, fun l =>
      QuaternionBundle.Ends.mem_continuationData_of_dependsOn (.inr ()) (endAt_eq hW) le_rfl one_pos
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
      ho).of_injective ?_
    · rcases k with k | k <;> rfl
    · rcases k with k | k <;> rfl
    · rintro (i | i) (j | j) h
      · rfl
      · exact absurd h (by norm_num [endSign])
      · exact absurd h (by norm_num [endSign])
      · rfl
  · classical
    funext x y
    have h1 := hW.number_signs (o := o₀ N) (c := fun _ _ => ()) (U := univ)
      (x := SliceDatum.limits (N.classEquiv.symm (x ())) (N.classEquiv.symm (y ())))
      (x' := limits x y) fun k => by rcases k with k | k <;> rfl
    have h2 := ho.number_eq (fun b v => N.isRegular b.1 b.2 v) (N.classEquiv.symm (x ()))
      (N.classEquiv.symm (y ()))
    have h3 {S : Set (ℝ × N.datum.Slice → FormSpace)} :
        {z : Unit × (ℝ × N.datum.Slice → FormSpace) | z.2 ∈ S ∧ z.1 ∈ univ} = {z | z.2 ∈ S} :=
      ext fun z => and_iff_left trivial
    refine Eq.symm ((congrArg Int.cast (h1.trans ((congrArg (((N.datum.family Unit).problem
      fun _ _ => ()).number · _) h3).trans h2))).trans ?_)
    simp [Matrix.one_apply]

omit hW in
/-- **The numbers of solutions on a cylinder** are homotopic to the unit matrix, up to a sign. -/
theorem IsCylinder.isHomotopic (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}
    (hσ : ∀ {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} (m : X.Model)
      (Q : Perturbation m.bundle), Nonempty (SignSystem m.ends Q o₀ r r'))
    (ho : SliceDatum.IsCoherent (N := N.datum) N.degree (o₀ N)) (h : X.IsCylinder) {m : X.Model}
    {c : Entries (fun _ : Unit => N) fun _ : Unit => N}
    (hc : m.IsCount m.ends.slicedData o₀ r r' c) :
    Entries.IsHomotopic r r' (fun x y => (1 : Matrix N.Generator N.Generator ℂ) (x ()) (y ()))
      c := by
  obtain ⟨W, hW⟩ : ∃ W : N.datum.bundle.cylinder.Ends (slice (fun _ : Unit => N) fun _ : Unit => N)
      (endSign Unit Unit), W.IsReindexed N.datum.cylinder
        ((Equiv.ofUnique Unit (Fin 1)).sumCongr (Equiv.ofUnique Unit (Fin 1))) :=
    N.datum.cylinder.exists_isReindexed _ (fun k => by rcases k with k | k <;> rfl)
      fun k => by rcases k with k | k <;> rfl
  obtain ⟨j, hj⟩ := h.exists_isIsomorphism
  obtain ⟨c₀, ⟨P, o, h1, ⟨R, h2⟩, h3⟩, h4⟩ := hj.exists_isCount (N.lineModel W hW) m (hσ m)
  have hM : @BorelSpace (ℝ × N.datum.Slice) _ (borel _) := @BorelSpace.mk _ _ (borel _) rfl
  have hM' (U : Set N.line.Space) := (N.lineModel W hW).exists_time_pos (U := U)
  refine (Model.IsCount.isHomotopic (𝒟 := (N.lineModel W hW).ends.continuationData)
    (@exists_entries_eq_one N W hW o₀ r r' (borel _) hM ho)
    ⟨P, o, h1, ⟨R, fun l => QuaternionBundle.Ends.slicedData_subset hM' (h2 l)⟩, h3⟩
    (fun _ _ => QuaternionBundle.Ends.continuationData_mono)
    QuaternionBundle.Ends.mem_continuationData_congr (hσ _) fun hQ σ =>
      comparisonLaws_of_isContinuationClass ho₀ σ (by simp) hM'
        QuaternionBundle.Ends.isContinuationClass_continuationData
          (QuaternionBundle.Ends.isPathClosed_continuationData hM' hQ)).trans ?_
  exact h4.isHomotopic hc (fun _ _ => QuaternionBundle.Ends.slicedData_mono)
    QuaternionBundle.Ends.mem_slicedData_congr (hσ m) (Model.comparisonLaws ho₀)

omit hW in
/-- **The matrix of a cylinder** is homotopic to a multiple of the unit matrix. -/
theorem IsMatrix.isNullHomotopic_of_isCylinder (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}
    (hσ : ∀ {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} (m : X.Model)
      (Q : Perturbation m.bundle), Nonempty (SignSystem m.ends Q o₀ r r'))
    (ho : SliceDatum.IsCoherent (N := N.datum) N.degree (o₀ N)) (h : X.IsCylinder)
    {c : Entries (fun _ : Unit => N) fun _ : Unit => N} (hc : IsMatrix o₀ X r r' c) :
    ∃ a : ℂ, a ≠ 0 ∧ Entries.IsNullHomotopic r r' fun x y =>
      c x y - a * (1 : Matrix N.Generator N.Generator ℂ) (x ()) (y ()) := by
  obtain ⟨a, ha, c, hc, rfl⟩ := hc
  obtain ⟨m, h1⟩ := hc.exists_model
  obtain ⟨b, hb, h2⟩ := (h.isHomotopic ho₀ hσ ho h1).exists_isNullHomotopic one_ne_zero ha
  rw [one_smul] at h2
  exact ⟨b, hb, h2⟩

end Bordism

end FurtherProofs.InstantonKnot
