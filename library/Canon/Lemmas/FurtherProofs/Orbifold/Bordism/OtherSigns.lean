/-
Other signs of a closed three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Boundary
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Comparison
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OfEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.SingleEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant

/-!
# Other signs of a closed three-orbifold

The signs of the trajectories over a closed three-orbifold belong to a one-form.  For two one-forms
the constant connections over the cylinder have signs, too, and the numbers of trajectories differ
by these signs of the generators.

## Main result

* `FurtherProofs.Orbifold.FloerSlice.exists_eq_mul_differential`: **other signs** change the
  differential by signs of the generators.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle.Ends (ofCobordism isReindexed_ofCobordism)
open FurtherProofs.InstantonKnot (corner_bordered endSign isInvertible_bordered pathForm
  productSign productSign_mul_self)
open Bordism (entries)

/-- The signs of regular solutions are units. -/
private theorem isUnit_sgn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {P : Family F Unit} {S : Set (M → FormSpace)} (o : P.Signs S)
    {z : Unit × (M → FormSpace)} (hz : z.2 ∈ S) (hA : F.theory.IsField z.2)
    (hr : (P.problem fun _ _ => ()).IsRegular z) :
    IsUnit (o.sgn z ((P.problem fun _ _ => ()).linearization z)) := by
  obtain ⟨L, hL, hi⟩ := hr
  have h1 : o.sgn z L =
      o.signOf (⟨z, hz⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S}) L := dif_pos hz
  rw [hL.linearization_eq, h1]
  exact Int.isUnit_iff.2 (o.sign_eq_one_or ((corner_bordered L).trans (hL.fieldOperator_eq hA).symm)
    (isInvertible_bordered hi))

/-- **Other signs** change the differential by signs of the generators. -/
theorem FloerSlice.exists_eq_mul_differential (N : FloerSlice) {u : N.datum.UnitForm}
    (hu : u.IsSmooth) {d : N.Generator → ZMod 2} {o : N.datum.Signs}
    (hd : N.datum.cylinder.HasParity (N.datum.family Unit)
      fun x => d (x (.inl 0)) + d (x (.inr 0)))
    (hu' : ∃ σ, N.datum.IsNormal u o σ) (ho : SliceDatum.IsCoherent d o)
    {n : Matrix N.Generator N.Generator ℤ} (hn : SliceDatum.IsCount o n) (hn' : ∀ s, n s s = 0) :
    ∃ c : N.Generator → ℤˣ, ∀ s t, n s t = c s * c t * N.differential s t := by
  let K : FloerSlice := { N with
    unitForm := u
    isSmooth_unitForm := hu
    degree := d
    hasParity_cylinder := hd
    signs := o
    isNormal := hu'
    isCoherent := ho
    differential := n
    differential_self := hn'
    isCount := hn }
  have hW := isReindexed_ofCobordism (K := N) (K' := K) N.datum.cylinder
  have hP := hW.isCylindrical (N.datum.isCylindrical_family Unit)
  obtain ⟨o₁, ho₁⟩ := Bordism.exists_isCoherent (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _) hP
  let F : Entries (fun _ : Unit => N) fun _ : Unit => K :=
    entries o₁ ((N.datum.family Unit).problem fun _ _ => ()) univ
  have h0 (x) : ((N.datum.family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (ofCobordism (K := N) (K' := K) N.datum.cylinder).withLimits x} 1 := by
    rw [hW.withLimits_eq (hW.heq_limits x)]
    exact fun z hz L hL hF hk => N.isRegularUpTo.isRegularTo _ z hz L hL hF (hk.trans (by norm_num))
  have h1 : F.differentialRight (fun _ => 0) = F.differentialLeft fun _ => 0 := by
    funext x y
    have h1 (x) : IsEmpty ((((N.datum.family Unit).problem fun _ _ => ()).level
        (fun _ _ => (-1 : ℝ)) 0).solutions
          {z | z.2 ∈ (ofCobordism (K := N) (K' := K) N.datum.cylinder).withLimits x}) :=
      ⟨fun z => absurd (Problem.mem_solutions_level.1 z.2).2 (by norm_num)⟩
    have h2 := (ho₁.number_level_eq hP (N.isLocallyDouble.prod.hasIndexStep)
      (by norm_num) N.datum.exists_time_pos (φ := fun _ => -1) (c := 1) contDiff_const one_pos
      (toFinite _).isCompact (fun x => (h0 x).mono fun z hz => hz.1)
      (fun x z hz => ((h1 x).false ⟨z, hz⟩).elim) x y).2
    have h3 : (((N.datum.family Unit).problem fun _ _ => ()).level (fun _ _ => (-1 : ℝ)) 0).number
        {z | z.2 ∈ (ofCobordism (K := N) (K' := K) N.datum.cylinder).withLimits
          (Bordism.limits x y)} (o₁ (Bordism.limits x y)).sgn = 0 := by
      have := h1 (Bordism.limits x y)
      exact finsum_of_isEmpty _
    have h4 : entries o₁ ((N.datum.family Unit).problem fun _ _ => ()) {_l | (-1 : ℝ) < 0} = F := by
      simp only [neg_lt_zero, zero_lt_one, ofPred_true]
      rfl
    rw [h3, h4, Module.finrank_zero_of_subsingleton, zero_add, pow_one] at h2
    have h5 : Bordism.boundarySign Unit ≠ 0 := by
      have h5 : productSign Unit ℝ ≠ 0 := left_ne_zero_of_mul_eq_one productSign_mul_self
      simpa [Bordism.boundarySign] using h5
    linear_combination (mul_eq_zero.1 h2.symm).resolve_left h5
  have h2 : N.differential * F.toMatrix = F.toMatrix * n :=
    (Entries.toMatrix_differentialRight F).symm.trans ((congrArg Entries.toMatrix h1).trans
      (Entries.toMatrix_differentialLeft F))
  have hl (s t : N.Generator) : (ofCobordism (K := N) (K' := K) N.datum.cylinder).withLimits
      (Bordism.limits (uniqueElim s) (uniqueElim t)) =
        N.datum.cylinder.withLimits (SliceDatum.limits s t) :=
    hW.withLimits_eq fun k => by rcases k with k | k <;> rfl
  let σ (s t : N.Generator) (z : Unit × (ℝ × N.datum.Slice → FormSpace)) : ℤ :=
    (o₁ (Bordism.limits (uniqueElim s) (uniqueElim t))).sgn z
      (((N.datum.family Unit).problem fun _ _ => ()).linearization z)
  have h3 (s t : N.Generator) : F.toMatrix s t = ((N.datum.family Unit).problem fun _ _ => ()).count
      {z | z.2 ∈ N.datum.cylinder.withLimits (SliceDatum.limits s t)} (σ s t) := by
    have h4 {S : Set (ℝ × N.datum.Slice → FormSpace)} :
        {z : Unit × (ℝ × N.datum.Slice → FormSpace) | z.2 ∈ S ∧ z.1 ∈ univ} = {z | z.2 ∈ S} :=
      ext fun z => and_iff_left trivial
    exact congrArg (((N.datum.family Unit).problem fun _ _ => ()).count · (σ s t)) (h4.trans
      (congrArg (fun S => {z : Unit × (ℝ × N.datum.Slice → FormSpace) | z.2 ∈ S}) (hl s t)))
  have h4 (s : N.Generator) : IsUnit (F.toMatrix s s) := by
    induction s using Quotient.inductionOn with | h b
    rw [h3, SliceDatum.count_eq b (fun v => N.isRegular b.1 b.2 v) ()]
    · exact isUnit_sgn _ ((hl _ _).superset (SliceDatum.constant_mem_withLimits b))
        (SliceDatum.isField_constant b.2.1) (SliceDatum.isRegular_constant b.2
          (fun v => N.isRegular b.1 b.2 v) ())
    · intro A B hA hB hA' hB' hAB hr
      exact ((ho₁.isInvariant _).sgn_eq (z := ((), A)) (w := ((), B))
        (N.bundle.cylinder.theory.isCondition_of_subsingleton _) hA hB ((hl _ _).superset hA')
          ((hl _ _).superset hB') rfl hAB hr).2
  have h5 {s t : N.Generator} (h : s ≠ t) : F.toMatrix s t = 0 :=
    (h3 s t).trans (SliceDatum.count_eq_zero h _)
  choose c hc using h4
  refine ⟨c, fun s t => ?_⟩
  have h6 : N.differential s t * c t = c s * n s t := by
    have h6 := congrFun₂ h2 s t
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single t (fun u _ hu => by
      rw [h5 hu, mul_zero]) fun h => (h (Finset.mem_univ _)).elim,
      Finset.sum_eq_single s (fun u _ hu => by rw [h5 hu.symm, zero_mul]) fun h =>
        (h (Finset.mem_univ _)).elim] at h6
    rwa [hc, hc]
  rw [mul_assoc, mul_comm (c t : ℤ), h6, ← mul_assoc, Int.units_coe_mul_self, one_mul]

end FurtherProofs.Orbifold
