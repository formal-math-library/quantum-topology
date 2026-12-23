/-
The boundary of a cylinder of parameters for families of metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Sides
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SignSystem

/-!
# The two sides of a homotopy

A homotopy `R` joins two families `P 1` and `P (-1)` of metrics and perturbations.  The solutions
over its two sides are those of the two families, and they count with opposite signs.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.number_level_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (lastSign)

open OrbifoldSpace

namespace QuaternionBundle.Ends.SignSystem

open FurtherProofs.InstantonKnot (lastSign)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs} (σ : W.SignSystem Q r d o₀)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

omit [SigmaCompactSpace M] in
/-- **The number of solutions over the sides of a homotopy** is the difference of the numbers for
the two families.  These have finitely many regular solutions if there are finitely many over the
sides. -/
theorem number_level_eq {R : Family F (Λ × ℝ)} (hR : R.IsOver W Q) {P : ℤˣ → Family F Λ}
    (hP : ∀ i, (P i).IsOver W Q)
    (hRP : ∀ i l, ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), R.AgreesAt m (P i) m.1) {h : Λ → ℝ} (x)
    (hh : ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x}, ∀ d ≤ 1,
      (R.problem fun _ _ => ()).HasDimension z d → h =ᶠ[𝓝 z.1.1] 0) :
    let R' := (R.problem fun _ _ => ()).level (fun p _ => h p.1 + p.2 ^ 2 - 1) 0
    Finite (Quotient (R'.setoid (W.ofDimension (R.problem fun _ _ => ()) x 1))) →
      (∀ i, ((P i).problem fun _ _ => ()).IsCounted {z | z.2 ∈ W.withLimits x} fun z =>
        (σ.signs (hP i) x).sgn z (((P i).problem fun _ _ => ()).linearization z)) ∧
      R'.number {z | z.2 ∈ W.withLimits x} (σ.signs hR x).sgn =
        lastSign Λ * lastSign Unit * (σ.number (hP 1) univ x - σ.number (hP (-1)) univ x) := by
  intro R' hf
  let P' (i : ℤˣ) : Problem F.theory Λ Unit := (P i).problem fun _ _ => ()
  let K' := {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x}
  have hi (i : ℤˣ) : ((i : ℤ) : ℝ) ^ 2 = 1 ∧ SignType.sign (2 * ((i : ℤ) : ℝ)) = (i : ℤ) := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · norm_num
    · refine ⟨by norm_num, ?_⟩
      rw [sign_neg (by norm_num)]
      rfl
  have h1 (i : ℤˣ) (l : Λ) :
      (R.problem fun _ _ => ()).AgreesNear ((P' i).comp Prod.fst) (l, ((i : ℤ) : ℝ)) :=
    (hRP i l).mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  have h2 {i : ℤˣ} {z : Λ × (M → FormSpace)} (hz : z ∈ (P' i).solutions K')
      (hr : (P' i).IsRegular z) : ((z.1, ((i : ℤ) : ℝ)), z.2) ∈
        R'.solutions (W.ofDimension (R.problem fun _ _ => ()) x 1) := by
    have h2 := (h1 i z.1).isSolution_iff.2 hz.1
    have h3 := (h1 i z.1).hasDimension_iff.2 hr.hasDimension
    refine Problem.mem_solutions_level.2 ⟨⟨h2, hz.2, h3⟩, ?_⟩
    simp only
    rw [(hh _ ⟨h2, hz.2⟩ 1 le_rfl h3).self_of_nhds, (hi i).1, Pi.zero_apply, zero_add, sub_self]
  have h3 (i : ℤˣ) : (P' i).IsCounted K'
      fun z => (σ.signs (hP i) x).sgn z ((P' i).linearization z) := by
    refine Problem.isCounted_of_finite (fun z hz w hw h4 h5 hr =>
      ((σ.isCoherent (hP i)).isInvariant x).sgn_eq (F.theory.isCondition_of_contDiff contDiff_const)
        hz.1.isField hw.1.isField hz.2 hw.2 h4 h5 hr) ?_
    refine .of_injective (fun c => (⟦⟨_, h2 c.1.out.2 c.2⟩⟧ : Quotient (R'.setoid _)))
      fun c c' hc => Subtype.ext ?_
    obtain ⟨h4, h5⟩ := Quotient.exact (s := R'.setoid _) hc
    rw [← c.1.out_eq, ← c'.1.out_eq]
    exact Quotient.sound (s := (P' i).setoid K') ⟨(Prod.ext_iff.1 h4).1, h5⟩
  refine ⟨h3, (Problem.number_level_eq_sum h1 hh h3
    (s := lastSign Λ * lastSign Unit) fun i z hz L hL hLi => ?_).trans ?_⟩
  · have h4 := (σ.signs hR x).signOf_withParameter (L := L) (c := 2 * ((i : ℤ) : ℝ))
      (z := (⟨((z.1, ((i : ℤ) : ℝ)), z.2), hz.2⟩ :
        T.FieldSpace {z : (Λ × ℝ) × (M → FormSpace) | z.2 ∈ W.withLimits x}))
      ((Family.fst_comp_eq_fieldOperator hL hz.1.isField).trans
        (h1 i z.1).fieldOperator_eq.symm) hLi
      (mul_ne_zero two_ne_zero fun h => by simpa [h] using (hi i).1)
    refine (dif_pos hz.2).trans (h4.trans ?_)
    rw [(hi i).2]
    refine congrArg _ (Eq.trans ?_ (dif_pos hz.2).symm)
    exact σ.sign_eq hR (hP i) (hRP i z.1).self_of_nhds x hz.2 _
  · rw [UnitsInt.univ, Finset.sum_pair (by decide)]
    have h4 (i : ℤˣ) : σ.number (hP i) univ x = (P' i).number K' (σ.signs (hP i) x).sgn :=
      congrArg ((P' i).number · _) (ext fun z => and_iff_left (mem_univ z.1))
    rw [h4, h4, Units.val_one, Units.val_neg, Units.val_one, one_mul, neg_one_mul, sub_eq_add_neg]

end QuaternionBundle.Ends.SignSystem

end FurtherProofs.Orbifold
