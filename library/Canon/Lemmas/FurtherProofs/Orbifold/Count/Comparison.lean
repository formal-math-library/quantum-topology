/-
The numbers of solutions of two families over an orbifold which agree far out are homotopic.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SidesOfFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedSigns

/-!
# Comparison of families over orbifolds

Let two families of metrics and perturbations on a bordism have the same parameters and agree far
out.  They are joined by a homotopy, and the solutions over its boundary are those of the two
families.  So the difference of their numbers is homotopic to zero.  The homotopy is the number of
the solutions over the interior.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.SignSystem`: orientations for all families on a bordism.
* `FurtherProofs.Orbifold.Bordism.boundarySign`,
  `FurtherProofs.Orbifold.Bordism.homotopySign`: the signs of boundaries.
* `FurtherProofs.Orbifold.Bordism.ComparisonLaws`: what the comparison uses of the analysis.

## Main result

* `FurtherProofs.Orbifold.Bordism.ComparisonLaws.sub_eq_of_homotopy`: **the boundary of a
  homotopy**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Metric Module
open FurtherProofs.InstantonKnot (lastSign lastSign_eq productSign)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Coherent orientations for all families on a bordism with the ends `W`.  The incoming ends have
the order `r`, the outgoing ones the order `r'`. -/
abbrev SignSystem (W : F.Ends (slice N N') (endSign ι κ)) (Q : Perturbation F) (r : ι → ℕ)
    (r' : κ → ℕ) : Type _ :=
  W.SignSystem Q (Sum.elim r r') (fun e => (Sum.elim N N' e).degree)
    fun e => (Sum.elim N N' e).signs

variable {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F} {r : ι → ℕ} {r' : κ → ℕ}

/-- The sign of the boundary formula for families with parameters in `Λ`. -/
def boundarySign (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] : ℤ :=
  productSign Unit ℝ * (-1) ^ finrank ℝ Λ

/-- The sign of the boundary of a homotopy between families with parameters in `Λ`. -/
def homotopySign (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] : ℤ :=
  lastSign Λ * lastSign Unit * boundarySign (Λ × ℝ)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Classical in
/-- **What the comparison of families uses** of the analysis of the equation: the boundary formula,
and regular families with values in `𝒟` which do not change where they are regular already. -/
structure ComparisonLaws (σ : SignSystem W Q r r')
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) : Prop
    extends W.IsAmple Q 𝒟 where
  number_level_eq : ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {P : Family F Λ} (hP : P.IsOver W Q) {φ : Λ → ℝ} {c : ℝ}, ContDiff ℝ ∞ φ → 0 < c →
      IsCompact {l | φ l ≤ c} →
      let P' := P.problem fun _ _ => ()
      (∀ x, P'.IsRegularTo {z | z.2 ∈ W.withLimits x ∧ φ z.1 ≤ c} 1) →
      (∀ x, (P'.level (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) → ∀ x y,
        Finite (Quotient ((P'.level (fun l _ => φ l) 0).setoid
          (W.ofDimension P' (limits x y) 1))) ∧
        let K : Entries N N' := entries (σ.signs hP) P' {l | φ l < 0}
        (P'.level (fun l _ => φ l) 0).number {z | z.2 ∈ W.withLimits (limits x y)}
          (σ.signs hP (limits x y)).sgn =
            boundarySign Λ *
              (K.differentialRight r x y + (-1) ^ (finrank ℝ Λ + 1) * K.differentialLeft r' x y)

variable {σ : SignSystem W Q r r'} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  (h : ComparisonLaws σ 𝒟)
include h

namespace ComparisonLaws

/-- **The boundary of a homotopy** `R` between the families `P 1` and `P (-1)`. -/
theorem sub_eq_of_homotopy {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {R : Family F (Λ × ℝ)} (hR : R.IsOver W Q) {P : ℤˣ → Family F Λ}
    (hP : ∀ i, (P i).IsOver W Q)
    (hRP : ∀ i l, ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), R.AgreesAt m (P i) m.1)
    (hRr : ∀ x, (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hd : ∀ x, ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x}, ∀ d ≤ 1,
      (R.problem fun _ _ => ()).HasDimension z d → ‖z.1.1‖ < ρ)
    (hd0 : ∀ x, ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x},
      (R.problem fun _ _ => ()).HasDimension z 0 → |z.1.2| < 1) (x y) :
    (∀ i, ((P i).problem fun _ _ => ()).IsCounted {z | z.2 ∈ W.withLimits (limits x y)} fun z =>
      (σ.signs (hP i) (limits x y)).sgn z (((P i).problem fun _ _ => ()).linearization z)) ∧
    let K : Entries N N' := fun x y => σ.number hR univ (limits x y)
    σ.number (hP 1) univ (limits x y) - σ.number (hP (-1)) univ (limits x y) =
      homotopySign Λ *
        (K.differentialRight r x y + (-1) ^ finrank ℝ Λ * K.differentialLeft r' x y) := by
  let f : ContDiffBump (0 : Λ) := ⟨ρ, ρ + 1, hρ, by linarith⟩
  let g (l : Λ) : ℝ := 2 * (1 - f l)
  have h3 (x) : ∀ z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x}, ∀ d ≤ 1,
      (R.problem fun _ _ => ()).HasDimension z d → g =ᶠ[𝓝 z.1.1] 0 := by
    intro z hz d hd1 hzd
    have h4 := hd x z hz d hd1 hzd
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const h4] with l hl
    have h4 : f l = 1 := f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hl.le)
    simp [g, h4]
  have h4 : ContDiff ℝ ∞ fun z : Λ × ℝ => g z.1 + z.2 ^ 2 - 1 := by
    have h4 : ContDiff ℝ ∞ fun z : Λ × ℝ => f z.1 := f.contDiff.comp contDiff_fst
    exact ((contDiff_const.mul (contDiff_const.sub h4)).add (contDiff_snd.pow 2)).sub contDiff_const
  have h5 : IsCompact {z : Λ × ℝ | g z.1 + z.2 ^ 2 - 1 ≤ 1 / 2} := by
    refine ((isCompact_closedBall (0 : Λ) (ρ + 1)).prod (isCompact_closedBall (0 : ℝ)
      2)).of_isClosed_subset (isClosed_le h4.continuous continuous_const) fun z hz => ?_
    have hz : 2 * (1 - f z.1) + z.2 ^ 2 - 1 ≤ 1 / 2 := hz
    refine ⟨?_, mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq (by
      linarith [f.le_one (x := z.1)]) zero_le_two)⟩
    by_contra hc
    rw [f.zero_of_le_dist (not_le.1 hc).le] at hz
    nlinarith
  have h6 (i : ℤˣ) (l : Λ) : (R.problem fun _ _ => ()).AgreesNear
      (((P i).problem fun _ _ => ()).comp Prod.fst) (l, ((i : ℤ) : ℝ)) :=
    (hRP i l).mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  have h7 (i : ℤˣ) (x) : ((P i).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0 :=
    fun z hz => (h6 i z.1).isRegularTo_iff (k := 0) (A := z.2).1
      ((hRr x).mono (singleton_subset_iff.2 hz.2)) z ⟨hz.1, rfl⟩
  obtain ⟨h7, h8⟩ := h.number_level_eq hR h4 one_half_pos h5
    (fun x => (hRr x).mono fun z hz => hz.1) (fun x => Problem.isRegularTo_level
      (P := fun i => (P i).problem fun _ _ => ()) h6 (h3 x) fun i => h7 i x) x y
  obtain ⟨h9, h10⟩ := σ.number_level_eq hR hP hRP _ (h3 _) h7
  refine ⟨h9, ?_⟩
  intro K
  have h11 : lastSign Λ * lastSign Unit * (lastSign Λ * lastSign Unit) = 1 := by
    rcases lastSign_eq Λ with h | h <;> rcases lastSign_eq Unit with h' | h' <;> simp [h, h']
  have h12 : entries (σ.signs hR) (R.problem fun _ _ => ()) {z | g z.1 + z.2 ^ 2 - 1 < 0} =
      fun x y => σ.number hR univ (limits x y) := by
    funext x y
    refine (σ.number_congr hR (U' := univ) fun z hz hz0 => ⟨fun _ => trivial,
      fun _ => ?_⟩)
    have h13 : g z.1.1 = 0 := (h3 _ z hz 0 zero_le_one hz0).self_of_nhds
    have h14 := (sq_lt_one_iff_abs_lt_one z.1.2).2 (hd0 _ z hz hz0)
    show g z.1.1 + z.1.2 ^ 2 - 1 < 0
    linarith
  rw [h10, h12, finrank_prod, finrank_self, add_assoc, pow_add, one_add_one_eq_two, neg_one_sq,
    mul_one] at h8
  rw [homotopySign, mul_assoc]
  exact ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) h11).trans (one_mul _))).symm.trans
    (congrArg _ h8)

end ComparisonLaws

end FurtherProofs.Orbifold.Bordism
