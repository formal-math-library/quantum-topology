/-
The numbers of closed sums exist.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ClosedDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProperIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PlaneSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ClosedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LongPlaneNeck

/-!
# The numbers of closed sums exist

A closed sum consists of two halves with a long neck between them.  Its charge and the index of the
equation of anti-self-duality are determined by flat connections on the halves.  If the index is
four and the bundle is odd over tori in the slice of the neck, then the numbers of the closed sum
exist for all long necks.

## Main definitions

* `FurtherProofs.InstantonKnot.Half.HasFlatSlice L a`: a flat connection of index zero on a half,
  with the slices `a`.
* `FurtherProofs.InstantonKnot.ClosedSum.HasIndexFour S`: the charge is `1 / 2` and the index is
  four.

## Main results

* `FurtherProofs.InstantonKnot.ClosedSum.eventually_isRegularTo`: **the solutions are regular**.
* `FurtherProofs.InstantonKnot.ClosedSum.HasIndexFour.exists_hasNumbers`: **the numbers exist**.
* `FurtherProofs.InstantonKnot.ClosedSum.HasIndexFour.of_hasFlatSlice`: closed sums of other
  halves.
-/

open scoped Manifold ContDiff Quaternion Real Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {X Y : Type*} [TopologicalSpace X] [ChartedSpace H₁ X]
  [IsManifold I₁ ∞ X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [ChartedSpace H₁ Y]
  [IsManifold I₁ ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {K : SliceDatum J}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {L : Half I₁ X K 1} {R : Half I₁ Y K (-1)} (S : ClosedSum I M L R)

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [J.Boundaryless]
  [MeasurableSpace X] [BorelSpace X] in
theorem Half.sigmaCompactSpace {ε : ℝ} (L : Half I₁ X K ε) : SigmaCompactSpace X :=
  ⟨⟨fun m => {x | L.ends.time x ≤ m}, fun m => L.ends.isEndSystem.isCompact_le m,
    eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (L.ends.time x))⟩⟩

/-- The half `L` has a flat connection of index zero, whose slices on the end are `a`. -/
def Half.HasFlatSlice {ε : ℝ} (L : Half I₁ X K ε) (a : K.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    Prop :=
  ∃ A, L.bundle.IsConnection A ∧ (∀ i j x, L.bundle.curvature A i j x = 0) ∧
    (∀ t y, 0 < ε * t → A ((L.ends.endAt (.inl ())).map (t, y)) = liftForm (a y)) ∧
      (0 : Perturbation L.bundle).problem.HasDimension ((), A) 0

omit [PreconnectedSpace M] in
/-- The charge and the index of a closed sum are determined by the slices. -/
private theorem ClosedSum.charge_eq [I₁.Boundaryless] [T2Space X] [T2Space Y]
    (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE' : finrank ℝ E' = 3)
    (hK : K.term.IsRegular) {a b : {a // K.term.IsCritical a}} (hL : L.HasFlatSlice a.1)
    (hR : R.HasFlatSlice b.1) (n : ℕ) {A : M → FormSpace} (hA : (S.bundle n).IsConnection A) :
    (S.bundle n).charge A = K.bundle.chernSimonsDifference 0 b.1 -
      K.bundle.chernSimonsDifference 0 a.1 ∧
    ∀ {d : ℤ}, (0 : Perturbation (S.bundle n)).problem.HasDimension ((), A) d →
      ∀ᶠ δ in 𝓝[>] 0, d - 8 * (S.bundle n).charge A = K.limitPart δ ⟦b⟧ - K.limitPart δ ⟦a⟧ := by
  obtain ⟨A₁, hA₁, hA₁0, hA₁a, hA₁d⟩ := hL
  obtain ⟨A₂, hA₂, hA₂0, hA₂b, hA₂d⟩ := hR
  have := L.sigmaCompactSpace
  have := R.sigmaCompactSpace
  have hS := S.isStretching
  have hX := hS.joinsEnds n
  have h1 := hX.charge_eq_of_constant hA hA₁ hA₂ (α := fun _ => a) (β := fun _ => b) (c := 0)
    (fun _ t y ht => hA₁a t y (by linarith)) (fun _ t y ht => hA₂b t y (by linarith)) (S.ends n)
  have h0 : L.bundle.charge A₁ = 0 ∧ R.bundle.charge A₂ = 0 := by
    constructor <;> simp [QuaternionBundle.charge, QuaternionBundle.chargeDensity, hA₁0, hA₂0]
  refine ⟨by simpa [h0] using h1, fun {d} hd => ?_⟩
  have h2 := hX.hasDimension_eq_of_constant hA hA₁ hA₂ (α := fun _ => a) (β := fun _ => b) (c := 0)
    (fun _ t y ht => hA₁a t y (by linarith)) (fun _ t y ht => hA₂b t y (by linarith))
      (hS.hasOuterEnds n) hE hE₁ hE₁ hE' (fun _ => hK) (P := 0) ⟨0, isEmptyElim⟩
      hS.isCylindrical_left.isAdapted hS.isCylindrical_right.isAdapted hd hA₁d hA₂d
  simpa [h0] using h2

/-- **Regular solutions**: on long necks all solutions of bounded charge are regular, if the bundle
is odd over tori in the slice. -/
theorem ClosedSum.eventually_isRegularTo [Nonempty K.Slice] {ℓ ℓ' : ℝ}
    {θ : ℝ × ℝ → K.Slice → K.Slice} (hK : K.bundle.HasOddOrbits 1 2 ℓ ℓ' θ) (c : ℝ) :
    ∀ᶠ n in atTop, ∀ d,
      (0 : Perturbation (S.bundle n)).problem.IsRegularTo {z | (S.bundle n).charge z.2 ≤ c} d := by
  obtain ⟨r, hr, h⟩ := hK.exists_isRegularTo (I := I) c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn
  obtain ⟨κ, hκ⟩ := S.exists_hasPlaneFactor n
  have hX := S.isStretching.joinsEnds n
  refine h hκ (j := (S.neck n).neck L.ends 3 ()) (a := 3) (b := 2 * (n + 1) + 6 - 3) ?_
    (by linarith) ?_
  · exact ((L.ends.endAt (.inl ())).isIdentification.trans hX.isIdentification_left).restrOpen _
  · rw [hX.source_neck le_rfl]

/-- All connections on the bundles of the closed sum have the charge `1 / 2` and the index four. -/
structure ClosedSum.HasIndexFour : Prop where
  charge_eq {n : ℕ} {A : M → FormSpace} : (S.bundle n).IsConnection A →
    (S.bundle n).charge A = 1 / 2
  hasDimension {n : ℕ} {A : M → FormSpace} : (S.bundle n).IsConnection A →
    (0 : Perturbation (S.bundle n)).problem.HasDimension ((), A) 4

variable {S}

/-- **The numbers exist** for long necks. -/
theorem ClosedSum.HasIndexFour.exists_hasNumbers [Nonempty M] [Nonempty K.Slice]
    (hS : S.HasIndexFour) {ℓ ℓ' : ℝ} {θ : ℝ × ℝ → K.Slice → K.Slice}
    (hK : K.bundle.HasOddOrbits 1 2 ℓ ℓ' θ) : ∃ p q, S.HasNumbers p q := by
  have h (n : ℕ) : ∃ p q, (∀ d, (0 : Perturbation (S.bundle n)).problem.IsRegularTo
      {z | (S.bundle n).charge z.2 ≤ 1 / 2} d) →
        (S.bundle n).HasNumbers (fun _ => surfaceBivector (1 / π)) p q := by
    obtain ⟨κ, hκ⟩ := S.exists_hasPlaneFactor n
    obtain ⟨o, ho⟩ := hκ.exists_isInvariant (0 : Perturbation (S.bundle n)) univ
    have hv : (S.frame n).volume.real univ ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2
      (isOpen_univ.measure_pos (S.frame n).volume univ_nonempty).ne'
    refine ⟨_, _, fun h => ⟨fun {A} hA => ?_, o, ho, (div_mul_cancel₀ _ hv).symm, rfl⟩⟩
    obtain ⟨D, hD, hF, hd⟩ := hS.hasDimension hA.isConnection
    exact ⟨D, hD, hF, hd, h 4 ((), A)
      ⟨Perturbation.isSolution_problem_iff.2 hA, (hS.charge_eq hA.isConnection).le⟩ D hD hF hd.le⟩
  choose p q h using h
  exact ⟨p, q, (S.eventually_isRegularTo hK (1 / 2)).mono h⟩

variable {X₀ Y₀ : Type*} [TopologicalSpace X₀] [ChartedSpace H₁ X₀] [IsManifold I₁ ∞ X₀]
  [MeasurableSpace X₀] [BorelSpace X₀] [TopologicalSpace Y₀] [ChartedSpace H₁ Y₀]
  [IsManifold I₁ ∞ Y₀] [MeasurableSpace Y₀] [BorelSpace Y₀] {E₀ : Type*} [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless] {M₀ : Type*}
  [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [MeasurableSpace M₀]
  [BorelSpace M₀] [T2Space M₀] [CompactSpace M₀] {L₀ : Half I₁ X₀ K 1} {R₀ : Half I₁ Y₀ K (-1)}
  {S₀ : ClosedSum I₀ M₀ L₀ R₀}

omit [PreconnectedSpace M] in
/-- **Closed sums of other halves** whose flat connections have the same slices. -/
theorem ClosedSum.HasIndexFour.of_hasFlatSlice [I₁.Boundaryless] [T2Space X] [T2Space Y]
    [T2Space X₀] [T2Space Y₀] (h₀ : S₀.HasIndexFour) (hE₀ : finrank ℝ E₀ = 4)
    (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE' : finrank ℝ E' = 3)
    (hK : K.term.IsRegular) {a b : {a // K.term.IsCritical a}} (hL₀ : L₀.HasFlatSlice a.1)
    (hR₀ : R₀.HasFlatSlice b.1) (hL : L.HasFlatSlice a.1) (hR : R.HasFlatSlice b.1) :
    S.HasIndexFour := by
  have h0 := (S₀.bundle 0).isConnection_zero
  obtain ⟨h1, h2⟩ := S₀.charge_eq hE₀ hE₁ hE' hK hL₀ hR₀ 0 h0
  have h3 {n : ℕ} {A : M → FormSpace} (hA : (S.bundle n).IsConnection A) :
      (S.bundle n).charge A = 1 / 2 :=
    (S.charge_eq hE hE₁ hE' hK hL hR n hA).1.trans (h1.symm.trans (h₀.charge_eq h0))
  refine ⟨h3, fun {n A} hA => ?_⟩
  have h4 := ((0 : Perturbation (S.bundle n)).family Unit).hasDimension_index (l := ())
    (fun _ => Matrix.PosDef.one) hA hA ((isCompact_range hA.1.continuous_norm).bddAbove.imp
      fun _ h x => h ⟨x, rfl⟩)
  obtain ⟨δ, h5, h6⟩ := ((h2 (h₀.hasDimension h0)).and
    ((S.charge_eq hE hE₁ hE' hK hL hR n hA).2 h4)).exists
  rw [← h5, h3 hA, h₀.charge_eq h0] at h6
  have h7 := sub_left_injective h6
  exact (Int.cast_injective h7) ▸ h4

end FurtherProofs.InstantonKnot
