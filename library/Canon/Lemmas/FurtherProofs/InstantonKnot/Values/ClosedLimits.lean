/-
Integrals over closed manifolds with long necks, as sums over the limits on the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.ComplexSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FlatRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Stretching
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RegularNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ClosedOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProperIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ClosedSums

/-!
# Integrals over closed sums

A closed four-manifold consists of two halves and a long neck.  A form on the connections over the
left half and one over the right half have a product.  Its integral over the anti-self-dual
connections tends, up to a sign, to the sum over the limits on the neck of the products of the
integrals over the halves.  The sign is the same for all forms.

## Main definitions

* `FurtherProofs.InstantonKnot.Half.signs L x`: the complex signs on a half.
* `FurtherProofs.InstantonKnot.ClosedSum.signs S n A`: the complex signs on a closed sum.

## Main results

* `FurtherProofs.InstantonKnot.ClosedSum.isGlued_signs`: the complex signs multiply.
* `FurtherProofs.InstantonKnot.ClosedSum.tendsto_integral`: **the limit of the integrals**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

omit [FiniteDimensional ℝ E] in
/-- A connected manifold meets each of its ends. -/
theorem exists_mem_time_pos [PreconnectedSpace M] {k : κ} (y : (N k).Slice) {U : Set M}
    (hU : IsClopen U) (hU' : U.Nonempty) : ∃ y ∈ U, 0 < W.time y := by
  obtain rfl := (isClopen_iff.1 hU).resolve_left hU'.ne_empty
  have h : 0 < ε k * (ε k * 1) := by rw [← mul_assoc, W.sign_mul_self, one_mul]; exact one_pos
  exact ⟨(W.endAt k).map (ε k * 1, y), mem_univ _,
    h.trans_eq (W.time_map k (p := (ε k * 1, y)) h).symm⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M]

/-- The signs of all connections give the signs of those with given limits. -/
private theorem integral_of_univ {P : Perturbation F} (o : (P.family Unit).Signs univ)
    (x : ∀ k, (N k).CriticalClass) {k : ℕ} (Ω : SectionForm M FormSpace k) :
    W.integral (P := P) (x := x) (o.mono fun _ _ => mem_univ _) Ω =
      (P.problem.integral (W.ofDimension P.problem x k) o.sgn (Ω.onPairs Unit) : ℝ) :=
  congrArg Complex.ofReal (integral_congr_ae (.of_forall fun q =>
    congrArg (fun n : ℤ => (n : ℝ) * _) (o.sgn_mono _ q.exists_mk_eq.choose.mem.1 _)))

end QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {X Y : Type*} [TopologicalSpace X] [ChartedSpace H₁ X]
  [IsManifold I₁ ∞ X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [ChartedSpace H₁ Y]
  [IsManifold I₁ ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {K : SliceDatum J}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {L : Half I₁ X K 1} {R : Half I₁ Y K (-1)} {x y : K.CriticalClass} {a b : ℕ}

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace X]
  [BorelSpace X] in
/-- The vectors of the plane are parallel on a half. -/
private theorem Half.isParallelVector {ε : ℝ} (L : Half I₁ X K ε) {j : Fin 4} (hj : 2 ≤ j) :
    L.frame.IsParallelVector j :=
  L.exists_hasPlaneFactor.choose_spec.isParallelVector hj

/-- The vectors of the plane are parallel on a closed sum. -/
private theorem ClosedSum.isParallelVector (S : ClosedSum I M L R) (n : ℕ) {j : Fin 4}
    (hj : 2 ≤ j) : (S.frame n).IsParallelVector j :=
  (S.exists_hasPlaneFactor n).choose_spec.isParallelVector hj

variable [I.Boundaryless] [I₁.Boundaryless] [J.Boundaryless] [T2Space M] [CompactSpace M]
  [T2Space X] [SigmaCompactSpace X] [T2Space Y] [SigmaCompactSpace Y]

/-- The one-forms on a half are embedded. -/
private theorem Half.exists_isEmbedded {ε : ℝ} (L : Half I₁ X K ε) :
    ∃ C, L.bundle.imaginaryForms.IsEmbedded C :=
  ⟨_, L.bundle.imaginaryForms.isEmbedded L.ends.isEndSystem.exists_isSobolevPiece_univ.choose_spec⟩

/-- The complex signs on a half. -/
def Half.signs {ε : ℝ} (L : Half I₁ X K ε)
    (x : ∀ k, (Sum.elim (fun _ : Unit => K) Empty.elim k : SliceDatum J).CriticalClass) :
    ((0 : Perturbation L.bundle).family Unit).Signs (L.ends.withLimits x) :=
  Perturbation.planeSigns (fun _ _ => rfl) L.exists_isEmbedded.choose_spec
    (L.isParallelVector le_rfl) (L.isParallelVector (by decide)) _

/-- The complex signs on a closed sum. -/
def ClosedSum.signs (S : ClosedSum I M L R) (n : ℕ) (A : Set (M → FormSpace)) :
    ((0 : Perturbation (S.bundle n)).family Unit).Signs A :=
  Perturbation.planeSigns (fun _ _ => rfl)
    (S.bundle n).imaginaryForms.exists_isEmbedded.choose_spec (S.isParallelVector n le_rfl)
    (S.isParallelVector n (by decide)) _

/-- **The complex signs multiply.** -/
theorem ClosedSum.isGlued_signs (S : ClosedSum I M L R)
    (B B' : ∀ k, {B // (Sum.elim (fun _ : Unit => K) Empty.elim k :
      SliceDatum J).term.IsCritical B}) :
    Orientation.IsGlued atTop (fun i => (S.neck i).pieces (ImaginaryForm 4)
      (S.isStretching.isGluedProblem i).left.isIdentification_imaginaryForms
      (S.isStretching.isGluedProblem i).right.isIdentification_imaginaryForms)
      (fun _ _ _ => 1)
      (fun i => (S.ends i).nearSigns (fun x => S.signs i ((S.ends i).withLimits x)) univ
        (LongNeck.outerLimits B B'))
      (L.ends.nearSigns L.signs univ B) (R.ends.nearSigns R.signs univ B') := by
  have h := LongNeck.isGlued_complexOrientation (W := ImaginaryForm 4) (Y := quarterTurn)
    (Y' := quarterTurn) S.neck S.isStretching.tendsto
    (fun i => (S.isStretching.isGluedProblem i).left.isIdentification_imaginaryForms)
    (fun i => (S.isStretching.isGluedProblem i).right.isIdentification_imaginaryForms)
    (fun i => (S.bundle i).jetValue_jetTurn (S.isParallelVector i le_rfl)
      (S.isParallelVector i (by decide)))
    (L.bundle.jetValue_jetTurn (L.isParallelVector le_rfl) (L.isParallelVector (by decide)))
    (R.bundle.jetValue_jetTurn (R.isParallelVector le_rfl) (R.isParallelVector (by decide)))
    quarterTurn_comp_self quarterTurn_comp_self
    (Z := fun i => (S.frame i).FieldSpace
      {z | z.1 ∈ univ ∧ z.2 ∈ (S.ends i).near (LongNeck.outerLimits B B')})
    (Z₁ := L.frame.FieldSpace {z | z.1 ∈ univ ∧ z.2 ∈ L.ends.near B})
    (Z₂ := R.frame.FieldSpace {z | z.1 ∈ univ ∧ z.2 ∈ R.ends.near B'})
    (fun i z => Perturbation.isAlmostComplex_fieldOperator (P := 0) (fun _ _ => rfl)
      (S.bundle i).imaginaryForms.exists_isEmbedded.choose_spec _ _ z.1)
    (fun z => Perturbation.isAlmostComplex_fieldOperator (P := 0) (fun _ _ => rfl)
      L.exists_isEmbedded.choose_spec _ _ z.1)
    (fun z => Perturbation.isAlmostComplex_fieldOperator (P := 0) (fun _ _ => rfl)
      R.exists_isEmbedded.choose_spec _ _ z.1)
  exact h

omit [SigmaCompactSpace X] in
/-- The integrals on a half are zero if the dimension is not divisible by four. -/
theorem Half.HasFlatNumber.integral_eq_zero {ε : ℝ} {L : Half I₁ X K ε} (hL : L.HasFlatNumber x a)
    {u : ∀ k, (Sum.elim (fun _ : Unit => K) Empty.elim k : SliceDatum J).CriticalClass}
    (o : ((0 : Perturbation L.bundle).family Unit).Signs (L.ends.withLimits u)) {k : ℕ}
    (hk : ¬ 4 ∣ k) (Ω : SectionForm X FormSpace k) : L.ends.integral o Ω = 0 := by
  have : IsEmpty (OrbitSpace L.bundle.boundedGaugeGroup
      ((0 : Perturbation L.bundle).problem.SolutionSpace
        (L.ends.ofDimension (0 : Perturbation L.bundle).problem u k))) := ⟨fun q =>
    let z := q.exists_mk_eq.choose
    hk (Int.natCast_dvd_natCast.1 (hL.four_dvd ⟨u, z.isSolution, z.mem.1⟩ z.mem.2))⟩
  exact congrArg Complex.ofReal (integral_of_isEmpty ..)

variable [ConnectedSpace M] [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace K.Slice]

/-- **The limit of the integrals** over the anti-self-dual connections on closed sums with longer
and longer necks.  The signs `χ n` do not depend on the forms. -/
theorem ClosedSum.tendsto_integral (S : ClosedSum I M L R) (hL : L.HasFlatNumber x a)
    (hR : R.HasFlatNumber y b) (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4)
    (hE' : finrank ℝ E' = 3)
    (hreg : ∀ᶠ n in atTop, ∀ A, (S.bundle n).IsSolution 0 A →
      (0 : Perturbation (S.bundle n)).IsRegularPoint 4 A)
    (hp : ∀ᶠ n in atTop, ((0 : Perturbation (S.bundle n)).family Unit).IsProperAt ())
    (hdim : ∀ᶠ n in atTop, ∃ A, (S.bundle n).IsConnection A ∧
      (0 : Perturbation (S.bundle n)).problem.HasDimension ((), A) 4)
    {o : ∀ n, ((0 : Perturbation (S.bundle n)).family Unit).Signs univ} :
    ∃ χ : ℕ → ℤ, (∀ n, χ n = 1 ∨ χ n = -1) ∧ ∀ {k j : ℕ}, k + j = 4 →
      ∀ {𝒟' : Set (X → FormSpace)} {𝒟'' : Set (Y → FormSpace)} {Ω' : SectionForm X FormSpace k}
        {Ψ' : SectionForm X FormSpace (k + 1)} {Ω'' : SectionForm Y FormSpace j}
        {Ψ'' : SectionForm Y FormSpace (j + 1)},
        (∀ A ∈ 𝒟', ∀ u ∈ L.bundle.gaugeGroup, L.bundle.gaugeTransform u A ∈ 𝒟') →
        (∀ A ∈ 𝒟'', ∀ u ∈ R.bundle.gaugeGroup, R.bundle.gaugeTransform u A ∈ 𝒟'') →
        (∀ A ∈ L.ends.solutions 0, L.bundle.IsNeighbourhood 𝒟' A) →
        (∀ A ∈ R.ends.solutions 0, R.bundle.IsNeighbourhood 𝒟'' A) →
        L.bundle.IsIntegrand 𝒟' Ω' Ψ' → R.bundle.IsIntegrand 𝒟'' Ω'' Ψ'' →
        Tendsto (fun n => (S.ends n).integral (P := 0) (x := isEmptyElim)
            ((o n).mono fun _ _ => trivial) ((S.neck n).wedge Ω' Ω'') -
          χ n * ∑ᶠ u : K.CriticalClass, L.ends.integral (L.signs (singleLimit u)) Ω' *
            R.ends.integral (R.signs (singleLimit u)) Ω'') atTop (𝓝 0) := by
  obtain ⟨t₀⟩ : Nonempty K.Slice := ConnectedSpace.toNonempty
  have hX (U : Set X) (hU : IsClopen U) (hU' : U.Nonempty) :=
    L.ends.exists_mem_time_pos (k := .inl ()) t₀ hU hU'
  have hY (U : Set Y) (hU : IsClopen U) (hU' : U.Nonempty) :=
    R.ends.exists_mem_time_pos (k := .inl ()) t₀ hU hU'
  choose s hs h1 using fun n => Perturbation.exists_integral_eq_mul (S.signs n univ) (o n)
  have hc (k : ℕ) : coordinateSign k = 1 ∨ coordinateSign k = -1 :=
    mul_self_eq_one_iff.1 (coordinateSign_mul_self k)
  refine ⟨s, hs, ?_⟩
  intro k j hkj 𝒟' 𝒟'' Ω' Ψ' Ω'' Ψ'' h𝒟' h𝒟'' hN' hN'' hΩ' hΩ''
  -- the integrals converge
  have h2 := S.isStretching.eventually_isIntegrand hX hY hE hE₁ hE₁ hE' (x := isEmptyElim)
    (y := isEmptyElim) (d := k + j) (by omega) (hL.isRegularUpTo _) (hR.isRegularUpTo _) h𝒟' h𝒟''
      hN' hN'' hΩ' hΩ''
  have hi : ∀ᶠ n in atTop, (S.ends n).IsIntegrable (P := 0)
      (x := LongNeck.allLimits isEmptyElim isEmptyElim) (S.signs n _)
        ((S.neck n).wedge Ω' Ω'') := by
    filter_upwards [h2, hreg, hp] with n h2 hreg hp
    obtain ⟨𝒟, hd, hb, -, h𝒟⟩ := h2.exists_isExtDeriv
    have hreg' : ∀ A, (S.bundle n).IsSolution 0 A →
        (0 : Perturbation (S.bundle n)).IsRegularPoint (k + j) A := by
      rw [hkj]
      exact hreg
    have hsol := (S.ends n).solutions_ofDimension_eq (P := 0) hreg'
      (Sum.rec isEmptyElim isEmptyElim)
    exact (S.ends n).isIntegrable_of_isProperAt _ Perturbation.hasSmoothBounds_zero.isSmoothTerm hp
      (o := S.signs n univ) (Perturbation.isInvariant_planeSigns _ _ _ _) (fun A hA =>
        (h𝒟 A (hsol.ge ⟨Perturbation.isSolution_problem_iff.2 hA, trivial⟩)).mem hA.isConnection)
          (by omega) hreg' hb hd
  have hreg' := S.isStretching.eventually_isRegularUpTo hX hY hE hE₁ hE₁ hE' (d := (k + j : ℕ))
    (hL.isRegularUpTo _) (hR.isRegularUpTo _) (by omega) (by omega)
      fun n => (S.ends n).isCylindrical_zero isEmptyElim
  have hkj' : ((k + j : ℕ) : ℤ) = 4 := by rw [hkj]; rfl
  have h3 := S.isStretching.tendsto_integral_wedge_of_isEmpty hX hY hE hE₁ hE₁ hE' (k := k) (j := j)
    (x := isEmptyElim) (y := isEmptyElim) (by omega) (hL.isRegularUpTo _) (hR.isRegularUpTo _) hreg'
    Perturbation.hasSmoothBounds_zero.isSmoothTerm Perturbation.hasSmoothBounds_zero.isSmoothTerm
    (hΩ'.mono fun A hA => (hN' A hA).mem hA.choose_spec.1.isField.1)
    (hΩ''.mono fun A hA => (hN'' A hA).mem hA.choose_spec.1.isField.1)
    (o' := L.signs) (o'' := R.signs) (o := fun i x => S.signs i _)
    (fun x => Perturbation.isInvariant_planeSigns _ _ _ _)
    (fun x => Perturbation.isInvariant_planeSigns _ _ _ _)
    (fun i x => Perturbation.isInvariant_planeSigns _ _ _ _) hi (χ := fun _ _ => 1)
    (fun _ _ => isUnit_one) (fun B B' _ _ _ => S.isGlued_signs B B')
    (hdim.mono fun n ⟨A, hA, h⟩ => ⟨A, hA, hkj'.symm ▸ h⟩)
  -- the sum over the limits
  let g (v : ∀ k, (Sum.elim (fun _ : Unit => K) Empty.elim k : SliceDatum J).CriticalClass) : ℂ :=
    coordinateSign k * L.ends.integral (L.signs v) Ω' *
      (coordinateSign j * R.ends.integral (R.signs v) Ω'')
  have h4 (u : K.CriticalClass) : g (LongNeck.allLimits (fun _ => u) isEmptyElim) =
      coordinateSign 4 * (L.ends.integral (L.signs (singleLimit u)) Ω' *
        R.ends.integral (R.signs (singleLimit u)) Ω'') := by
    rw [show LongNeck.allLimits (fun _ => u) isEmptyElim = singleLimit u from
      funext (Sum.rec (fun _ => rfl) isEmptyElim)]
    by_cases hk : 4 ∣ k
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (k = 0 ∧ j = 4) ∨ (k = 4 ∧ j = 0) := by omega
      all_goals
        simp only [g, coordinateSign_zero]
        push_cast
        ring
    · simp only [g, hL.integral_eq_zero _ hk]
      ring
  have h5 : ∑ᶠ v : Unit → K.CriticalClass, ((1 : ℤ) : ℂ) * g (LongNeck.allLimits v isEmptyElim) =
      coordinateSign 4 * ∑ᶠ u : K.CriticalClass, L.ends.integral (L.signs (singleLimit u)) Ω' *
        R.ends.integral (R.signs (singleLimit u)) Ω'' := by
    rw [mul_finsum, ← finsum_comp_equiv (Equiv.funUnique Unit K.CriticalClass)]
    exact finsum_congr fun v => by rw [Int.cast_one, one_mul]; exact h4 (v ())
  have h6 : (Nat.card ((Unit → ℤˣ) ⧸ L.ends.neckSigns R.ends) : ℂ) = 1 := by
    rw [L.ends.card_neckSigns R.ends, Nat.cast_one]
  have h7 {m : ℤ} (hm : m = 1 ∨ m = -1) (z : ℂ) : ‖(m : ℂ) * z‖ = ‖z‖ := by
    rcases hm with rfl | rfl <;> simp
  refine tendsto_zero_iff_norm_tendsto_zero.2
    ((tendsto_zero_iff_norm_tendsto_zero.1 h3).congr' ?_)
  filter_upwards [hreg] with n hreg
  have h8 : (S.ends n).integral (P := 0) (x := isEmptyElim) ((o n).mono fun _ _ => trivial)
      ((S.neck n).wedge Ω' Ω'') = s n * (S.ends n).integral (P := 0)
        (x := LongNeck.allLimits isEmptyElim isEmptyElim) (S.signs n _)
          ((S.neck n).wedge Ω' Ω'') := by
    rw [Subsingleton.elim (LongNeck.allLimits isEmptyElim isEmptyElim) isEmptyElim]
    refine ((S.ends n).integral_of_univ _ _ _).trans ?_
    rw [h1 n (by rw [hkj]; exact hreg)]
    push_cast
    exact congrArg (_ * ·) ((S.ends n).integral_of_univ _ _ _).symm
  rw [h8, ← mul_sub, h7 (hs n)]
  refine (congrArg norm ((congrArg₂ (· - ·) (congrArg (fun m => (coordinateSign m : ℂ) * _) hkj)
    (congrArg₂ (· * ·) h6 h5)).trans ?_)).trans (h7 (hc 4) _)
  ring

end FurtherProofs.InstantonKnot
