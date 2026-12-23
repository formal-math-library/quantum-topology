/-
Making families of equations regular without changing them where they are regular, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.ExistsRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.FixedParameters

/-!
# Regular families relative to the boundary over orbifolds

Let a family of equations on a four-dimensional orbifold with ends be regular for the parameters
near the boundary of an open set.  Then small further perturbations, which only act in a compact
part of the open set, make it regular for all parameters in this set.  For this the linearised
equation with variable perturbations has to be onto.  It is if the equations have unique
continuation from the ends.

## Main definitions

* `FurtherProofs.Orbifold.Family.withMultiples`: further perturbations, multiplied by one
  more parameter.
* `FurtherProofs.Orbifold.Family.IsUniversallyRegular P D W U`: with variable perturbations
  in `D` the family is regular for the parameters in `U`.

## Main results

* `FurtherProofs.Orbifold.Family.isUniversallyRegular_of_detectsAt`,
  `FurtherProofs.Orbifold.Family.isUniversallyRegular_of_mem_continuationData`: equations
  with unique continuation.
* `FurtherProofs.Orbifold.Family.exists_isRegularTo_withTerms_of_countable`: countably many
  families at once.
* `FurtherProofs.Orbifold.Family.IsOver.exists_isRegularTo`: families near a given one.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ X : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The perturbations are linear in the elements of the space, also at fields which are not
connections. -/
theorem PerturbationSpace.perturbation_smul (D : PerturbationSpace F X) (c : ℝ) (w : X)
    (A : M → FormSpace) : (D.perturbation (c • w)).toFun A = c • (D.perturbation w).toFun A := by
  funext x
  simp only [Pi.smul_apply, perturbation_toFun, map_smul, smul_assoc, tsum_const_smul'']

namespace Family

variable (P : Family F Λ) (D : PerturbationSpace F X) {b : Unit → Λ → ℝ} (w : Unit → X)
  (hb : ∀ i, ContDiff ℝ ∞ (b i)) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} {Q : Perturbation F}

private theorem term_withTerms {ι : Type} [Fintype ι] {b : ι → Λ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (w : ι → X) (l : Λ) (A : M → FormSpace) : (P.withTerms D w hb).term l A =
      P.term l A + ∑ i, b i l • (D.perturbation (w i)).toFun A := P.addTerms_term _ _ _ _ l A

/-- The family with further perturbations, which are multiplied by one more parameter. -/
def withMultiples : Family F (Λ × ℝ) :=
  (P.comp contDiff_fst).withTerms D w (b := fun i z => z.2 * b i z.1) fun i =>
    contDiff_snd.mul ((hb i).comp contDiff_fst)

theorem withMultiples_term (l : Λ) (t : ℝ) (A : M → FormSpace) :
    (P.withMultiples D w hb).term (l, t) A =
      P.term l A + (t * b () l) • (D.perturbation (w ())).toFun A :=
  (term_withTerms ..).trans (congrArg (P.term l A + ·) (Fintype.sum_unique _))

/-- The family for one value of the further parameter. -/
theorem withMultiples_problem {Φ : Type*} (c : Λ → (M → FormSpace) → Φ) (t : ℝ) :
    ((P.withMultiples D w hb).comp (f := fun l => (l, t)) (by fun_prop)).problem c =
      (P.withTerms D (t • w) hb).problem c := by
  have h : ((P.withMultiples D w hb).comp (f := fun l => (l, t)) (by fun_prop)).term =
      (P.withTerms D (t • w) hb).term := by
    funext l A
    refine (P.withMultiples_term D w hb l t A).trans ?_
    rw [term_withTerms, Fintype.sum_unique, Pi.smul_apply, D.perturbation_smul, smul_smul, mul_comm]
  exact congrArg (fun q => (⟨P.metric, q, c⟩ : Problem F.theory Λ Φ)) h

variable {P D}

theorem IsOver.withMultiples (hP : P.IsOver W Q) (hD : ∀ i, (D.term i).IsLocalOver W.time) :
    (P.withMultiples D w hb).IsOver W Q :=
  ⟨(hP.comp contDiff_fst).toIsCylindrical.withTerms _ w hD, hP.fixedTerm_eq, fun l =>
    hP.eventually_eq_one l.1⟩

variable [J.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [Finite κ]
  {U V : Set Λ} {k : ℤ} {κ₀ : Set κ}

/-- The linearised equation with variable perturbations is onto at the solutions with parameters in
`U` and limits at the ends `W`, for all coefficients. -/
def IsUniversallyRegular (P : Family F Λ) (D : PerturbationSpace F X) (W : F.Ends N ε) (U : Set Λ) :
    Prop :=
  ∀ b : Unit → Λ → ℝ, (∀ i, ContDiff ℝ ∞ (b i)) → ∀ z,
    (P.universal D b fun _ _ => ()).IsSolution z → z.1.1 ∈ U → b () z.1.1 ≠ 0 → ∀ x,
      z.2 ∈ W.withLimits x → ∀ L, (P.universal D b fun _ _ => ()).IsLinearization z L → Surjective L

/-- **Equations with unique continuation** from some ends are regular for generic perturbations, if
these detect the coclosed forms on the slices of the solutions on these ends. -/
theorem isUniversallyRegular_of_detectsAt {R : ℝ}
    (hP : ∀ l ∈ U, (P.metric l, P.term l) ∈ W.continuationData R κ₀) (hW : P.IsAdapted W)
    (hs : ∀ l ∈ U, P.HasSliceTerms l W R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hD : D.IsDetecting W 𝓣 R)
    (h𝓣 : ∀ b : Unit → Λ → ℝ, (∀ i, ContDiff ℝ ∞ (b i)) → ∀ z,
      (P.universal D b fun _ _ => ()).IsSolution z → z.1.1 ∈ U → (∃ x, z.2 ∈ W.withLimits x) →
        ∀ k ∈ κ₀, ∀ t, R < ε k * t → SliceTerm.DetectsAt (𝓣 k) ((W.toEnd k).slice z.2 t)) :
    P.IsUniversallyRegular D W U := fun b hb z hz hl hi x hx _ hL =>
  surjective_universal_of_detectsAt (f := fun _ => ()) hb hW hM hN contDiff_const hD
    (h𝓣 b hb z hz hl ⟨x, hx⟩) (hP _ hl) (hs _ hl) hz hx hi (fun _ => ⟨0, rfl⟩) hL

/-- **Equations with unique continuation** are regular for generic perturbations. -/
theorem isUniversallyRegular_of_mem_continuationData {R : ℝ}
    (hP : ∀ l ∈ U, (P.metric l, P.term l) ∈ W.continuationData R) (hW : P.IsAdapted W)
    (hs : ∀ l ∈ U, P.HasSliceTerms l W R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hD : D.IsDetecting W 𝓣 R)
    (h𝓣 : ∀ k, SliceTerm.Detects (𝓣 k)) : P.IsUniversallyRegular D W U :=
  fun _ hb _ hz hl hi _ hx _ hL => surjective_universal (f := fun _ => ()) hb hW hM hN
    contDiff_const hD h𝓣 (hP _ hl) (hs _ hl) hz hx hi (fun _ => ⟨0, rfl⟩) hL

variable [CompleteSpace X] [SecondCountableTopology X]

/-- **Small perturbations which make countably many families regular** at once, and only act in a
compact part of an open set. -/
theorem exists_isRegularTo_withTerms_of_countable {ι : Type*} [Countable ι] {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {W : ∀ i, (F i).Ends N ε}
    {P : ∀ i, Family (F i) Λ} {D : ∀ i, PerturbationSpace (F i) X}
    (hW : ∀ i, (P i).IsAdapted (W i))
    (hM : ∀ i, ∀ U : Set (M i), IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W i).time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hV : IsOpen V) (hUV : frontier U ⊆ V)
    (hD : ∀ i, (P i).IsUniversallyRegular (D i) (W i) U) (hk : k ≤ 1)
    (hr : ∀ i x, ((P i).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (W i).withLimits x ∧ z.1 ∈ V} k) :
    ∃ (b : Unit → Λ → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i)) (w : Unit → X) (K : Set Λ),
      IsCompact K ∧ K ⊆ U ∧ (∀ l ∉ K, b () l = 0) ∧ ∀ (n : ℕ) (i x),
        (((P i).withTerms (D i) ((n + 1 : ℝ)⁻¹ • w) hb).problem fun _ _ => ()).IsRegularTo
          {z | z.2 ∈ (W i).withLimits x ∧ z.1 ∈ closure U} k := by
  obtain ⟨K, hK, hVK, hKU⟩ := exists_compact_between (hUc.diff hV) hU fun l hl => by
    by_contra h
    exact hl.2 (hUV ⟨hl.1, fun h' => h (interior_subset h')⟩)
  obtain ⟨b, hb, h0, hb0⟩ : ∃ b : Unit → Λ → ℝ, (∀ i, ContDiff ℝ ∞ (b i)) ∧
      (∀ i l, b i l ≠ 0 ↔ l ∈ interior K) ∧ ∀ i l, 0 ≤ b i l := by
    obtain ⟨b, hbK, hb, hb0⟩ := (isOpen_interior (s := K)).exists_contDiff_support_eq (n := ⊤)
    exact ⟨fun _ => b, fun _ => hb, fun _ l => by rw [← hbK, mem_support], fun _ l =>
      (hb0 ⟨l, rfl⟩).1⟩
  choose G hG hGd h1 using fun i => exists_isGδ_of_surjective (W := W i) (D := D i)
    (f := fun _ : Λ => ()) hb (hW i) (hM i) hN contDiff_const fun z hz ⟨_, hi⟩ x hx L hL =>
      hD i b hb z hz (hKU (interior_subset ((h0 _ _).1 hi))) hi x hx L hL
  have hn (n : ℕ) : (n + 1 : ℝ)⁻¹ ≠ 0 := inv_ne_zero n.cast_add_one_ne_zero
  obtain ⟨w, hw⟩ := (dense_iInter_of_Gδ (fun j : ι × ℕ =>
    (hG j.1).preimage (continuous_const_smul (j.2 + 1 : ℝ)⁻¹)) fun j =>
      (hGd j.1).preimage (isOpenMap_smul₀ (hn j.2))).nonempty
  refine ⟨b, hb, w, K, hK, hKU, fun l hl => ?_, fun n i x => ?_⟩
  · exact not_not.1 fun h => hl (interior_subset ((h0 _ _).1 h))
  refine isRegularTo_addTerms _ _ _ _ _ hb0 ?_ ?_
  · refine (hr i x).mono fun z hz => ⟨hz.1.1, ?_⟩
    by_contra hV
    exact (h0 _ _).2 (hVK ⟨hz.1.2, hV⟩) (hz.2 ())
  · exact fun z hz L hL hF hi => h1 i _ (mem_iInter.1 hw (i, n)) x z ⟨hz.1, hz.2.1.1, hz.2.2⟩ L hL
      hF (hi.trans hk)

/-- **Small perturbations which make a family regular** and only act in a compact part of an open
set. -/
theorem exists_isRegularTo_withTerms (hW : P.IsAdapted W)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hV : IsOpen V) (hUV : frontier U ⊆ V)
    (hD : P.IsUniversallyRegular D W U) (hk : k ≤ 1)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} k) :
    ∃ (b : Unit → Λ → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i)) (w : Unit → X) (K : Set Λ),
      IsCompact K ∧ K ⊆ U ∧ (∀ l ∉ K, b () l = 0) ∧ ∀ (n : ℕ) (x),
        ((P.withTerms D ((n + 1 : ℝ)⁻¹ • w) hb).problem fun _ _ => ()).IsRegularTo
          {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure U} k :=
  let ⟨b, hb, w, K, hK, hKU, hbK, h⟩ := exists_isRegularTo_withTerms_of_countable
    (ι := Unit) (fun _ => hW) (fun _ => hM) hN hU hUc hV hUV (fun _ => hD) hk fun _ => hr
  ⟨b, hb, w, K, hK, hKU, hbK, fun n => h n ()⟩

/-- **Regular families near a given one.**  The family `R` joins `P` to families which are regular
for the parameters in `U`.  It only moves `P` in a compact part of `U`, by further perturbations. -/
theorem IsOver.exists_isRegularTo (hP : P.IsOver W Q) (hDW : ∀ i, (D.term i).IsLocalOver W.time)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hV : IsOpen V) (hUV : frontier U ⊆ V)
    (hD : P.IsUniversallyRegular D W U) (hk : k ≤ 1)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} k) :
    ∃ R : Family F (Λ × ℝ), R.IsOver W Q ∧ (∀ z, R.metric z = P.metric z.1 ∧ ∃ (a : ℝ) (w : X),
        ∀ A, R.term z A = P.term z.1 A + a • (D.perturbation w).toFun A) ∧
      (∀ l, R.AgreesAt (l, 0) P l) ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ l ∉ K, ∀ t, R.AgreesAt (l, t) P l) ∧ ∀ (n : ℕ) (x),
        ((R.comp (f := fun l => (l, (n + 1 : ℝ)⁻¹)) (by fun_prop)).problem
          fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure U} k := by
  obtain ⟨b, hb, w, K, hK, hKU, hbK, h⟩ :=
    exists_isRegularTo_withTerms hP.isAdapted hM hN hU hUc hV hUV hD hk hr
  have h1 (l : Λ) (t : ℝ) (h : t * b () l = 0) :
      (P.withMultiples D w hb).AgreesAt (l, t) P l :=
    ⟨rfl, funext fun A => by rw [withMultiples_term, h, zero_smul, add_zero]⟩
  refine ⟨P.withMultiples D w hb, hP.withMultiples w hb hDW,
    fun z => ⟨rfl, _, _, P.withMultiples_term D w hb z.1 z.2⟩, fun l => h1 l 0 (zero_mul _),
    ⟨K, hKU, hK, fun l hl t => h1 l t (by rw [hbK l hl, mul_zero])⟩, fun n x => ?_⟩
  rw [withMultiples_problem]
  exact h n x

end Family

end FurtherProofs.Orbifold
