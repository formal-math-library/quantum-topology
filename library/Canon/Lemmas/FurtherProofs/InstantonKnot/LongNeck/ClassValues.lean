/-
The values of forms at classes of solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FormValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.IntegralLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ContinuousValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LevelSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularGap

/-!
# Values of forms at classes of solutions

An invariant form has a value at each class of solutions.  On longer and longer necks the values of
the product of two forms tend to the product of their values.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.orbitValue`

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_orbitValue`
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_orbitValue_zero`: the value for other
  dimensions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)
open Finset.HasAntidiagonal (antidiagonal)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

section Value

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {P : Perturbation F} {x : ∀ e, (N e).CriticalClass}
  (o : (P.family Unit).Signs (W.withLimits x)) {k : ℕ} (Ω : SectionForm M FormSpace k) {d : ℕ}

/-- The value of the form `Ω` at a class of solutions. -/
def QuaternionBundle.Ends.orbitValue (q : W.Orbits P x d) : ℝ :=
  P.problem.value o.sgn (Ω.onPairs Unit)
    (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field)

variable {o Ω}

/-- The value at a representative. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.orbitValue_mk [SigmaCompactSpace M] [J.Boundaryless]
    [Finite κ]
    {dΩ : SectionForm M FormSpace (k + 1)} (hW : W.IsRegularUpTo P k)
    (ho : o.IsInvariant) (hΩ : F.IsIntegrand (W.solutions P) Ω dΩ)
    (a : P.problem.SolutionSpace (W.ofDimension P.problem x k)) :
    Ends.orbitValue o Ω (OrbitSpace.mk a) =
      P.problem.value o.sgn (Ω.onPairs Unit) ((), a.field) := by
  obtain ⟨𝒟, -, hB, -, hD⟩ := hΩ.exists_isExtDeriv
  exact hW.value_eq le_rfl ho hB ((hD _ ⟨_, a.isSolution, a.mem.1⟩).mem a.isSolution.isField.1)
    (OrbitSpace.exists_mk_eq (OrbitSpace.mk a)).choose_spec.symm

end Value

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [I.Boundaryless]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ]
  [Finite κ'] {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
  {o' : ∀ x, (P'.family Unit).Signs (W'.withLimits x)}
  {o'' : ∀ x, (P''.family Unit).Signs (W''.withLimits x)}
  {o : ∀ i x, ((P i).family Unit).Signs ((W i).withLimits x)}

section Pair

variable {u : ∀ k, (K k).CriticalClass} {p q : ℕ}
  {a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p)}
  {b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) q)}

omit [SigmaCompactSpace L] [SigmaCompactSpace R] in
/-- The limits of a matched pair of solutions. -/
private theorem exists_limits_of_areMatched (hP' : W'.IsRegularUpTo P' p)
    (hP'' : W''.IsRegularUpTo P'' q) (hab : W'.AreMatched W'' a.field b.field) :
    ∃ (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) ∧
      (a.field ∈ W'.near B ∧ b.field ∈ W''.near B') ∧
      (fun k => (⟦B k⟧ : (Sum.elim K N k).CriticalClass)) = allLimits u x ∧
        (fun k => (⟦B' k⟧ : (Sum.elim K N' k).CriticalClass)) = allLimits u y := by
  obtain ⟨B₁, B₁', hB₁, hB₁', hBB₁⟩ := hab
  obtain ⟨-, B, hB, hBu, hBn⟩ := Ends.exists_isCritical_of_isSolution hP'.isCylindrical
    (F'.theory.isCondition_of_contDiff (contDiff_const (c := ()))) hP'.isMorse a.isSolution a.mem.1
      (.refl _) hB₁
  obtain ⟨-, B', hB', hBu', hBn'⟩ := Ends.exists_isCritical_of_isSolution hP''.isCylindrical
    (F''.theory.isCondition_of_contDiff (contDiff_const (c := ()))) hP''.isMorse b.isSolution
      b.mem.1 (.refl _) hB₁'
  exact ⟨B, B', fun k => Subtype.ext ((hB _).trans ((hBB₁ k).trans (hB' _).symm)), ⟨hBn, hBn'⟩, hBu,
    hBu'⟩

variable {k j : ℕ} {Ω' : SectionForm L FormSpace k} {dΩ' : SectionForm L FormSpace (k + 1)}
  {Ω'' : SectionForm R FormSpace j} {dΩ'' : SectionForm R FormSpace (j + 1)}

/-- **The values at the solutions near a matched pair.** -/
theorem IsStretching.tendsto_orbitValue
    {a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) k)}
    {b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) j)}
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
    (hP' : W'.IsRegularUpTo P' k) (hP'' : W''.IsRegularUpTo P'' j)
    (hab : W'.AreMatched W'' a.field b.field)
    (hΩ' : F'.IsIntegrand (W'.solutions P') Ω' dΩ')
    (hΩ'' : F''.IsIntegrand (W''.solutions P'') Ω'' dΩ'') (ho' : ∀ x, (o' x).IsInvariant)
    (ho'' : ∀ x, (o'' x).IsInvariant) (ho : ∀ i x, (o i x).IsInvariant) {c : ℤ}
    (hχ : ∀ (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
      (fun k => (⟦B k⟧ : (Sum.elim K N k).CriticalClass)) = allLimits u x →
      (fun k => (⟦B' k⟧ : (Sum.elim K N' k).CriticalClass)) = allLimits u y →
      Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
        (h.isGluedProblem i).left.isIdentification_imaginaryForms
        (h.isGluedProblem i).right.isIdentification_imaginaryForms) (fun _ _ _ => c)
        (fun i => (W i).nearSigns (o i) univ (outerLimits B B')) (W'.nearSigns o' univ B)
        (W''.nearSigns o'' univ B')) :
    Tendsto (fun q : Σ i, (W i).Orbits (P i) (allLimits x y) (k + j) => coordinateSign (k + j) *
        Ends.orbitValue (o q.1 (allLimits x y)) ((X q.1).wedge Ω' Ω'') q.2)
      (nearClasses l P (fun i => (W i).ofDimension (P i).problem (allLimits x y) (k + j : ℕ)) X
        (a.field, b.field))
      (𝓝 (c * (coordinateSign k * Ends.orbitValue (o' (allLimits u x)) Ω' (OrbitSpace.mk a) *
        (coordinateSign j * Ends.orbitValue (o'' (allLimits u y)) Ω'' (OrbitSpace.mk b))))) := by
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  have h0 := exists_limits_of_areMatched hP' hP'' hab
  obtain ⟨B, B', hBB', ⟨hB, hB'⟩, hu, hu'⟩ := h0
  have ha := hP'.isRegularPoint le_rfl a
  have hb := hP''.isRegularPoint le_rfl b
  have h1 := h.tendsto_value_nearPair hE₁ hE₂ a.isSolution b.isSolution hab ha hb
    (Perturbation.IsRegularPoint.exists_hasGap ha a.isSolution.isField
      (F'.imaginaryForms.isEmbedded hC'))
    (Perturbation.IsRegularPoint.exists_hasGap hb b.isSolution.isField
      (F''.imaginaryForms.isEmbedded hC'')) hB hB' hΩ' hΩ''
    ⟨_, a.isSolution, a.mem.1⟩ ⟨_, b.isSolution, b.mem.1⟩ ho (hχ B B' hBB' hu hu')
  have hxy : (fun k => ⟦outerLimits B B' k⟧) = allLimits x y :=
    funext (Sum.rec (fun k => congrFun hu (.inr k)) fun k => congrFun hu' (.inr k))
  rw [hxy, hu, hu'] at h1
  let e (q : Σ i, (W i).Orbits (P i) (allLimits x y) (k + j)) : Σ i, M i → FormSpace :=
    ⟨q.1, q.2.exists_mk_eq.choose.field⟩
  have h2 : Tendsto e (comap e (nearPair l F X (a.field, b.field))) (nearPair l F X
      (a.field, b.field) ⊓ 𝓟 {A | ((), A.2) ∈ (P A.1).problem.solutions
        {z | z.2 ∈ (W A.1).withLimits (allLimits x y)}}) :=
    tendsto_inf.2 ⟨tendsto_comap, tendsto_principal.2 (.of_forall fun q =>
      ⟨q.2.exists_mk_eq.choose.isSolution, q.2.exists_mk_eq.choose.mem.1⟩)⟩
  have h3 := h1.comp h2
  rw [hP'.orbitValue_mk (ho' _) hΩ' a, hP''.orbitValue_mk (ho'' _) hΩ'' b]
  refine tendsto_sub_nhds_zero_iff.1 (h3.congr fun q => ?_)
  have h4 : Ends.orbitValue (o q.1 (allLimits x y)) ((X q.1).wedge Ω' Ω'') q.2 =
      (P q.1).problem.value (o q.1 (allLimits x y)).sgn (((X q.1).wedge Ω' Ω'').onPairs Unit)
        ((), q.2.exists_mk_eq.choose.field) := rfl
  rw [h4, Function.comp_apply]

/-- **The values of forms of other degrees** at the solutions near a matched pair. -/
theorem IsStretching.tendsto_orbitValue_zero
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
    (hP' : W'.IsRegularUpTo P' p) (hP'' : W''.IsRegularUpTo P'' q)
    (hab : W'.AreMatched W'' a.field b.field) (hpq : p + q = k + j) (hp : p ≠ k)
    (hΩ' : F'.IsIntegrand (W'.solutions P') Ω' dΩ')
    (hΩ'' : F''.IsIntegrand (W''.solutions P'') Ω'' dΩ'') (ho : ∀ i x, (o i x).IsInvariant) :
    Tendsto (fun q : Σ i, (W i).Orbits (P i) (allLimits x y) (k + j) =>
        Ends.orbitValue (o q.1 (allLimits x y)) ((X q.1).wedge Ω' Ω'') q.2)
      (nearClasses l P (fun i => (W i).ofDimension (P i).problem (allLimits x y) (k + j : ℕ)) X
        (a.field, b.field)) (𝓝 0) := by
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  have h0 := exists_limits_of_areMatched hP' hP'' hab
  obtain ⟨B, B', hBB', ⟨hB, hB'⟩, hu, hu'⟩ := h0
  have ha := hP'.isRegularPoint le_rfl a
  have hb := hP''.isRegularPoint le_rfl b
  have h1 := h.tendsto_value_nearPair_zero hE₁ hE₂ a.isSolution b.isSolution hab ha hb
    (Perturbation.IsRegularPoint.exists_hasGap ha a.isSolution.isField
      (F'.imaginaryForms.isEmbedded hC'))
    (Perturbation.IsRegularPoint.exists_hasGap hb b.isSolution.isField
      (F''.imaginaryForms.isEmbedded hC'')) hB hB' hpq hp hΩ' hΩ''
    ⟨_, a.isSolution, a.mem.1⟩ ⟨_, b.isSolution, b.mem.1⟩ ho
  have hxy : (fun k => ⟦outerLimits B B' k⟧) = allLimits x y :=
    funext (Sum.rec (fun k => congrFun hu (.inr k)) fun k => congrFun hu' (.inr k))
  rw [hxy] at h1
  let e (q : Σ i, (W i).Orbits (P i) (allLimits x y) (k + j)) : Σ i, M i → FormSpace :=
    ⟨q.1, q.2.exists_mk_eq.choose.field⟩
  have h2 : Tendsto e (comap e (nearPair l F X (a.field, b.field))) (nearPair l F X
      (a.field, b.field) ⊓ 𝓟 {A | ((), A.2) ∈ (P A.1).problem.solutions
        {z | z.2 ∈ (W A.1).withLimits (allLimits x y)}}) :=
    tendsto_inf.2 ⟨tendsto_comap, tendsto_principal.2 (.of_forall fun q =>
      ⟨q.2.exists_mk_eq.choose.isSolution, q.2.exists_mk_eq.choose.mem.1⟩)⟩
  have h3 := h1.comp h2
  exact h3.congr fun q => rfl

end Pair

end LongNeck

end FurtherProofs.InstantonKnot
