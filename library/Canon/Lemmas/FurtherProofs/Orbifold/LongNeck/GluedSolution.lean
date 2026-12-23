/-
Solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slicewise
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Family
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedZero
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.HalfProblem

/-!
# Solutions on long necks

Let perturbed equations on manifolds with longer and longer necks be made of two on the halves.
Near a pair of regular solutions on the halves the equation with gauge fixing has exactly one zero
on a long neck, and the linearised problems split in the limit.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.TendsToHalf`: connections which tend to one on the left
  half.
* `FurtherProofs.Orbifold.LongNeck.IsLinearizedNear`: the linearised problem on the left half
  is close to a given operator.

## Main results

* `FurtherProofs.Orbifold.LongNeck.exists_zero_of_isRegular`: zeros on long necks.
* `FurtherProofs.Orbifold.LongNeck.isSplitting_linearization`: linearised problems on long
  necks.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm IsSplitting beside)

open FurtherProofs.InstantonKnot (neckSlope)

open FurtherProofs.InstantonKnot (symbolBound toForm)

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I'' R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {s : L → ℝ} {s' : R → ℝ} {F' : QuaternionBundle T'} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {Λ' Φ' : Type*} [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {P' : Problem F'.theory Λ' Φ'}

namespace LongNeck

open FurtherProofs.InstantonKnot (ImaginaryForm IsSplitting beside)

open FurtherProofs.InstantonKnot (neckSlope)

open FurtherProofs.InstantonKnot (symbolBound toForm)

/-- On the left halves the connections `A i` tend to `a`. -/
def TendsToHalf (l : Filter ι) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (F' : QuaternionBundle T') (A : ∀ i, M i → FormSpace) (a : L → FormSpace) : Prop :=
  ∃ δ : ι → F'.imaginaryForms.jets, Tendsto δ l (𝓝 0) ∧
    ∀ ε > 0, ∀ᶠ i in l, (X i).IsNear (A i) a (δ i) ε

/-- On the left half the connection `A` is one over the left half whose linearised problem, for the
parameter `l`, is at most `ε` from `D'`. -/
def IsLinearizedNear {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    {T : MetricFrame I M 4} {r : ℝ} (X : LongNeck T' s T'' s' T r) (P' : Problem F'.theory Λ' Φ')
    (l : Λ') (A : M → FormSpace)
    (D' : Λ' × F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Φ') (ε : ℝ) : Prop :=
  ∃ (a : L → FormSpace) (D₀ : Λ' × F'.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T'.volume × Φ'), F'.theory.IsField a ∧
      (∀ x, s x < 7 / 4 * r → A (X.left x) = a x) ∧ P'.IsLinearization (l, a) D₀ ∧ ‖D₀ - D'‖ ≤ ε

section

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {P : ∀ i, Problem (F i).theory Λ Φ} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
  (h : ∀ i, (X i).IsHalfProblem (P i) P' π ϖ) (hP' : P'.IsSlicewise s)
include hP'

omit [I''.Boundaryless] in
/-- The slice maps tend to those on the left half. -/
theorem TendsToHalf.exists_isHalfMap {A : ∀ i, M i → FormSpace} {a : L → FormSpace} {l₀ : Λ}
    (hAa : TendsToHalf l X F' A a) (hA : ∀ i, (F i).theory.IsField (A i))
    (ha : F'.theory.IsField a)
    {S : ∀ i, Λ × (F i).imaginaryForms.jets → Lp (ImaginaryForm 4) 2 (T i).volume × Φ}
    (hS : ∀ᶠ i in l, (P i).IsSliceMap (l₀, A i) (S i))
    {S' : Λ' × F'.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
    (hS' : P'.IsSliceMap (π l₀, a) S') :
    ∃ δ, Tendsto δ l (𝓝 0) ∧ ∀ ε > 0, ∀ᶠ i in l,
      (X i).IsHalfMap (h i).isIdentification_imaginaryForms π ϖ (S i) S' (δ i) ε := by
  obtain ⟨δ, hδ, hδA⟩ := hAa
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  have h1 (C : ℝ) : Tendsto (fun i => C * ‖δ i‖) l (𝓝 0) := by
    simpa using hδ.norm.const_mul C
  filter_upwards [hδA (ε / 32) (by positivity), hS,
    (h1 ‖F'.deformationOperator ha.1 ha.2‖).eventually_le_const hε] with i h2 hS h3
  exact (h i).isHalfMap hP' (z := (l₀, A i)) (hA i) ha h2 hS hS' (c := ε) (by linarith) h3

omit [I''.Boundaryless] in
/-- **The linearised problems tend to that on the left half** if the connections do. -/
theorem eventually_isHalf_linearization (hr : Tendsto r l atTop) (hπ : ∀ l, ‖π l‖ ≤ ‖l‖)
    {z : ∀ i, Λ × (M i → FormSpace)} (hz : ∀ᶠ i in l, (F i).theory.IsField (z i).2)
    {D : ∀ i, Λ × (F i).imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 (T i).volume × Φ}
    {D' : Λ' × F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
    (hD : ∀ᶠ i in l, (P i).IsLinearization (z i) (D i))
    (hD' : ∀ ε > 0, ∀ᶠ i in l, (X i).IsLinearizedNear P' (π (z i).1) (z i).2 D' ε) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in l,
      (X i).IsHalf (h i).isIdentification_imaginaryForms π ϖ (D i) D' ε := by
  filter_upwards [hD' _ (half_pos hε), hz, hD, hr.eventually_ge_atTop (8 * neckSlope)] with
    i h1 hz hD h2 y
  obtain ⟨a, D₀, ha, hza, hD₀, h1⟩ := h1
  have h3 := (h i).isHalf hP' hz ha hza hD hD₀ y
  have h4 := norm_toHalf_le (hF' := (h i).isIdentification_imaginaryForms) h2 hπ y
  have h5 := ((X i).norm_trim_le ((D₀ - D') ((X i).toHalf _ π y))).trans
    ((D₀ - D').le_of_opNorm_le_of_le h1 h4)
  rw [sub_apply, map_sub] at h5
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h3 h5).trans_eq ?_)
  ring

end

variable [FiniteDimensional ℝ Λ'] {Q' : Family F' Λ'} {c' : Λ' → (L → FormSpace) → Φ'}
  {z' : Λ' × (L → FormSpace)}

/-- The slice map at a regular solution. -/
theorem exists_isSliceMap (hs : (Q'.problem c').IsSlicewise s) (hsc : Continuous s)
    (hc' : F'.theory.IsCondition c') {C : ℝ≥0} (hC : F'.imaginaryForms.IsEmbedded C)
    (hz : (Q'.problem c').IsSolution z') (hr : (Q'.problem c').IsRegular z') :
    ∃ S' D', (Q'.problem c').IsSliceMap z' S' ∧ HasStrictFDerivAt S' D' 0 ∧ S' 0 = 0 ∧
      D'.IsInvertible ∧ CommutesWithTime s D' symbolBound := by
  obtain ⟨S', hS', h⟩ := Q'.exists_isSliceMap hc' hz.isField (by
    rw [hz.equation_eq_zero]
    exact MemLp.zero) hC
  have h1 : HasStrictFDerivAt S' (fderiv ℝ S' 0) 0 :=
    hS'.contDiffAt.hasStrictFDerivAt two_ne_zero
  have h2 := Q'.isLinearization hz.isField h h1.hasFDerivAt.differentiableAt
  obtain ⟨D', hD', hi⟩ := hr
  refine ⟨S', fderiv ℝ S' 0, h, h1, ?_, h2.eq hD' ▸ hi, hs.commutesWithTime hsc hz.isField.1 h2⟩
  obtain ⟨h3, h4⟩ := h.apply_eq 0 (J := 0) (w := 0) .zero
  have h5 : ((0 : Λ'), fun x => F'.theory.inclusion ((0 : L → ImaginaryForm 4) x)) = 0 :=
    Prod.ext rfl (funext fun x => map_zero _)
  rw [h5, add_zero] at h4
  refine Prod.ext (Lp.ext ?_) (h4.trans hz.condition_eq_zero)
  filter_upwards [h3, Lp.coeFn_zero (ImaginaryForm 4) 2 T'.volume] with x h6 h7
  refine toForm.injective ((h6.trans ?_).trans (congrArg toForm h7.symm))
  have h8 : F'.theory.fixing ((Q'.problem c').metric z'.1) z'.2 0 x = 0 := by
    rw [QuaternionBundle.fixing_eq, QuaternionBundle.deformation_eq_zero, map_zero]
    refine .of_eq ?_
    simpa using ((Q'.problem c').metric z'.1).components_smul (0 : L → FormSpace) 0
  rw [h5, Problem.sliceEquation, add_zero, hz.equation_eq_zero]
  exact (congrArg _ h8).trans ((add_zero _).trans (map_zero toForm).symm)

variable [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R] [T2Space R]
  [∀ i, T2Space (M i)] [FiniteDimensional ℝ Φ'] {F'' : QuaternionBundle T''} {Λ'' Φ'' : Type*}
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  [FiniteDimensional ℝ Λ''] [FiniteDimensional ℝ Φ''] {P'' : Problem F''.theory Λ'' Φ''}
  {P : ∀ i, Problem (F i).theory (Λ' × Λ'') (Φ' × Φ'')}

/-- **The linearised problems split in the limit** if the connections tend to pairs of connections
on the halves. -/
theorem isSplitting_linearization (hP : ∀ i, (X i).IsGluedProblem (P i) P' P'')
    (hr : Tendsto r l atTop) (hs : P'.IsSlicewise s) (hs' : P''.IsSlicewise s')
    {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)} (hz : ∀ᶠ i in l, (F i).theory.IsField (z i).2)
    {D : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ'')}
    {D' : Λ' × F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
    {D'' : Λ'' × F''.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T''.volume × Φ''}
    (hD : ∀ᶠ i in l, (P i).IsLinearization (z i) (D i))
    (h₁ : ∀ ε > 0, ∀ᶠ i in l, (X i).IsLinearizedNear P' (z i).1.1 (z i).2 D' ε)
    (h₂ : ∀ ε > 0, ∀ᶠ i in l, (X i).swap.IsLinearizedNear P'' (z i).1.2 (z i).2 D'' ε)
    (hD' : CommutesWithTime s D' symbolBound) (hD'' : CommutesWithTime s' D'' symbolBound) :
    IsSplitting l (fun i => ((X i).pieces (ImaginaryForm 4)
        (hP i).left.isIdentification_imaginaryForms
        (hP i).right.isIdentification_imaginaryForms).extend (Λ' × Λ'') (Φ' × Φ''))
      (fun i => D i ∘L (ContinuousLinearEquiv.prodComm ℝ (F i).imaginaryForms.jets (Λ' × Λ'') :
        _ →L[ℝ] _))
      (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.imaginaryForms.jets Λ' : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.imaginaryForms.jets Λ'' : _ →L[ℝ] _))) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact fun _ _ => .of_forall hι.elim
  exact isSplitting_of_isHalf hr (X i₀).isNeckTime_left.contMDiff.continuous.measurable
    (X i₀).isNeckTime_right.contMDiff.continuous.measurable hD' hD''
    (fun _ hε => eventually_isHalf_linearization (fun i => (hP i).left) hs hr
      (fun l => norm_fst_le l) hz hD h₁ hε)
    fun _ hε => eventually_isHalf_linearization (X := fun i => (X i).swap)
      (fun i => (hP i).right) hs' hr (fun l => norm_snd_le l) hz hD h₂ hε

variable {Q'' : Family F'' Λ''} {c'' : Λ'' → (R → FormSpace) → Φ''} {z'' : Λ'' × (R → FormSpace)}
  {A : ∀ i, M i → FormSpace}

/-- **Solutions on long necks.**  Near a pair of regular solutions on the halves the equation with
gauge fixing has exactly one zero. -/
theorem exists_zero_of_isRegular
    (hP : ∀ i, (X i).IsGluedProblem (P i) (Q'.problem c') (Q''.problem c''))
    (hr : Tendsto r l atTop) (hs : (Q'.problem c').IsSlicewise s)
    (hs' : (Q''.problem c'').IsSlicewise s') (hc' : F'.theory.IsCondition c')
    (hc'' : F''.theory.IsCondition c'') {C' C'' : ℝ≥0} (hC' : F'.imaginaryForms.IsEmbedded C')
    (hC'' : F''.imaginaryForms.IsEmbedded C'') (hz' : (Q'.problem c').IsSolution z')
    (hz'' : (Q''.problem c'').IsSolution z'') (hi' : (Q'.problem c').IsRegular z')
    (hi'' : (Q''.problem c'').IsRegular z'') (hA : ∀ i, (F i).theory.IsField (A i))
    (hA' : TendsToHalf l X F' A z'.2) (hA'' : TendsToHalf l (fun i => (X i).swap) F'' A z''.2)
    {S : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →
      Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ'')}
    (hS : ∀ᶠ i in l, (P i).IsSliceMap ((z'.1, z''.1), A i) (S i))
    (hSd : ∀ᶠ i in l, DifferentiableAt ℝ (S i) 0) :
    ∃ ρ > 0, (∀ᶠ i in l, ∀ y z : (Λ' × Λ'') × (F i).imaginaryForms.jets, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
      S i y = 0 → S i z = 0 → y = z) ∧ ∀ η > 0, ∀ᶠ i in l, ∃ z, ‖z‖ ≤ η ∧ S i z = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨1, one_pos, .of_forall hι.elim, fun _ _ => .of_forall hι.elim⟩
  have hsc : Continuous s := (X i₀).isNeckTime_left.contMDiff.continuous
  have hsc' : Continuous s' := (X i₀).isNeckTime_right.contMDiff.continuous
  obtain ⟨S', D', hS', hD', h0', hI', hT'⟩ := exists_isSliceMap hs hsc hc' hC' hz' hi'
  obtain ⟨S'', D'', hS'', hD'', h0'', hI'', hT''⟩ := exists_isSliceMap hs' hsc' hc'' hC'' hz'' hi''
  obtain ⟨δ', hδ', h1⟩ := hA'.exists_isHalfMap (fun i => (hP i).left) hs hA hz'.isField hS hS'
  obtain ⟨δ'', hδ'', h2⟩ :=
    hA''.exists_isHalfMap (fun i => (hP i).right) hs' hA hz''.isField hS hS''
  exact exists_zero h1 h2 hδ' hδ'' hr hsc.measurable hsc'.measurable hD' hD'' hT' hT'' hSd hI' hI''
    h0' h0''

end LongNeck

end FurtherProofs.Orbifold
