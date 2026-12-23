/-
The signs of glued solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.HalfProblem

/-!
# The signs of glued solutions

## Main results

* `FurtherProofs.Orbifold.LongNeck.eventually_sgn_eq`: the signs of glued solutions.
-/

open scoped Manifold ContDiff
open MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm IsSplitting beside)

open FurtherProofs.InstantonKnot (gluedSign)

open PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ']
  [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ''] [FiniteDimensional ℝ Φ''] {Q' : Family F' Λ'}
  {Q'' : Family F'' Λ''} {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  (hQ : ∀ i, (X i).IsGluedProblem ((Q i).problem (c i)) (Q'.problem c') (Q''.problem c''))

include hQ in
/-- **The signs of glued solutions** are the products of the signs. -/
theorem LongNeck.eventually_sgn_eq {K' : Set (Λ' × (L → FormSpace))}
    {K'' : Set (Λ'' × (R → FormSpace))} {K : ∀ i, Set ((Λ' × Λ'') × (M i → FormSpace))}
    {o' : (Q'.problem fun _ _ => ()).Signs K'} {o'' : (Q''.problem fun _ _ => ()).Signs K''}
    {o : ∀ i, ((Q i).problem fun _ _ => ()).Signs (K i)} {χ : ι → ℤ} (hr : Tendsto r l atTop)
    (hχ : InstantonKnot.Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
      (hQ i).left.isIdentification_imaginaryForms (hQ i).right.isIdentification_imaginaryForms)
        (fun i _ _ => χ i) o o' o'')
    {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)}
    {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)} (hz' : z' ∈ K') (hz'' : z'' ∈ K'')
    (hz : ∀ᶠ i in l, z i ∈ K i)
    {D' : Λ' × F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
    {D'' : Λ'' × F''.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T''.volume × Φ''}
    {D : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ'')}
    (hD' : (Q'.problem c').IsLinearization z' D') (hD'' : (Q''.problem c'').IsLinearization z'' D'')
    (hD : ∀ᶠ i in l, ((Q i).problem (c i)).IsLinearization (z i) (D i))
    (hA' : F'.theory.IsField z'.2) (hA'' : F''.theory.IsField z''.2)
    (hA : ∀ᶠ i in l, (F i).theory.IsField (z i).2)
    (hi' : D'.IsInvertible) (hi'' : D''.IsInvertible)
    (hsplit : IsSplitting l (fun i => ((X i).pieces (ImaginaryForm 4)
        (hQ i).left.isIdentification_imaginaryForms
        (hQ i).right.isIdentification_imaginaryForms).extend (Λ' × Λ'') (Φ' × Φ''))
      (fun i => D i ∘L (ContinuousLinearEquiv.prodComm ℝ (F i).imaginaryForms.jets (Λ' × Λ'') :
        _ →L[ℝ] _))
      (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.imaginaryForms.jets Λ' : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.imaginaryForms.jets Λ'' : _ →L[ℝ] _)))) :
    ∀ᶠ i in l, (o i).sgn (z i) (D i) =
      gluedSign Λ' Λ'' Φ' Φ'' * χ i * (o'.sgn z' D' * o''.sgn z'' D'') := by
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
  · exact .of_forall fun i => (h0.false i).elim
  have hs : Measurable s := (X i₀).isNeckTime_left.contMDiff.continuous.measurable
  have hs' : Measurable s' := (X i₀).isNeckTime_right.contMDiff.continuous.measurable
  have hP := LongNeck.isExhausting_pieces (ImaginaryForm 4) X hr hs hs'
    (fun i => (hQ i).left.isIdentification_imaginaryForms)
    fun i => (hQ i).right.isIdentification_imaginaryForms
  filter_upwards [hχ.eventually_signOf_eq hP (z₁ := ⟨z', hz'⟩) (z₂ := ⟨z'', hz''⟩)
    (Family.fst_comp_eq_fieldOperator hD' hA') (Family.fst_comp_eq_fieldOperator hD'' hA'')
    hi' hi'' hsplit, hz, hD, hA] with i h1 h2 h3 h6
  have h4 : o'.sgn z' D' = o'.signOf ⟨z', hz'⟩ D' := dif_pos hz'
  have h5 : o''.sgn z'' D'' = o''.signOf ⟨z'', hz''⟩ D'' := dif_pos hz''
  rw [h4, h5]
  exact (dif_pos h2).trans (h1 ⟨z i, h2⟩ (Family.fst_comp_eq_fieldOperator h3 h6))

end FurtherProofs.Orbifold
