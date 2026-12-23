/-
Linearised problems near glued solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearLinearization
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.LevelNumber

/-!
# Regular solutions on long necks

Two matched regular solutions on the halves of longer and longer necks are glued.  Then the
linearised problems at the sums of the glued solutions and of small forms split in the limit, into
those at the given solutions.  So they are isomorphisms, and their signs are products.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_isRegular`: the isomorphisms.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_sgn_eq`: the signs.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)}

namespace IsStretching

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
  (hz' : (Q'.problem c').IsSolution z') (hz'' : (Q''.problem c'').IsSolution z'')
  (hi' : (Q'.problem c').IsRegular z') (hi'' : (Q''.problem c'').IsRegular z'')
  (hab : W'.AreMatched W'' z'.2 z''.2)
  {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)} {x : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets}
  (hx : Tendsto (fun i => ‖x i‖) l (𝓝 0)) (hz : ∀ᶠ i in l,
    (F i).theory.IsTranslate ((z'.1, z''.1), (X i).glue z'.2 z''.2) (x i) (z i) ∧
      (F i).theory.IsField (z i).2)
include h hz' hz'' hab hz

omit [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R] [Finite η] hz' hz'' hab in
/-- The linearised problems exist. -/
theorem eventually_isLinearization : ∀ᶠ i in l,
    ((Q i).problem (c i)).IsLinearization (z i) (((Q i).problem (c i)).linearization (z i)) := by
  filter_upwards [hz] with i ⟨_, h2⟩
  obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨D, hD⟩ := Family.exists_isLinearization (P := Q i) (h.isCondition i) h2
    ((F i).imaginaryForms.isEmbedded hC)
  rwa [hD.linearization_eq]

include hx

section Linearization

variable {D' : Λ' × F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
  {D'' : Λ'' × F''.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T''.volume × Φ''}
  (hD' : (Q'.problem c').IsLinearization z' D') (hD'' : (Q''.problem c'').IsLinearization z'' D'')
include hD' hD''

/-- The linearised problems tend to those on both halves. -/
theorem eventually_isLinearizedNear {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l,
    (X i).IsLinearizedNear (Q'.problem c') (z i).1.1 (z i).2 D' ε ∧
      (X i).swap.IsLinearizedNear (Q''.problem c'') (z i).1.2 (z i).2 D'' ε := by
  obtain ⟨S', hd', hS', -⟩ := Family.exists_isSliceMap_of_isSolution W' h.isCondition_left hz'
  obtain ⟨S'', hd'', hS'', -⟩ :=
    Family.exists_isSliceMap_of_isSolution W'' h.isCondition_right hz''
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨hA', hA''⟩ := hab.exists_isNear_glue h.tendsto h.joinsEnds
  have hA (i : ι) := isField_glue (X i) (h.joinsEnds i).isIdentification_left
    (h.joinsEnds i).isIdentification_right hz'.isField hz''.isField
  have h1 : fderiv ℝ S' 0 = D' := (Family.isLinearization hz'.isField hS'
    (hd'.contDiffAt.differentiableAt (by simp))).eq hD'
  have h2 : fderiv ℝ S'' 0 = D'' := (Family.isLinearization hz''.isField hS''
    (hd''.contDiffAt.differentiableAt (by simp))).eq hD''
  have h3 := TendsToHalf.eventually_isLinearizedNear (fun i => (h.isGluedProblem i).left) h.tendsto
    (fun l => norm_fst_le l) h.isCondition_left (F'.imaginaryForms.isEmbedded hC')
    (l₀ := (z'.1, z''.1)) hA' hA hz'.isField hS' (hd'.of_le (by simp)) hx hz hε
  have h4 := TendsToHalf.eventually_isLinearizedNear (X := fun i => (X i).swap)
    (fun i => (h.isGluedProblem i).right) h.tendsto (fun l => norm_snd_le l) h.isCondition_right
    (F''.imaginaryForms.isEmbedded hC'') (l₀ := (z'.1, z''.1)) hA'' hA hz''.isField hS''
    (hd''.of_le (by simp)) hx hz hε
  rw [h1] at h3
  rw [h2] at h4
  exact h3.and h4

variable [FiniteDimensional ℝ Φ'] [FiniteDimensional ℝ Φ'']

/-- **The linearised problems split in the limit.** -/
theorem isSplitting {D : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ'')}
    (hD : ∀ᶠ i in l, ((Q i).problem (c i)).IsLinearization (z i) (D i)) :
    IsSplitting l (fun i => ((X i).pieces (ImaginaryForm 4)
        (h.isGluedProblem i).left.isIdentification_imaginaryForms
        (h.isGluedProblem i).right.isIdentification_imaginaryForms).extend (Λ' × Λ'') (Φ' × Φ''))
      (fun i => D i ∘L (ContinuousLinearEquiv.prodComm ℝ (F i).imaginaryForms.jets (Λ' × Λ'') :
        _ →L[ℝ] _))
      (beside (D' ∘L (ContinuousLinearEquiv.prodComm ℝ F'.imaginaryForms.jets Λ' : _ →L[ℝ] _))
        (D'' ∘L (ContinuousLinearEquiv.prodComm ℝ F''.imaginaryForms.jets Λ'' : _ →L[ℝ] _))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ => eventually_bot
  have h1 := isSlicewise_of_isGluedProblem h.isGluedProblem h.tendsto h.joinsEnds
  have h2 := l.nonempty_of_neBot.some
  have h3 {ε : ℝ} (hε : 0 < ε) := h.eventually_isLinearizedNear hz' hz'' hab hx hz hD' hD'' hε
  exact isSplitting_linearization h.isGluedProblem h.tendsto h1.1 h1.2 (hz.mono fun _ => And.right)
    hD (fun ε hε => (h3 hε).mono fun _ => And.left) (fun ε hε => (h3 hε).mono fun _ => And.right)
    (h1.1.commutesWithTime (X h2).isNeckTime_left.contMDiff.continuous hz'.isField.1 hD')
    (h1.2.commutesWithTime (X h2).isNeckTime_right.contMDiff.continuous hz''.isField.1 hD'')

end Linearization

variable [FiniteDimensional ℝ Φ'] [FiniteDimensional ℝ Φ'']
include hi' hi''

/-- **Sums of glued solutions and of small forms are regular.** -/
theorem eventually_isRegular : ∀ᶠ i in l, ((Q i).problem (c i)).IsRegular (z i) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have i₀ := l.nonempty_of_neBot.some
  obtain ⟨D', hD', hI'⟩ := hi'
  obtain ⟨D'', hD'', hI''⟩ := hi''
  have h1 := h.eventually_isLinearization hz
  have h2 := h.isSplitting hz' hz'' hab hx hz hD' hD''
    (D := fun i => ((Q i).problem (c i)).linearization (z i)) h1
  have h3 := (isExhausting_pieces (ImaginaryForm 4) X h.tendsto
    (X i₀).isNeckTime_left.contMDiff.continuous.measurable
    (X i₀).isNeckTime_right.contMDiff.continuous.measurable
    (fun i => (h.isGluedProblem i).left.isIdentification_imaginaryForms)
    fun i => (h.isGluedProblem i).right.isIdentification_imaginaryForms).extend (U := Λ' × Λ'')
      (W := Φ' × Φ'')
  have h4 := isInvertible_beside (hI'.comp (ContinuousLinearMap.isInvertible_equiv
    (f := ContinuousLinearEquiv.prodComm ℝ F'.imaginaryForms.jets Λ')))
      (hI''.comp (ContinuousLinearMap.isInvertible_equiv
        (f := ContinuousLinearEquiv.prodComm ℝ F''.imaginaryForms.jets Λ'')))
  filter_upwards [h1, h3.eventually_isInvertible h2 h4] with i h5 h6
  exact ⟨_, h5, ContinuousLinearMap.isInvertible_comp_equiv.1 h6⟩

/-- **The signs of glued solutions** are the products of the signs. -/
theorem eventually_sgn_eq {K₁ : Set (Λ' × (L → FormSpace))} {K₂ : Set (Λ'' × (R → FormSpace))}
    {K₀ : ∀ i, Set ((Λ' × Λ'') × (M i → FormSpace))}
    {o' : (Q'.problem fun _ _ => ()).Signs K₁} {o'' : (Q''.problem fun _ _ => ()).Signs K₂}
    {o : ∀ i, ((Q i).problem fun _ _ => ()).Signs (K₀ i)} {χ : ι → ℤ}
    (hχ : Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
      (h.isGluedProblem i).left.isIdentification_imaginaryForms
      (h.isGluedProblem i).right.isIdentification_imaginaryForms) (fun i _ _ => χ i) o o' o'')
    (hK' : z' ∈ K₁) (hK'' : z'' ∈ K₂) (hK : ∀ᶠ i in l, z i ∈ K₀ i) :
    ∀ᶠ i in l, (o i).sgn (z i) (((Q i).problem (c i)).linearization (z i)) =
      gluedSign Λ' Λ'' Φ' Φ'' * χ i * (o'.sgn z' ((Q'.problem c').linearization z') *
        o''.sgn z'' ((Q''.problem c'').linearization z'')) := by
  obtain ⟨D', hD', hI'⟩ := hi'
  obtain ⟨D'', hD'', hI''⟩ := hi''
  have h1 := h.eventually_isLinearization hz
  rw [hD'.linearization_eq, hD''.linearization_eq]
  exact LongNeck.eventually_sgn_eq h.isGluedProblem h.tendsto hχ hK' hK'' hK hD' hD'' h1 hz'.isField
    hz''.isField (hz.mono fun _ => And.right) hI' hI''
      (h.isSplitting hz' hz'' hab hx hz hD' hD'' h1)

end IsStretching

end FurtherProofs.InstantonKnot.LongNeck
