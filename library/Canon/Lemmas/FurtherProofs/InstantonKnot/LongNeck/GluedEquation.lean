/-
The equation at glued connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Neck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Cut

/-!
# The equation at glued connections

Let connections on long necks tend to solutions on the halves, and their parameters to those of the
solutions.  Then the left sides of the equations tend to zero in `L²`.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.eLpNorm_le_add`: norms of functions on long necks.
* `FurtherProofs.InstantonKnot.LongNeck.eventually_eLpNorm_equation_le`: the equation.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] {s : L → ℝ} {Λ' Φ' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']

namespace LongNeck

section Half

variable {T' : MetricFrame I' L 4} {F' : QuaternionBundle T'}

/-- The equation is a part of the equation with gauge fixing. -/
private theorem norm_equation_le {Q : Family F' Λ'} {c : Λ' → (L → FormSpace) → Φ'}
    {z y : Λ' × (L → FormSpace)} (hz : F'.IsConnection (z + y).2) (x : L) :
    ‖(Q.problem c).equation (z + y) x‖ ≤ ‖(Q.problem c).sliceEquation z y x‖ := by
  have h0 : (Q.problem c).equation (z + y) x 0 = 0 := by
    have h1 (l : Λ') {A : L → FormSpace} (hA : F'.IsConnection A) : Q.term l A x 0 = 0 := by
      simp [Family.term, Perturbation.apply_zero _ x hA]
    exact (congrArg (0 + ·) (h1 _ hz)).trans (add_zero _)
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine Fin.cases ?_ (fun i => le_of_eq ?_) i
  · rw [h0, norm_zero, zero_pow two_ne_zero]
    positivity
  · exact congrArg (‖·‖ ^ 2) (add_zero _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {s' : R → ℝ} {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, BoundarylessManifold I (M i)] [BoundarylessManifold I' L]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] {A : ∀ i, M i → FormSpace}

/-- The equation on the left half. -/
private theorem eventually_eLpNorm_left_le {P : ∀ i, Problem (F i).theory Λ Φ} {Q' : Family F' Λ'}
    {c' : Λ' → (L → FormSpace) → Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
    (h : ∀ i, (X i).IsHalfProblem (P i) (Q'.problem c') π ϖ) {z' : Λ' × (L → FormSpace)}
    (hz' : F'.theory.IsField z'.2) (hA' : TendsToHalf l X F' A z'.2)
    (hA : ∀ i, (F i).theory.IsField (A i))
    {S' : Λ' × F'.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
    (hS' : (Q'.problem c').IsSliceMap z' S') (h0 : S' 0 = 0) {m : ι → Λ}
    (hm : Tendsto (fun i => π (m i)) l (𝓝 z'.1)) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ i in l, eLpNorm ((P i).equation (m i, A i) ∘ (X i).left) 2
      (T'.volume.restrict {x | s x ≤ r i}) ≤ δ := by
  obtain ⟨J, hJ, hJA⟩ := hA'
  have h1 : Tendsto (fun i => ‖(S' (π (m i) - z'.1, J i)).1‖ₑ) l (𝓝 0) := by
    have h2 := (hm.sub_const z'.1).prodMk_nhds hJ
    rw [sub_self] at h2
    have h3 : Tendsto (fun i => ‖(S' (π (m i) - z'.1, J i)).1‖ₑ) l (𝓝 ‖(S' 0).1‖ₑ) :=
      ((hS'.continuous.tendsto (0, 0)).comp h2).fst_nhds.enorm
    rwa [h0, Prod.fst_zero, enorm_zero] at h3
  filter_upwards [hJA 1 one_pos, h1.eventually_le_const hδ] with i hi h2
  obtain ⟨d, hd, -, -, hAd⟩ := hi
  refine le_trans ?_ h2
  have hr := (X i).pos
  have hd' := QuaternionBundle.isConnection_toForm hd.isSmooth
  obtain ⟨h3, -⟩ := hS'.apply_eq (π (m i) - z'.1) hd
  rw [Lp.enorm_def]
  refine (eLpNorm_mono_ae ?_).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
  refine (ae_restrict_iff' ?_).2 (h3.mono fun x h4 (hx : s x ≤ r i) => ?_)
  · exact measurableSet_le (X i).isNeckTime_left.contMDiff.continuous.measurable measurable_const
  have h5 : (z' + (π (m i) - z'.1, fun x => F'.theory.inclusion (d x))) =
      (π (m i), z'.2 + fun x => toForm (d x)) := Prod.ext (add_sub_cancel _ _) rfl
  have h6 := (h i).equation_eq (m i) (hA i).1 (hz'.1.add hd') (b := 7 / 4 * r i) (by positivity)
    (by linarith) (fun y hy => (hAd y hy).symm) (hx.trans_lt (by linarith))
  refine (congrArg norm h6.symm).trans_le ?_
  rw [← toForm.norm_map]
  refine le_trans ?_ (congrArg norm h4).ge
  rw [← h5]
  exact norm_equation_le (h5 ▸ hz'.1.add hd') x

end Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [BoundarylessManifold I' L] [SigmaCompactSpace L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] {s' : R → ℝ}

/-- The norm of a function on a manifold with a long neck is at most the sum of the norms on the
halves. -/
theorem eLpNorm_le_add {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
    {T'' : MetricFrame I'' R n} {r : ℝ} (X : LongNeck T' s T'' s' T r) {V : Type*}
    [NormedAddCommGroup V] (f : M → V) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    eLpNorm f p T.volume ≤ eLpNorm (f ∘ X.left) p (T'.volume.restrict {x | s x ≤ r}) +
      eLpNorm (f ∘ X.right) p (T''.volume.restrict {x | s' x ≤ r}) := by
  have hr := X.pos
  have h1 : {x | s x ≤ r} ⊆ X.left.source := fun x (hx : s x ≤ r) => by
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans_lt (by linarith)
  have h2 : {x | s' x ≤ r} ⊆ X.right.source := fun x (hx : s' x ≤ r) => by
    rw [X.isNeckHalf_right.source_eq]
    exact hx.trans_lt (by linarith)
  rw [← X.isNeckHalf_left.toIsIdentification.eLpNorm_image h1,
    ← X.isNeckHalf_right.toIsIdentification.eLpNorm_image h2]
  refine le_trans (le_of_eq ?_) (PropertyP.eLpNorm_restrict_union_le hp hp' f _ _)
  suffices h : X.left '' {x | s x ≤ r} ∪ X.right '' {x | s' x ≤ r} = univ by
    rw [h, Measure.restrict_univ]
  refine eq_univ_of_forall fun y => ?_
  rcases le_total (X.time y) 0 with hy | hy
  · obtain ⟨h3, h4⟩ := X.isNeckHalf_left.apply_symm (y := y) (by linarith)
    exact .inl ⟨_, h4.trans_le (by linarith), X.left.right_inv h3⟩
  · obtain ⟨h3, h4⟩ := X.isNeckHalf_right.apply_symm (y := y) (by linarith)
    exact .inr ⟨_, h4.trans_le (by linarith), X.right.right_inv h3⟩

variable {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {Λ'' Φ'' : Type*} [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {A : ∀ i, M i → FormSpace}

/-- **The equation at connections which tend to solutions** on the halves tends to zero. -/
theorem eventually_eLpNorm_equation_le {P : ∀ i, Problem (F i).theory (Λ' × Λ'') (Φ' × Φ'')}
    {Q' : Family F' Λ'} {c' : Λ' → (L → FormSpace) → Φ'} {Q'' : Family F'' Λ''}
    {c'' : Λ'' → (R → FormSpace) → Φ''}
    (hP : ∀ i, (X i).IsGluedProblem (P i) (Q'.problem c') (Q''.problem c''))
    {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)} (hz' : F'.theory.IsField z'.2)
    (hz'' : F''.theory.IsField z''.2) (hA : ∀ i, (F i).theory.IsField (A i))
    (hA' : TendsToHalf l X F' A z'.2) (hA'' : TendsToHalf l (fun i => (X i).swap) F'' A z''.2)
    {S' : Λ' × F'.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T'.volume × Φ'}
    {S'' : Λ'' × F''.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T''.volume × Φ''}
    (hS' : (Q'.problem c').IsSliceMap z' S') (hS'' : (Q''.problem c'').IsSliceMap z'' S'')
    (h' : S' 0 = 0) (h'' : S'' 0 = 0) {m : ι → Λ' × Λ''} (hm : Tendsto m l (𝓝 (z'.1, z''.1)))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ i in l, eLpNorm ((P i).equation (m i, A i)) 2 (T i).volume ≤ δ := by
  have hδ' := ENNReal.half_pos hδ.ne'
  filter_upwards [eventually_eLpNorm_left_le (fun i => (hP i).left) hz' hA' hA hS' h' hm.fst_nhds
    hδ', eventually_eLpNorm_left_le (X := fun i => (X i).swap) (fun i => (hP i).right) hz'' hA'' hA
      hS'' h'' hm.snd_nhds hδ'] with i h1 h2
  exact ((X i).eLpNorm_le_add _ one_le_two ENNReal.ofNat_ne_top).trans
    ((add_le_add h1 h2).trans_eq (ENNReal.add_halves δ))

end LongNeck

end FurtherProofs.InstantonKnot
