/-
Solutions of small dimension on long necks are regular if those on both halves are.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.UniformInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.DualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SmallLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularVolume

/-!
# Regular equations on long necks

If the solutions of dimension at most seven on both halves of longer and longer necks are regular,
then so are those on the whole four-manifolds, as soon as the necks are long enough.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.surjective_of_hasDualBound`: dual bounds and
  regular solutions.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_nonneg`: no dimension is negative.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_isRegularUpTo`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- **Solutions with a dual bound** are regular. -/
theorem QuaternionBundle.Ends.surjective_of_hasDualBound {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {P : Perturbation F} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
    {ε : κ → ℝ} (W : F.Ends N ε) {A : M → FormSpace} (hA : F.theory.IsField A) {c : ℝ≥0}
    (hc : P.HasDualBound A univ c)
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : P.problem.IsLinearization ((), A) L) : Function.Surjective L := by
  have h := W.isEndSystem
  obtain ⟨S, hS⟩ := h.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  obtain ⟨B, hB⟩ := h.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨k, hk⟩ := hA.2
  replace hk (x : M) := (hk x).trans (Real.le_coe_toNNReal k)
  obtain ⟨Q, hQ, -⟩ := Perturbation.exists_rightInverse h.isExhaustion hB hC hA.1 hk hc
  exact fun v => ⟨((), Q v.1),
    (Perturbation.linearization_apply hL hA.1 ⟨_, hk⟩ hC _).trans (Prod.ext (hQ v.1) rfl)⟩

namespace LongNeck.IsStretching

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] [T2Space L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R]
  [BorelSpace R] [SigmaCompactSpace R] [T2Space R] [I.Boundaryless] [I₁.Boundaryless]
  [I₂.Boundaryless] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {η κ κ' : Type*} [Finite η] [Finite κ]
  [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ}
  {ε' : κ' → ℝ} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P' : Perturbation F'}
  {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)} {d : ℤ}
  (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
    (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
  (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3)
include h hL hR hE hE₁ hE₂ hE'

/-- **No dimension is negative** on long necks. -/
theorem eventually_nonneg (hP' : W'.IsRegularUpTo P' 0) (hP'' : W''.IsRegularUpTo P'' 0) :
    ∀ᶠ i in l, ∀ x A d, ((), A) ∈ (P i).problem.solutions ((W i).ofDimension (P i).problem x d) →
      0 ≤ d := by
  have : ∀ k, Finite (Sum.elim N N' k).CriticalClass :=
    Sum.rec (fun k => (hP'.isMorse (.inr k)).finite) fun k => (hP''.isMorse (.inr k)).finite
  refine eventually_all.2 fun x => ?_
  by_contra hcon
  obtain ⟨i, hi, hA⟩ := exists_seq_of_frequently fun _ : ℕ =>
    (not_eventually.1 hcon).and_eventually (h.tendsto.eventually_gt_atTop 1)
  simp only [not_forall, not_le] at hA
  choose A d hAd hd using fun n => (hA n).1
  obtain ⟨x, y, rfl⟩ : ∃ x' y', x = Sum.rec x' y' :=
    ⟨fun k => x (.inl k), fun k => x (.inr k), funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  have hA' (n : ℕ) := mem_solutions_prod (hAd n)
  obtain ⟨B, B', t, t', z', z'', u, v, m, m', q, q', p, d', d'', e, hb, h1, h2, h3, g1, g2, g3, h4,
    -, -⟩ := (h.comp hi).exists_hasDimension (fun n => (hA n).2) (fun k => hP'.isMorse (.inl k))
      (fun k => hP'.isMorse (.inr k)) (fun k => hP''.isMorse (.inr k)) hL hR hE hE₁ hE₂ hE'
      (finrank_zero_of_subsingleton.trans_le (by norm_num))
      (finrank_zero_of_subsingleton.trans_le (by norm_num)) (hP'.isRegularOver (by norm_num))
      (hP''.isRegularOver (by norm_num)) (z := fun n => (((), ()), A n)) (d := d)
      (fun n => (hA' n).1.isField) (fun n => (hA' n).1.equation_eq_zero) (fun n => (hA' n).2.1)
      (fun n => by simp) (fun n => (hA' n).2.2) ⟨0, fun n => (hd n).le⟩
  obtain ⟨n, h4⟩ := h4.exists
  have h5 := h3 rfl
  have h6 := g3 rfl
  have := hd n
  omega

/-- **Solutions of small dimension on long necks** are regular if those on both halves are. -/
theorem eventually_isRegularUpTo (hP' : W'.IsRegularUpTo P' d) (hP'' : W''.IsRegularUpTo P'' d)
    (hd0 : 0 ≤ d) (hd : d ≤ 7) (hP : ∀ i, ((P i).family Unit).IsCylindrical (W i)) :
    ∀ᶠ i in l, (W i).IsRegularUpTo (P i) d := by
  have (k : η) : ConnectedSpace (K k).Slice := (hP'.isMorse (.inl k)).connectedSpace
  have (k : κ) : ConnectedSpace (N k).Slice := (hP'.isMorse (.inr k)).connectedSpace
  have (k : κ') : ConnectedSpace (N' k).Slice := (hP''.isMorse (.inr k)).connectedSpace
  have h1 (d') (hd' : d' ∈ Finset.Icc 0 d) : ∀ᶠ i in l, ∀ x A, ((), A) ∈
      (P i).problem.solutions ((W i).ofDimension (P i).problem x d') →
        ∃ C, (P i).HasDualBound A univ C := by
    obtain ⟨h0, h1⟩ := Finset.mem_Icc.1 hd'
    obtain ⟨h2, h3⟩ := h.hasLimitsBefore hL hR hE hE₁ hE₂ hE' (hP'.mono h1) (hP''.mono h1) h0
      (h1.trans hd) (S := fun i => {A | 1 < r i ∧ ∃ x, ((), A) ∈
        (P i).problem.solutions ((W i).ofDimension (P i).problem x d')}) fun i A hA => hA
    obtain ⟨C, hC⟩ := h.exists_hasDualBound (fun k => (hP'.isMorse (.inl k)).isRegular)
      (fun k => (hP'.isMorse (.inr k)).isRegular) (fun k => (hP''.isMorse (.inr k)).isRegular)
      (fun i A hA => hA.2.choose_spec.1.isField.1) h2 h3
    filter_upwards [hC, h.tendsto.eventually_gt_atTop 1] with i hC hr x A hA using
      ⟨C, hC A ⟨hr, x, hA⟩⟩
  filter_upwards [h.eventually_nonneg hL hR hE hE₁ hE₂ hE' (hP'.mono hd0) (hP''.mono hd0),
    (Finset.Icc 0 d).eventually_all.2 h1] with i h0 h1
  refine ⟨Sum.rec (fun k => hP'.isMorse (.inr k)) fun k => hP''.isMorse (.inr k), hP i,
    fun x z hz L hL hF hi => ?_, Sum.rec (fun k => hP'.isRegularTo_perturbation (.inr k)) fun k =>
      hP''.isRegularTo_perturbation (.inr k)⟩
  have hz' : ((), z.2) ∈ (P i).problem.solutions
    ((W i).ofDimension (P i).problem x L.toLinearMap.index) := ⟨hz.1, hz.2, L, hL, hF, rfl⟩
  obtain ⟨C, hC⟩ := h1 _ (Finset.mem_Icc.2 ⟨h0 _ _ _ hz', hi⟩) x _ hz'
  exact (W i).surjective_of_hasDualBound hz.1.isField hC hL

end LongNeck.IsStretching

end FurtherProofs.InstantonKnot
