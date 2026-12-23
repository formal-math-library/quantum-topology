/-
Bounds of the forms of surfaces which cross long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.IrreducibleNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckWindows
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SmallLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SurfaceParts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NeckFormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.WindowSum

/-!
# Bounds of surfaces which cross long necks

Let a surface in a closed four-manifold cross a long neck.  Its form differs little from that of the
parts which are cut off on the neck, as the middle of the neck sees only how far the tangent vectors
are from multiples of the velocity.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.HasVelocityBound`: the form sees the neck only through the
  distances of the tangent vectors from multiples of the velocity.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isFormBound_sideCut`: the parts which
  are cut off on the neck.
* `FurtherProofs.InstantonKnot.LongNeck.exists_isBoundedAt_sum`: the middle part.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_hasVelocityBound`: the difference of
  the squares.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace halfCut)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The difference of two squares. -/
private theorem SectionForm.wedge_self_sub {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (Ω Ω' : SectionForm M V k) :
    Ω.wedge Ω - Ω'.wedge Ω' = Ω.wedge (Ω - Ω') + (Ω - Ω').wedge Ω' := by
  funext A
  refine AlternatingMap.ext fun a => ?_
  show Ω.wedge Ω A a - Ω'.wedge Ω' A a = Ω.wedge (Ω - Ω') A a + (Ω - Ω').wedge Ω' A a
  simp only [SectionForm.wedge_apply]
  rw [← mul_sub, ← mul_add, WedgeAlgebra.altSum, WedgeAlgebra.altSum, WedgeAlgebra.altSum,
    WedgeAlgebra.altSum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  have h (B : M → V) (b) : (Ω - Ω') B b = Ω B b - Ω' B b := rfl
  simp only [h]
  ring

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A : M → FormSpace} {p p' : (M → FormSpace) → ℝ≥0∞} {B B' : ℝ≥0} {k : ℕ}

/-- Forms which see small sizes. -/
private theorem Perturbation.IsBoundedAt.mul {Ω : SectionForm M FormSpace (k + 1)}
    (h : P.IsBoundedAt A p B Ω) {ρ : ℝ≥0} (hρ : ρ ≤ 1) (hp : ∀ a, p a ≤ ρ * p' a) :
    P.IsBoundedAt A p' (B * ρ) Ω := fun b hb => by
  refine (h b hb).trans ((mul_le_mul_right (Finset.prod_le_prod' fun i _ => hp _) _).trans ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right (mul_le_mul_left ?_ _) _
  exact_mod_cast pow_le_of_le_one zero_le hρ k.succ_ne_zero

/-- The difference of the squares of two forms which are near to each other. -/
private theorem Perturbation.IsBoundedAt.wedge_self_sub {Ω Ω' : SectionForm M FormSpace k}
    (h : P.IsBoundedAt A p B Ω) (h' : P.IsBoundedAt A p B' (Ω - Ω')) :
    P.IsBoundedAt A p ((k + k).factorial * (B' * (2 * B + B'))) (Ω.wedge Ω - Ω'.wedge Ω') := by
  have h1 : P.IsBoundedAt A p (B + B') Ω' := fun b hb => by
    have h2 : Ω' A (fun i x => toForm ((b i).2.1 x)) = Ω A (fun i x => toForm ((b i).2.1 x)) -
      (Ω - Ω') A fun i x => toForm ((b i).2.1 x) := (sub_sub_cancel _ _).symm
    rw [h2, ENNReal.coe_add, add_mul]
    exact _root_.enorm_sub_le.trans (add_le_add (h b hb) (h' b hb))
  rw [SectionForm.wedge_self_sub]
  exact ((h.wedge h').add (h'.wedge h1)).mono (fun _ => le_rfl) (le_of_eq (by ring))

end Bounded

namespace LongNeck

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {T' : MetricFrame I₁ L 4} {s : L → ℝ} {F' : QuaternionBundle T'} {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

section Velocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ} {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {s' : R → ℝ} {F'' : QuaternionBundle T''}

/-- The form `Ω` is bounded by the norms of tangent vectors at `A` on both cores and their distances
from multiples of the velocity in the windows of the neck.  A larger weight `ρ⁻¹` of the windows
between the times `m` from both sides makes the bound smaller by the factor `ρ`. -/
def HasVelocityBound (X : LongNeck T' s T'' s' T r) (W' : F'.Ends N ε) (W'' : F''.Ends N' ε')
    (P : Perturbation F) (A : M → FormSpace) (D m : ℕ) (B : ℝ≥0) {k : ℕ}
    (Ω : SectionForm M FormSpace k) : Prop :=
  ∀ (φ : (M → FormSpace) → ℕ → ℝ) (ρ : ℝ≥0), 0 < ρ → ρ ≤ 1 → P.IsBoundedAt A (fun a =>
    T.fadingNorm (fun n => X.left '' (X.left.source ∩ {x | W'.time x ≤ n}) ∪
      X.right '' (X.right.source ∩ {x | W''.time x ≤ n})) a +
    (windowNorm T.volume (fun l => X.window D (l + 2)) (Finset.Ico (D + 2) (⌊2 * r⌋₊ - (D + 2)))
      (fun l x => a x + φ a l • F.curvatureForm A x 0) +
    ρ⁻¹ * windowNorm T.volume (fun l => X.window D (l + 2)) (Finset.Ico m (⌊2 * r⌋₊ - m))
      fun l x => a x + φ a l • F.curvatureForm A x 0)) (B * ρ) Ω

end Velocity

/-- The form of a part of a surface in one half. -/
private theorem exists_isIntegrand_halfCut [I₁.Boundaryless] [Finite η] [IsEmpty κ] {σ : ℝ}
    {W : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hW : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) (hs : ContMDiff I₁ 𝓘(ℝ) ∞ s)
    {κ₀ : L → ℝ} (hT' : T'.HasPlaneFactor κ₀) {S : Set (L → FormSpace)} {a b : ℝ} (ha : 0 ≤ a)
    (θ : W.SliceFields a b) {D : ℝ} (hD : 0 ≤ D) (hbD : b ≤ D + 5)
    (hS : ∀ A ∈ S, F'.IsNeighbourhood (W.irreducibleOn (Icc a (D + 5))) A) (c : ℝ) :
    ∃ Ω', F'.IsIntegrand S
      (θ.surfaceForm (fun x => surfaceBivector (c * halfCut (s x - D))) hbD) Ω' := by
  have h1 (x : L) (hx : s x < D + 2) : W.time x < D + 5 :=
    (hW.time_lt (by linarith) hx).trans_eq (by ring)
  exact θ.exists_isIntegrand hbD ((tsupport_halfCut_subset hs.continuous c).trans fun x hx => h1 x
    ((show s x ≤ D + 3 / 2 from hx).trans_lt (by linarith))) ha
      (hT'.isBivector_halfCut hs (W.isEndSystem.isCompact_le (D + 5))
        (isClosed_le W.isEndSystem.contMDiff.continuous continuous_const)
          (fun x hx => (h1 x hx).le) c) hS

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R]
  {T'' : MetricFrame I₂ R 4} {s' : R → ℝ} {F'' : QuaternionBundle T''} [I₁.Boundaryless]
  [I₂.Boundaryless] [Finite η] [IsEmpty κ] [IsEmpty κ'] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {ι : Type*} {l : Filter ι}
  [l.IsCountablyGenerated] {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, CompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P' : Perturbation F'}
  {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)} {x : ∀ k, (N k).CriticalClass}
  {y : ∀ k, (N' k).CriticalClass}

/-- **Surfaces which are cut off on the neck** have bounded forms. -/
theorem IsStretching.exists_isFormBound_sideCut
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) {d : ℕ} (hd : d ≤ 7)
    (hP' : W'.IsRegularUpTo P' d) (hP'' : W''.IsRegularUpTo P'' d)
    (hT : ∀ i, ∃ κ₀, (T i).HasPlaneFactor κ₀) {κ₁ : L → ℝ} (hT' : T'.HasPlaneFactor κ₁)
    {κ₂ : R → ℝ} (hT'' : T''.HasPlaneFactor κ₂) :
    ∃ a₀ : ℝ, ∀ a > a₀, ∀ {b : ℝ} (θ' : W'.SliceFields a b) (θ'' : W''.SliceFields a b) (c D : ℝ),
      0 ≤ D → b ≤ D + 5 → ∃ B : ℝ≥0, ∀ᶠ i in l,
        ∀ θ : (F i).ConnectionField ((X i).sliceIrreducibles (F i) W' a) univ,
          (X i).IsJointField θ' θ'' θ → (P i).IsFormBound {A | ((), A) ∈ (P i).problem.solutions
              ((W i).ofDimension (P i).problem (Sum.rec x y) d)}
            (fun n => (X i).left '' ((X i).left.source ∩ {x | W'.time x ≤ n}) ∪
              (X i).right '' ((X i).right.source ∩ {x | W''.time x ≤ n})) B
            (θ.surfaceForm fun x => surfaceBivector (c * (X i).sideCut D x)) := by
  obtain ⟨a₀, ha₀⟩ := h.eventually_mem_sliceIrreducibles hL hR hE hE₁ hE₂ hE' hd hP' hP''
  obtain ⟨R₁, hR₁⟩ := hP'.exists_isNeighbourhood
  obtain ⟨R₂, hR₂⟩ := hP''.exists_isNeighbourhood
  refine ⟨max (max a₀ 3) (max R₁ R₂), fun a ha b θ' θ'' c D hD hbD => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at ha
  obtain ⟨⟨ha0, ha3⟩, ha1, ha2⟩ := ha
  by_cases hl : l = ⊥
  · exact ⟨0, hl ▸ eventually_bot⟩
  obtain ⟨i₀⟩ := (neBot_iff.2 hl).nonempty
  have hX := h.joinsEnds i₀
  have h0 {t : ℝ} (ht : t < a) : Icc a (D + 5) ⊆ Ioi t := fun u hu => ht.trans_le hu.1
  obtain ⟨_, h1⟩ := exists_isIntegrand_halfCut hX.isEndTime_left (X i₀).isNeckTime_left.contMDiff
    hT' (by linarith) θ' hD hbD (hR₁ _ isCompact_Icc (h0 ha1)) c
  obtain ⟨_, h2⟩ := exists_isIntegrand_halfCut hX.isEndTime_right (X i₀).isNeckTime_right.contMDiff
    hT'' (by linarith) θ'' hD hbD (hR₂ _ isCompact_Icc (h0 ha2)) c
  obtain ⟨𝒟', h1, h1', -, h1''⟩ := h1.exists_isExtDeriv
  obtain ⟨𝒟'', h2, h2', -, h2''⟩ := h2.exists_isExtDeriv
  obtain ⟨B', B'', hB⟩ := h.exists_isFormBound_comap hL hR hE hE₁ hE₂ hE' (x := x) (y := y) hd hP'
    hP'' h1 h1' h1'' h2 h2' h2''
  refine ⟨B' + B'', ?_⟩
  filter_upwards [hB, ha₀ a ha0, h.tendsto.eventually_ge_atTop (max (a + 1) (D + 2))]
    with i ⟨hB', hB''⟩ hA hr θ hθ A hAS b hb
  obtain ⟨h3, h4⟩ := hθ.surfaceForm_eq (h.joinsEnds i) (hT i).choose_spec hT'
    hT'' ha3 ((le_max_left _ _).trans hr) hD hbD ((le_max_right _ _).trans hr) (hA _ A hAS)
      (fun j => isConnection_toForm (MetricBundle.isJet_smoothJet (b j).2).isSmooth) c
  have h5 : (fun x => surfaceBivector (c * (X i).sideCut D x)) = fun x =>
      surfaceBivector (c * halfCut (r i + (X i).time x - D)) +
        surfaceBivector (c * halfCut (r i + (X i).swap.time x - D)) := by
    ext x j k
    simp [sideCut, mul_add, add_mul]
  rw [h5, θ.surfaceForm_add]
  exact le_of_eq_of_le (congrArg _ (congrArg₂ (· + ·) h3 h4)) (((hB' A hAS).add (hB'' A hAS)) b hb)

omit [IsEmpty κ] [IsEmpty κ'] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] [Finite η] [I₂.Boundaryless] in
/-- **The middle part of a surface** which crosses a long neck is bounded by the distances of the
tangent vectors from multiples of the velocity. -/
theorem exists_isBoundedAt_sum [Subsingleton η] (k : η) {S : ∀ i, Set (M i → FormSpace)}
    (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    (hS : W'.HasLimitsBefore l (0 : Perturbation F') (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'}) (hE' : finrank ℝ E' = 3) {R₀ : ℝ}
    (hP : (W'.toEnd (.inl k)).IsSliceTermAfter (0 : Perturbation F').toFun R₀)
    (hT : ∀ i, ∃ κ₀, (T i).HasPlaneFactor κ₀) {κ₁ : L → ℝ} (hT' : T'.HasPlaneFactor κ₁) {a b : ℝ}
    (ha : 3 < a) (hb : 3 ≤ b) (θ' : W'.SliceFields a b) (θ'' : W''.SliceFields a b) (c : ℝ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ᶠ i in l,
      ∀ θ : (F i).ConnectionField ((X i).sliceIrreducibles (F i) W' a) univ,
      (X i).IsJointField θ' θ'' θ → ∀ A ∈ S i, A ∈ (X i).sliceIrreducibles (F i) W' a →
      (F i).IsSolution (0 : Perturbation (F i)).toFun A →
      (∃ L, (0 : Perturbation (F i)).problem.IsLinearization ((), A) L) →
      ∀ Z : Finset ℕ, (∀ l ∈ Z, D ≤ l ∧ (l + D : ℝ) ≤ 2 * r i) →
        ∀ φ : (M i → FormSpace) → ℕ → ℝ, (0 : Perturbation (F i)).IsBoundedAt A
          (fun a => windowNorm (T i).volume (fun l => (X i).window D (l + 2)) Z fun l x =>
            a x + φ a l • (F i).curvatureForm A x 0) D
          (∑ l ∈ Z, θ.surfaceForm fun x =>
            surfaceBivector (c * windowCut (r i + 3 + (X i).time x - (l + 2)))) := by
  obtain ⟨D, hD⟩ := exists_enorm_surfaceForm_le (k := k) (m := 3) (f := fun t => c * windowCut t)
    (θ' := θ') (θ'' := θ'') hX hS hE' hP hT hT' ha hb (contDiff_const.mul contDiff_windowCut)
      (tsupport_mul_subset_right.trans (tsupport_windowCut_subset.trans fun t ht => ⟨by
        push_cast
        linarith [ht.1], by
        push_cast
        linarith [ht.2]⟩))
  refine ⟨D + 4, fun D' hD' => hD.mono fun i hD θ hθ A hA hAi hAs ⟨L, hL⟩ Z hZ φ =>
    Perturbation.isBoundedAt_sum φ fun l hl b hb g => ?_⟩
  obtain ⟨C, hC⟩ := (T i).exists_isSobolevPiece_of_isCompact isCompact_univ
  obtain ⟨h1, h2⟩ := hZ l hl
  replace h1 : (D' : ℝ) ≤ l := Nat.cast_le.2 h1
  replace hD' : (D + 4 : ℝ) ≤ D' := by exact_mod_cast hD'
  have h3 := hD θ hθ A hA hAi (fun j x => by simpa using hAs.selfDualCurvature_add j x) (l + 2)
    (by linarith) (by linarith) (fun j x => toForm ((b j).2.1 x))
    (fun j => isConnection_toForm (MetricBundle.isJet_smoothJet (b j).2).isSmooth)
    (fun j x => by
      have h := Perturbation.deformation_add_deriv_eq_zero hL hAs.isConnection
        ((isCompact_range hAs.isConnection.1.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩)
        ((F i).imaginaryForms.isEmbedded hC) (hb j) x
      rwa [Perturbation.zero_deriv, Pi.zero_apply, add_zero] at h) g
  have h4 : D ≤ D' := by exact_mod_cast (show (D : ℝ) ≤ D' by linarith)
  refine h3.trans (mul_le_mul' (by exact_mod_cast h4) (Finset.prod_le_prod' fun j _ =>
    eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)))
  rw [(hX i).isEndTime_left.image_piece (X i) k (by linarith) (by linarith)]
  exact fun x hx => (show |r i + 3 + (X i).time x - (l + 2)| ≤ D from hx).trans (by linarith)

/-- **The square of a surface which crosses a long neck**, without that of the part which is cut off
at the time `m`. -/
theorem IsStretching.exists_hasVelocityBound [Subsingleton η] (k : η)
    (h : IsStretching l X W' W'' W ((0 : Perturbation F').family Unit)
      ((0 : Perturbation F'').family Unit) (fun i => (0 : Perturbation (F i)).family (Unit × Unit))
      (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) {d : ℕ} (hd : d ≤ 7)
    (hP' : W'.IsRegularUpTo 0 d) (hP'' : W''.IsRegularUpTo 0 d)
    (hT : ∀ i, ∃ κ₀, (T i).HasPlaneFactor κ₀) {κ₁ : L → ℝ} (hT' : T'.HasPlaneFactor κ₁)
    {κ₂ : R → ℝ} (hT'' : T''.HasPlaneFactor κ₂) (hr : ∀ i, ∃ n : ℕ, 2 * r i = n) :
    ∃ a₀ : ℝ, ∀ a > a₀, ∀ {b : ℝ}, 3 ≤ b → ∀ (θ' : W'.SliceFields a b) (θ'' : W''.SliceFields a b)
      (c : ℝ), ∃ (D : ℕ) (B : ℝ≥0), ∀ m ≥ D + 2, ∀ᶠ i in l,
        ∀ θ : (F i).ConnectionField ((X i).sliceIrreducibles (F i) W' a) univ,
          (X i).IsJointField θ' θ'' θ → ∀ A, ((), A) ∈ (0 : Perturbation (F i)).problem.solutions
              ((W i).ofDimension (0 : Perturbation (F i)).problem (Sum.rec x y) d) →
            (X i).HasVelocityBound W' W'' (0 : Perturbation (F i)) A D m B
              ((θ.surfaceForm fun _ => surfaceBivector c).wedge
                (θ.surfaceForm fun _ => surfaceBivector c) -
              (θ.surfaceForm fun x => surfaceBivector (c * (X i).sideCut (m - 5 / 4) x)).wedge
                (θ.surfaceForm fun x => surfaceBivector (c * (X i).sideCut (m - 5 / 4) x))) := by
  obtain ⟨a₁, ha₁⟩ := h.exists_isFormBound_sideCut hL hR hE hE₁ hE₂ hE' (x := x) (y := y) hd hP'
    hP'' hT hT' hT''
  obtain ⟨a₂, ha₂⟩ := h.eventually_mem_sliceIrreducibles hL hR hE hE₁ hE₂ hE' hd hP' hP''
  obtain ⟨hS, -⟩ := h.hasLimitsBefore hL hR hE hE₁ hE₂ hE' hP' hP'' (Int.natCast_nonneg _)
    (by exact_mod_cast hd) (S := fun i => {A | 1 < r i ∧ ∃ x, ((), A) ∈
      (0 : Perturbation (F i)).problem.solutions ((W i).ofDimension _ x d)}) fun i A hA => hA
  obtain ⟨R₀, hR₀⟩ := hP'.isCylindrical.isAdapted
  refine ⟨max 3 (max a₁ a₂), fun a ha b hb θ' θ'' c => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at ha
  obtain ⟨ha3, ha1, ha2⟩ := ha
  obtain ⟨D₀, hD₀⟩ := exists_isBoundedAt_sum k h.joinsEnds hS hE' (hR₀ (.inl k)) hT hT' ha3 hb θ'
    θ'' c
  set D := max D₀ ⌈b⌉₊
  have hD := hD₀ D (le_max_left _ _)
  have hbD : b ≤ D := (Nat.le_ceil b).trans (Nat.cast_le.2 (le_max_right _ _))
  obtain ⟨B, hB⟩ := ha₁ a ha1 θ' θ'' c ((D + 2 : ℕ) - 5 / 4)
    (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨D, (2 + 2).factorial * (D * (2 * (B + D) + D)), fun m hm => ?_⟩
  filter_upwards [hB, hD, ha₂ a ha2, h.tendsto.eventually_gt_atTop (m + 1)]
    with i hB hD hAi hri θ hθ A hA φ ρ hρ hρ1
  obtain ⟨n, hn⟩ := hr i
  rw [hn, Nat.floor_natCast]
  have hmn : 2 * m + 2 < n := by exact_mod_cast (show (2 * m + 2 : ℝ) < n by linarith)
  have hA' : 1 < r i ∧ ∃ x, ((), A) ∈ (0 : Perturbation (F i)).problem.solutions
    ((W i).ofDimension _ x d) := ⟨by linarith [m.cast_nonneg (α := ℝ)], _, hA⟩
  have hsum {q : ℕ} (hq : D + 2 ≤ q) (hqm : q ≤ m) := (X i).surfaceForm_eq_add_sum θ (m := q)
    (n := n - q) (by omega) (by rw [Nat.cast_sub (by omega), hn]; ring) c
  have hwin {q : ℕ} (hq : D + 2 ≤ q) (hqm : q ≤ m) := hD θ hθ A hA' (hAi _ A hA)
    (Perturbation.isSolution_of_problem hA.1) ⟨_, hA.2.2.choose_spec.1⟩ (Finset.Ico q (n - q))
    (fun l hl => ⟨by
      have h1 := (Finset.mem_Ico.1 hl).1
      omega, by
      have h1 := (Finset.mem_Ico.1 hl).2
      rw [hn]
      exact_mod_cast (show l + D ≤ n by omega)⟩) φ
  refine (Perturbation.IsBoundedAt.wedge_self_sub (B := B + D) (B' := D * ρ) ?_ ?_).mono
    (fun _ => le_rfl) ?_
  · rw [hsum le_rfl hm]
    exact ((hB θ hθ A hA).mono (fun _ => le_self_add) le_rfl).add ((hwin le_rfl hm).mono
      (fun _ => le_add_of_nonneg_of_le zero_le le_self_add) le_rfl)
  · rw [hsum hm le_rfl, add_sub_cancel_left]
    refine (hwin hm le_rfl).mul hρ1 fun a => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (le_add_of_nonneg_of_le zero_le le_add_self) _)
    rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hρ.ne', ENNReal.coe_one, one_mul]
  · calc (2 + 2).factorial * (D * ρ * (2 * (B + D) + D * ρ))
      _ ≤ (2 + 2).factorial * (D * ρ * (2 * (B + D) + D * 1)) := by gcongr
      _ = _ := by ring

end LongNeck

end FurtherProofs.InstantonKnot
