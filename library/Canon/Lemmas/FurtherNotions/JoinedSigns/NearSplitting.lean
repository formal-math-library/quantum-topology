/-
The linearised equations if a path of connections is joined to an end of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Attached
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting

/-!
# Paths of connections joined to an end

A connection over a four-orbifold tends to a connection of the slice on an end.  If it is changed
far out on this end by a path of connections which starts there, then the linearised equations split
into those of the connection and those of the path over the cylinder.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isSplitting_operator_add`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι : Type*} {l : Filter ι} {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : ι → Pieces E F E' F'} {T : ι → E →L[ℝ] F}
  {S : E' →L[ℝ] F'}

/-- Small operators almost split. -/
private theorem Pieces.isSplit_of_norm_le {P : Pieces E F E' F'} {T : E →L[ℝ] F} {c δ : ℝ}
    (hP : P.IsBoundedBy c) (hc : 0 ≤ c) (hT : ‖T‖ ≤ δ) (hS : ‖S‖ ≤ δ) :
    P.IsSplit T S (2 * c * δ) := by
  have hδ := (norm_nonneg T).trans hT
  refine ⟨fun u => ?_, fun v => ?_⟩
  · have h1 := (S.le_of_opNorm_le hS (P.cut u)).trans
      (mul_le_mul_of_nonneg_left (hP.norm_cut u) hδ)
    have h2 := (hP.norm_cutF (T u)).trans (mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT u) hc)
    linarith [norm_sub_le (S (P.cut u)) (P.cutF (T u))]
  · have h1 := (T.le_of_opNorm_le hT (P.glue v)).trans
      (mul_le_mul_of_nonneg_left (hP.norm_glue v) hδ)
    have h2 := (hP.norm_glueF (S v)).trans (mul_le_mul_of_nonneg_left (S.le_of_opNorm_le hS v) hc)
    linarith [norm_sub_le (T (P.glue v)) (P.glueF (S v))]

/-- Operators near operators which split in the limit split in the limit. -/
theorem isSplitting_of_near (hP : ∃ c, ∀ᶠ i in l, (P i).IsBoundedBy c)
    (h : ∀ δ > 0, ∃ (T' : ι → E →L[ℝ] F) (S' : E' →L[ℝ] F'), IsSplitting l P T' S' ∧
      ‖S - S'‖ ≤ δ ∧ ∀ᶠ i in l, ‖T i - T' i‖ ≤ δ) : IsSplitting l P T S := by
  obtain ⟨c, hP⟩ := hP
  intro ε hε
  obtain ⟨T', S', h1, h2, h3⟩ := h (ε / (4 * max c 1)) (by positivity)
  filter_upwards [hP, h1 (ε / 2) (half_pos hε), h3] with i h4 h5 h6
  have h7 := h5.add ((P i).isSplit_of_norm_le (h4.mono (le_max_left c 1)) (by positivity) h6 h2)
  rw [add_sub_cancel, add_sub_cancel] at h7
  refine h7.mono (le_of_eq ?_)
  have h8 : max c 1 ≠ 0 := (one_pos.trans_le (le_max_right c 1)).ne'
  field_simp
  ring

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm IsSplitting)

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ}

/-- The linearised equations at near connections are near. -/
private theorem Family.exists_norm_operator_sub_le (hl : ∀ x, (P.metric l).toFun x = 1)
    {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) : ∃ c : ℝ≥0, ∀ {A B : M → FormSpace},
      F.theory.IsField A → F.theory.IsField B → ∀ {δ : ℝ≥0},
        eLpNorm (fun x => B x - A x) 4 T.volume ≤ δ →
          ‖P.operator l B - P.operator l A‖ ≤ c * δ := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
  have h1 {A : M → FormSpace} (hA : F.theory.IsField A) :
      P.operator l A = Q.sliceDeriv hA.1 hA.2 hC 0 := by
    obtain ⟨L, hL, e⟩ := P.exists_operator_eq l hA hC
    exact ContinuousLinearMap.ext fun K =>
      (e K).trans (Family.linearization_apply_zero hl hQ hA.1 hL hA.2 hC K)
  refine ⟨Q.linearBound C, fun hA hB δ h => ?_⟩
  rw [h1 hA, h1 hB]
  exact Perturbation.norm_sliceDeriv_sub_le_of_near hA.1 hB.1 hA.2 hB.2 hC h

end Near

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ} {k : κ}

omit [J.Boundaryless] [Finite κ] in
/-- A connection is cut off to one near it, far out on the ends. -/
private theorem exists_cut {A A₀ : M → FormSpace} (hA : F.theory.IsField A)
    (hA₀ : F.IsConnection A₀) (hn : T.IsNear A A₀) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ A', F.theory.IsField A' ∧ eLpNorm (fun x => A' x - A x) 4 T.volume ≤ δ ∧
      ∃ R, ∀ x, R < W.time x → A' x = A₀ x := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  obtain ⟨K, hK, h1⟩ := PropertyP.exists_isCompact_eLpNorm_compl_le hn.memLp_four four_ne_zero
    (by simp) (ENNReal.coe_pos.2 hδ)
  obtain ⟨R, hR⟩ := (hK.image W.isEndSystem.contMDiff.continuous).bddAbove
  let θ (x : M) : ℝ := PropertyP.stepCutoff R (W.time x)
  have hθ : IsSmoothFunction I θ :=
    (PropertyP.contDiff_stepCutoff R).contMDiff.comp W.isEndSystem.contMDiff
  obtain ⟨a, ha⟩ := hA.2
  obtain ⟨b, hb⟩ := hn.exists_norm_le
  have h2 (x : M) : ‖(1 - θ x) • (A x - A₀ x)‖ ≤ ‖A x - A₀ x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (PropertyP.stepCutoff_le_one R _))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self 1 (PropertyP.stepCutoff_nonneg R (W.time x)))
  have h3 (x : M) : A x + -((1 - θ x) • (A x - A₀ x)) = A₀ x + θ x • (A x - A₀ x) := by module
  refine ⟨fun x => A₀ x + θ x • (A x - A₀ x), ⟨hA₀.add ((hA.1.sub hA₀).smul hθ), a + b,
    fun x => ?_⟩, ?_, R + 1, fun x hx => ?_⟩
  · refine (congrArg norm (h3 x).symm).trans_le ?_
    exact (norm_add_le _ _).trans (add_le_add (ha x) ((norm_neg _).trans_le ((h2 x).trans (hb x))))
  · refine le_trans ?_ h1
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.compl]
    refine eLpNorm_mono fun x => ?_
    change ‖A₀ x + θ x • (A x - A₀ x) - A x‖ ≤ _
    rw [← h3, add_sub_cancel_left, norm_neg]
    by_cases hx : x ∈ K
    · have h4 : θ x = 1 := PropertyP.stepCutoff_eq_one (hR (mem_image_of_mem _ hx))
      rw [h4, sub_self, zero_smul, norm_zero]
      exact norm_nonneg _
    · rw [indicator_of_mem (mem_compl hx)]
      exact h2 x
  · have h4 : θ x = 0 := PropertyP.stepCutoff_eq_zero hx.le
    change A₀ x + θ x • (A x - A₀ x) = A₀ x
    rw [h4, zero_smul, add_zero]

/-- **A path of connections is joined to an end**: the linearised equations split. -/
theorem isSplitting_operator_add (hP : P.IsCylindrical W) (hl : ∀ x, (P.metric l).toFun x = 1)
    {A A₀ : M → FormSpace} (hA : F.theory.IsField A) (hA₀ : F.IsConnection A₀) (hn : T.IsNear A A₀)
    {b : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R : ℝ}
    (h₀ : ∀ t y, R < ε k * t → A₀ ((W.endAt k).map (t, y)) = liftForm (b y))
    {A₂ : ℝ × (N k).Slice → FormSpace} (hA₂ : (N k).bundle.cylinder.theory.IsField A₂)
    {B : Ioi (0 : ℝ) → M → FormSpace} (hB : ∀ᶠ r in atTop, F.theory.IsField (B r))
    (h₁ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ x, (∀ p : ℝ × (N k).Slice, 0 < ε k * p.1 →
      (W.endAt k).map p = x → ε k * p.1 < 15 / 8 * r) → B r x = 0)
    (h₂ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ p : ℝ × (N k).Slice, r / 4 < ε k * p.1 →
      B r ((W.endAt k).map p) = A₂ (p.1 - ε k * (2 * r + 3), p.2) - liftForm (b p.2)) :
    IsSplitting atTop (W.pieces k) (fun r => P.operator l (A + B r))
      ((P.operator l A).prodMap (((N k).family Unit).operator () A₂)) := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨c, hc⟩ := Family.exists_norm_operator_sub_le (P := P) hl hC
  have hadd {A B : M → FormSpace} (hA : F.theory.IsField A) (hB : F.theory.IsField B) :
      F.theory.IsField (A + B) := by
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact ⟨hA.1.add hB.1, a + b, fun x => (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩
  refine InstantonKnot.isSplitting_of_near
    (W.isEndSystem.isExhausting_pieces k (ImaginaryForm 4) _ _).exists_isBoundedBy fun δ hδ => ?_
  obtain ⟨δ', hδ', h3⟩ : ∃ δ' : ℝ≥0, 0 < δ' ∧ c * δ' ≤ δ := by
    refine ⟨(δ / (c + 1)).toNNReal, Real.toNNReal_pos.2 (by positivity), ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨A', hA', h4, R', hR'⟩ := exists_cut (W := W) hA hA₀ hn hδ'
  refine ⟨fun r => P.operator l (A' + B r), (P.operator l A').prodMap _,
    isSplitting_operator (A' := fun r => A' + B r) hP hA' hA₂ (hB.mono fun r => hadd hA') ?_ ?_ l,
    ?_, ?_⟩
  · filter_upwards [h₁] with r h5 x hx
    rw [Pi.add_apply, h5 x hx, add_zero]
  · filter_upwards [h₂, eventually_gt_atTop (⟨max 1 (4 * max R R'), by simp⟩ : Ioi (0 : ℝ))]
      with r h5 hr p hp
    have h6 : 4 * max R R' < r.1 := (le_max_right _ _).trans_lt hr
    have h7 : 0 < r.1 := r.2
    have h8 : W.time ((W.endAt k).map p) = ε k * p.1 :=
      W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 (by linarith))
    rw [Pi.add_apply, h5 p hp, hR' _ (by linarith [le_max_right R R']),
      h₀ p.1 p.2 (by linarith [le_max_left R R']), add_sub_cancel]
  · have h5 : (P.operator l A).prodMap (((N k).family Unit).operator () A₂) -
        (P.operator l A').prodMap (((N k).family Unit).operator () A₂) =
          (P.operator l A - P.operator l A').prodMap 0 :=
      ContinuousLinearMap.ext fun x => Prod.ext rfl (sub_self _)
    rw [h5]
    refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun x => ?_
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · have h6 := hc hA' hA (eLpNorm_sub_comm A A' 4 T.volume ▸ h4)
      exact ((P.operator l A - P.operator l A').le_of_opNorm_le (h6.trans h3) x.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) hδ.le)
    · exact norm_zero.trans_le (by positivity)
  · filter_upwards [hB] with r hr
    refine (hc (hadd hA' hr) (hadd hA hr) ?_).trans h3
    refine le_trans (le_of_eq ?_) (eLpNorm_sub_comm A A' 4 T.volume ▸ h4)
    exact congrArg (fun f => eLpNorm f 4 T.volume) (funext fun x => by simp)

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
