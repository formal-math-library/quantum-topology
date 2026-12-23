/-
Long necks which are cut at nearly the same place.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Pieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClosePieces

/-!
# Cuts at nearly the same place

If two cut-offs which live on two manifolds are close to each other and vary slowly, then the
sections which are cut off by them are close to each other.  So a long neck may be cut in two ways
at nearly the same place.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.isClose_pieces`
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V}

namespace MetricFrame.IsSharedCutoff

variable {j j₂ : OpenPartialHomeomorph L M} {δ δ₂ c : ℝ} {χ χ₂ : L → ℝ} {χ' χ₂' : M → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [SigmaCompactSpace L] in
/-- Cut-offs which are close on one manifold are close on the other one. -/
private theorem abs_sub_le (h : T'.IsSharedCutoff T j δ χ χ')
    (h₂ : T'.IsSharedCutoff T j₂ δ₂ χ₂ χ₂') (hj : ∀ x ∈ j₂.source, x ∈ j.source ∧ j₂ x = j x)
    (hc : ∀ y, |χ₂' y - χ' y| ≤ c) (x : L) : |χ₂ x - χ x| ≤ c := by
  by_cases hx : x ∈ j.source
  · have h1 := hc (j x)
    rw [h.apply_eq x hx] at h1
    by_cases hx₂ : x ∈ j₂.source
    · rwa [← (hj x hx₂).2, h₂.apply_eq x hx₂] at h1
    · have h2 : j x ∉ j₂.target := fun hy => hx₂ <| by
        obtain ⟨h3, h4⟩ := hj _ (j₂.map_target hy)
        rw [j₂.right_inv hy] at h4
        rw [j.injOn hx h3 h4]
        exact j₂.map_target hy
      rwa [h₂.symm.eq_zero h2, ← h₂.eq_zero hx₂] at h1
  · rw [h.eq_zero hx, h₂.eq_zero fun hx₂ => hx (hj x hx₂).1, sub_zero, abs_zero]
    exact (abs_nonneg _).trans (hc (j x))

/-- Square integrable functions, cut off in two ways. -/
private theorem norm_cutLp_sub_le (h : T'.IsSharedCutoff T j δ χ χ')
    (h₂ : T'.IsSharedCutoff T j₂ δ₂ χ₂ χ₂') (hj : ∀ x ∈ j₂.source, x ∈ j.source ∧ j₂ x = j x)
    (hc : ∀ y, |χ₂' y - χ' y| ≤ c) (hc0 : 0 ≤ c) (f : Lp W 2 T.volume) :
    ‖h₂.cutLp W f - h.cutLp W f‖ ≤ c * ‖f‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := h.toIsIdentification.carryLp W f) ?_).trans
    (mul_le_mul_of_nonneg_left (h.toIsIdentification.norm_carryLp_le f) hc0)
  filter_upwards [Lp.coeFn_sub (h₂.cutLp W f) (h.cutLp W f), h₂.coeFn_cutLp f, h.coeFn_cutLp f,
    h.toIsIdentification.coeFn_carryLp f] with x h1 h2 h3 h4
  have h5 : χ₂ x • f (j₂ x) = χ₂ x • f (j x) := by
    by_cases hx : x ∈ j₂.source
    · rw [(hj x hx).2]
    · rw [h₂.eq_zero hx, zero_smul, zero_smul]
  rw [h1, Pi.sub_apply, h2, h3, h4, h5, ← sub_smul, norm_smul]
  by_cases hx : x ∈ j.source
  · rw [indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (h.abs_sub_le h₂ hj hc x) (norm_nonneg _)
  · rw [h.eq_zero hx, h₂.eq_zero fun hx₂ => hx (hj x hx₂).1, sub_zero, norm_zero, zero_mul]
    positivity

/-- Sections of class `L²_1`, cut off in two ways. -/
private theorem norm_cutJets_sub_le [T2Space L] (h : T'.IsSharedCutoff T j δ χ χ')
    (h₂ : T'.IsSharedCutoff T j₂ δ₂ χ₂ χ₂') (hF : F'.IsIdentification F j)
    (hF₂ : F'.IsIdentification F j₂) (hj : ∀ x ∈ j₂.source, x ∈ j.source ∧ j₂ x = j x)
    (hc : ∀ y, |χ₂' y - χ' y| ≤ c) (hc0 : 0 ≤ c) (J : F.jets) :
    ‖h₂.cutJets hF₂ J - h.cutJets hF J‖ ≤ (2 * c + δ + δ₂) * ‖J‖ := by
  have hJ : ‖F.jetValue J‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have hJ' : ‖F.jetGradient J‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
  have h1 : ‖F'.jetValue (h₂.cutJets hF₂ J - h.cutJets hF J)‖ ≤ c * ‖J‖ := by
    rw [map_sub, h₂.jetValue_cutJets hF₂, h.jetValue_cutJets hF]
    exact (h.norm_cutLp_sub_le h₂ hj hc hc0 _).trans (mul_le_mul_of_nonneg_left hJ hc0)
  have h2 : ‖F'.jetGradient (h₂.cutJets hF₂ J - h.cutJets hF J)‖ ≤ (c + δ + δ₂) * ‖J‖ := by
    have h3 := (h.norm_jetGradient_cutJets_sub_le hF J).trans
      (mul_le_mul_of_nonneg_left hJ h.nonneg)
    have h4 := (h₂.norm_jetGradient_cutJets_sub_le hF₂ J).trans
      (mul_le_mul_of_nonneg_left hJ h₂.nonneg)
    have h5 := (h.norm_cutLp_sub_le h₂ hj hc hc0 (F.jetGradient J)).trans
      (mul_le_mul_of_nonneg_left hJ' hc0)
    rw [map_sub, ← sub_add_sub_cancel _ (h₂.cutLp _ (F.jetGradient J)),
      ← sub_add_sub_cancel (h₂.cutLp _ (F.jetGradient J)) (h.cutLp _ (F.jetGradient J))]
    refine (norm_add_le _ _).trans ((add_le_add h4 ((norm_add_le _ _).trans (add_le_add h5
      (norm_sub_rev _ _ |>.trans_le h3)))).trans_eq (by ring))
  have h3 (K : F'.jets) : ‖K‖ ≤ ‖F'.jetValue K‖ + ‖F'.jetGradient K‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have h4 : ‖K‖ ^ 2 = ‖F'.jetValue K‖ ^ 2 + ‖F'.jetGradient K‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 K.1
    rw [h4]
    nlinarith [norm_nonneg (F'.jetValue K), norm_nonneg (F'.jetGradient K)]
  exact (h3 _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- The identifications agree in the other direction. -/
private theorem symm_eq {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
    {j j₂ : OpenPartialHomeomorph L M} (hj : ∀ x ∈ j₂.source, x ∈ j.source ∧ j₂ x = j x) :
    ∀ y ∈ j₂.symm.source, y ∈ j.symm.source ∧ j₂.symm y = j.symm y := fun y hy => by
  obtain ⟨h1, h2⟩ := hj _ (j₂.map_target hy)
  rw [j₂.right_inv hy] at h2
  exact ⟨h2 ▸ j.map_source h1, (j.left_inv h1).symm.trans (congrArg j.symm h2.symm)⟩

end MetricFrame.IsSharedCutoff

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T'' : MetricFrame I'' R n} {s s₂ : L → ℝ} {s' s₂' : R → ℝ}
  {r r₂ : ℝ} {F'' : MetricBundle T'' V} [T2Space L] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M]

/-- **A long neck which is cut in two ways** at nearly the same place. -/
theorem LongNeck.isClose_pieces {X : LongNeck T' s T'' s' T r} {X₂ : LongNeck T' s₂ T'' s₂' T r₂}
    {hF' : F'.IsIdentification F X.left} {hF'' : F''.IsIdentification F X.right}
    {hF₂' : F'.IsIdentification F X₂.left} {hF₂'' : F''.IsIdentification F X₂.right}
    (hleft : ∀ x ∈ X₂.left.source, x ∈ X.left.source ∧ X₂.left x = X.left x)
    (hright : ∀ x ∈ X₂.right.source, x ∈ X.right.source ∧ X₂.right x = X.right x) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ y, |neckLeft (X₂.time y / r₂) - neckLeft (X.time y / r)| ≤ c)
    (hc' : ∀ y, |neckLeft (-X₂.time y / r₂) - neckLeft (-X.time y / r)| ≤ c) :
    (X.pieces W hF' hF'').IsClose (X₂.pieces W hF₂' hF₂'')
      (2 * (2 * c + neckSlope / r + neckSlope / r₂)) := by
  have h := X.isSharedCutoff
  have h₂ := X₂.isSharedCutoff
  have g := X.swap.isSharedCutoff
  have g₂ := X₂.swap.isSharedCutoff
  have hr := div_nonneg neckSlope_nonneg X.pos.le
  have hr₂ := div_nonneg neckSlope_nonneg X₂.pos.le
  have hle (x : ℝ) (hx : 0 ≤ x) : c * x ≤ (2 * c + neckSlope / r + neckSlope / r₂) * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx
  have hle' (x : ℝ) (hx : 0 ≤ x) : (2 * c + neckSlope / r + neckSlope / r₂) * x ≤
      2 * (2 * c + neckSlope / r + neckSlope / r₂) * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx
  have hc1 := h.abs_sub_le h₂ hleft hc
  have hc2 := g.abs_sub_le g₂ hright hc'
  constructor
  · intro J
    refine (max_le ?_ ?_).trans (hle' _ (norm_nonneg J))
    · exact h.norm_cutJets_sub_le h₂ hF' hF₂' hleft hc hc0 J
    · exact g.norm_cutJets_sub_le g₂ hF'' hF₂'' hright hc' hc0 J
  · intro w
    refine (max_le ?_ ?_).trans ((hle _ (norm_nonneg w)).trans (hle' _ (norm_nonneg w)))
    · exact h.norm_cutLp_sub_le h₂ hleft hc hc0 w
    · exact g.norm_cutLp_sub_le g₂ hright hc' hc0 w
  · intro J
    have h1 := h.symm.norm_cutJets_sub_le h₂.symm hF'.symm hF₂'.symm
      (MetricFrame.IsSharedCutoff.symm_eq hleft) hc1 hc0 J.1
    have h2 := g.symm.norm_cutJets_sub_le g₂.symm hF''.symm hF₂''.symm
      (MetricFrame.IsSharedCutoff.symm_eq hright) hc2 hc0 J.2
    refine (congrArg norm (add_sub_add_comm _ _ _ _)).trans_le ((norm_add_le _ _).trans
      ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left (norm_fst_le J) (by positivity)))
        (h2.trans (mul_le_mul_of_nonneg_left (norm_snd_le J) (by positivity)))).trans_eq (by ring)))
  · intro w
    have h1 := h.symm.norm_cutLp_sub_le h₂.symm (MetricFrame.IsSharedCutoff.symm_eq hleft) hc1 hc0
      w.1
    have h2 := g.symm.norm_cutLp_sub_le g₂.symm (MetricFrame.IsSharedCutoff.symm_eq hright) hc2 hc0
      w.2
    refine (congrArg norm (add_sub_add_comm _ _ _ _)).trans_le ((norm_add_le _ _).trans
      ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left (norm_fst_le w) hc0))
        (h2.trans (mul_le_mul_of_nonneg_left (norm_snd_le w) hc0))).trans ?_))
    linarith [hle _ (norm_nonneg w)]

end FurtherProofs.InstantonKnot
