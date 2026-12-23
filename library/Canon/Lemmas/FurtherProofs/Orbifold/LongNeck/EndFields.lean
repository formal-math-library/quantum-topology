/-
Products with fields of linear maps on an end which is cut far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Operator
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CutField
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndNeck

/-!
# Fields of linear maps on ends

An end is cut further and further out, and operators on the sections split in the limit.  Then their
products with fields of linear maps split, if the fields do.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.isSplitting_jetValue`: the values of the sections.
* `FurtherProofs.Orbifold.IsEndSystem.isSplitting_fieldMulL`,
  `FurtherProofs.Orbifold.IsEndSystem.isSplitting_lpSmul`: products with fields and functions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (lateTime_of_ge neckLeft neckLeft_eq_zero)

noncomputable section

namespace FurtherProofs

/-- Products with operators which split. -/
private theorem InstantonKnot.IsSplitting.comp_left {ι : Type*} {l : Filter ι} {X Y : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, NormedSpace ℝ (Y i)] {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : ∀ i, InstantonKnot.Pieces (X i) (Y i) E' F'}
    {T : ∀ i, X i →L[ℝ] Y i} {S : E' →L[ℝ] F'} (h : InstantonKnot.IsSplitting l P T S)
    {A : ∀ i, Y i →L[ℝ] Y i} {B : F' →L[ℝ] F'} {c : ℝ} (hA : ∀ i w, ‖A i w‖ ≤ c * ‖w‖)
    (h₁ : ∀ᶠ i in l, ∀ w, (P i).cutF (A i w) = B ((P i).cutF w))
    (h₂ : ∀ᶠ i in l, ∀ w, (P i).glueF (B w) = A i ((P i).glueF w)) :
    InstantonKnot.IsSplitting l P (fun i => A i ∘L T i) (B ∘L S) := fun ε hε => by
  obtain ⟨C, hC⟩ : ∃ C, C = max ‖B‖ (max c 1) := ⟨_, rfl⟩
  have hC1 : ‖B‖ ≤ C := hC ▸ le_max_left _ _
  have hC2 : c ≤ C := hC ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC0 : 0 < C := zero_lt_one.trans_le (hC ▸ (le_max_right _ _).trans (le_max_right _ _))
  filter_upwards [h (ε / C) (by positivity), h₁, h₂] with i h3 h4 h5
  refine ⟨fun u => ?_, fun v => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h4, ← map_sub]
    refine (ContinuousLinearMap.le_of_opNorm_le B hC1 _).trans
      ((mul_le_mul_of_nonneg_left (h3.comm_cut u) hC0.le).trans_eq ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ hC0.ne']
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h5, ← map_sub]
    refine (hA i _).trans ((mul_le_mul_of_nonneg_right hC2 (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (h3.comm_glue v) hC0.le).trans_eq ?_))
    rw [← mul_assoc, mul_div_cancel₀ _ hC0.ne']

namespace Orbifold

open InstantonKnot (IsSplitting translate)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M (n + 1)} [T2Space M] {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}
  (h : IsEndSystem τ Φ) {k : κ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle (Φ k).frame.cylinder V}
  (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
  (hF : F'.IsIdentification F (Φ k).map)

namespace IsEndSystem

/-- **The values** of sections split. -/
theorem isSplitting_jetValue : IsSplitting atTop (h.pieces k V hF' hF) (fun _ => F.jetValue)
    (F.jetValue.prodMap F'.jetValue) := fun ε hε => .of_forall fun r => by
  set X := h.neck k r.2
  have h1 (K : F.jets) : (h.pieces k V hF' hF r).cutF (F.jetValue K) =
      F.jetValue.prodMap F'.jetValue ((h.pieces k V hF' hF r).cut K) :=
    Prod.ext (X.isSharedCutoff.jetValue_cutJets (h.isIdentification_neck_left k r.2 F) K).symm
      (X.swap.isSharedCutoff.jetValue_cutJets (h.isIdentification_neck_right k r.2 hF' hF) K).symm
  have h2 (K : F.jets × F'.jets) : F.jetValue ((h.pieces k V hF' hF r).glue K) =
      (h.pieces k V hF' hF r).glueF (F.jetValue.prodMap F'.jetValue K) :=
    (map_add F.jetValue _ _).trans (congrArg₂ (· + ·)
      (X.isSharedCutoff.symm.jetValue_cutJets (h.isIdentification_neck_left k r.2 F).symm K.1)
      (X.swap.isSharedCutoff.symm.jetValue_cutJets
        (h.isIdentification_neck_right k r.2 hF' hF).symm K.2))
  refine ⟨fun u => ?_, fun v => ?_⟩
  · rw [h1, sub_self, norm_zero]
    positivity
  · rw [h2, sub_self, norm_zero]
    positivity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Cutting and glueing commute with fields which agree. -/
private theorem comm_fieldMulL {r : Ioi (0 : ℝ)} {Y Y₁ : M → W →L[ℝ] W}
    {Y₂ : ℝ × (Φ k).Slice → W →L[ℝ] W} (hY : MemLp Y ∞ T.volume) (hY₁ : MemLp Y₁ ∞ T.volume)
    (hY₂ : MemLp Y₂ ∞ (Φ k).frame.cylinder.volume)
    (h₁ : ∀ x, (∀ p, (Φ k).map p = x → (Φ k).sign * p.1 ≤ 3 / 2 * r + 3) → Y₁ x = Y x)
    (h₂ : ∀ p : ℝ × (Φ k).Slice, r / 2 < (Φ k).sign * p.1 →
      Y₂ (p.1 - (Φ k).sign * (2 * r + 3), p.2) = Y ((Φ k).map p)) :
    (∀ f, (h.pieces k W hF' hF r).cutF (fieldMulL T.volume Y hY f) =
      ((fieldMulL T.volume Y₁ hY₁).prodMap (fieldMulL _ Y₂ hY₂))
        ((h.pieces k W hF' hF r).cutF f)) ∧
    ∀ f, (h.pieces k W hF' hF r).glueF
      (((fieldMulL T.volume Y₁ hY₁).prodMap (fieldMulL _ Y₂ hY₂)) f) =
        fieldMulL T.volume Y hY ((h.pieces k W hF' hF r).glueF f) := by
  set X := h.neck k r.2
  have hr : (0 : ℝ) < r := r.2
  have h3 {x : M} (hx : neckLeft (lateTimeOn τ Φ {k} x / r - 1) ≠ 0) : Y₁ x = Y x := by
    refine h₁ x fun p hp => ?_
    by_contra h4
    refine hx (neckLeft_eq_zero ?_)
    rw [← hp, h.lateTimeOn_map (mem_singleton k) (((Φ k).mem_source_map p).2 (by linarith)),
      lateTime_of_ge (by linarith), le_sub_iff_add_le, le_div_iff₀ hr]
    linarith
  have h4 {p : ℝ × (Φ k).Slice} (hp : neckLeft (-(Φ k).sign * p.1 / r - 1) ≠ 0) :
      Y₂ p = Y (X.right p) := by
    have h5 : -(Φ k).sign * p.1 / r < 3 / 2 := by
      by_contra h5
      exact hp (neckLeft_eq_zero (by linarith))
    have h6 := (div_lt_iff₀ hr).1 h5
    have h7 := h₂ (p.1 + (Φ k).sign * (2 * r + 3), p.2) (by
      rw [mul_add, ← mul_assoc, (Φ k).sign_mul_self]
      linarith)
    rw [add_sub_cancel_right] at h7
    exact h7
  refine ⟨fun f => Prod.ext (X.isSharedCutoff.cutLp_fieldMulL hY hY₁ (fun _ _ hx => h3 hx) f)
    (X.swap.isSharedCutoff.cutLp_fieldMulL hY hY₂ (fun _ _ hp => h4 hp) f), fun f =>
      (congrArg₂ (· + ·) (X.isSharedCutoff.symm.cutLp_fieldMulL hY₁ hY (fun y hy h5 => ?_) f.1)
        (X.swap.isSharedCutoff.symm.cutLp_fieldMulL hY₂ hY (fun y hy h5 => ?_) f.2)).trans
          (map_add _ _ _).symm⟩
  · have h6 := X.isSharedCutoff.apply_eq _ (X.left.map_target hy)
    have h7 : X.left (X.left.symm y) = y := X.left.right_inv hy
    exact (h3 (x := X.left.symm y) (by rw [← h6]; exact h7.symm ▸ h5)).symm
  · have h6 := X.swap.isSharedCutoff.apply_eq _ (X.right.map_target hy)
    have h7 : X.right (X.right.symm y) = y := X.right.right_inv hy
    have h8 := h4 (p := X.right.symm y) (by rw [← h6]; exact h7.symm ▸ h5)
    rw [h7] at h8
    exact h8.symm

/-- **Products with fields of linear maps** split if the fields are given by one field over the
orbifold and by one field over the cylinder. -/
theorem isSplitting_fieldMulL {A : Ioi (0 : ℝ) → F.jets →L[ℝ] Lp W 2 T.volume}
    {B : F.jets × F'.jets →L[ℝ] Lp W 2 T.volume × Lp W 2 (Φ k).frame.cylinder.volume}
    (hA : IsSplitting atTop (h.pieces k W hF' hF) A B) {Y : Ioi (0 : ℝ) → M → W →L[ℝ] W}
    {Y₁ : M → W →L[ℝ] W} {Y₂ : ℝ × (Φ k).Slice → W →L[ℝ] W} (hY : ∀ r, MemLp (Y r) ∞ T.volume)
    (hY₁ : MemLp Y₁ ∞ T.volume) (hY₂ : MemLp Y₂ ∞ (Φ k).frame.cylinder.volume) {c : ℝ}
    (hc : ∀ r, ‖fieldMulL T.volume (Y r) (hY r)‖ ≤ c)
    (h₁ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ x,
      (∀ p, (Φ k).map p = x → (Φ k).sign * p.1 ≤ 3 / 2 * r + 3) → Y₁ x = Y r x)
    (h₂ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ p : ℝ × (Φ k).Slice, r / 2 < (Φ k).sign * p.1 →
      Y₂ (p.1 - (Φ k).sign * (2 * r + 3), p.2) = Y r ((Φ k).map p)) :
    IsSplitting atTop (h.pieces k W hF' hF) (fun r => fieldMulL T.volume (Y r) (hY r) ∘L A r)
      ((fieldMulL T.volume Y₁ hY₁).prodMap (fieldMulL _ Y₂ hY₂) ∘L B) :=
  hA.comp_left (fun r => ContinuousLinearMap.le_of_opNorm_le _ (hc r))
    ((h₁.and h₂).mono fun r h3 => (h.comm_fieldMulL hF' hF (hY r) hY₁ hY₂ h3.1 h3.2).1)
    ((h₁.and h₂).mono fun r h3 => (h.comm_fieldMulL hF' hF (hY r) hY₁ hY₂ h3.1 h3.2).2)

/-- **Products with functions** split. -/
theorem isSplitting_lpSmul {A : Ioi (0 : ℝ) → F.jets →L[ℝ] Lp W 2 T.volume}
    {B : F.jets × F'.jets →L[ℝ] Lp W 2 T.volume × Lp W 2 (Φ k).frame.cylinder.volume}
    (hA : IsSplitting atTop (h.pieces k W hF' hF) A B) {θ : Ioi (0 : ℝ) → M → ℝ} {θ₁ : M → ℝ}
    {θ₂ : ℝ × (Φ k).Slice → ℝ} (hθ : ∀ r, T.IsBoundedCutoff (θ r)) (hθ₁ : T.IsBoundedCutoff θ₁)
    (hθ₂ : (Φ k).frame.cylinder.IsBoundedCutoff θ₂)
    (hθ' : ∀ r x, |θ r x| ≤ 1)
    (h₁ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ x,
      (∀ p, (Φ k).map p = x → (Φ k).sign * p.1 ≤ 3 / 2 * r + 3) → θ₁ x = θ r x)
    (h₂ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ p : ℝ × (Φ k).Slice, r / 2 < (Φ k).sign * p.1 →
      θ₂ (p.1 - (Φ k).sign * (2 * r + 3), p.2) = θ r ((Φ k).map p)) :
    IsSplitting atTop (h.pieces k W hF' hF) (fun r => lpSmul W (hθ r) ∘L A r)
      ((lpSmul W hθ₁).prodMap (lpSmul W hθ₂) ∘L B) :=
  h.isSplitting_fieldMulL hF' hF hA (Y := fun r x => θ r x • ContinuousLinearMap.id ℝ W)
    (Y₁ := fun x => θ₁ x • ContinuousLinearMap.id ℝ W)
    (Y₂ := fun p => θ₂ p • ContinuousLinearMap.id ℝ W) _ _ _ (c := 1)
    (fun r => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => norm_fieldMulL_apply_le _ u
      (.of_forall fun x _ => by
        rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
          (hθ' r x)))
    (h₁.mono fun r h3 x hx => congrArg (· • ContinuousLinearMap.id ℝ W) (h3 x hx))
    (h₂.mono fun r h3 p hp => congrArg (· • ContinuousLinearMap.id ℝ W) (h3 p hp))

end IsEndSystem

end Orbifold

end FurtherProofs
