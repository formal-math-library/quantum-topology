/-
Zeros and derivatives of maps on long necks, compared with those on the halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RegularFamily

/-!
# Values and derivatives on long necks

Maps `S i` on manifolds with long necks are close to maps `S'` and `S''` on the two halves.  Points
which tend to points `q'` and `q''` on the halves have values and derivatives which tend to those of
`S'` and `S''` there.  The inverse maps exist on balls of a fixed radius, and they and their
derivatives tend to those on the halves, too.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.exists_contDiffAt_inverse`: the inverse maps.
* `FurtherProofs.InstantonKnot.LongNeck.tendsto_norm_inverse_sub`: their values.
* `FurtherProofs.InstantonKnot.LongNeck.tendsto_norm_fderiv_inverse_sub`: their derivatives.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold Metric

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {s : L → ℝ} {s' : R → ℝ} {ε : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {Λ Φ Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ'']

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M n} {F : MetricBundle T V} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {hF' : F'.IsIdentification F X.left}
  {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} {S : Λ × F.jets → Lp W 2 T.volume × Φ}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {δ : F'.jets}
  {D : Λ × F.jets →L[ℝ] Lp W 2 T.volume × Φ} {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'}

/-- The value at a point. -/
theorem IsHalfMap.norm_apply_sub_le (h : X.IsHalfMap hF' π ϖ S S' δ ε) (y : Λ × F.jets) :
    ‖X.restrict W ϖ (S y) - X.trim W Φ' (S' ((0, δ) + X.toHalf hF' π y))‖ ≤ ε * (1 + ‖y‖) := by
  have h1 := h.norm_sub_le y 0
  rw [map_zero, add_zero, sub_zero, map_sub, map_sub, sub_sub_sub_comm] at h1
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h1 h.norm_zero_le).trans_eq ?_)
  ring

/-- **The derivatives** on the left half. -/
theorem IsHalfMap.isHalf (h : X.IsHalfMap hF' π ϖ S S' δ ε) (hε : 0 ≤ ε) {y : Λ × F.jets}
    (hS : HasFDerivAt S D y) (hS' : HasFDerivAt S' D' ((0, δ) + X.toHalf hF' π y)) :
    X.IsHalf hF' π ϖ D D' ε := fun u => by
  have h1 : HasFDerivAt (fun y => X.restrict W ϖ (S y) -
      X.trim W Φ' (S' ((0, δ) + X.toHalf hF' π y)))
      (X.restrict W ϖ ∘L D - X.trim W Φ' ∘L D' ∘L X.toHalf hF' π) y :=
    ((X.restrict W ϖ).hasFDerivAt.comp _ hS).sub ((X.trim W Φ').hasFDerivAt.comp _
      (hS'.comp y ((X.toHalf hF' π).hasFDerivAt.const_add _)))
  refine ContinuousLinearMap.le_of_opNorm_le _ (h1.le_of_lip' hε (.of_forall fun x => ?_)) u
  refine (congrArg norm ?_).trans_le (h.norm_sub_le x y)
  rw [map_sub, map_sub, sub_sub_sub_comm]

/-- Conditions in another form. -/
theorem IsHalfMap.comp_conditions {Φ₁ : Type*} [NormedAddCommGroup Φ₁] [NormedSpace ℝ Φ₁]
    (h : X.IsHalfMap hF' π ϖ S S' δ ε) {ϖ₁ : Φ₁ →L[ℝ] Φ'} {σ : Φ →L[ℝ] Φ₁} (hσ : ϖ₁ ∘L σ = ϖ) :
    X.IsHalfMap hF' π ϖ₁ (fun y => ((S y).1, σ (S y).2)) S' δ ε := by
  subst hσ
  refine ⟨fun y z => ?_, h.norm_zero_le⟩
  have h1 : X.restrict W ϖ₁ (((S y).1, σ (S y).2) - ((S z).1, σ (S z).2)) =
      X.restrict W (ϖ₁ ∘L σ) (S y - S z) :=
    Prod.ext rfl (congrArg ϖ₁ (map_sub σ _ _).symm)
  rw [h1]
  exact h.norm_sub_le y z

end One


variable [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]

section Glue

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M n} {F : MetricBundle T V} {r : ℝ}
  (X : LongNeck T' s T'' s' T r) (hF' : F'.IsIdentification F X.left)
  (hF'' : F''.IsIdentification F X.right)

variable (Λ' Λ'') in
/-- Parameters and sections from those on the halves. -/
def glueVariation : (Λ' × F'.jets) × (Λ'' × F''.jets) →L[ℝ] (Λ' × Λ'') × F.jets :=
  ((ContinuousLinearMap.fst ℝ Λ' F'.jets).prodMap (.fst ℝ Λ'' F''.jets)).prod
    ((X.glueLeft hF' ∘L .snd ℝ Λ' F'.jets).coprod (X.swap.glueLeft hF'' ∘L .snd ℝ Λ'' F''.jets))

theorem norm_glueVariation_le (hr : neckSlope ≤ r) (y : (Λ' × F'.jets) × (Λ'' × F''.jets)) :
    ‖X.glueVariation Λ' Λ'' hF' hF'' y‖ ≤ 8 * ‖y‖ := by
  have h1 := X.norm_glueLeft_le hF' hr y.1.2
  have h2 := X.swap.norm_glueLeft_le hF'' hr y.2.2
  have h3 := norm_fst_le y
  have h4 := norm_snd_le y
  have h5 := norm_fst_le y.1
  have h6 := norm_snd_le y.1
  have h7 := norm_fst_le y.2
  have h8 := norm_snd_le y.2
  have h9 := norm_nonneg y
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, ?_⟩
  · exact h5.trans (by linarith)
  · exact h7.trans (by linarith)
  · exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by linarith))

/-- Glued sections on the left half. -/
theorem toHalf_glueVariation (y : (Λ' × F'.jets) × (Λ'' × F''.jets)) :
    X.toHalf hF' (.fst ℝ Λ' Λ'') (X.glueVariation Λ' Λ'' hF' hF'' y) =
      y.1 + (0, X.defect hF' hF'' (y.1.2, y.2.2)) :=
  Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm

/-- Glued sections on the right half. -/
theorem toHalf_swap_glueVariation (y : (Λ' × F'.jets) × (Λ'' × F''.jets)) :
    X.swap.toHalf hF'' (.snd ℝ Λ' Λ'') (X.glueVariation Λ' Λ'' hF' hF'' y) =
      y.2 + (0, X.swap.defect hF'' hF' (y.2.2, y.1.2)) := by
  have h1 : ∀ Y : LongNeck T' s T'' s' T r, Y = X → ∀ h₁ : F'.IsIdentification F Y.left,
      Y.glueLeft h₁ = X.glueLeft hF' := by
    rintro _ rfl _
    rfl
  refine Prod.ext (add_zero _).symm (Eq.trans ?_ (add_sub_cancel _ _).symm)
  refine congrArg (X.swap.leftJets hF'') ((add_comm _ _).trans (congrArg _ ?_))
  exact (DFunLike.congr_fun (h1 _ X.swap_swap hF') y.1.2).symm

end Glue

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left}
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).right}

section Left

variable {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} {S : ∀ i, Λ × (F i).jets → Lp W 2 (T i).volume × Φ}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {δ : ι → F'.jets}
  (h : ∀ ε > 0, ∀ᶠ i in l, (X i).IsHalfMap (hF' i) π ϖ (S i) S' (δ i) ε)
  (hδ : Tendsto δ l (𝓝 0)) {α : Type*} {𝓁 : Filter α} {φ : α → ι} (hφ : Tendsto φ 𝓁 l)
  {y : ∀ a, Λ × (F (φ a)).jets} {q : Λ' × F'.jets}
  (hy : Tendsto (fun a => (X (φ a)).toHalf (hF' (φ a)) π (y a)) 𝓁 (𝓝 q))

omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]

include hδ hφ hy in
private theorem tendsto_add_toHalf : Tendsto (fun a => ((0 : Λ'), δ (φ a)) +
    (X (φ a)).toHalf (hF' (φ a)) π (y a)) 𝓁 (𝓝 q) := by
  have h1 := ((tendsto_const_nhds (x := (0 : Λ'))).prodMk_nhds (hδ.comp hφ)).add hy
  rwa [Prod.mk_zero_zero, zero_add] at h1

include h hδ hφ hy

/-- **The values** on the left halves. -/
theorem tendsto_norm_restrict_sub (hS' : ContinuousAt S' q) {B : ℝ} (hB : ∀ᶠ a in 𝓁, ‖y a‖ ≤ B) :
    Tendsto (fun a => ‖(X (φ a)).restrict W ϖ (S (φ a) (y a)) -
      (X (φ a)).trim W Φ' (S' q)‖) 𝓁 (𝓝 0) := by
  let p a := ((0 : Λ'), δ (φ a)) + (X (φ a)).toHalf (hF' (φ a)) π (y a)
  have h1 : Tendsto p 𝓁 (𝓝 q) := tendsto_add_toHalf hδ hφ hy
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  filter_upwards [hφ.eventually (h (ε / 2 / (1 + |B|)) (by positivity)), hB,
    (tendsto_iff_norm_sub_tendsto_zero.1 (hS'.tendsto.comp h1)).eventually_lt_const (half_pos hε)]
    with a h2 h3 h4
  have h5 := h2.norm_apply_sub_le (y a)
  have h6 := ((X (φ a)).norm_trim_le (S' (p a) - S' q)).trans_lt h4
  have h7 : ε / 2 / (1 + |B|) * (1 + ‖y a‖) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    exact h3.trans (le_abs_self B)
  rw [map_sub] at h6
  rw [norm_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub ((X (φ a)).restrict W ϖ (S (φ a) (y a)))
    ((X (φ a)).trim W Φ' (S' (p a))) ((X (φ a)).trim W Φ' (S' q))]

/-- **The derivatives** on the left halves. -/
theorem tendsto_norm_restrict_deriv_sub (hS' : ContDiff ℝ 1 S')
    {D : ∀ a, Λ × (F (φ a)).jets →L[ℝ] Lp W 2 (T (φ a)).volume × Φ}
    (hD : ∀ᶠ a in 𝓁, HasFDerivAt (S (φ a)) (D a) (y a)) {u : ∀ a, Λ × (F (φ a)).jets}
    {v : Λ' × F'.jets} {C : ℝ} (hC : ∀ᶠ a in 𝓁, ‖u a‖ ≤ C)
    (hu : Tendsto (fun a => (X (φ a)).toHalf (hF' (φ a)) π (u a)) 𝓁 (𝓝 v)) : Tendsto (fun a =>
      ‖(X (φ a)).restrict W ϖ (D a (u a)) - (X (φ a)).trim W Φ' (fderiv ℝ S' q v)‖) 𝓁 (𝓝 0) := by
  let p a := ((0 : Λ'), δ (φ a)) + (X (φ a)).toHalf (hF' (φ a)) π (y a)
  have h1 : Tendsto p 𝓁 (𝓝 q) := tendsto_add_toHalf hδ hφ hy
  let u' a := (X (φ a)).toHalf (hF' (φ a)) π (u a)
  have h2 : Tendsto (fun a => fderiv ℝ S' (p a) (u' a)) 𝓁 (𝓝 (fderiv ℝ S' q v)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto (fderiv ℝ S' q, v) |>.comp
      ((((hS'.continuous_fderiv one_ne_zero).tendsto q).comp h1).prodMk_nhds hu)
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  filter_upwards [hφ.eventually (h (ε / 2 / (1 + |C|)) (by positivity)), hC, hD,
    (tendsto_iff_norm_sub_tendsto_zero.1 h2).eventually_lt_const (half_pos hε)] with a h3 h4 hD h5
  have h6 := h3.isHalf (by positivity) hD (hS'.differentiable one_ne_zero (p a)).hasFDerivAt (u a)
  have h7 := ((X (φ a)).norm_trim_le _).trans_lt h5
  have h8 : ε / 2 / (1 + |C|) * ‖u a‖ ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    exact (h4.trans (le_abs_self C)).trans (le_add_of_nonneg_left zero_le_one)
  rw [map_sub] at h7
  rw [norm_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub ((X (φ a)).restrict W ϖ (D a (u a)))
    ((X (φ a)).trim W Φ' (fderiv ℝ S' (p a) (u' a))) ((X (φ a)).trim W Φ' (fderiv ℝ S' q v))]

end Left

omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
/-- Variations which tend to each other have the same limits on the left halves. -/
theorem tendsto_toHalf_of_norm_sub {α : Type*} {𝓁 : Filter α} {φ : α → ι}
    (hr : Tendsto (fun a => r (φ a)) 𝓁 atTop) {π : Λ →L[ℝ] Λ'} (hπ : ∀ x, ‖π x‖ ≤ ‖x‖)
    {y z : ∀ a, Λ × (F (φ a)).jets} {q : Λ' × F'.jets}
    (h : Tendsto (fun a => ‖y a - z a‖) 𝓁 (𝓝 0))
    (hz : Tendsto (fun a => (X (φ a)).toHalf (hF' (φ a)) π (z a)) 𝓁 (𝓝 q)) :
    Tendsto (fun a => (X (φ a)).toHalf (hF' (φ a)) π (y a)) 𝓁 (𝓝 q) := by
  have h1 := h.const_mul 2
  rw [mul_zero] at h1
  have h2 : Tendsto (fun a => (X (φ a)).toHalf (hF' (φ a)) π (y a - z a)) 𝓁 (𝓝 0) :=
    squeeze_zero_norm' ((hr.eventually_ge_atTop (8 * neckSlope)).mono fun a ha =>
      norm_toHalf_le ha hπ _) h1
  have h3 := h2.add hz
  rw [zero_add] at h3
  exact h3.congr fun a => by rw [map_sub, sub_add_cancel]

section Both

variable [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  {S : ∀ i, (Λ' × Λ'') × (F i).jets → Lp W 2 (T i).volume × (Φ' × Φ'')}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {S'' : Λ'' × F''.jets → Lp W 2 T''.volume × Φ''}
  {δ' : ι → F'.jets} {δ'' : ι → F''.jets}
  (h' : ∀ ε > 0, ∀ᶠ i in l,
    (X i).IsHalfMap (hF' i) (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') (S i) S' (δ' i) ε)
  (h'' : ∀ ε > 0, ∀ᶠ i in l,
    (X i).swap.IsHalfMap (hF'' i) (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') (S i) S'' (δ'' i) ε)
  (hδ' : Tendsto δ' l (𝓝 0)) (hδ'' : Tendsto δ'' l (𝓝 0)) {α : Type*} {𝓁 : Filter α} {φ : α → ι}
  (hφ : Tendsto φ 𝓁 l) {y : ∀ a, (Λ' × Λ'') × (F (φ a)).jets} {q' : Λ' × F'.jets}
  {q'' : Λ'' × F''.jets}
  (hy' : Tendsto (fun a => (X (φ a)).toHalf (hF' (φ a)) (.fst ℝ Λ' Λ'') (y a)) 𝓁 (𝓝 q'))
  (hy'' : Tendsto (fun a => (X (φ a)).swap.toHalf (hF'' (φ a)) (.snd ℝ Λ' Λ'') (y a)) 𝓁 (𝓝 q''))

omit [T2Space L] [T2Space R] in
/-- Functions and conditions which tend to conditions on both halves. -/
private theorem tendsto_norm_sub {v : ∀ a, Lp W 2 (T (φ a)).volume × (Φ' × Φ'')} {b' : Φ'}
    {b'' : Φ''} (h1 : Tendsto (fun a => ‖(X (φ a)).restrict W (.fst ℝ Φ' Φ'') (v a) -
      (X (φ a)).trim W Φ' (0, b')‖) 𝓁 (𝓝 0))
    (h2 : Tendsto (fun a => ‖(X (φ a)).swap.restrict W (.snd ℝ Φ' Φ'') (v a) -
      (X (φ a)).swap.trim W Φ'' (0, b'')‖) 𝓁 (𝓝 0)) :
    Tendsto (fun a => ‖v a - (0, b', b'')‖) 𝓁 (𝓝 0) := by
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) h3
  refine ((X (φ a)).norm_le_add_restrict _).trans_eq ?_
  rw [map_sub, map_sub]
  have h4 : (X (φ a)).restrict W (.fst ℝ Φ' Φ'') (0, b', b'') = (X (φ a)).trim W Φ' (0, b') :=
    Prod.ext ((map_zero ((X (φ a)).leftLp W)).trans (map_zero ((X (φ a)).trimLp W)).symm) rfl
  have h5 : (X (φ a)).swap.restrict W (.snd ℝ Φ' Φ'') (0, b', b'') =
      (X (φ a)).swap.trim W Φ'' (0, b'') :=
    Prod.ext ((map_zero ((X (φ a)).swap.leftLp W)).trans
      (map_zero ((X (φ a)).swap.trimLp W)).symm) rfl
  rw [h4, h5]

include h' h'' hδ' hδ'' hφ hy' hy''

/-- **The values at points which tend to zeros on the halves**, up to the conditions. -/
theorem tendsto_norm_apply_sub {B : ℝ} (hB : ∀ᶠ a in 𝓁, ‖y a‖ ≤ B) (hS' : ContinuousAt S' q')
    (hS'' : ContinuousAt S'' q'') {b' : Φ'} {b'' : Φ''} (hb' : S' q' = (0, b'))
    (hb'' : S'' q'' = (0, b'')) :
    Tendsto (fun a => ‖S (φ a) (y a) - (0, b', b'')‖) 𝓁 (𝓝 0) :=
  tendsto_norm_sub (X := X) (hb' ▸ tendsto_norm_restrict_sub h' hδ' hφ hy' hS' hB)
    (hb'' ▸ tendsto_norm_restrict_sub (X := fun i => (X i).swap) h'' hδ'' hφ hy'' hS'' hB)

/-- **The derivatives at points which tend to points on the halves**. -/
theorem tendsto_norm_deriv_sub (hS' : ContDiff ℝ 1 S') (hS'' : ContDiff ℝ 1 S'')
    {D : ∀ a, (Λ' × Λ'') × (F (φ a)).jets →L[ℝ] Lp W 2 (T (φ a)).volume × (Φ' × Φ'')}
    (hD : ∀ᶠ a in 𝓁, HasFDerivAt (S (φ a)) (D a) (y a)) {u : ∀ a, (Λ' × Λ'') × (F (φ a)).jets}
    {v' : Λ' × F'.jets} {v'' : Λ'' × F''.jets} {C : ℝ} (hC : ∀ᶠ a in 𝓁, ‖u a‖ ≤ C)
    (hu' : Tendsto (fun a => (X (φ a)).toHalf (hF' (φ a)) (.fst ℝ Λ' Λ'') (u a)) 𝓁 (𝓝 v'))
    (hu'' : Tendsto (fun a => (X (φ a)).swap.toHalf (hF'' (φ a)) (.snd ℝ Λ' Λ'') (u a)) 𝓁 (𝓝 v''))
    {b' : Φ'} {b'' : Φ''} (hb' : fderiv ℝ S' q' v' = (0, b'))
    (hb'' : fderiv ℝ S'' q'' v'' = (0, b'')) :
    Tendsto (fun a => ‖D a (u a) - (0, b', b'')‖) 𝓁 (𝓝 0) :=
  tendsto_norm_sub (X := X) (hb' ▸ tendsto_norm_restrict_deriv_sub h' hδ' hφ hy' hS' hD hC hu')
    (hb'' ▸ tendsto_norm_restrict_deriv_sub (X := fun i => (X i).swap) h'' hδ'' hφ hy'' hS'' hD hC
      hu'')

end Both

section Glue

variable [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  (hr : Tendsto r l atTop)
include hr

variable (X hF' hF'') in
/-- Glued sections tend to the given ones on the left halves. -/
theorem tendsto_toHalf_glueVariation (y : (Λ' × F'.jets) × (Λ'' × F''.jets)) :
    Tendsto (fun i => (X i).toHalf (hF' i) (.fst ℝ Λ' Λ'')
      ((X i).glueVariation Λ' Λ'' (hF' i) (hF'' i) y)) l (𝓝 y.1) := by
  simp only [toHalf_glueVariation]
  have h1 := (tendsto_const_nhds (x := y.1)).add ((tendsto_const_nhds (x := (0 : Λ'))).prodMk_nhds
    (tendsto_defect X hr hF' hF'' (y.1.2, y.2.2)))
  rwa [Prod.mk_zero_zero, add_zero] at h1

variable (X hF' hF'') in
/-- Glued sections tend to the given ones on the right halves. -/
theorem tendsto_toHalf_swap_glueVariation (y : (Λ' × F'.jets) × (Λ'' × F''.jets)) :
    Tendsto (fun i => (X i).swap.toHalf (hF'' i) (.snd ℝ Λ' Λ'')
      ((X i).glueVariation Λ' Λ'' (hF' i) (hF'' i) y)) l (𝓝 y.2) := by
  simp only [toHalf_swap_glueVariation]
  have h1 := (tendsto_const_nhds (x := y.2)).add ((tendsto_const_nhds (x := (0 : Λ''))).prodMk_nhds
    (tendsto_defect (fun i => (X i).swap) hr hF'' hF' (y.2.2, y.1.2)))
  rwa [Prod.mk_zero_zero, add_zero] at h1

end Glue

section Inverse

variable [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  [CompleteSpace W] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ''] [FiniteDimensional ℝ Φ']
  [FiniteDimensional ℝ Φ'']
  {S : ∀ i, (Λ' × Λ'') × (F i).jets → Lp W 2 (T i).volume × (Φ' × Φ'')}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {S'' : Λ'' × F''.jets → Lp W 2 T''.volume × Φ''}
  {δ' : ι → F'.jets} {δ'' : ι → F''.jets}

/-- **The inverse maps on long necks** are of class `C¹` on a ball of a fixed radius. -/
theorem exists_contDiffAt_inverse
    (h' : ∀ ε > 0, ∀ᶠ i in l,
      (X i).IsHalfMap (hF' i) (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') (S i) S' (δ' i) ε)
    (h'' : ∀ ε > 0, ∀ᶠ i in l,
      (X i).swap.IsHalfMap (hF'' i) (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') (S i) S'' (δ'' i) ε)
    (hδ' : Tendsto δ' l (𝓝 0)) (hδ'' : Tendsto δ'' l (𝓝 0)) (hr : Tendsto r l atTop)
    (hs : Measurable s) (hs' : Measurable s') (hS : ∀ᶠ i in l, ContDiff ℝ 1 (S i))
    {D' : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'}
    {D'' : Λ'' × F''.jets →L[ℝ] Lp W 2 T''.volume × Φ''}
    (hS' : HasStrictFDerivAt S' D' 0) (hS'' : HasStrictFDerivAt S'' D'' 0) {C : ℝ}
    (hD' : CommutesWithTime s D' C) (hD'' : CommutesWithTime s' D'' C)
    (hi' : D'.IsInvertible) (hi'' : D''.IsInvertible) (h0' : S' 0 = 0) (h0'' : S'' 0 = 0) :
    ∃ c > 0, ∃ ρ > 0, ∃ g : ∀ i, Lp W 2 (T i).volume × (Φ' × Φ'') → (Λ' × Λ'') × (F i).jets,
      ∀ᶠ i in l, (∀ y z : (Λ' × Λ'') × (F i).jets, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
        ‖y - z‖ ≤ c * ‖S i y - S i z‖) ∧ ∀ w, ‖w‖ ≤ ρ / (4 * c) →
          ContDiffAt ℝ 1 (g i) w ∧ ‖g i w‖ < ρ ∧ S i (g i w) = w := by
  have := FiniteDimensional.complete ℝ Λ'
  have := FiniteDimensional.complete ℝ Λ''
  have := FiniteDimensional.complete ℝ Φ'
  have := FiniteDimensional.complete ℝ Φ''
  obtain ⟨c, hc, ρ, hρ, h1⟩ := exists_inverse h' h'' hδ' hδ'' hr hs hs' hS' hS'' hD' hD''
    (hS.mono fun i hi => hi.differentiable one_ne_zero 0) hi' hi''
  have h2 := tendsto_norm_apply_zero h' h'' hδ' hδ'' hS'.continuousAt hS''.continuousAt h0' h0''
  have h3 (i : ι) : ∃ g : Lp W 2 (T i).volume × (Φ' × Φ'') → (Λ' × Λ'') × (F i).jets,
      ContDiff ℝ 1 (S i) → (∀ y z : (Λ' × Λ'') × (F i).jets, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
        ‖y - z‖ ≤ c * ‖S i y - S i z‖) → closedBall (S i 0) (ρ / c) ⊆ S i '' closedBall 0 ρ →
          ∀ w ∈ ball (S i 0) (ρ / c), ContDiffAt ℝ 1 (g) w ∧ ‖g w‖ < ρ ∧ S i (g w) = w := by
    by_cases h : ContDiff ℝ 1 (S i) ∧ (∀ y z : (Λ' × Λ'') × (F i).jets, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
        ‖y - z‖ ≤ c * ‖S i y - S i z‖) ∧ closedBall (S i 0) (ρ / c) ⊆ S i '' closedBall 0 ρ
    · obtain ⟨g, hg⟩ := InstantonKnot.exists_contDiffAt_inverse hc h.1 h.2.1 h.2.2
      exact ⟨g, fun _ _ _ => hg⟩
    · exact ⟨0, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose g hg using h3
  refine ⟨c, hc, ρ, hρ, g, ?_⟩
  filter_upwards [h1, hS, h2.eventually_lt_const (show 0 < ρ / (4 * c) by positivity)]
    with i h3 h4 h5
  refine ⟨h3.1, fun w hw => hg i h4 h3.1 (h3.2 ρ ⟨hρ.le, le_rfl⟩) w ?_⟩
  rw [mem_ball, dist_eq_norm]
  have h6 : ρ / (4 * c) + ρ / (4 * c) < ρ / c := by
    rw [← two_mul, mul_div_assoc', div_lt_div_iff₀ (by positivity) hc]
    nlinarith [mul_pos hρ hc]
  linarith [norm_sub_le w (S i 0)]

end Inverse

section Values

variable [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {S : ∀ i, (Λ' × Λ'') × (F i).jets → Lp W 2 (T i).volume × (Φ' × Φ'')}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {S'' : Λ'' × F''.jets → Lp W 2 T''.volume × Φ''}
  {δ' : ι → F'.jets} {δ'' : ι → F''.jets}
  (h' : ∀ ε > 0, ∀ᶠ i in l,
    (X i).IsHalfMap (hF' i) (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') (S i) S' (δ' i) ε)
  (h'' : ∀ ε > 0, ∀ᶠ i in l,
    (X i).swap.IsHalfMap (hF'' i) (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') (S i) S'' (δ'' i) ε)
  (hδ' : Tendsto δ' l (𝓝 0)) (hδ'' : Tendsto δ'' l (𝓝 0))
  (hS' : ContDiff ℝ 1 S') (hS'' : ContDiff ℝ 1 S'') {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
  {g : ∀ i, Lp W 2 (T i).volume × (Φ' × Φ'') → (Λ' × Λ'') × (F i).jets}
  (hg : ∀ᶠ i in l, (∀ y z : (Λ' × Λ'') × (F i).jets, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
    ‖y - z‖ ≤ c * ‖S i y - S i z‖) ∧ ∀ w, ‖w‖ ≤ ρ / (4 * c) →
      ContDiffAt ℝ 1 (g i) w ∧ ‖g i w‖ < ρ ∧ S i (g i w) = w)
  {α : Type*} {𝓁 : Filter α} {φ : α → ι} (hφ : Tendsto φ 𝓁 l)
  {y : ∀ a, (Λ' × Λ'') × (F (φ a)).jets} {q' : Λ' × F'.jets} {q'' : Λ'' × F''.jets}
  (hy' : Tendsto (fun a => (X (φ a)).toHalf (hF' (φ a)) (.fst ℝ Λ' Λ'') (y a)) 𝓁 (𝓝 q'))
  (hy'' : Tendsto (fun a => (X (φ a)).swap.toHalf (hF'' (φ a)) (.snd ℝ Λ' Λ'') (y a)) 𝓁 (𝓝 q''))
  (hy : ∀ᶠ a in 𝓁, ‖y a‖ ≤ ρ) {b' : Φ'} {b'' : Φ''} (hb' : S' q' = (0, b'))
  (hb'' : S'' q'' = (0, b'')) {w : ∀ a, Lp W 2 (T (φ a)).volume × (Φ' × Φ'')}
  (hw : ∀ᶠ a in 𝓁, ‖w a‖ < ρ / (4 * c))
  (hwb : Tendsto (fun a => ‖w a - (0, b', b'')‖) 𝓁 (𝓝 0))

include h' h'' hδ' hδ'' hS' hS'' hc hg hφ hy' hy'' hy hb' hb'' hw hwb

omit [∀ i, T2Space (M i)] in
/-- **Points with given values** tend to those with the same values on the halves. -/
theorem tendsto_norm_inverse_sub : Tendsto (fun a => ‖g (φ a) (w a) - y a‖) 𝓁 (𝓝 0) := by
  have h1 := ((tendsto_norm_apply_sub h' h'' hδ' hδ'' hφ hy' hy'' hy hS'.continuous.continuousAt
    hS''.continuous.continuousAt hb' hb'').add hwb).const_mul c
  rw [add_zero, mul_zero] at h1
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [hφ.eventually hg, hy, hw] with a h2 h3 h4
  obtain ⟨-, h5, h6⟩ := h2.2 (w a) h4.le
  refine (h2.1 _ _ h5.le h3).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [h6, norm_sub_rev, add_comm]
  exact (norm_sub_rev _ _).trans_le ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq
    (congrArg _ (norm_sub_rev _ _)))

omit [∀ i, T2Space (M i)] in
/-- **The derivatives of points with given values** tend to those on the halves. -/
theorem tendsto_norm_fderiv_inverse_sub (hr : Tendsto r l atTop)
    (hS : ∀ᶠ i in l, ContDiff ℝ 1 (S i))
    {u : ∀ a, Lp W 2 (T (φ a)).volume × (Φ' × Φ'')} {z : ∀ a, (Λ' × Λ'') × (F (φ a)).jets}
    {v' : Λ' × F'.jets} {v'' : Λ'' × F''.jets} {C : ℝ} (hC : ∀ᶠ a in 𝓁, ‖z a‖ ≤ C)
    (hz' : Tendsto (fun a => (X (φ a)).toHalf (hF' (φ a)) (.fst ℝ Λ' Λ'') (z a)) 𝓁 (𝓝 v'))
    (hz'' : Tendsto (fun a => (X (φ a)).swap.toHalf (hF'' (φ a)) (.snd ℝ Λ' Λ'') (z a)) 𝓁 (𝓝 v''))
    {c' : Φ'} {c'' : Φ''} (hc' : fderiv ℝ S' q' v' = (0, c'))
    (hc'' : fderiv ℝ S'' q'' v'' = (0, c''))
    (hu : Tendsto (fun a => ‖u a - (0, c', c'')‖) 𝓁 (𝓝 0)) :
    Tendsto (fun a => ‖fderiv ℝ (g (φ a)) (w a) (u a) - z a‖) 𝓁 (𝓝 0) := by
  have h1 := tendsto_norm_inverse_sub h' h'' hδ' hδ'' hS' hS'' hc hg hφ hy' hy'' hy hb' hb'' hw hwb
  have h2 := hφ.eventually (hS.and hg)
  have h3 := ((tendsto_norm_deriv_sub h' h'' hδ' hδ'' hφ (y := fun a => g (φ a) (w a))
    (tendsto_toHalf_of_norm_sub (hr.comp hφ) norm_fst_le h1 hy')
    (tendsto_toHalf_of_norm_sub (X := fun i => (X i).swap) (hr.comp hφ) norm_snd_le h1 hy'')
    hS' hS'' (D := fun a => fderiv ℝ (S (φ a)) (g (φ a) (w a)))
    (h2.mono fun a h => (h.1.differentiable one_ne_zero _).hasFDerivAt) hC hz' hz'' hc'
    hc'').add hu).const_mul c
  rw [add_zero, mul_zero] at h3
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [h2, hw] with a ⟨h4, h5, h6⟩ h7
  obtain ⟨h8, h9, -⟩ := h6 (w a) h7.le
  have h10 := (h4.differentiable one_ne_zero (g (φ a) (w a))).hasFDerivAt
  have h11 := (h10.comp (w a) (h8.differentiableAt one_ne_zero).hasFDerivAt).unique
    ((hasFDerivAt_id (w a)).congr_of_eventuallyEq ((continuous_norm.continuousAt.eventually_lt_const
      h7).mono fun v hv => (h6 v hv.le).2.2))
  refine (norm_le_of_hasFDerivAt h10 ((continuous_norm.continuousAt.eventually_lt_const h9).mono
    fun v hv => h5 v _ hv.le h9.le) _).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [map_sub, ← ContinuousLinearMap.comp_apply, h11, add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq (congrArg _ (norm_sub_rev _ _))

end Values

end FurtherProofs.InstantonKnot.LongNeck
