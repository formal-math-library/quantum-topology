/-
Families of zeros on manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedValues

/-!
# Families of zeros on long necks

Maps `S i` on manifolds with long necks are close to maps `S'` and `S''` on the two halves.  If the
zeros of `S'` and `S''` near regular zeros are parametrised by spaces of finite dimension, then so
are the zeros of `S i` near the glued ones, by the pairs of parameters.  They tend to the glued
pairs of zeros, together with their derivatives.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsZeroFamily`: the zeros on long necks with parameters.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsZeroFamily.exists_eventually_norm_le`: they are small
  where those on the halves are.
* `FurtherProofs.InstantonKnot.LongNeck.exists_isZeroFamily`: they exist, and each small zero is
  one of them.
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

private theorem apply_mem_ball (K : Λ →L[ℝ] Φ) {d x : ℝ} (hd : 0 < d) {y : Λ}
    (hy : ‖y‖ ≤ 2 * x) (hx : x ≤ d / (2 * ‖K‖ + 1)) : K y ∈ ball 0 d := by
  rw [mem_ball_zero_iff]
  rw [le_div_iff₀ (by positivity)] at hx
  have h4 := mul_le_mul_of_nonneg_left hy (norm_nonneg K)
  have h5 := K.le_opNorm y
  have h6 := norm_nonneg y
  rcases (norm_nonneg K).eq_or_lt with h | h
  · rw [← h] at h5
    linarith
  · nlinarith

variable [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left}
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).right}

variable [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  {Θ' Θ'' : Type*} [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ'] [NormedAddCommGroup Θ'']
  [NormedSpace ℝ Θ'']

/-- **The zeros of the maps `S i` on long necks** with the parameters `U` are `θ i`.  They tend to
the pairs of zeros on the halves, which are `j'` and `j''`. -/
structure IsZeroFamily (l : Filter ι) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (hF' : ∀ i, F'.IsIdentification (F i) (X i).left)
    (hF'' : ∀ i, F''.IsIdentification (F i) (X i).right)
    (S : ∀ i, (Λ' × Λ'') × (F i).jets → Lp W 2 (T i).volume × (Φ' × Φ''))
    (j' : Θ' → Λ' × F'.jets) (j'' : Θ'' → Λ'' × F''.jets) (U : Set (Θ' × Θ''))
    (θ : ∀ i, Θ' × Θ'' → (Λ' × Λ'') × (F i).jets) : Prop where
  isOpen : IsOpen U
  contDiffAt : ∀ᶠ i in l, ∀ p ∈ U, ContDiffAt ℝ 1 (θ i) p
  apply_eq_zero : ∀ᶠ i in l, ∀ p ∈ U, S i (θ i p) = 0
  injOn : ∀ᶠ i in l, InjOn (θ i) U
  tendsto : ∀ p ∈ U, Tendsto (fun x : ι × (Θ' × Θ'') => ‖θ x.1 x.2 -
    (X x.1).glueVariation Λ' Λ'' (hF' x.1) (hF'' x.1) (j' p.1, j'' p.2)‖) (l ×ˢ 𝓝 p) (𝓝 0)
  tendsto_fderiv : ∀ p ∈ U, ∀ v, Tendsto (fun x : ι × (Θ' × Θ'') => ‖fderiv ℝ (θ x.1) x.2 v -
    (X x.1).glueVariation Λ' Λ'' (hF' x.1) (hF'' x.1)
      (fderiv ℝ j' p.1 v.1, fderiv ℝ j'' p.2 v.2)‖) (l ×ˢ 𝓝 p) (𝓝 0)

/-- **Statements near compact sets of parameters**, from statements near each parameter. -/
theorem eventually_forall_of_isCompact {Θ : Type*} [TopologicalSpace Θ] {K : Set Θ}
    (hK : IsCompact K) {q : ι → Θ → Prop} (h : ∀ p ∈ K, ∀ᶠ x in l ×ˢ 𝓝 p, q x.1 x.2) :
    ∀ᶠ i in l, ∀ p ∈ K, q i p := by
  obtain ⟨t, ht, t', ht', htt⟩ := mem_prod_iff.1 (hK.mem_prod_nhdsSet_of_forall h)
  exact Filter.mem_of_superset ht fun i hi p hp =>
    htt (mk_mem_prod hi (subset_of_mem_nhdsSet ht' hp))

omit [NormedSpace ℝ W] [NormedSpace ℝ Φ'] [NormedSpace ℝ Φ''] in
/-- The zeros on long necks are small where those on the halves are. -/
theorem IsZeroFamily.exists_eventually_norm_le {S : ∀ i, (Λ' × Λ'') × (F i).jets →
      Lp W 2 (T i).volume × (Φ' × Φ'')} {j' : Θ' → Λ' × F'.jets} {j'' : Θ'' → Λ'' × F''.jets}
    {U : Set (Θ' × Θ'')} {θ : ∀ i, Θ' × Θ'' → (Λ' × Λ'') × (F i).jets}
    (h : IsZeroFamily l X hF' hF'' S j' j'' U θ) (hr : Tendsto r l atTop) {p : Θ' × Θ''}
    (hp : p ∈ U) (hj' : ContinuousAt j' p.1) (h0' : j' p.1 = 0) (hj'' : ContinuousAt j'' p.2)
    (h0'' : j'' p.2 = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N ∈ 𝓝 p, N ⊆ U ∧ ∀ K ⊆ N, IsCompact K → ∀ᶠ i in l, ∀ q ∈ K, ‖θ i q‖ ≤ ρ := by
  have h1 : ContinuousAt (fun q : Θ' × Θ'' => (j' q.1, j'' q.2)) p :=
    (hj'.comp continuousAt_fst).prodMk (hj''.comp continuousAt_snd)
  have h2 : ∀ᶠ q in 𝓝 p, ‖(j' q.1, j'' q.2)‖ < ρ / 16 := h1.norm.eventually_lt_const (by
    show ‖(j' p.1, j'' p.2)‖ < ρ / 16
    rw [h0', h0'']
    exact norm_zero.trans_lt (by positivity))
  refine ⟨_, inter_mem h2 (h.isOpen.mem_nhds hp), inter_subset_right, fun K hK hKc =>
    eventually_forall_of_isCompact hKc fun q hq => ?_⟩
  have h3 : ‖(j' q.1, j'' q.2)‖ < ρ / 16 := (hK hq).1
  filter_upwards [(h.tendsto q (hK hq).2).eventually_le_const (half_pos hρ),
    tendsto_fst.eventually (hr.eventually_ge_atTop neckSlope)] with x h4 h5
  have h6 := (X x.1).norm_glueVariation_le (Λ' := Λ') (Λ'' := Λ'') (hF' x.1) (hF'' x.1) h5
    (j' q.1, j'' q.2)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h4 h6).trans (by linarith))

/-- Derivatives of maps with a trivial component. -/
private theorem fderiv_unit_prod {Θ Y : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (j : Θ → Y) (p v : Θ) :
    (fderiv ℝ (fun s => ((), j s)) p v).2 = fderiv ℝ j p v := by
  by_cases h : DifferentiableAt ℝ j p
  · rw [((hasFDerivAt_const () p).prodMk h.hasFDerivAt).fderiv]
    rfl
  · rw [fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt fun h1 => h h1.snd]
    rfl

omit [NormedSpace ℝ W] [NormedSpace ℝ Φ'] [NormedSpace ℝ Φ''] in
/-- **Families of zeros without parameters.** -/
theorem IsZeroFamily.tendsto_jets {S : ∀ i, (Unit × Unit) × (F i).jets →
      Lp W 2 (T i).volume × (Φ' × Φ'')} {j' : Θ' → F'.jets} {j'' : Θ'' → F''.jets}
    {U : Set (Θ' × Θ'')} {θ : ∀ i, Θ' × Θ'' → (Unit × Unit) × (F i).jets}
    (h : IsZeroFamily l X hF' hF'' S (fun s => ((), j' s)) (fun s => ((), j'' s)) U θ)
    {p : Θ' × Θ''} (hp : p ∈ U) :
    Tendsto (fun x : ι × (Θ' × Θ'') => ‖(θ x.1 x.2).2 - ((X x.1).glueLeft (hF' x.1) (j' p.1) +
      (X x.1).swap.glueLeft (hF'' x.1) (j'' p.2))‖) (l ×ˢ 𝓝 p) (𝓝 0) ∧
    ∀ v, Tendsto (fun x : ι × (Θ' × Θ'') => ‖fderiv ℝ (fun q => (θ x.1 q).2) x.2 v -
      ((X x.1).glueLeft (hF' x.1) (fderiv ℝ j' p.1 v.1) +
        (X x.1).swap.glueLeft (hF'' x.1) (fderiv ℝ j'' p.2 v.2))‖) (l ×ˢ 𝓝 p) (𝓝 0) := by
  have key (i : ι) (y : (Unit × Unit) × (F i).jets) (q : (Unit × F'.jets) × (Unit × F''.jets))
      {y₁ : (F i).jets} {a : F'.jets} {b : F''.jets} (hy : y.2 = y₁) (ha : q.1.2 = a)
      (hb : q.2.2 = b) : ‖y₁ - ((X i).glueLeft (hF' i) a + (X i).swap.glueLeft (hF'' i) b)‖ ≤
        ‖y - (X i).glueVariation Unit Unit (hF' i) (hF'' i) q‖ := by
    subst hy ha hb
    exact norm_snd_le (y - (X i).glueVariation Unit Unit (hF' i) (hF'' i) q)
  refine ⟨squeeze_zero (fun _ => norm_nonneg _) (fun x => key x.1 (θ x.1 x.2)
    (((), j' p.1), ((), j'' p.2)) rfl rfl rfl) (h.tendsto p hp), fun v =>
    squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (h.tendsto_fderiv p hp v)⟩
  filter_upwards [tendsto_fst.eventually h.contDiffAt,
    tendsto_snd.eventually (h.isOpen.mem_nhds hp)] with x h1 h2
  have h3 := ((h1 x.2 h2).differentiableAt one_ne_zero).hasFDerivAt.snd.fderiv
  exact key x.1 (fderiv ℝ (θ x.1) x.2 v) (fderiv ℝ (fun s => ((), j' s)) p.1 v.1,
    fderiv ℝ (fun s => ((), j'' s)) p.2 v.2) (DFunLike.congr_fun h3 v).symm
      (fderiv_unit_prod j' _ _) (fderiv_unit_prod j'' _ _)

variable (X hF' hF'') in
/-- Linear values on the halves. -/
def halfValues (K' : Λ' × F'.jets →L[ℝ] Θ') (K'' : Λ'' × F''.jets →L[ℝ] Θ'') (i : ι) :
    (Λ' × Λ'') × (F i).jets →L[ℝ] Θ' × Θ'' :=
  (K' ∘L (X i).toHalf (hF' i) (.fst ℝ Λ' Λ'')).prod
    (K'' ∘L (X i).swap.toHalf (hF'' i) (.snd ℝ Λ' Λ''))

variable (X hF' hF'') in
/-- The maps on long necks with further linear values on the halves. -/
def glueValues (S : ∀ i, (Λ' × Λ'') × (F i).jets → Lp W 2 (T i).volume × (Φ' × Φ''))
    (K' : Λ' × F'.jets →L[ℝ] Θ') (K'' : Λ'' × F''.jets →L[ℝ] Θ'') (i : ι)
    (y : (Λ' × Λ'') × (F i).jets) : Lp W 2 (T i).volume × ((Φ' × Θ') × (Φ'' × Θ'')) :=
  ((S i y).1, ContinuousLinearEquiv.prodProdProdComm ℝ Φ' Φ'' Θ' Θ''
    ((S i y).2, halfValues X hF' hF'' K' K'' i y))

variable {S : ∀ i, (Λ' × Λ'') × (F i).jets → Lp W 2 (T i).volume × (Φ' × Φ'')}
  {S' : Λ' × F'.jets → Lp W 2 T'.volume × Φ'} {S'' : Λ'' × F''.jets → Lp W 2 T''.volume × Φ''}
  {δ' : ι → F'.jets} {δ'' : ι → F''.jets}

  (h' : ∀ ε > 0, ∀ᶠ i in l,
    (X i).IsHalfMap (hF' i) (.fst ℝ Λ' Λ'') (.fst ℝ Φ' Φ'') (S i) S' (δ' i) ε)
  (h'' : ∀ ε > 0, ∀ᶠ i in l,
    (X i).swap.IsHalfMap (hF'' i) (.snd ℝ Λ' Λ'') (.snd ℝ Φ' Φ'') (S i) S'' (δ'' i) ε)
  (hδ' : Tendsto δ' l (𝓝 0)) (hδ'' : Tendsto δ'' l (𝓝 0))

omit [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] in
theorem contDiff_glueValues {m : ℕ∞ω} {i : ι} (h : ContDiff ℝ m (S i))
    {K' : Λ' × F'.jets →L[ℝ] Θ'} {K'' : Λ'' × F''.jets →L[ℝ] Θ''} :
    ContDiff ℝ m (glueValues X hF' hF'' S K' K'' i) :=
  (contDiff_fst.comp h).prodMk ((ContinuousLinearEquiv.contDiff _).comp
    ((contDiff_snd.comp h).prodMk (halfValues X hF' hF'' K' K'' i).contDiff))

include h' hδ' in
omit [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] in
/-- The maps with further values on the left halves. -/
theorem isHalfMap_glueValues (K' : Λ' × F'.jets →L[ℝ] Θ') (K'' : Λ'' × F''.jets →L[ℝ] Θ'') :
    ∀ ε > 0, ∀ᶠ i in l, (X i).IsHalfMap (hF' i) (.fst ℝ Λ' Λ'') (.fst ℝ (Φ' × Θ') (Φ'' × Θ''))
      (glueValues X hF' hF'' S K' K'' i) (addValues S' K') (δ' i) ε := fun ε hε => by
  have h1 : Tendsto (fun i => ‖K' (0, δ' i)‖) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.1
    (((K' ∘L .inr ℝ Λ' F'.jets).continuous.tendsto' 0 0 (map_zero _)).comp hδ')
  filter_upwards [h' ε hε, h1.eventually_le_const hε] with i h2 h3
  exact (h2.prodMk (K := halfValues X hF' hF'' K' K'' i) (K' := K') (ϖ' := .fst ℝ Θ' Θ'')
    (fun y => rfl) h3).comp_conditions
      (σ := (ContinuousLinearEquiv.prodProdProdComm ℝ Φ' Φ'' Θ' Θ'').toContinuousLinearMap) rfl

include h'' hδ'' in
omit [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] in
/-- The maps with further values on the right halves. -/
theorem isHalfMap_swap_glueValues (K' : Λ' × F'.jets →L[ℝ] Θ') (K'' : Λ'' × F''.jets →L[ℝ] Θ'') :
    ∀ ε > 0, ∀ᶠ i in l, (X i).swap.IsHalfMap (hF'' i) (.snd ℝ Λ' Λ'')
      (.snd ℝ (Φ' × Θ') (Φ'' × Θ'')) (glueValues X hF' hF'' S K' K'' i) (addValues S'' K'')
        (δ'' i) ε := fun ε hε => by
  have h1 : Tendsto (fun i => ‖K'' (0, δ'' i)‖) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.1
    (((K'' ∘L .inr ℝ Λ'' F''.jets).continuous.tendsto' 0 0 (map_zero _)).comp hδ'')
  filter_upwards [h'' ε hε, h1.eventually_le_const hε] with i h2 h3
  exact (h2.prodMk (K := halfValues X hF' hF'' K' K'' i) (K' := K'') (ϖ' := .snd ℝ Θ' Θ'')
    (fun y => rfl) h3).comp_conditions
      (σ := (ContinuousLinearEquiv.prodProdProdComm ℝ Φ' Φ'' Θ' Θ'').toContinuousLinearMap) rfl

variable (Φ' Φ'') in
/-- The values of zeros with given further values. -/
def zeroValue (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Θ' × Θ'' →L[ℝ] Y × ((Φ' × Θ') × (Φ'' × Θ'')) :=
  .inr ℝ Y _ ∘L (ContinuousLinearMap.inr ℝ Φ' Θ').prodMap (.inr ℝ Φ'' Θ'')

theorem norm_zeroValue (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : Θ' × Θ'') :
    ‖zeroValue Φ' Φ'' Y x‖ = ‖x‖ := by
  change ‖((0 : Y), ((0 : Φ'), x.1), ((0 : Φ''), x.2))‖ = ‖x‖
  simp [Prod.norm_def]

omit [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] in
theorem glueValues_eq_zeroValue_iff {K' : Λ' × F'.jets →L[ℝ] Θ'} {K'' : Λ'' × F''.jets →L[ℝ] Θ''}
    {i : ι} {y : (Λ' × Λ'') × (F i).jets} {x : Θ' × Θ''} :
    glueValues X hF' hF'' S K' K'' i y = zeroValue Φ' Φ'' (Lp W 2 (T i).volume) x ↔
      S i y = 0 ∧ halfValues X hF' hF'' K' K'' i y = x :=
  ⟨fun h => by
    have h1 : (S i y).1 = 0 := congrArg Prod.fst h
    have h2 : (S i y).2.1 = 0 := congrArg (fun z => z.2.1.1) h
    have h3 : (S i y).2.2 = 0 := congrArg (fun z => z.2.2.1) h
    have h4 : (halfValues X hF' hF'' K' K'' i y).1 = x.1 := congrArg (fun z => z.2.1.2) h
    have h5 : (halfValues X hF' hF'' K' K'' i y).2 = x.2 := congrArg (fun z => z.2.2.2) h
    exact ⟨Prod.ext h1 (Prod.ext h2 h3), Prod.ext h4 h5⟩, fun ⟨h1, h2⟩ => by
    rw [glueValues, h1, h2]
    rfl⟩

section Inverse

variable (hr : Tendsto r l atTop) (hS : ∀ᶠ i in l, ContDiff ℝ 1 (S i))
  (hS' : ContDiff ℝ 1 S') (hS'' : ContDiff ℝ 1 S'')
  {K' : Λ' × F'.jets →L[ℝ] Θ'} {K'' : Λ'' × F''.jets →L[ℝ] Θ''}
  {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
  {g : ∀ i, Lp W 2 (T i).volume × ((Φ' × Θ') × (Φ'' × Θ'')) → (Λ' × Λ'') × (F i).jets}
  (hg : ∀ᶠ i in l, (∀ y z : (Λ' × Λ'') × (F i).jets, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ →
    ‖y - z‖ ≤ c * ‖glueValues X hF' hF'' S K' K'' i y - glueValues X hF' hF'' S K' K'' i z‖) ∧
      ∀ w, ‖w‖ ≤ ρ / (4 * c) →
        ContDiffAt ℝ 1 (g i) w ∧ ‖g i w‖ < ρ ∧ glueValues X hF' hF'' S K' K'' i (g i w) = w)
  {j' : Θ' → Λ' × F'.jets} {j'' : Θ'' → Λ'' × F''.jets} {U' : Set Θ'} {U'' : Set Θ''}
  (hU' : IsOpen U') (hU'' : IsOpen U'') (hκ' : InjOn (fun p => K' (j' p)) U')
  (hκ'' : InjOn (fun p => K'' (j'' p)) U'') {ε : ℝ} (hε : ε ≤ ρ / (4 * c)) (hε' : ε ≤ ρ / 8)
  (hj' : ∀ p ∈ U', ContDiffAt ℝ 1 j' p ∧ (∀ᶠ q in 𝓝 p, S' (j' q) = 0) ∧ ‖K' (j' p)‖ < ε ∧
    ‖j' p‖ < ε)
  (hj'' : ∀ p ∈ U'', ContDiffAt ℝ 1 j'' p ∧ (∀ᶠ q in 𝓝 p, S'' (j'' q) = 0) ∧
    ‖K'' (j'' p)‖ < ε ∧ ‖j'' p‖ < ε)

include hε hj' hj'' in
omit [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] [NormedSpace ℝ W]
  [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
private theorem norm_zeroValue_lt (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : Θ' × Θ''} (hp : p ∈ U' ×ˢ U'') :
    ‖zeroValue Φ' Φ'' Y (pairValue K' K'' j' j'' p)‖ < ρ / (4 * c) :=
  (norm_zeroValue Y _).trans_lt ((max_lt (hj' p.1 hp.1).2.2.1 (hj'' p.2 hp.2).2.2.1).trans_le hε)

include hr hε' hj' hj'' in
omit [NormedSpace ℝ W] [NormedSpace ℝ Φ'] [NormedSpace ℝ Φ''] in
private theorem eventually_norm_glueVariation_le {p : Θ' × Θ''} (hp : p ∈ U' ×ˢ U'') :
    ∀ᶠ x in l ×ˢ 𝓝 p,
      ‖(X x.1).glueVariation Λ' Λ'' (hF' x.1) (hF'' x.1) (j' p.1, j'' p.2)‖ ≤ ρ := by
  have h1 : ‖(j' p.1, j'' p.2)‖ < ρ / 8 :=
    (max_lt (hj' p.1 hp.1).2.2.2 (hj'' p.2 hp.2).2.2.2).trans_le hε'
  exact tendsto_fst.eventually ((hr.eventually_ge_atTop neckSlope).mono fun i hi =>
    ((X i).norm_glueVariation_le (hF' i) (hF'' i) hi _).trans (by linarith))

include hU' hU'' hε hj' hj'' in
omit [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]
  [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] in
private theorem eventually_norm_zeroValue_lt {p : Θ' × Θ''} (hp : p ∈ U' ×ˢ U'') :
    ∀ᶠ x in l ×ˢ 𝓝 p, ‖zeroValue Φ' Φ'' (Lp W 2 (T x.1).volume) (pairValue K' K'' j' j'' x.2)‖ <
      ρ / (4 * c) := by
  have h1 : ∀ᶠ q in 𝓝 p, q ∈ U' ×ˢ U'' := (hU'.prod hU'').mem_nhds hp
  exact (tendsto_snd.eventually h1).mono fun x hx => norm_zeroValue_lt hε hj' hj'' _ hx

omit [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] in
private theorem tendsto_norm_zeroValue_sub {f : Θ' × Θ'' → Θ' × Θ''} {p : Θ' × Θ''}
    (hf : ContinuousAt f p) : Tendsto (fun x : ι × (Θ' × Θ'') =>
      ‖zeroValue Φ' Φ'' (Lp W 2 (T x.1).volume) (f x.2) - (0, (0, (f p).1), (0, (f p).2))‖)
        (l ×ˢ 𝓝 p) (𝓝 0) :=
  ((tendsto_iff_norm_sub_tendsto_zero.1 hf).comp (tendsto_snd (f := l) (g := 𝓝 p))).congr fun x =>
    (norm_zeroValue (Lp W 2 (T x.1).volume) (f x.2 - f p)).symm.trans
      (congrArg norm (map_sub _ _ _))

include hr hρ hg hε hj' hj'' in
omit [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] in
/-- The small zeros belong to the family. -/
private theorem exists_eventually_inverse_eq {a : Θ'} {b : Θ''}
    (ha : ∀ N ∈ 𝓝 a, ∀ᶠ w in 𝓝 0, ∃ p ∈ N ∩ U', K' (j' p) = w)
    (hb : ∀ N ∈ 𝓝 b, ∀ᶠ w in 𝓝 0, ∃ p ∈ N ∩ U'', K'' (j'' p) = w) {N : Set (Θ' × Θ'')}
    (hN : N ∈ 𝓝 (a, b)) : ∃ ρ₁ > 0, ∀ᶠ i in l, ∀ y : (Λ' × Λ'') × (F i).jets, ‖y‖ ≤ ρ₁ →
      S i y = 0 → ∃ p ∈ N ∩ U' ×ˢ U'',
        g i (zeroValue Φ' Φ'' (Lp W 2 (T i).volume) (pairValue K' K'' j' j'' p)) = y := by
  obtain ⟨N', hN', N'', hN'', hNN⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨d', hd', h1⟩ := Metric.eventually_nhds_iff_ball.1 (ha N' hN')
  obtain ⟨d'', hd'', h2⟩ := Metric.eventually_nhds_iff_ball.1 (hb N'' hN'')
  refine ⟨min ρ (min (d' / (2 * ‖K'‖ + 1)) (d'' / (2 * ‖K''‖ + 1))), by positivity, ?_⟩
  filter_upwards [hg, hr.eventually_ge_atTop (8 * neckSlope)] with i h4 h5 y hy hy0
  obtain ⟨hy1, hy2, hy3⟩ := (le_min_iff.1 hy).imp_right le_min_iff.1
  obtain ⟨p, hp, hp'⟩ := h1 _ (apply_mem_ball K' hd'
    (norm_toHalf_le (X := X i) (hF' := hF' i) (π := .fst ℝ Λ' Λ'') h5 norm_fst_le y) hy2)
  obtain ⟨q, hq, hq'⟩ := h2 _ (apply_mem_ball K'' hd'' (norm_toHalf_le (X := (X i).swap)
    (hF' := hF'' i) (π := .snd ℝ Λ' Λ'') h5 norm_snd_le y) hy3)
  have h6 : (p, q) ∈ U' ×ˢ U'' := ⟨hp.2, hq.2⟩
  refine ⟨(p, q), ⟨hNN ⟨hp.1, hq.1⟩, h6⟩, ?_⟩
  obtain ⟨-, h7, h8⟩ := h4.2 _ (norm_zeroValue_lt hε hj' hj'' _ h6).le
  have h9 := h4.1 _ y h7.le hy1
  have h10 : glueValues X hF' hF'' S K' K'' i y =
      zeroValue Φ' Φ'' (Lp W 2 (T i).volume) (pairValue K' K'' j' j'' (p, q)) :=
    glueValues_eq_zeroValue_iff.2 ⟨hy0, Prod.ext hp'.symm hq'.symm⟩
  rw [h8, h10, sub_self, norm_zero, mul_zero] at h9
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h9)

include h' h'' hδ' hδ'' hr hS' hS'' hc hg hU' hU'' hε hε' hj' hj''

private theorem tendsto_inverse {p : Θ' × Θ''} (hp : p ∈ U' ×ˢ U'') :
    Tendsto (fun x : ι × (Θ' × Θ'') => ‖g x.1 (zeroValue Φ' Φ'' (Lp W 2 (T x.1).volume)
      (pairValue K' K'' j' j'' x.2)) - (X x.1).glueVariation Λ' Λ'' (hF' x.1) (hF'' x.1)
        (j' p.1, j'' p.2)‖) (l ×ˢ 𝓝 p) (𝓝 0) :=
  tendsto_norm_inverse_sub (isHalfMap_glueValues h' hδ' K' K'')
    (isHalfMap_swap_glueValues h'' hδ'' K' K'') hδ' hδ'' (contDiff_addValues hS' K')
    (contDiff_addValues hS'' K'') hc hg tendsto_fst
    ((tendsto_toHalf_glueVariation X hF' hF'' hr (j' p.1, j'' p.2)).comp tendsto_fst)
    ((tendsto_toHalf_swap_glueVariation X hF' hF'' hr (j' p.1, j'' p.2)).comp tendsto_fst)
    (eventually_norm_glueVariation_le hr hε' hj' hj'' hp)
    (addValues_of_eq_zero (hj' p.1 hp.1).2.1.self_of_nhds K')
    (addValues_of_eq_zero (hj'' p.2 hp.2).2.1.self_of_nhds K'')
    (eventually_norm_zeroValue_lt hU' hU'' hε hj' hj'' hp)
    (tendsto_norm_zeroValue_sub
      (contDiffAt_pairValue (hj' p.1 hp.1).1 (hj'' p.2 hp.2).1).continuousAt)

private theorem tendsto_fderiv_inverse (hS : ∀ᶠ i in l, ContDiff ℝ 1 (S i)) {p : Θ' × Θ''}
    (hp : p ∈ U' ×ˢ U'') (v : Θ' × Θ'') :
    Tendsto (fun x : ι × (Θ' × Θ'') => ‖fderiv ℝ (g x.1) (zeroValue Φ' Φ''
      (Lp W 2 (T x.1).volume) (pairValue K' K'' j' j'' x.2)) (zeroValue Φ' Φ'' _
        (fderiv ℝ (pairValue K' K'' j' j'') x.2 v)) - (X x.1).glueVariation Λ' Λ'' (hF' x.1)
          (hF'' x.1) (fderiv ℝ j' p.1 v.1, fderiv ℝ j'' p.2 v.2)‖) (l ×ˢ 𝓝 p) (𝓝 0) := by
  have hd := contDiffAt_pairValue (K := K') (K' := K'') (hj' p.1 hp.1).1 (hj'' p.2 hp.2).1
  have h1 := tendsto_norm_zeroValue_sub (T := T) (W := W) (Φ' := Φ') (Φ'' := Φ'') (l := l)
    ((hd.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := v)))
  rw [fderiv_pairValue (hj' p.1 hp.1).1 (hj'' p.2 hp.2).1] at h1
  exact tendsto_norm_fderiv_inverse_sub (isHalfMap_glueValues h' hδ' K' K'')
    (isHalfMap_swap_glueValues h'' hδ'' K' K'') hδ' hδ'' (contDiff_addValues hS' K')
    (contDiff_addValues hS'' K'') hc hg tendsto_fst
    ((tendsto_toHalf_glueVariation X hF' hF'' hr (j' p.1, j'' p.2)).comp tendsto_fst)
    ((tendsto_toHalf_swap_glueVariation X hF' hF'' hr (j' p.1, j'' p.2)).comp tendsto_fst)
    (eventually_norm_glueVariation_le hr hε' hj' hj'' hp)
    (addValues_of_eq_zero (hj' p.1 hp.1).2.1.self_of_nhds K')
    (addValues_of_eq_zero (hj'' p.2 hp.2).2.1.self_of_nhds K'')
    (eventually_norm_zeroValue_lt hU' hU'' hε hj' hj'' hp)
    (tendsto_norm_zeroValue_sub hd.continuousAt) hr (hS.mono fun i hi => contDiff_glueValues hi)
    (C := 8 * ‖(fderiv ℝ j' p.1 v.1, fderiv ℝ j'' p.2 v.2)‖)
    (tendsto_fst.eventually ((hr.eventually_ge_atTop neckSlope).mono fun i hi =>
      (X i).norm_glueVariation_le (hF' i) (hF'' i) hi _))
    ((tendsto_toHalf_glueVariation X hF' hF'' hr
      (fderiv ℝ j' p.1 v.1, fderiv ℝ j'' p.2 v.2)).comp tendsto_fst)
    ((tendsto_toHalf_swap_glueVariation X hF' hF'' hr
      (fderiv ℝ j' p.1 v.1, fderiv ℝ j'' p.2 v.2)).comp tendsto_fst)
    (fderiv_addValues_apply hS' K' (hj' p.1 hp.1).1 (hj' p.1 hp.1).2.1 v.1)
    (fderiv_addValues_apply hS'' K'' (hj'' p.2 hp.2).1 (hj'' p.2 hp.2).2.1 v.2) h1

include hκ' hκ''

/-- The inverse maps give a family of zeros. -/
private theorem isZeroFamily_inverse (hS : ∀ᶠ i in l, ContDiff ℝ 1 (S i)) :
    IsZeroFamily l X hF' hF'' S j' j'' (U' ×ˢ U'') fun i p =>
      g i (zeroValue Φ' Φ'' (Lp W 2 (T i).volume) (pairValue K' K'' j' j'' p)) := by
  have h1 {p} (hp : p ∈ U' ×ˢ U'') :=
    contDiffAt_pairValue (K := K') (K' := K'') (hj' p.1 hp.1).1 (hj'' p.2 hp.2).1
  have h2 : ∀ᶠ i in l, ∀ p ∈ U' ×ˢ U'',
      ContDiffAt ℝ 1 (g i) (zeroValue Φ' Φ'' _ (pairValue K' K'' j' j'' p)) ∧
        S i (g i (zeroValue Φ' Φ'' _ (pairValue K' K'' j' j'' p))) = 0 ∧
          halfValues X hF' hF'' K' K'' i (g i (zeroValue Φ' Φ'' _ (pairValue K' K'' j' j'' p))) =
            pairValue K' K'' j' j'' p := hg.mono fun i hi p hp => by
    obtain ⟨h1, -, h2⟩ := hi.2 _ (norm_zeroValue_lt hε hj' hj'' _ hp).le
    exact ⟨h1, glueValues_eq_zeroValue_iff.1 h2⟩
  refine ⟨hU'.prod hU'', h2.mono fun i hi p hp => ?_, h2.mono fun i hi p hp => (hi p hp).2.1,
    h2.mono fun i hi p hp q hq hpq => ?_, fun p hp => tendsto_inverse h' h'' hδ' hδ'' hr hS' hS''
      hc hg hU' hU'' hε hε' hj' hj'' hp, fun p hp v => (tendsto_fderiv_inverse h' h'' hδ' hδ'' hr
        hS' hS'' hc hg hU' hU'' hε hε' hj' hj'' hS hp v).congr' ?_⟩
  · exact (hi p hp).1.comp p ((zeroValue (Θ' := Θ') (Θ'' := Θ'') Φ' Φ''
      (Lp W 2 (T i).volume)).contDiff.comp_contDiffAt p (h1 hp))
  · have h3 := (hi p hp).2.2.symm.trans ((congrArg _ hpq).trans (hi q hq).2.2)
    exact Prod.ext (hκ' hp.1 hq.1 (congrArg Prod.fst h3)) (hκ'' hp.2 hq.2 (congrArg Prod.snd h3))
  · have h3 : ∀ᶠ q in 𝓝 p, q ∈ U' ×ˢ U'' := (hU'.prod hU'').mem_nhds hp
    filter_upwards [tendsto_fst.eventually h2, tendsto_snd.eventually h3] with x h4 h5
    have h6 := ((h4 x.2 h5).1.differentiableAt one_ne_zero).hasFDerivAt.comp x.2
      ((zeroValue (Θ' := Θ') (Θ'' := Θ'') Φ' Φ'' (Lp W 2 (T x.1).volume)).hasFDerivAt.comp x.2
        ((h1 h5).differentiableAt one_ne_zero).hasFDerivAt)
    exact congrArg norm (congrArg (· - _) (DFunLike.congr_fun h6.fderiv v).symm)

end Inverse

variable [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ''] [FiniteDimensional ℝ Φ']
  [FiniteDimensional ℝ Φ''] [FiniteDimensional ℝ Θ'] [FiniteDimensional ℝ Θ''] [CompleteSpace W]

include h' h'' hδ' hδ''

/-- **Families of zeros on long necks.**  If the zeros near regular zeros on the halves are
parametrised by `j'` and `j''`, those near the glued ones on long necks are parametrised by pairs of
parameters, and each small zero is one of them. -/
theorem exists_isZeroFamily (hr : Tendsto r l atTop) (hs : Measurable s) (hs' : Measurable s')
    (hS : ∀ᶠ i in l, ContDiff ℝ 1 (S i)) (hS' : ContDiff ℝ 1 S') (hS'' : ContDiff ℝ 1 S'') {C : ℝ}
    (hD' : CommutesWithTime s (fderiv ℝ S' 0) C) (hD'' : CommutesWithTime s' (fderiv ℝ S'' 0) C)
    {j' : Θ' → Λ' × F'.jets} {j'' : Θ'' → Λ'' × F''.jets} {a : Θ'} {b : Θ''}
    (hj' : IsRegularFamily S' j' a) (hj'' : IsRegularFamily S'' j'' b) :
    ∃ U θ, (a, b) ∈ U ∧ IsZeroFamily l X hF' hF'' S j' j'' U θ ∧
      ∀ N ∈ 𝓝 (a, b), ∃ ρ > 0, ∀ᶠ i in l, ∀ y, ‖y‖ ≤ ρ → S i y = 0 → ∃ p ∈ N ∩ U, θ i p = y := by
  have := FiniteDimensional.complete ℝ Φ'
  have := FiniteDimensional.complete ℝ Φ''
  have := FiniteDimensional.complete ℝ Λ'
  have := FiniteDimensional.complete ℝ Λ''
  have := FiniteDimensional.complete ℝ Θ'
  have := FiniteDimensional.complete ℝ Θ''
  obtain ⟨K', hK', hi'⟩ := hj'.exists_coordinates (hS'.differentiable one_ne_zero 0)
  obtain ⟨K'', hK'', hi''⟩ := hj''.exists_coordinates (hS''.differentiable one_ne_zero 0)
  have h0' : S' 0 = 0 := by
    rw [← hj'.apply_eq_zero]
    exact hj'.eventually_eq_zero.self_of_nhds
  have h0'' : S'' 0 = 0 := by
    rw [← hj''.apply_eq_zero]
    exact hj''.eventually_eq_zero.self_of_nhds
  obtain ⟨c, hc, ρ, hρ, g, hg⟩ := exists_contDiffAt_inverse (isHalfMap_glueValues h' hδ' K' K'')
    (isHalfMap_swap_glueValues h'' hδ'' K' K'') hδ' hδ'' hr hs hs'
    (hS.mono fun i hi => contDiff_glueValues hi)
    (hasStrictFDerivAt_addValues (hS'.contDiffAt.hasStrictFDerivAt one_ne_zero) K')
    (hasStrictFDerivAt_addValues (hS''.contDiffAt.hasStrictFDerivAt one_ne_zero) K'')
    hD' hD'' hi' hi'' ((addValues_of_eq_zero h0' K').trans (by rw [map_zero]; rfl))
    ((addValues_of_eq_zero h0'' K'').trans (by rw [map_zero]; rfl))
  have hε : 0 < min (ρ / (4 * c)) (ρ / 8) := by positivity
  obtain ⟨U', hU', ha, hκ', hj1, hj2⟩ := hj'.exists_isOpen hK' hε
  obtain ⟨U'', hU'', hb, hκ'', hk1, hk2⟩ := hj''.exists_isOpen hK'' hε
  refine ⟨U' ×ˢ U'', _, ⟨ha, hb⟩, isZeroFamily_inverse h' h'' hδ' hδ'' hr hS' hS'' hc hg hU' hU''
    hκ' hκ'' (min_le_left _ _) (min_le_right _ _) hj1 hk1 hS, fun N hN => ?_⟩
  exact exists_eventually_inverse_eq hr hρ hg (min_le_left _ _) hj1 hk1 hj2 hk2 hN

end FurtherProofs.InstantonKnot.LongNeck
