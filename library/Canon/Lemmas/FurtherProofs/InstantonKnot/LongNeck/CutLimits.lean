/-
Limits and inner products of sections over manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedValues

/-!
# Limits of sections over long necks

Sections over manifolds with longer and longer necks are cut in the neck.  If both parts tend to
sections over the halves, then the inner products of such sections tend to the sums of the inner
products on the halves.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.inner_eq_add`: inner products of the parts.
* `FurtherProofs.InstantonKnot.LongNeck.tendsto_inner_jetValue`: the limits of inner products.
* `FurtherProofs.InstantonKnot.LongNeck.tendsto_cut_of_norm_sub_glue`: the parts of sections which
  are close to glued ones.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] {n : ℕ} {T' : MetricFrame I' L n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Inner products of functions which are cut off. -/
theorem MetricFrame.IsSharedCutoff.inner_cutLp {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M n}
    {j : OpenPartialHomeomorph L M} {δ : ℝ} {χ : L → ℝ} {χ' : M → ℝ}
    (h : T'.IsSharedCutoff T j δ χ χ') (f g : Lp V 2 T.volume) :
    ⟪h.cutLp V f, h.cutLp V g⟫ = ∫ y, χ' y ^ 2 * ⟪f y, g y⟫ ∂T.volume := by
  have h1 : AEStronglyMeasurable (fun y => χ' y ^ 2 * ⟪f y, g y⟫) T.volume :=
    (h.contMDiff'.continuous.pow 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable g))
  have h2 : ∀ y ∉ j.target, χ' y ^ 2 * ⟪f y, g y⟫ = 0 := fun y hy => by
    rw [h.symm.eq_zero hy, zero_pow two_ne_zero, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2, ← h.toIsIdentification.integral_comp h1,
    L2.inner_def]
  have h3 : ∀ x ∉ j.source, χ x ^ 2 * ⟪f (j x), g (j x)⟫ = 0 := fun x hx => by
    rw [h.eq_zero hx, zero_pow two_ne_zero, zero_mul]
  refine (integral_congr_ae ?_).trans ((setIntegral_eq_integral_of_forall_compl_eq_zero
    h3).symm.trans (setIntegral_congr_fun j.open_source.measurableSet fun x hx => ?_))
  · filter_upwards [h.coeFn_cutLp f, h.coeFn_cutLp g] with x hf hg
    rw [hf, hg, real_inner_smul_left, real_inner_smul_right]
    ring
  · simp only [h.apply_eq x hx]

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ}

namespace LongNeck

/-- **Inner products** are the sums of those of the parts. -/
theorem inner_eq_add {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M n} {r : ℝ}
    (X : LongNeck T' s T'' s' T r) (f g : Lp V 2 T.volume) :
    ⟪f, g⟫ = ⟪X.isSharedCutoff.cutLp V f, X.isSharedCutoff.cutLp V g⟫ +
      ⟪X.swap.isSharedCutoff.cutLp V f, X.swap.isSharedCutoff.cutLp V g⟫ := by
  have h1 {χ : M → ℝ} (hχ : Continuous χ) (hb : ∀ y, |χ y| ≤ 1) :
      Integrable (fun y => χ y ^ 2 * ⟪f y, g y⟫) T.volume :=
    (L2.integrable_inner f g).bdd_mul (c := 1) (hχ.pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hb y))
  rw [X.isSharedCutoff.inner_cutLp, X.swap.isSharedCutoff.inner_cutLp, ← integral_add
    (h1 X.isSharedCutoff.contMDiff'.continuous X.isSharedCutoff.abs_le)
    (h1 X.swap.isSharedCutoff.contMDiff'.continuous X.swap.isSharedCutoff.abs_le), L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← add_mul, X.neckLeft_sq_add, one_mul]

variable [T2Space L] [T2Space R] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left}
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).right} {p q : F'.jets × F''.jets}

/-- **The inner products** of sections whose parts have limits. -/
theorem tendsto_inner_jetValue {x y : ∀ i, (F i).jets}
    (hx : Tendsto (fun i => ((X i).pieces W (hF' i) (hF'' i)).cut (x i)) l (𝓝 p))
    (hy : Tendsto (fun i => ((X i).pieces W (hF' i) (hF'' i)).cut (y i)) l (𝓝 q)) :
    Tendsto (fun i => ⟪(F i).jetValue (x i), (F i).jetValue (y i)⟫) l
      (𝓝 (⟪F'.jetValue p.1, F'.jetValue q.1⟫ + ⟪F''.jetValue p.2, F''.jetValue q.2⟫)) := by
  have h1 {x : ∀ i, (F i).jets} {p : F'.jets × F''.jets}
      (hx : Tendsto (fun i => ((X i).pieces W (hF' i) (hF'' i)).cut (x i)) l (𝓝 p)) :
      Tendsto (fun i => (X i).isSharedCutoff.cutLp V ((F i).jetValue (x i))) l
          (𝓝 (F'.jetValue p.1)) ∧
        Tendsto (fun i => (X i).swap.isSharedCutoff.cutLp V ((F i).jetValue (x i))) l
          (𝓝 (F''.jetValue p.2)) := by
    refine ⟨((F'.jetValue.continuous.tendsto _).comp hx.fst_nhds).congr fun i => ?_,
      ((F''.jetValue.continuous.tendsto _).comp hx.snd_nhds).congr fun i => ?_⟩
    · exact (X i).isSharedCutoff.jetValue_cutJets (hF' i) (x i)
    · exact (X i).swap.isSharedCutoff.jetValue_cutJets (hF'' i) (x i)
  exact (((h1 hx).1.inner (h1 hy).1).add ((h1 hx).2.inner (h1 hy).2)).congr fun i =>
    ((X i).inner_eq_add _ _).symm

section Cut

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} (hr : Tendsto r l atTop)
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left}
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).right}
include hr

omit [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] in
omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
/-- The limits of the left parts. -/
private theorem tendsto_cutJets {y : ∀ i, (F i).jets} {J : F'.jets}
    (h : Tendsto (fun i => (X i).leftJets (hF' i) (y i)) l (𝓝 J)) :
    Tendsto (fun i => (X i).isSharedCutoff.cutJets (hF' i) (y i)) l (𝓝 J) := by
  have h1 : Tendsto (fun i => (X i).isSharedCutoff_self.cutJets F'.isIdentification_refl
      ((X i).leftJets (hF' i) (y i) - J)) l (𝓝 0) := by
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul 2
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hr.eventually_ge_atTop neckSlope] with i hi
    have h3 : neckSlope / r i ≤ 1 := (div_le_one (X i).pos).2 hi
    exact ((X i).isSharedCutoff_self.norm_cutJets_le F'.isIdentification_refl _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have h2 := h1.add (tendsto_cutJets_self X hr J)
  rw [zero_add] at h2
  refine h2.congr fun i => ?_
  rw [← map_add, sub_add_cancel, cutJets_leftJets]

/-- **The parts** of sections over long necks with limits on the halves. -/
theorem tendsto_cut {y : ∀ i, (F i).jets} {p : F'.jets × F''.jets}
    (h' : Tendsto (fun i => (X i).leftJets (hF' i) (y i)) l (𝓝 p.1))
    (h'' : Tendsto (fun i => (X i).swap.leftJets (hF'' i) (y i)) l (𝓝 p.2)) :
    Tendsto (fun i => ((X i).pieces W (hF' i) (hF'' i)).cut (y i)) l (𝓝 p) :=
  (tendsto_cutJets hr h').prodMk_nhds (tendsto_cutJets (X := fun i => (X i).swap) hr h'')

/-- The parts of sections which tend to glued sections. -/
theorem tendsto_cut_of_norm_sub {Λ' Λ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {y : ∀ i, (Λ' × Λ'') × (F i).jets}
    {p : (Λ' × F'.jets) × (Λ'' × F''.jets)} (h : Tendsto (fun i => ‖y i -
      (X i).glueVariation Λ' Λ'' (hF' i) (hF'' i) p‖) l (𝓝 0)) :
    Tendsto (fun i => ((X i).pieces W (hF' i) (hF'' i)).cut (y i).2) l (𝓝 (p.1.2, p.2.2)) :=
  tendsto_cut hr (tendsto_toHalf_of_norm_sub (φ := id) hr norm_fst_le h
      (tendsto_toHalf_glueVariation X hF' hF'' hr p)).snd_nhds
    (tendsto_toHalf_of_norm_sub (X := fun i => (X i).swap) (φ := id) hr norm_snd_le h
      (tendsto_toHalf_swap_glueVariation X hF' hF'' hr p)).snd_nhds

/-- The same without parameters. -/
theorem tendsto_cut_of_norm_sub_glueLeft {y : ∀ i, (F i).jets} {a : F'.jets} {b : F''.jets}
    (h : Tendsto (fun i => ‖y i - ((X i).glueLeft (hF' i) a + (X i).swap.glueLeft (hF'' i) b)‖) l
      (𝓝 0)) : Tendsto (fun i => ((X i).pieces W (hF' i) (hF'' i)).cut (y i)) l (𝓝 (a, b)) := by
  refine tendsto_cut_of_norm_sub (Λ' := Unit) (Λ'' := Unit) hr (y := fun i => (((), ()), y i))
    (p := (((), a), ((), b))) (h.congr fun i => Eq.symm ?_)
  exact (Prod.norm_def _).trans (max_eq_right ((norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le
    (norm_nonneg _)))

/-- **The parts of sections which are close to glued ones.** -/
theorem tendsto_cut_of_norm_sub_glue {y : ∀ i, (F i).jets} {p : F'.jets × F''.jets}
    (h : Tendsto (fun i => ‖y i - ((X i).pieces W (hF' i) (hF'' i)).glue p‖) l (𝓝 0)) :
    Tendsto (fun i => ((X i).pieces W (hF' i) (hF'' i)).cut (y i)) l (𝓝 p) := by
  have h1 := ((tendsto_cutJets_self X hr p.1).prodMk_nhds
    (tendsto_cutJets_self (fun i => (X i).swap) hr p.2))
  have h2 := h.add ((tendsto_iff_norm_sub_tendsto_zero.1 h1).const_mul 4)
  rw [mul_zero, add_zero] at h2
  refine tendsto_cut_of_norm_sub (Λ' := Unit) (Λ'' := Unit) hr (y := fun i => (((), ()), y i))
    (p := (((), p.1), ((), p.2))) (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h2)
  filter_upwards [hr.eventually_ge_atTop neckSlope] with i hi
  have h3 := ((X i).isBoundedBy_pieces (W := W) (hF' := hF' i) (hF'' := hF'' i) hi).norm_glue
    (((X i).isSharedCutoff_self.cutJets F'.isIdentification_refl p.1,
      (X i).swap.isSharedCutoff_self.cutJets F''.isIdentification_refl p.2) - p)
  rw [map_sub, norm_sub_rev] at h3
  refine le_trans (le_of_eq ?_) ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add_right h3 _))
  exact (Prod.norm_def _).trans (max_eq_right ((norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le
    (norm_nonneg _)))

end Cut

end LongNeck

end FurtherProofs.InstantonKnot
