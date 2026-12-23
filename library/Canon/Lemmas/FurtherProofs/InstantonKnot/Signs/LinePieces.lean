/-
Paths over a cylinder which is cut in a neck have their pieces at given times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineSplit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSpaces

/-!
# Pieces of paths

Sections over a cylinder are paths of sections over the slice.  If the cylinder is cut in a neck,
the pieces lie at two times which move apart.  Paths with the weight `exp (δ t)` are moved to these
times, and this multiplies them with a positive factor.

## Main definition

* `FurtherProofs.InstantonKnot.LiesAt F l P c`: the first pieces lie at the times `c i`.

## Main results

* `FurtherProofs.InstantonKnot.liesAt_laterPieces`,
  `FurtherProofs.InstantonKnot.liesAt_laterPieces_swap`: the two pieces of a cylinder.
* `FurtherProofs.InstantonKnot.IsSquareSpace.isPlaced`: paths with a straight weight.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {ι : Type*} {l : Filter ι} {E₂ F₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- **The path of a section which is cut off** by a function of the time. -/
theorem MetricBundle.slicePath_cutJets {j : OpenPartialHomeomorph (ℝ × N) (ℝ × N)} {δ c : ℝ}
    {χ χ' : ℝ × N → ℝ} {θ : ℝ → ℝ} (h : T.cylinder.IsSharedCutoff T.cylinder j δ χ χ')
    (hj : F.cylinder.IsIdentification F.cylinder j) (hjc : ∀ p ∈ j.source, j p = (p.1 + c, p.2))
    (hθ : Continuous θ) (hθ1 : ∀ t, |θ t| ≤ 1) (hχ : ∀ p, χ p = θ p.1) (J : F.cylinder.jets)
    (t : ℝ) : F.slicePath (h.cutJets hj J) t = θ t • F.slicePath J (t + c) := by
  have h1 : F.slicePath (h.cutJets hj J) =ᵐ[volume] fun t => θ t • F.slicePath J (t + c) := by
    filter_upwards [coeFn_sliceEquiv_jetValue (h.cutJets hj J),
      coeFn_sliceEquiv_cutLp h hj hjc hθ hθ1 hχ (F.cylinder.jetValue J),
      (measurePreserving_add_right volume c).quasiMeasurePreserving.ae
        (coeFn_sliceEquiv_jetValue J)] with t h2 h3 h4
    rw [← h2, h.jetValue_cutJets, h3, h4]
  exact congrFun ((Continuous.ae_eq_iff_eq volume (F.slicePath _).continuous
    (hθ.smul ((F.slicePath J).continuous.comp (continuous_add_const c)))).1 h1) t

variable (F) in
/-- The first pieces of the sections over a cylinder lie at the times `c i`. -/
structure LiesAt (l : Filter ι) (P : ι → Pieces F.cylinder.jets (Lp V 2 T.cylinder.volume)
    (F.cylinder.jets × E₂) (Lp V 2 T.cylinder.volume × F₂)) (c : ι → ℝ) : Prop where
  exists_cutoff : ∃ θ : ι → ℝ → ℝ, (∀ i, Continuous (θ i)) ∧ (∀ i t, |θ i t| ≤ 1) ∧
    (∀ t, ∀ᶠ i in l, θ i t = 1) ∧ ∀ i f, F.sliceEquiv ((P i).glueF (f, 0)) =ᵐ[volume]
      fun t => θ i (t - c i) • F.sliceEquiv f (t - c i)
  eventually_eq (z : F.cylinder.jets × E₂) (R : ℝ) : ∀ᶠ i in l, ∀ t ∈ Icc (-R) R,
    F.slicePath ((P i).glue z) (t + c i) = F.slicePath z.1 t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
private theorem symm_apply {j : OpenPartialHomeomorph (ℝ × N) (ℝ × N)} {c : ℝ}
    (hj : ∀ p ∈ j.source, j p = (p.1 + c, p.2)) (p : ℝ × N) (hp : p ∈ j.symm.source) :
    j.symm p = (p.1 + -c, p.2) := by
  have h1 := hj _ (j.map_target hp)
  rw [j.right_inv hp] at h1
  exact Prod.ext (eq_add_neg_of_add_eq (congrArg Prod.fst h1).symm) (congrArg Prod.snd h1).symm

/-- Pieces which are glued with functions of the time. -/
private theorem liesAt {P : ι → Pieces F.cylinder.jets (Lp V 2 T.cylinder.volume)
      (F.cylinder.jets × F.cylinder.jets) (Lp V 2 T.cylinder.volume × Lp V 2 T.cylinder.volume)}
    {j j' : ι → OpenPartialHomeomorph (ℝ × N) (ℝ × N)} {δ δ' c c' : ι → ℝ}
    {χ χ' : ι → ℝ × N → ℝ} {θ θ' : ι → ℝ → ℝ}
    (h : ∀ i, T.cylinder.IsSharedCutoff T.cylinder (j i) (δ i) (χ i) fun p => θ i p.1)
    (h' : ∀ i, T.cylinder.IsSharedCutoff T.cylinder (j' i) (δ' i) (χ' i) fun p => θ' i p.1)
    (hj : ∀ i, F.cylinder.IsIdentification F.cylinder (j i))
    (hj' : ∀ i, F.cylinder.IsIdentification F.cylinder (j' i))
    (hc : ∀ i, ∀ p ∈ (j i).source, j i p = (p.1 + c i, p.2))
    (hc' : ∀ i, ∀ p ∈ (j' i).source, j' i p = (p.1 + c' i, p.2))
    (hθ : ∀ i, Continuous (θ i)) (hθ' : ∀ i, Continuous (θ' i)) (hθ1 : ∀ i t, |θ i t| ≤ 1)
    (hθ1' : ∀ i t, |θ' i t| ≤ 1)
    (h1 : ∀ R, ∀ᶠ i in l, ∀ t ∈ Icc (-R) R, θ i (t + c i) = 1 ∧ θ' i (t + c i) = 0)
    (hP : ∀ i z, (P i).glue z =
      (h i).symm.cutJets (hj i).symm z.1 + (h' i).symm.cutJets (hj' i).symm z.2)
    (hPF : ∀ i f, (P i).glueF (f, 0) = (h i).symm.cutLp V f) : LiesAt F l P c where
  exists_cutoff := by
    refine ⟨fun i t => θ i (t + c i), fun i => (hθ i).comp (continuous_add_const (c i)),
      fun i t => hθ1 i _, fun t => (h1 |t|).mono fun i hi => (hi t ⟨neg_abs_le t, le_abs_self t⟩).1,
      fun i f => ?_⟩
    simp only [hPF, sub_eq_add_neg, neg_add_cancel_right]
    exact MetricBundle.coeFn_sliceEquiv_cutLp (h i).symm (hj i).symm (symm_apply (hc i)) (hθ i)
      (hθ1 i) (fun _ => rfl) f
  eventually_eq z R := (h1 R).mono fun i hi t ht => by
    have h2 := MetricBundle.slicePath_cutJets (h i).symm (hj i).symm (symm_apply (hc i)) (hθ i)
      (hθ1 i) (fun _ => rfl) z.1 (t + c i)
    have h3 := MetricBundle.slicePath_cutJets (h' i).symm (hj' i).symm (symm_apply (hc' i)) (hθ' i)
      (hθ1' i) (fun _ => rfl) z.2 (t + c i)
    simp only [(hi t ht).1, one_smul, add_neg_cancel_right] at h2
    simp only [(hi t ht).2, zero_smul] at h3
    rw [hP, map_add F.slicePath]
    exact (congrArg₂ (· + ·) h2 h3).trans (add_zero _)

section Later

open MetricFrame.End (laterPieces)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {T' : MetricFrame J M (n + 1)} {Ψ : T'.End I} (F : MetricBundle Ψ.frame V)
  (a : ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- The places of the neck move away. -/
private theorem eventually_neckLeft_eq (R : ℝ) {σ : ℝ} (hσ : σ * σ = 1) :
    ∀ᶠ i : Ioi (0 : ℝ) in atTop, ∀ t ∈ Icc (-R) R,
      neckLeft ((σ * t + 2 * a - i) / i) = 1 ∧ neckLeft (-(σ * t + 2 * a - i) / i) = 0 := by
  filter_upwards [(map_val_Ioi_atTop (0 : ℝ)).le (eventually_ge_atTop (2 * (R + 2 * |a|)))] with i
    hi t ht
  have h1 : |σ * t| = |t| := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have h2 := abs_add_le (σ * t) (2 * a)
  rw [h1, abs_mul, abs_two] at h2
  have h3 : (σ * t + 2 * a - i) / i ≤ -1 / 2 := by
    rw [div_le_iff₀ i.2]
    linarith [abs_le.2 ht, show 2 * (R + 2 * |a|) ≤ i from hi, le_abs_self (σ * t + 2 * a)]
  exact ⟨neckLeft_eq_one h3, neckLeft_eq_zero (by
    rw [neg_div]
    linarith)⟩

/-- **The first piece** of a cylinder which is cut in a neck stays where it is. -/
theorem liesAt_laterPieces :
    LiesAt F atTop (laterPieces V F.isIdentification_translate a) fun _ => 0 := by
  refine liesAt (θ := fun i t => neckLeft ((Ψ.sign * t + 2 * a - i) / i))
    (θ' := fun i t => neckLeft (-(Ψ.sign * t + 2 * a - i) / i))
    (fun i : Ioi (0 : ℝ) => (Ψ.laterNeck a i.2).isSharedCutoff)
    (fun i => (Ψ.laterNeck a i.2).swap.isSharedCutoff)
    (fun i => F.cylinder.isIdentification_ofSet _)
    (fun i => (F.isIdentification_translate _).restrOpen (isOpen_lt (by fun_prop) continuous_const))
    (fun i p _ => ?_) (fun i p _ => rfl) (fun i => ?_) (fun i => ?_)
    (fun _ _ => Real.abs_cos_le_one _) (fun _ _ => Real.abs_cos_le_one _) (fun R => ?_)
    (fun _ _ => rfl) fun i f => ?_
  · rw [add_zero]
    rfl
  · exact contDiff_neckLeft.continuous.comp (by fun_prop)
  · exact contDiff_neckLeft.continuous.comp (by fun_prop)
  · simp only [add_zero]
    exact eventually_neckLeft_eq a R Ψ.sign_mul_self
  · exact (congrArg ((Ψ.laterNeck a i.2).isSharedCutoff.symm.cutLp V f + ·)
      (map_zero ((Ψ.laterNeck a i.2).swap.isSharedCutoff.symm.cutLp V))).trans (add_zero _)

/-- **The second piece** of a cylinder which is cut in a neck moves away. -/
theorem liesAt_laterPieces_swap :
    LiesAt F atTop (fun i => (laterPieces V F.isIdentification_translate a i).swap)
      fun i => Ψ.sign * (2 * i - 2 * a) := by
  refine liesAt (c' := fun _ => 0) (θ := fun i t => neckLeft (-(Ψ.sign * t + 2 * a - i) / i))
    (θ' := fun i t => neckLeft ((Ψ.sign * t + 2 * a - i) / i))
    (fun i : Ioi (0 : ℝ) => (Ψ.laterNeck a i.2).swap.isSharedCutoff)
    (fun i => (Ψ.laterNeck a i.2).isSharedCutoff)
    (fun i => (F.isIdentification_translate _).restrOpen (isOpen_lt (by fun_prop) continuous_const))
    (fun i => F.cylinder.isIdentification_ofSet _)
    (fun i p _ => rfl) (fun i p _ => ?_) (fun i => ?_) (fun i => ?_)
    (fun _ _ => Real.abs_cos_le_one _) (fun _ _ => Real.abs_cos_le_one _) (fun R => ?_)
    (fun i z => ?_) fun i f => ?_
  · rw [add_zero]
    rfl
  · exact contDiff_neckLeft.continuous.comp (by fun_prop)
  · exact contDiff_neckLeft.continuous.comp (by fun_prop)
  · filter_upwards [eventually_neckLeft_eq 0 R (σ := -Ψ.sign) (by simp [Ψ.sign_mul_self])] with i hi
      t ht
    have h1 : Ψ.sign * (t + Ψ.sign * (2 * i - 2 * a)) + 2 * a - i = -(-Ψ.sign * t + 2 * 0 - i) := by
      linear_combination (2 * i - 2 * a) * Ψ.sign_mul_self
    rw [h1, neg_neg]
    exact hi t ht
  · exact add_comm ((Ψ.laterNeck a i.2).isSharedCutoff.symm.cutJets
      (F.cylinder.isIdentification_ofSet _).symm z.2) _
  · exact (congrArg (· + (Ψ.laterNeck a i.2).swap.isSharedCutoff.symm.cutLp V f)
      (map_zero ((Ψ.laterNeck a i.2).isSharedCutoff.symm.cutLp V))).trans (zero_add _)

end Later

section Placed

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U₁ : Submodule ℝ X}
  {Φ : U₁ →ₗ[ℝ] ℝ → SmoothSection F} {δ : ℝ} {τ : ℝ → X → X} {ν : Seminorm ℝ (SmoothSection F)}
  {P : ι → Pieces F.cylinder.jets (Lp V 2 T.cylinder.volume) (F.cylinder.jets × E₂)
    (Lp V 2 T.cylinder.volume × F₂)} {c : ι → ℝ}

/-- The path of a section which is a good path. -/
theorem IsSquareSpace.slicePath_eq {φ : ℝ → ℝ} (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ)
    {J : F.cylinder.jets} {u : U₁} (hJ : F.cylinder.jetValue J = (h.weakSpaces hφ).value u)
    (t : ℝ) : F.slicePath J t = Real.exp (φ t) • (Φ u t : Completion (SmoothSection F)) := by
  have h1 := (MetricBundle.coeFn_sliceEquiv_jetValue J).symm
  rw [hJ] at h1
  exact congrFun ((Continuous.ae_eq_iff_eq volume (F.slicePath J).continuous
    (hφ.continuous.rexp.smul (h.continuous u))).1 (h1.trans (h.coeFn_sliceEquiv_value hφ u))) t

/-- A path near a piece, at the place of the piece. -/
private theorem norm_smul_sub_le (h : IsSquareSpace Φ fun t => δ * t)
    (hφ : ContDiff ℝ ∞ fun t => δ * t) {J J' K : F.cylinder.jets} {u w : U₁} {t c : ℝ}
    (hJ : F.cylinder.jetValue J = (h.weakSpaces hφ).value u)
    (hK : F.cylinder.jetValue K = (h.weakSpaces hφ).value w)
    (h1 : F.slicePath J' (t + c) = F.slicePath K t) :
    ‖Real.exp (δ * c) • Φ u (t + c) - Φ w t‖ ≤ Real.exp (-(δ * t)) * (2 * ‖J - J'‖) := by
  have h2 := h.slicePath_eq hφ hJ (t + c)
  have h3 := h1.trans (h.slicePath_eq hφ hK t)
  have h4 : Real.exp (δ * t) • ((Real.exp (δ * c) • Φ u (t + c) - Φ w t : SmoothSection F) :
      Completion (SmoothSection F)) = F.slicePath (J - J') (t + c) := by
    rw [map_sub F.slicePath]
    refine Eq.trans ?_ (congrArg₂ (· - ·) h2 h3).symm
    rw [Completion.coe_sub, Completion.coe_smul, smul_sub, smul_smul, ← Real.exp_add, mul_add]
  have h5 := MetricBundle.norm_slicePath_apply_le (J - J') (t + c)
  rw [← h4, norm_smul, Completion.norm_coe, Real.norm_eq_abs, Real.abs_exp] at h5
  rwa [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]

private theorem isLocallySmall_sub (h : IsSquareSpace Φ fun t => δ * t)
    (hφ : ContDiff ℝ ∞ fun t => δ * t) {J J' : ι → F.cylinder.jets} {K : F.cylinder.jets}
    {u : ι → U₁} {w : U₁}
    (hJ : ∀ᶠ i in l, F.cylinder.jetValue (J i) = (h.weakSpaces hφ).value (u i))
    (hK : F.cylinder.jetValue K = (h.weakSpaces hφ).value w)
    (h1 : ∀ R, ∀ᶠ i in l, ∀ t ∈ Icc (-R) R, F.slicePath (J' i) (t + c i) = F.slicePath K t)
    (hJJ' : Tendsto (fun i => J i - J' i) l (𝓝 0)) :
    IsLocallySmall (normSeminorm ℝ (SmoothSection F)) l fun i t =>
      Real.exp (δ * c i) • Φ (u i) (t + c i) - Φ w t := fun R => by
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_prod_principal_iff.2 ?_
  filter_upwards [hJ, h1 R, (tendsto_zero_iff_norm_tendsto_zero.1 hJJ').eventually_lt_const
    (u := ε / (2 * Real.exp (|δ| * R))) (by positivity)] with i h2 h3 h4 t ht
  have h5 : -(δ * t) ≤ |δ| * R := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ht) (abs_nonneg δ)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
  refine (norm_smul_sub_le h hφ h2 hK (h3 t ht)).trans_lt ((mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 h5) (by positivity)).trans_lt ?_)
  rw [lt_div_iff₀ (by positivity)] at h4
  linarith

/-- Cut-offs which tend to one do not change a function in the end. -/
private theorem tendsto_norm_of_ae_eq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [l.IsCountablyGenerated] {g : ℝ → G} (hg : MemLp g 2 volume) {θ : ι → ℝ → ℝ}
    (hθ : ∀ i, Continuous (θ i)) (hθ1 : ∀ i t, |θ i t| ≤ 1) (h1 : ∀ t, ∀ᶠ i in l, θ i t = 1)
    {f : ι → Lp G 2 (volume : Measure ℝ)}
    (hf : ∀ i, f i =ᵐ[volume] fun t => (1 - θ i (t - c i)) • g (t - c i)) :
    Tendsto (fun i => ‖f i‖) l (𝓝 0) := by
  have h2 (i : ι) : ‖f i‖ ^ 2 = ∫ t, ‖(1 - θ i t) • g t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      ← integral_sub_right_eq_self (fun t => ‖(1 - θ i t) • g t‖ ^ 2) (c i)]
    refine integral_congr_ae ?_
    filter_upwards [hf i] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
  have h3 : Tendsto (fun i => ‖f i‖ ^ 2) l (𝓝 0) := by
    simp only [h2]
    have h4 := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := l)
      (F := fun i t => ‖(1 - θ i t) • g t‖ ^ 2) (f := fun _ => 0) (fun t => 4 * ‖g t‖ ^ 2)
      (.of_forall fun i => (((continuous_const.sub (hθ i)).aestronglyMeasurable.smul
        hg.aestronglyMeasurable).norm.pow 2)) (.of_forall fun i => .of_forall fun t => ?_)
      (hg.integrable_norm_pow two_ne_zero |>.const_mul 4) (.of_forall fun t => ?_)
    · simpa using h4
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [abs_le.1 (hθ1 i t)]
    · refine tendsto_const_nhds.congr' ((h1 t).mono fun i hi => ?_)
      simp [hi]
  simpa using h3.sqrt

/-- A moved path minus a piece of the path. -/
private theorem sub_ae_eq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {p : ℝ → G}
    {θ : ℝ → ℝ} {c : ℝ} {f g k : Lp G 2 (volume : Measure ℝ)}
    (hf : f =ᵐ[volume] fun t => Real.exp (δ * t) • p (t - c))
    (hg : g =ᵐ[volume] fun t => θ (t - c) • k (t - c))
    (hk : k =ᵐ[volume] fun t => Real.exp (δ * t) • p t) :
    ((Real.exp (δ * c))⁻¹ • f - g : Lp G 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun t => (1 - θ (t - c)) • Real.exp (δ * (t - c)) • p (t - c) := by
  filter_upwards [Lp.coeFn_sub ((Real.exp (δ * c))⁻¹ • f) g, Lp.coeFn_smul (Real.exp (δ * c))⁻¹ f,
    hf, hg, (measurePreserving_sub_right volume c).quasiMeasurePreserving.ae hk]
    with t h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, h5, smul_smul, ← Real.exp_neg, ← Real.exp_add,
    sub_smul, one_smul, mul_sub, neg_add_eq_sub]

private theorem tendsto_sub_glueF [l.IsCountablyGenerated] (h : IsSquareSpace Φ fun t => δ * t)
    (hφ : ContDiff ℝ ∞ fun t => δ * t) (hP : LiesAt F l P c) {w : U₁} {v : ι → U₁}
    (hv : ∀ i t, Φ (v i) t = Φ w (t - c i)) :
    Tendsto (fun i => (Real.exp (δ * c i))⁻¹ • (h.weakSpaces hφ).value (v i) -
      (P i).glueF ((h.weakSpaces hφ).value w, 0)) l (𝓝 0) := by
  obtain ⟨θ, hθ, hθ1, h1, h2⟩ := hP.exists_cutoff
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  simp only [← F.sliceEquiv.norm_map, map_sub F.sliceEquiv, map_smul F.sliceEquiv]
  refine tendsto_norm_of_ae_eq (c := c) (h.memLp w) hθ hθ1 h1 fun i =>
    sub_ae_eq (p := fun t => (Φ w t : Completion (SmoothSection F))) ?_ (h2 i _)
      (h.coeFn_sliceEquiv_value hφ w)
  simpa only [hv] using h.coeFn_sliceEquiv_value hφ (v i)

/-- **Paths with a straight weight** are moved to the pieces, up to a positive factor. -/
theorem IsSquareSpace.isPlaced [l.IsCountablyGenerated] (h : IsSquareSpace Φ fun t => δ * t)
    (hφ : ContDiff ℝ ∞ fun t => δ * t) (hτ : ArePaths τ Φ ν) (hP : LiesAt F l P c) :
    (h.weakSpaces hφ).IsPlaced (h.weakSpaces hφ) τ Φ l P c fun i => Real.exp (δ * c i) where
  pos i := Real.exp_pos _
  le := le_rfl
  tendsto_glueF {w v} hv := tendsto_sub_glueF h hφ hP fun i t => by
    obtain ⟨y, hy, hy'⟩ := hτ.exists_move (c i) w
    rw [← hy', show y = v i from Subtype.ext (hy.trans (hv i).symm)]
  isLocallySmall {w} _ {z x u} hz hx hxz :=
    isLocallySmall_sub h hφ hx hz (hP.eventually_eq z) hxz

end Placed

end FurtherProofs.InstantonKnot
