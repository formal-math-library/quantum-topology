/-
Tangent vectors of conical bifolds which are carried along diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Equations
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FreePoints

/-!
# Vectors over conical bifolds

A diffeomorphism of a manifold which keeps the points of a smooth surface need not be smooth over a
bifold in normal coordinates along the surface.  But it carries vectors over the bifold which tend
to vectors along the surface to vectors which tend to the same ones.

In the coordinates `(w ^ 2, a)` of the manifold and `(w, a)` of the bifold the diffeomorphism keeps
the points `(0, a)`.  So it changes the distance from the surface by a bounded factor, and the
derivatives of this distance along the surface are small near the surface.

## Main result

* `FurtherProofs.ConicalBifolds.tendsto_carried`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

namespace FurtherProofs.ConicalBifolds

section Root

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {F : ℝ × ℂ × T → ℂ × T} {s₀ : ℝ}
  {a₀ : T} (hF : ContDiffAt ℝ 2 F (s₀, 0, a₀))
  (hF0 : ∀ᶠ q : ℝ × T in 𝓝 (s₀, a₀), F (q.1, 0, q.2) = (0, q.2))
include hF hF0

/-- Along the plane the derivative is the identity. -/
private theorem eventually_fderiv_eq : ∀ᶠ q : ℝ × T in 𝓝 (s₀, a₀), ∀ c : T,
    fderiv ℝ F (q.1, 0, q.2) (0, 0, c) = (0, c) := by
  have h1 : Tendsto (fun q : ℝ × T => (q.1, (0 : ℂ), q.2)) (𝓝 (s₀, a₀)) (𝓝 (s₀, 0, a₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [hF0.eventually_nhds, h1.eventually (hF.eventually (by simp))] with q h2 h3 c
  let L : T →L[ℝ] ℂ × T := .inr ℝ ℂ T
  have h4 : HasFDerivAt (fun a => (q.1, L a)) ((0 : T →L[ℝ] ℝ).prod L) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk L.hasFDerivAt
  have h5 := ((h3.differentiableAt (by simp)).hasFDerivAt (x := (q.1, L q.2))).comp q.2 h4
  have h6 := h5.unique (L.hasFDerivAt.congr_of_eventuallyEq
    ((Continuous.prodMk_right q.1).tendsto q.2 |>.eventually h2))
  exact DFunLike.congr_fun h6 c

variable (hFi : ∀ v, fderiv ℝ F (s₀, 0, a₀) (0, v) = 0 → v = 0)

/-- The derivatives along the plane are small near the plane. -/
private theorem exists_norm_fst_fderiv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ × ℂ × T in 𝓝 (s₀, 0, a₀),
    ∀ c : T, ‖(fderiv ℝ F q (0, 0, c)).1‖ ≤ C * ‖q.2.1‖ * ‖c‖ := by
  let P : ((ℝ × ℂ × T) →L[ℝ] ℂ × T) →L[ℝ] T →L[ℝ] ℂ :=
    (ContinuousLinearMap.compL ℝ T (ℂ × T) ℂ (.fst ℝ ℂ T)).comp
      ((ContinuousLinearMap.compL ℝ T (ℝ × ℂ × T) (ℂ × T)).flip
        ((ContinuousLinearMap.inr ℝ ℝ (ℂ × T)).comp (.inr ℝ ℂ T)))
  have h1 : ContDiffAt ℝ 1 (fun q => P (fderiv ℝ F q)) (s₀, 0, a₀) :=
    P.contDiff.contDiffAt.comp _ (hF.fderiv_right (by norm_num))
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have h2 : Tendsto (fun q : ℝ × ℂ × T => (q.1, (0 : ℂ), q.2.2)) (𝓝 (s₀, 0, a₀))
    (𝓝 (s₀, 0, a₀)) := Continuous.tendsto' (by fun_prop) _ _ rfl
  have h3 : Tendsto (fun q : ℝ × ℂ × T => (q.1, q.2.2)) (𝓝 (s₀, 0, a₀)) (𝓝 (s₀, a₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  refine ⟨K, K.2, ?_⟩
  filter_upwards [ht, h2.eventually ht, h3.eventually (eventually_fderiv_eq hF hF0)]
    with q h4 h5 h6 c
  have h7 := hK.norm_sub_le h4 h5
  have h8 : P (fderiv ℝ F (q.1, 0, q.2.2)) = 0 :=
    ContinuousLinearMap.ext fun c => congrArg Prod.fst (h6 c)
  have h9 : q - (q.1, (0 : ℂ), q.2.2) = (0, q.2.1, 0) := by ext <;> simp
  rw [h8, sub_zero, h9] at h7
  refine ((P (fderiv ℝ F q)).le_opNorm c).trans (mul_le_mul_of_nonneg_right (h7.trans_eq ?_)
    (norm_nonneg c))
  simp

include hFi in
/-- The distance from the plane grows at most by a factor. -/
private theorem exists_le_norm_fst : ∃ c > 0, ∀ᶠ q : ℝ × ℂ × T in 𝓝 (s₀, 0, a₀),
    c * ‖q.2.1‖ ≤ ‖(F q).1‖ := by
  let A : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ T).comp ((fderiv ℝ F (s₀, 0, a₀)).comp
    ((ContinuousLinearMap.inr ℝ ℝ (ℂ × T)).comp (.inl ℝ ℂ T)))
  have h1 : LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.2 fun z hz => by
    have h2 := (eventually_fderiv_eq hF hF0).self_of_nhds (fderiv ℝ F (s₀, 0, a₀) (0, z, 0)).2
    have h3 : (z, -(fderiv ℝ F (s₀, 0, a₀) (0, z, 0)).2) = 0 := hFi _ (by
      rw [show ((0 : ℝ), z, -(fderiv ℝ F (s₀, 0, a₀) (0, z, 0)).2) = (0, z, 0) -
        (0, 0, (fderiv ℝ F (s₀, 0, a₀) (0, z, 0)).2) by ext <;> simp, map_sub, h2, sub_eq_zero]
      exact Prod.ext hz rfl)
    exact congrArg Prod.fst h3
  obtain ⟨K, hK, hA⟩ := LinearMap.exists_antilipschitzWith _ h1
  have hK' : (0 : ℝ) < K := hK
  have h2 := (hF.hasStrictFDerivAt (by simp)).isLittleO.bound (c := (2 * K : ℝ)⁻¹) (by positivity)
  have h3 : Tendsto (fun q : ℝ × ℂ × T => (q, (q.1, (0 : ℂ), q.2.2))) (𝓝 (s₀, 0, a₀))
    (𝓝 ((s₀, 0, a₀), (s₀, 0, a₀))) := Continuous.tendsto' (by fun_prop) _ _ rfl
  have h4 : Tendsto (fun q : ℝ × ℂ × T => (q.1, q.2.2)) (𝓝 (s₀, 0, a₀)) (𝓝 (s₀, a₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  refine ⟨(2 * K : ℝ)⁻¹, by positivity, ?_⟩
  filter_upwards [h3.eventually h2, h4.eventually hF0] with q h5 h6
  have h7 : q - (q.1, (0 : ℂ), q.2.2) = (0, q.2.1, 0) := by ext <;> simp
  rw [h7, h6] at h5
  have h8 : ‖(F q).1 - A q.2.1‖ ≤ (2 * K : ℝ)⁻¹ * ‖q.2.1‖ := by
    refine ((norm_fst_le _).trans h5).trans_eq' ?_ |>.trans_eq ?_
    · exact congrArg norm (by simp [A])
    · simp
  have h9 : ‖q.2.1‖ ≤ K * ‖A q.2.1‖ := by simpa using hA.le_mul_norm_sub (x := q.2.1) (y := 0)
  have h10 := norm_sub_norm_le (A q.2.1) (A q.2.1 - (F q).1)
  rw [sub_sub_cancel, norm_sub_rev] at h10
  have h11 : (K : ℝ)⁻¹ * ‖q.2.1‖ ≤ ‖A q.2.1‖ := (inv_mul_le_iff₀ hK').2 h9
  have h12 : (2 * K : ℝ)⁻¹ * ‖q.2.1‖ + (2 * K : ℝ)⁻¹ * ‖q.2.1‖ = (K : ℝ)⁻¹ * ‖q.2.1‖ := by
    field_simp
    ring
  linarith

include hFi in
/-- **Vectors which are read at square roots** of the first coordinate. -/
private theorem tendsto_root {κ : Type*} {l : Filter κ} {s : κ → ℝ} {w w' b b' : κ → ℂ}
    {a c c' : κ → T} {c₀ : T} (hs : Tendsto s l (𝓝 s₀)) (hw : Tendsto w l (𝓝 0))
    (ha : Tendsto a l (𝓝 a₀)) (hw0 : ∀ᶠ k in l, w k ≠ 0)
    (hw' : ∀ᶠ k in l, w' k ^ 2 = (F (s k, w k ^ 2, a k)).1) (hb : Tendsto b l (𝓝 0))
    (hc : Tendsto c l (𝓝 c₀)) (h : ∀ᶠ k in l, (2 * w' k * b' k, c' k) =
      fderiv ℝ F (s k, w k ^ 2, a k) (0, 2 * w k * b k, c k)) :
    Tendsto b' l (𝓝 0) ∧ Tendsto c' l (𝓝 c₀) := by
  have hq : Tendsto (fun k => (s k, w k ^ 2, a k)) l (𝓝 (s₀, 0, a₀)) := by
    have h1 := hw.pow 2
    rw [zero_pow two_ne_zero] at h1
    exact hs.prodMk_nhds (h1.prodMk_nhds ha)
  have hD : Tendsto (fun k => fderiv ℝ F (s k, w k ^ 2, a k)) l (𝓝 (fderiv ℝ F (s₀, 0, a₀))) :=
    (hF.continuousAt_fderiv (by simp)).tendsto.comp hq
  obtain ⟨C, -, h1⟩ := exists_norm_fst_fderiv_le hF hF0
  obtain ⟨d, hd, h2⟩ := exists_le_norm_fst hF hF0 hFi
  have hn (x : ℂ) : ‖((0 : ℝ), x, (0 : T))‖ = ‖x‖ := by simp
  constructor
  · have h3 : Tendsto (fun k => (‖fderiv ℝ F (s k, w k ^ 2, a k)‖ * (2 * ‖b k‖) +
        C * ‖w k‖ * ‖c k‖) / (2 * √d)) l (𝓝 0) := by
      have h4 := ((hD.norm.mul (hb.norm.const_mul 2)).add
        ((hw.norm.const_mul C).mul hc.norm)).div_const (2 * √d)
      simpa using h4
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hq.eventually h1, hq.eventually h2, h, hw', hw0] with k h4 h5 h6 h7 h8
    have h9 : √d * ‖w k‖ ≤ ‖w' k‖ := by
      rw [← h7, norm_pow, norm_pow] at h5
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rwa [mul_pow, Real.sq_sqrt hd.le]
    have h10 : ‖2 * w' k * b' k‖ ≤ ‖fderiv ℝ F (s k, w k ^ 2, a k)‖ * ‖2 * w k * b k‖ +
        C * ‖w k ^ 2‖ * ‖c k‖ := by
      have h11 : 2 * w' k * b' k = _ := congrArg Prod.fst h6
      rw [show ((0 : ℝ), 2 * w k * b k, c k) = (0, 2 * w k * b k, 0) + (0, 0, c k) by simp,
        map_add] at h11
      rw [h11]
      exact (norm_add_le _ _).trans (add_le_add ((norm_fst_le _).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans_eq (congrArg _ (hn _)))) (h4 _))
    have h12 : 0 < ‖w k‖ := norm_pos_iff.2 h8
    have h13 : 0 < √d := Real.sqrt_pos.2 hd
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ h12
    simp only [norm_mul, norm_pow, Complex.norm_ofNat] at h10
    nlinarith [mul_le_mul_of_nonneg_right h9 (norm_nonneg (b' k))]
  · have h3 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hD.prodMk_nhds
      ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds
        (((hw.const_mul 2).mul hb).prodMk_nhds hc)))
    simp only [mul_zero, (eventually_fderiv_eq hF hF0).self_of_nhds c₀] at h3
    refine ((continuous_snd.tendsto _).comp h3).congr' ?_
    filter_upwards [h] with k hk
    exact (congrArg Prod.snd hk).symm

end Root

/-- Vectors converge if their images under a local diffeomorphism do. -/
private theorem tendsto_of_fderiv {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {R : V → V'} {x₀ : V}
    (hR : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V') ∞ R x₀) {κ : Type*} {l : Filter κ} {x v : κ → V}
    {v₀ : V} (hx : Tendsto x l (𝓝 x₀))
    (h : Tendsto (fun k => fderiv ℝ R (x k) (v k)) l (𝓝 (fderiv ℝ R x₀ v₀))) :
    Tendsto v l (𝓝 v₀) := by
  have h1 : ContDiffAt ℝ ∞ hR.localInverse (R x₀) :=
    contMDiffAt_iff_contDiffAt.1 hR.localInverse_contMDiffAt
  have h2 : ContDiffAt ℝ ∞ R x₀ := contMDiffAt_iff_contDiffAt.1 hR.contMDiffAt
  have h3 : ∀ᶠ y in 𝓝 x₀, ∀ v, fderiv ℝ hR.localInverse (R y) (fderiv ℝ R y v) = v := by
    filter_upwards [hR.localInverse_eventuallyEq_left.eventuallyEq_nhds,
      (h2.of_le (m := 1) (by simp)).eventually (by simp),
      h2.continuousAt.eventually ((h1.of_le (m := 1) (by simp)).eventually (by simp))]
      with y h4 h5 h6 v
    have h7 := (h6.differentiableAt (by simp)).hasFDerivAt.comp y
      (h5.differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (h7.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h4)) v
  have h4 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
    (((h1.continuousAt_fderiv (by simp)).tendsto.comp (h2.continuousAt.tendsto.comp hx)).prodMk_nhds
      h)
  dsimp only at h4
  rw [h3.self_of_nhds] at h4
  exact h4.congr' ((hx.eventually h3).mono fun k hk => hk _)

open Orbifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {i : A.Index} {x₀ : Coord n}

/-- The derivative of a root vanishes on the vectors along the singular set. -/
private theorem fderiv_root_eq_zero (hx₀ : x₀ ∈ A.domain i) (hS : A.chart i x₀ ∈ S) {f : M → ℂ}
    {r : Coord n → ℂ} (hr : IsRootAt 𝓘(ℝ, Coord n) I (A.chart i) f r x₀)
    (hf0 : f (A.chart i x₀) = 0) {v₀ : Coord n}
    (hv₀ : ∀ g ∈ signGroup (A.axes i), signAct g x₀ = x₀ → signAct g v₀ = v₀) :
    fderiv ℝ r x₀ v₀ = 0 := by
  have h1 : ¬ IsFree (A.axes i) x₀ := (A.chart_mem_iff i x₀ hx₀).1 hS
  unfold IsFree at h1
  push Not at h1
  obtain ⟨g, hg, hgx, hg1⟩ := h1
  obtain ⟨k, hk⟩ : ∃ k, g k = -1 := by
    by_contra h
    push Not at h
    exact hg1 (funext fun k => (Int.units_eq_one_or (g k)).resolve_right (h k))
  set σ := GaugeAnalysis.BifoldCone.signMap g
  have hσ (x) : σ x = signAct g x := congrFun (GaugeAnalysis.BifoldCone.coe_signMap g) x
  have hσx : σ x₀ = x₀ := (hσ x₀).trans hgx
  have hσc : A.chart i ∘ σ =ᶠ[𝓝 x₀] A.chart i := by
    filter_upwards [(A.isOpen_domain i).mem_nhds hx₀] with y hy
    have h2 := A.stable_domain i g hg hy
    exact (congrArg _ (hσ y)).trans ((A.chart_eq_iff i y hy _ h2).2 ⟨g, hg, rfl⟩).symm
  have hr0 : r x₀ = 0 := by
    have := hr.eventually_sq.self_of_nhds
    rwa [hf0, pow_eq_zero_iff two_ne_zero] at this
  have hrd : DifferentiableAt ℝ r x₀ := by
    have := hr.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)
    exact mdifferentiableAt_iff_differentiableAt.1 this
  -- the squares of the derivatives agree
  have h2 (v : Coord n) : fderiv ℝ r x₀ (σ v) ^ 2 = fderiv ℝ r x₀ v ^ 2 := by
    have h3 (v : Coord n) := (hrd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.pow 2
    have h4 (v : Coord n) : Tendsto (fun t : ℝ => x₀ + t • v) (𝓝[≠] 0) (𝓝 x₀) :=
      (Continuous.tendsto' (by fun_prop) 0 x₀ (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h3 (σ v)) ((h3 v).congr' ?_)
    filter_upwards [(h4 v).eventually hr.eventually_sq, (h4 (σ v)).eventually hr.eventually_sq,
      (h4 v).eventually hσc] with t h5 h6 h7
    rw [Function.comp_apply, map_add, map_smul, hσx] at h7
    rw [hr0, sub_zero, sub_zero, smul_pow, smul_pow, h5, h6, h7]
  set v₁ : Coord n := EuclideanSpace.single k 1
  have h3 : σ v₁ = -v₁ := by
    rw [hσ]
    ext l
    by_cases h : l = k
    · subst h
      simp [signAct, v₁, hk]
    · simp [signAct, v₁, h]
  have h4 : fderiv ℝ r x₀ v₁ ≠ 0 := fun h => by
    have h5 : mfderiv 𝓘(ℝ, Coord n) I (A.chart i) x₀ v₁ = 0 := by
      have h6 := mfderiv_comp x₀ (g := A.chart i) (f := σ) (I := 𝓘(ℝ, Coord n))
        (I' := 𝓘(ℝ, Coord n)) (I'' := I) (hσx.symm ▸
          hr.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp))
        σ.mdifferentiableAt
      rw [hσc.mfderiv_eq, hσx, σ.mfderiv_eq] at h6
      have h7 := (DFunLike.congr_fun h6 v₁).trans
        (congrArg (mfderiv 𝓘(ℝ, Coord n) I (A.chart i) x₀) h3)
      have := IsAddTorsionFree.of_isTorsionFree ℝ E
      exact (self_eq_neg (G := E)).1 (h7.trans (map_neg _ _))
    have h6 := hr.eq_zero v₁ h5 (by rw [mfderiv_eq_fderiv]; exact h)
    exact one_ne_zero ((PiLp.single_eq_zero_iff 2 k).1 h6)
  have h5 := h2 (v₀ + v₁)
  rw [map_add, h3, hσ, hv₀ g hg hgx, map_add, map_add, map_neg] at h5
  have h6 : 4 * fderiv ℝ r x₀ v₀ * fderiv ℝ r x₀ v₁ = 0 := by linear_combination -h5
  simpa [h4] using h6

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- The singular points are the zeros of a function with a root. -/
private theorem eq_zero_iff (hx₀ : x₀ ∈ A.domain i) {f : M → ℂ} {r : Coord n → ℂ}
    (hr : IsRootAt 𝓘(ℝ, Coord n) I (A.chart i) f r x₀)
    (hE : Module.finrank ℝ (Coord n) = Module.finrank ℝ E)
    (hf : ∀ᶠ y in 𝓝 (A.chart i x₀), ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y)
    (hfs : Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) f (A.chart i x₀))) :
    f (A.chart i x₀) = 0 ↔ A.chart i x₀ ∈ S := by
  rw [← not_iff_not, ← ne_eq, ← hr.exists_injOn_iff hE hf fun _ => hfs, A.chart_mem_iff i _ hx₀,
    not_not, FoamBifolds.isFree_iff_eventually]
  have h1 := (A.isOpen_domain i).mem_nhds hx₀
  refine ⟨fun ⟨V, hV, hi⟩ => ?_, fun h => ?_⟩
  · filter_upwards [prod_mem_nhds (inter_mem hV h1) (inter_mem hV h1)] with p hp h
    exact hi hp.1.1 hp.2.1 ((A.chart_eq_iff i _ hp.1.2 _ hp.2.2).2 h)
  · rw [nhds_prod_eq] at h
    obtain ⟨V, hV, h2⟩ := eventually_prod_self_iff'.1 h
    exact ⟨_, inter_mem hV h1, fun y hy y' hy' e =>
      h2 y hy.1 y' hy'.1 ((A.chart_eq_iff i y hy.2 y' hy'.2).1 e)⟩

/-- **Diffeomorphisms which keep the singular points** carry vectors near the singular set to near
ones, if they tend to a vector along the singular set. -/
theorem tendsto_carried (hx₀ : x₀ ∈ A.domain i) (hS : A.chart i x₀ ∈ S)
    (hA : A.IsConicalAt (A.chart i x₀)) {f : M → ℂ}
    (hf : ∀ᶠ y in 𝓝 (A.chart i x₀), ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y ∧ (f y = 0 ↔ y ∈ S))
    (hfs : Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) f (A.chart i x₀))) {Θ : ℝ → M ≃ₘ⟮I, I⟯ M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => Θ q.1 q.2)
    (hΘS : ∀ s, ∀ y ∈ S, Θ s y = y) {κ : Type*} {l : Filter κ} {s : κ → ℝ} {s₀ : ℝ}
    (hs : Tendsto s l (𝓝 s₀)) {x x' : κ → Coord n} (hx : Tendsto x l (𝓝 x₀))
    (hx' : Tendsto x' l (𝓝 x₀)) (hxS : ∀ k, A.chart i (x k) ∉ S)
    (hxx' : ∀ k, A.chart i (x' k) = Θ (s k) (A.chart i (x k))) {v v' : κ → Coord n} {v₀ : Coord n}
    (hv : Tendsto v l (𝓝 v₀)) (hv₀ : ∀ g ∈ signGroup (A.axes i), signAct g x₀ = x₀ →
      signAct g v₀ = v₀)
    (hvv' : ∀ k, mfderiv 𝓘(ℝ, Coord n) I (A.chart i) (x' k) (v' k) =
      mfderiv I I (Θ (s k)) (A.chart i (x k)) (mfderiv 𝓘(ℝ, Coord n) I (A.chart i) (x k) (v k))) :
    Tendsto v' l (𝓝 v₀) := by
  have hE := hA.finrank_eq
  obtain ⟨U, f₁, hU, hpU, hf₁0, hf₁, hroot⟩ := exists_equation hS hA hf hfs
  obtain ⟨r, hr⟩ := hroot i x₀ hx₀ hpU
  have hf₁' {y} (hy : y ∈ U) : ∀ᶠ y in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f₁ y := by
    filter_upwards [hU.mem_nhds hy] with y hy using (hf₁ y hy).1
  obtain ⟨m, hm⟩ := exists_finrank_eq_add_two (hf₁ _ hpU).2
  obtain ⟨u, hu, hu0⟩ := exists_coordinates hm (hf₁ _ hpU).2
  -- coordinates of the manifold and of the chart
  let φ (y : M) : ℂ × EuclideanSpace ℝ (Fin m) := (f₁ y, u y)
  let R (z : Coord n) : ℂ × EuclideanSpace ℝ (Fin m) := (r z, u (A.chart i z))
  have hφ : IsLocalDiffeomorphAt I 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin m)) ∞ φ (A.chart i x₀) := by
    have := isLocalDiffeomorphAt_prodMk hm (hf₁' hpU) hu hu0
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
  have hR : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin m)) ∞ R x₀ := by
    have := hr.isLocalDiffeomorphAt (hE.trans hm) ((hf₁ _ hpU).1.mdifferentiableAt (by simp)) hu hu0
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
  have hzero : ∀ᶠ y in 𝓝 (A.chart i x₀), f₁ y = 0 ↔ y ∈ S := by
    refine .filter_mono (BifoldAtlas.nhds_le_map hx₀) (eventually_map.2 ?_)
    filter_upwards [(A.isOpen_domain i).mem_nhds hx₀,
      BifoldAtlas.continuousAt_chart hx₀ (hU.mem_nhds hpU)] with z hz hzU
    obtain ⟨r', hr'⟩ := hroot i z hz hzU
    exact eq_zero_iff hz hr' hE (hf₁' hzU) (hf₁ _ hzU).2
  -- the diffeomorphisms in these coordinates
  let F (q : ℝ × ℂ × EuclideanSpace ℝ (Fin m)) := φ (Θ q.1 (hφ.localInverse q.2))
  have hφ0 : φ (A.chart i x₀) = (0, u (A.chart i x₀)) := Prod.ext hf₁0 rfl
  have hg0 : hφ.localInverse (φ (A.chart i x₀)) = A.chart i x₀ :=
    hφ.localInverse_left_inv hφ.localInverse_mem_target
  have hΘp : Θ s₀ (A.chart i x₀) = A.chart i x₀ := hΘS s₀ _ hS
  have hF : ContDiffAt ℝ ∞ F (s₀, φ (A.chart i x₀)) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ × EuclideanSpace ℝ (Fin m)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q => (q.1, hφ.localInverse q.2)) (s₀, φ (A.chart i x₀)) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        (hφ.localInverse_contMDiffAt.comp (s₀, φ (A.chart i x₀)) contDiff_snd.contMDiff.contMDiffAt)
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq hφ.contMDiffAt
      ((hΘ _).comp _ h1) ?_)
    exact (congrArg (Θ s₀) hg0).trans hΘp
  have hF0 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin m) in 𝓝 (s₀, u (A.chart i x₀)),
      F (q.1, 0, q.2) = (0, q.2) := by
    have h1 : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin m) => ((0 : ℂ), q.2))
      (𝓝 (s₀, u (A.chart i x₀))) (𝓝 (φ (A.chart i x₀))) :=
        hφ0 ▸ Continuous.tendsto' (by fun_prop) _ _ rfl
    have h2 := hφ.localInverse_contMDiffAt.continuousAt.tendsto
    rw [hg0] at h2
    filter_upwards [h1.eventually hφ.localInverse_eventuallyEq_right,
      h1.eventually (h2.eventually hzero)] with q h3 h4
    have h5 : φ (hφ.localInverse (0, q.2)) = (0, q.2) := h3
    exact (congrArg φ (hΘS _ _ (h4.1 (congrArg Prod.fst h5)))).trans h5
  have hch : ∀ᶠ q : ℝ × M in 𝓝 (s₀, A.chart i x₀), ∀ v : TangentSpace I q.2,
      mfderiv I 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin m)) φ (Θ q.1 q.2) (mfderiv I I (Θ q.1) q.2 v) =
        fderiv ℝ F (q.1, φ q.2)
          (0, mfderiv I 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin m)) φ q.2 v) := by
    have h1 := eventually_contMDiffAt_of_isLocalDiffeomorphAt hφ
    have h2 : Tendsto (fun q : ℝ × M => Θ q.1 q.2) (𝓝 (s₀, A.chart i x₀)) (𝓝 (A.chart i x₀)) :=
      hΘ.continuous.tendsto' _ _ hΘp
    have h3 : Tendsto (fun q : ℝ × M => (q.1, φ q.2)) (𝓝 (s₀, A.chart i x₀))
        (𝓝 (s₀, φ (A.chart i x₀))) :=
      (continuous_fst.tendsto _).prodMk_nhds
        (hφ.contMDiffAt.continuousAt.tendsto.comp (continuous_snd.tendsto _))
    filter_upwards [h2.eventually h1, (continuous_snd.tendsto _).eventually h1,
      h3.eventually ((hF.of_le (m := 1) (by simp)).eventually (by simp)),
      (continuous_snd.tendsto _).eventually hφ.localInverse_eventuallyEq_left.eventuallyEq_nhds]
      with q h4 h5 h6 h7 v
    have h8 := mfderiv_comp q.2 (h4.mdifferentiableAt (by simp))
      ((Θ q.1).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    have h9 : HasFDerivAt (fun z => F (q.1, z)) ((fderiv ℝ F (q.1, φ q.2)).comp (.inr ℝ ℝ _))
        (φ q.2) :=
      (h6.differentiableAt (by simp)).hasFDerivAt.comp (φ q.2)
        (hasFDerivAt_prodMk_right q.1 (φ q.2))
    have h10 := (h9.hasMFDerivAt.comp q.2 (h5.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h11 : φ ∘ Θ q.1 =ᶠ[𝓝 q.2] (fun z => F (q.1, z)) ∘ φ := by
      filter_upwards [h7] with y hy
      exact congrArg (fun y => φ (Θ q.1 y)) hy.symm
    rw [h11.mfderiv_eq, h10] at h8
    exact (DFunLike.congr_fun h8 v).symm
  have hFi (w) (hw : fderiv ℝ F (s₀, 0, u (A.chart i x₀)) (0, w) = 0) : w = 0 := by
    obtain ⟨v, rfl⟩ := (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective w
    rw [← hφ0] at hw
    have h1 : IsLocalDiffeomorphAt I 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin m)) ∞ φ
      (Θ s₀ (A.chart i x₀)) := hΘp.symm ▸ hφ
    have h2 := (h1.mfderivToContinuousLinearEquiv (by simp)).injective
      (((hch.self_of_nhds v).trans hw).trans (map_zero _).symm)
    have h3 := (((Θ s₀).isLocalDiffeomorph (A.chart i x₀)).mfderivToContinuousLinearEquiv
      (by simp)).injective (h2.trans (map_zero _).symm)
    exact (congrArg _ h3).trans (map_zero _)
  -- the coordinates of the chart
  have hN : ∀ᶠ z in 𝓝 x₀, φ (A.chart i z) = (r z ^ 2, u (A.chart i z)) ∧ ∀ v : Coord n,
      mfderiv I 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin m)) φ (A.chart i z)
        (mfderiv 𝓘(ℝ, Coord n) I (A.chart i) z v) =
          (2 * r z * (fderiv ℝ R z v).1, (fderiv ℝ R z v).2) := by
    have h1 := eventually_contMDiffAt_of_isLocalDiffeomorphAt hφ
    filter_upwards [hr.eventually_sq.eventually_nhds, hr.eventually_contMDiffAt_proj,
      (BifoldAtlas.continuousAt_chart hx₀).eventually h1,
      eventually_contMDiffAt_of_isLocalDiffeomorphAt hR] with z h2 h3 h4 h5
    refine ⟨Prod.ext h2.self_of_nhds.symm rfl, fun v => ?_⟩
    have h6 := mfderiv_comp z (h4.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))
    have h7 : φ ∘ A.chart i =ᶠ[𝓝 z] (fun q => (q.1 ^ 2, q.2)) ∘ R := by
      filter_upwards [h2] with y hy using Prod.ext hy.symm rfl
    have h8 : HasFDerivAt (fun q : ℂ × EuclideanSpace ℝ (Fin m) => (q.1 ^ 2, q.2))
        (((2 * r z) • ContinuousLinearMap.fst ℝ ℂ _).prod (.snd ℝ ℂ _)) (R z) := by
      have h9 := (hasFDerivAt_fst (𝕜 := ℝ) (p := R z)).pow 2
      rw [pow_one, two_smul, ← two_mul] at h9
      exact h9.prodMk hasFDerivAt_snd
    have h9 := (h8.hasMFDerivAt.comp z (h5.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h7.mfderiv_eq, h9] at h6
    have h10 := (DFunLike.congr_fun h6 v).symm
    rw [mfderiv_eq_fderiv] at h10
    exact h10
  have hRc : ContDiffAt ℝ ∞ R x₀ := contMDiffAt_iff_contDiffAt.1 hR.contMDiffAt
  have hRv : Tendsto (fun k => fderiv ℝ R (x k) (v k)) l (𝓝 (fderiv ℝ R x₀ v₀)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (fderiv ℝ R x₀, v₀)).comp
      (((hRc.continuousAt_fderiv (by simp)).tendsto.comp hx).prodMk_nhds hv)
  have hR0 : (fderiv ℝ R x₀ v₀).1 = 0 := by
    have h1 := (hRc.differentiableAt (by simp)).hasFDerivAt.fst.fderiv
    rw [← fderiv_root_eq_zero hx₀ hS hr hf₁0 hv₀]
    exact (DFunLike.congr_fun h1 v₀).symm
  have hR1 : R x₀ = (0, u (A.chart i x₀)) := by
    have h1 := hr.eventually_sq.self_of_nhds
    rw [hf₁0, pow_eq_zero_iff two_ne_zero] at h1
    exact Prod.ext h1 rfl
  have hRx : Tendsto (fun k => R (x k)) l (𝓝 (0, u (A.chart i x₀))) :=
    hR1 ▸ hRc.continuousAt.tendsto.comp hx
  have hy : Tendsto (fun k => A.chart i (x k)) l (𝓝 (A.chart i x₀)) :=
    (BifoldAtlas.continuousAt_chart hx₀).tendsto.comp hx
  rw [hφ0] at hF
  have key : ∀ᶠ k in l, F (s k, r (x k) ^ 2, u (A.chart i (x k))) =
      (r (x' k) ^ 2, u (A.chart i (x' k))) := by
    filter_upwards [hx.eventually hN, hx'.eventually hN,
      hy.eventually hφ.localInverse_eventuallyEq_left] with k h1 h2 h3
    rw [← h1.1, ← h2.1, hxx']
    exact congrArg (fun y => φ (Θ (s k) y)) h3
  have hr0 : ∀ᶠ k in l, r (x k) ≠ 0 := by
    filter_upwards [hx.eventually hr.eventually_sq, hy.eventually hzero] with k h1 h2 h3
    exact hxS k (h2.1 (by rw [← h1, h3, zero_pow two_ne_zero]))
  have hd : ∀ᶠ k in l, (2 * r (x' k) * (fderiv ℝ R (x' k) (v' k)).1, (fderiv ℝ R (x' k) (v' k)).2) =
      fderiv ℝ F (s k, r (x k) ^ 2, u (A.chart i (x k)))
        (0, 2 * r (x k) * (fderiv ℝ R (x k) (v k)).1, (fderiv ℝ R (x k) (v k)).2) := by
    filter_upwards [hx.eventually hN, hx'.eventually hN, (hs.prodMk_nhds hy).eventually hch]
      with k h1 h2 h3
    rw [← h2.2, ← h1.2, ← h1.1, hvv', hxx']
    exact h3 _
  obtain ⟨h1, h2⟩ := tendsto_root (hF.of_le (by norm_cast)) hF0 hFi hs
    ((continuous_fst.tendsto _).comp hRx) ((continuous_snd.tendsto _).comp hRx) hr0
    (key.mono fun k hk => (congrArg Prod.fst hk).symm) (hR0 ▸ (continuous_fst.tendsto _).comp hRv)
    ((continuous_snd.tendsto _).comp hRv) hd
  refine tendsto_of_fderiv hR hx' ?_
  have h3 := h1.prodMk_nhds h2
  rwa [← hR0] at h3

end FurtherProofs.ConicalBifolds
