/-
Paths in every order of the scale of the smooth pairs are smooth sections of the cylinder.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FieldPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.JetBounds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SmoothFamilyJets
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PairFields
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SmoothKernel.Core
import Canon.Lemmas.SpectralFlow.RegularScale.RegularSolutions
import Canon.Lemmas.SpectralFlow.RegularScale.Regularity
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Smooth sections from paths in every order

Let the orders of the scale of a solvable operator on the smooth pairs control the jet norms.  A
path in the completion that has in every order a lift smooth in the time is a path of smooth pairs,
smooth in time and point together, and each of its mixed derivatives is bounded at every time by a
derivative of the lift to some order.  So weights in the orders give the decay of the sections of
the cylinder.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_smoothFamily_of_lifts`: the smooth family.
* `FarTopology.InstantonClosed.Cylinder.isBddPairPath_toPair`: bounded paths of fields are bounded
  paths of pairs.
* `FarTopology.InstantonClosed.Cylinder.exists_mem_sections_of_lifts`: decaying sections.
* `FarTopology.InstantonClosed.Cylinder.exists_mem_orientationSections_of_lifts`: the sections on
  which orientations are taken.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A bounded linear map commutes with the derivatives in time. -/
theorem iteratedDeriv_clm_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {v : ℝ → X} (hv : ContDiff ℝ ∞ v)
    (j : ℕ) : iteratedDeriv j (fun t => L (v t)) = fun t => L (iteratedDeriv j v t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    funext t
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact (L.hasFDerivAt.comp_hasDerivAt t
      ((hv.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t)).hasDerivAt).deriv

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Words

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Derivatives along a word commute with constant linear maps. -/
theorem foldr_frameDeriv_clm (L : V →L[ℝ] W) {f : M → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (w : List (Fin 3)) : w.foldr (Manifold.frameDeriv e.toFun) (fun y => L (f y)) =
      fun y => L (w.foldr (Manifold.frameDeriv e.toFun) f y) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext x
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact Manifold.frameDeriv_clm_apply e.toFun a L
      ((Manifold.contMDiff_foldr_frameDeriv e.isFrame hf w x).mdifferentiableAt (by simp))

/-- Derivatives along a word add. -/
theorem foldr_frameDeriv_add {f g : M → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) (w : List (Fin 3)) :
    w.foldr (Manifold.frameDeriv e.toFun) (f + g) =
      w.foldr (Manifold.frameDeriv e.toFun) f + w.foldr (Manifold.frameDeriv e.toFun) g := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldr_cons, ih]
    exact frameDeriv_add' a (Manifold.contMDiff_foldr_frameDeriv e.isFrame hf w)
      (Manifold.contMDiff_foldr_frameDeriv e.isFrame hg w)

end Words

variable [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : End ℝ (PairFields e)} (hT : SolvableOperator T)
  (hlow : ∀ m, ∃ (n : ℕ) (C : ℝ), ∀ u : PairFields e,
    jetNorm e.toFun m ⇑u ≤ C * ‖(hT.shiftEquiv ^ n) u‖)

include hlow

omit [ConnectedSpace M] in
/-- A point of every order is a smooth pair. -/
theorem exists_coe_eq {x : Completion (PairFields e)}
    (hx : ∀ n, x ∈ (hT.inclusion ^ n).range) :
    ∃ p : PairFields e, (p : Completion (PairFields e)) = x := by
  obtain ⟨u, hu, hux⟩ := hT.exists_seq_cauchy_of_mem_range (m := 0) hx
  obtain ⟨v, hv, hlim⟩ := exists_contMDiff_tendsto_of_cauchy e.isFrame (fun n => (u n).contMDiff)
    fun m ε hε => by
      obtain ⟨n, C, hle⟩ := hlow m
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hu n) (ε / (|C| + 1)) (by positivity)
      refine ⟨N, fun a ha b hb => ?_⟩
      have h1 := hN a ha b hb
      rw [dist_eq_norm, ← map_sub, SolvableOperator.norm_embed, lt_div_iff₀ (by positivity)] at h1
      refine ((hle (u a - u b)).trans ?_).trans_lt h1
      nlinarith [norm_nonneg ((hT.shiftEquiv ^ n) (u a - u b)), le_abs_self C]
  have hup : Tendsto u atTop (𝓝 (FrameFields.mk e.isFrame v hv)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (hlim.congr fun n => by rw [FrameFields.norm_eq]; rfl)
  exact ⟨FrameFields.mk e.isFrame v hv, tendsto_nhds_unique
    (((Completion.continuous_coe _).tendsto _).comp hup)
    (by simpa only [SolvableOperator.embed_zero, Function.comp_def] using hux)⟩

/-- A derivative along a word at a point is a bounded linear map of one order, with a bound that
does not depend on the point. -/
theorem exists_jetEval (w : List (Fin 3)) :
    ∃ (n : ℕ) (C : ℝ), ∀ x, ∃ L : Completion (PairFields e) →L[ℝ] imaginaryValues, ‖L‖ ≤ C ∧
      ∀ (p : PairFields e) (y : Completion (PairFields e)),
        (hT.inclusion ^ n) y = (p : Completion (PairFields e)) →
          L y = w.foldr (Manifold.frameDeriv e.toFun) (⇑p) x := by
  obtain ⟨Cs, hCs, hsup⟩ := exists_norm_foldr_le_jetNorm (V := imaginaryValues) e.isFrame
    finrank_euclideanSpace_fin
  obtain ⟨n, C, hle⟩ := hlow (w.length + 2)
  refine ⟨n, Cs * max C 0, fun x => ?_⟩
  let f : PairFields e →ₗ[ℝ] imaginaryValues :=
    { toFun := fun p => w.foldr (Manifold.frameDeriv e.toFun) (⇑p) x
      map_add' := fun p q => by
        rw [FrameFields.coe_add, foldr_frameDeriv_add p.contMDiff q.contMDiff w]; rfl
      map_smul' := fun c p => by
        exact congrFun (foldr_frameDeriv_clm (c • ContinuousLinearMap.id ℝ imaginaryValues)
          p.contMDiff w) x }
  have hbd : ∀ p, ‖f p‖ ≤ Cs * max C 0 * ‖hT.embed n p‖ := fun p => by
    rw [SolvableOperator.norm_embed, mul_assoc]
    refine (hsup w _ p.contMDiff x).trans (mul_le_mul_of_nonneg_left ?_ hCs)
    exact (hle p).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  refine ⟨f.extendOfNorm (hT.embed n),
    LinearMap.opNorm_extendOfNorm_le (hT.denseRange_embed n) (by positivity) hbd,
    fun p y hy => ?_⟩
  rw [show y = hT.embed n p from
    hT.injective_inclusion_pow n (hy.trans (inclusion_pow_embed_self hT n p).symm),
    LinearMap.extendOfNorm_eq (hT.denseRange_embed n) ⟨_, hbd⟩ p]
  rfl

variable {u : ℝ → Completion (PairFields e)} {v : ℕ → ℝ → Completion (PairFields e)}
  (hv : ∀ n t, (hT.inclusion ^ n) (v n t) = u t) (hsm : ∀ n, ContDiff ℝ ∞ (v n))

include hv hsm

/-- **The smooth family of a path in every order.**  Each mixed derivative is bounded by a
derivative of the lift to some order. -/
theorem exists_smoothFamily_of_lifts :
    ∃ F : ℕ → ℝ → PairFields e, (∀ t, (F 0 t : Completion (PairFields e)) = u t) ∧
      (∀ j, IsSmoothFamily fun t x => F j t x) ∧
      (∀ j t x, HasDerivAt (fun s => F j s x) (F (j + 1) t x) t) ∧
      ∀ j (w : List (Fin 3)), ∃ (n : ℕ) (C : ℝ), ∀ t x,
        ‖w.foldr (Manifold.frameDeriv e.toFun) (⇑(F j t)) x‖ ≤
          C * ‖iteratedDeriv j (v n) t‖ := by
  have hlift : ∀ j n t, (hT.inclusion ^ n) (iteratedDeriv j (v n) t) = iteratedDeriv j u t :=
    fun j n t => by
      rw [show u = fun s => (hT.inclusion ^ n) (v n s) from funext fun s => (hv n s).symm]
      exact (congrFun (iteratedDeriv_clm_apply _ (hsm n) j) t).symm
  choose F hF using fun j t => exists_coe_eq hT hlow (x := iteratedDeriv j u t)
    fun n => ⟨_, hlift j n t⟩
  choose n C L hL hLp using exists_jetEval hT hlow
  have hval : ∀ j w t x, w.foldr (Manifold.frameDeriv e.toFun) (⇑(F j t)) x =
      L w x (iteratedDeriv j (v (n w)) t) := fun j w t x =>
    (hLp w x (F j t) _ ((hlift j (n w) t).trans (hF j t).symm)).symm
  have hdiff : ∀ j k t, HasDerivAt (iteratedDeriv j (v k)) (iteratedDeriv (j + 1) (v k) t) t :=
    fun j k t => by
      rw [iteratedDeriv_succ]
      exact ((hsm k).differentiable_iteratedDeriv j
        (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt
  have hd : ∀ j (w : List (Fin 3)) t x, HasDerivAt (fun s => w.foldr (Manifold.frameDeriv e.toFun) (⇑(F j s)) x)
      (w.foldr (Manifold.frameDeriv e.toFun) (⇑(F (j + 1) t)) x) t := fun j w t x => by
    simp only [hval]
    exact (L w x).hasFDerivAt.comp_hasDerivAt t (hdiff j (n w) t)
  have hc : ∀ j (w : List (Fin 3)), Continuous fun p : ℝ × M =>
      w.foldr (Manifold.frameDeriv e.toFun) (⇑(F j p.1)) p.2 := fun j w => by
    refine continuous_iff_continuousAt.2 fun q => ?_
    set g := fun p : ℝ × M => w.foldr (Manifold.frameDeriv e.toFun) (⇑(F j p.1)) p.2
    set V' := iteratedDeriv j (v (n w))
    have h1 : Tendsto (fun p : ℝ × M => g p - g (q.1, p.2)) (𝓝 q) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun p : ℝ × M => C w * ‖V' p.1 - V' q.1‖) (fun p => ?_) ?_
      · simp only [g, hval, ← map_sub]
        exact ((L w p.2).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hL w p.2) (norm_nonneg _))
      · have h : Continuous V' := continuous_iff_continuousAt.2 fun s =>
          (hdiff j (n w) s).continuousAt
        simpa using ((((h.comp continuous_fst).tendsto q).sub_const (V' q.1)).norm).const_mul (C w)
    have h2 : Tendsto (fun p : ℝ × M => g (q.1, p.2)) (𝓝 q) (𝓝 (g q)) :=
      (((Manifold.contMDiff_foldr_frameDeriv e.isFrame (F j q.1).contMDiff w).continuous).comp
        continuous_snd).tendsto q
    simpa [ContinuousAt, g] using h1.add h2
  refine ⟨F, fun t => by rw [hF, iteratedDeriv_zero], fun j => isSmoothFamily_of_jets e
    (F := fun j t => ⇑(F j t)) (fun j t => (F j t).contMDiff) hc hd j,
    fun j t x => hd j [] t x, fun j w => ⟨n w, C w, fun t x => ?_⟩⟩
  rw [hval]
  exact ((L w x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL w x) (norm_nonneg _))

/-- The pairs of a path in every order: smooth, with mixed derivatives bounded by those of the
lifts. -/
theorem exists_pairPath_of_lifts :
    ∃ p : ℝ → PairFields e, (∀ t, (p t : Completion (PairFields e)) = u t) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M => (toPair (p q.1)).1 q.2) ∧
      (∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun q : ℝ × M => (toPair (p q.1)).2 a q.2) ∧
      ∀ j (w : List (Fin 3)), ∃ (n : ℕ) (C : ℝ), ∀ t x,
        ‖e.iteratedDeriv w (timeDeriv^[j] (fun s => toPair (p s)) t).1 x‖ ≤
            C * ‖iteratedDeriv j (v n) t‖ ∧
          ∀ a, ‖e.iteratedDeriv w ((timeDeriv^[j] (fun s => toPair (p s)) t).2 a) x‖ ≤
            C * ‖iteratedDeriv j (v n) t‖ := by
  obtain ⟨F, hF0, hFs, hFd, hFb⟩ := exists_smoothFamily_of_lifts hT hlow hv hsm
  let π : Fin 4 → imaginaryValues →L[ℝ] ℍ[ℝ] := fun k =>
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).comp imaginaryValues.subtypeL
  have hπ : ∀ k (p : imaginaryValues), ‖π k p‖ ≤ ‖p‖ := fun k p => PiLp.norm_apply_le p.1 k
  have hiter : ∀ j, timeDeriv^[j] (fun s => toPair (F 0 s)) = fun s => toPair (F j s) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext t
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
      · exact ((π 0).hasFDerivAt.comp_hasDerivAt t (hFd j t x)).deriv
      · exact ((π a.succ).hasFDerivAt.comp_hasDerivAt t (hFd j t x)).deriv
  have hword : ∀ k (p : PairFields e) (w : List (Fin 3)) x,
      ‖e.iteratedDeriv w (fun y => π k (p y)) x‖ ≤
        ‖w.foldr (Manifold.frameDeriv e.toFun) (⇑p) x‖ := fun k p w x => by
    rw [show e.iteratedDeriv w (fun y => π k (p y)) = _ from
      foldr_frameDeriv_clm (π k) p.contMDiff w]
    exact hπ k _
  refine ⟨F 0, hF0, (π 0).contMDiff.comp (hFs 0), fun a => (π a.succ).contMDiff.comp (hFs 0),
    fun j w => ?_⟩
  obtain ⟨n, C, hC⟩ := hFb j w
  refine ⟨n, C, fun t x => ?_⟩
  rw [hiter]
  exact ⟨(hword 0 _ w x).trans (hC t x), fun a => (hword a.succ _ w x).trans (hC t x)⟩

/-- **Decaying sections.**  Lifts that decay exponentially with all derivatives give a section
of the cylinder. -/
theorem exists_mem_sections_of_lifts {δ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ n j, ∃ C : ℝ, ∀ t, ‖iteratedDeriv j (v n) t‖ ≤ C * Real.exp (-δ * |t|)) :
    ∃ p : ℝ → PairFields e, (∀ t, (p t : Completion (PairFields e)) = u t) ∧
      (fun t => toPair (p t)) ∈ sections e := by
  obtain ⟨p, hp, h1, h2, hb⟩ := exists_pairPath_of_lifts hT hlow hv hsm
  refine ⟨p, hp, h1, h2, fun t x => ⟨((p t) x).2 0, fun a => ((p t) x).2 a.succ⟩, δ, hδ,
    fun j w => ?_⟩
  obtain ⟨n, C, hC⟩ := hb j w
  obtain ⟨D, hD⟩ := hbd n j
  refine ⟨|C| * D, fun t _ x => ?_⟩
  have h : C * ‖iteratedDeriv j (v n) t‖ ≤ |C| * D * Real.exp (-δ * |t|) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hD t) (abs_nonneg C))
  exact ⟨(hC t x).1.trans h, fun a => ((hC t x).2 a).trans h⟩

/-- **Sections for orientations.**  Lifts that decay exponentially towards `∞` and grow less than
every exponential towards `-∞`, with all derivatives. -/
theorem exists_mem_orientationSections_of_lifts {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ n j, ∃ C : ℝ, ∀ t, 0 ≤ t → ‖iteratedDeriv j (v n) t‖ ≤ C * Real.exp (-δ * |t|))
    (hneg : ∀ η > 0, ∀ n j, ∃ C : ℝ, ∀ t ≤ 0,
      ‖iteratedDeriv j (v n) t‖ ≤ C * Real.exp (η * |t|)) :
    ∃ p : ℝ → PairFields e, (∀ t, (p t : Completion (PairFields e)) = u t) ∧
      (fun t => toPair (p t)) ∈ orientationSections e := by
  obtain ⟨p, hp, h1, h2, hb⟩ := exists_pairPath_of_lifts hT hlow hv hsm
  refine ⟨p, hp, h1, h2, fun t x => ⟨((p t) x).2 0, fun a => ((p t) x).2 a.succ⟩,
    ⟨δ, hδ, fun j w => ?_⟩, fun η hη j w => ?_⟩
  · obtain ⟨n, C, hC⟩ := hb j w
    obtain ⟨D, hD⟩ := hpos n j
    refine ⟨|C| * D, fun t ht x => ?_⟩
    have h : C * ‖iteratedDeriv j (v n) t‖ ≤ |C| * D * Real.exp (-δ * |t|) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hD t ht) (abs_nonneg C))
    exact ⟨(hC t x).1.trans h, fun a => ((hC t x).2 a).trans h⟩
  · obtain ⟨n, C, hC⟩ := hb j w
    obtain ⟨D, hD⟩ := hneg η hη n j
    refine ⟨|C| * D, fun t ht x => ?_⟩
    have h : C * ‖iteratedDeriv j (v n) t‖ ≤ |C| * D * Real.exp (η * |t|) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hD t ht) (abs_nonneg C))
    exact ⟨(hC t x).1.trans h, fun a => ((hC t x).2 a).trans h⟩

omit hv hsm

variable {p : ℝ → PairFields e} (hp : IsBddFieldPath hT p)

include hp

/-- **The converse bridge.**  A path of fields that is bounded smooth in every order is a bounded
path of pairs. -/
theorem IsBddFieldPath.isBddPairPath_toPair_of_lowerBound :
    IsBddPairPath e fun t => toPair (p t) := by
  obtain ⟨p', hp', h1, h2, hb⟩ := exists_pairPath_of_lifts hT hlow
    (u := fun t => (p t : Completion (PairFields e))) (v := fun n t => hT.embed n (p t))
    (fun n t => inclusion_pow_embed_self hT n (p t))
    fun n => contDiff_of_forall_isBddSmooth (hp n)
  obtain rfl : p' = p := funext fun t => Completion.coe_injective _ (hp' t)
  refine ⟨h1, h2, fun t x => ⟨((p' t) x).2 0, fun a => ((p' t) x).2 a.succ⟩, fun j w => ?_⟩
  obtain ⟨n, C, hC⟩ := hb j w
  obtain ⟨D, hD⟩ := (forall_isBddSmooth_iteratedDeriv (hp n) j 0).exists_bound
  have h : ∀ t, C * ‖iteratedDeriv j (fun t => hT.embed n (p' t)) t‖ ≤ |C| * D := fun t =>
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hD t) (abs_nonneg C))
  exact ⟨|C| * D, fun t x => ⟨(hC t x).1.trans (h t), fun a => ((hC t x).2 a).trans (h t)⟩⟩

/-- The derivative of a path of fields is one too, and its pairs are the derivative in time of
the pairs. -/
theorem IsBddFieldPath.exists_deriv :
    ∃ q : ℝ → PairFields e, IsBddFieldPath hT q ∧
      (∀ n t, HasDerivAt (fun s => hT.embed n (p s)) (hT.embed n (q t)) t) ∧
      ∀ t, timeDeriv (fun s => toPair (p s)) t = toPair (q t) := by
  have hlift : ∀ n t, (hT.inclusion ^ n) (hT.embed n (p t)) = (p t : Completion (PairFields e)) :=
    fun n t => inclusion_pow_embed_self hT n (p t)
  have hsm : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t) :=
    fun n => contDiff_of_forall_isBddSmooth (hp n)
  have hd : ∀ n t, HasDerivAt (fun s => hT.embed n (p s)) (deriv (fun s => hT.embed n (p s)) t) t :=
    fun n t => ((hsm n).differentiable (by simp) t).hasDerivAt
  have hdown : ∀ n t, (hT.inclusion ^ n) (deriv (fun s => hT.embed n (p s)) t) =
      deriv (fun s => (p s : Completion (PairFields e))) t := fun n t =>
    (((hT.inclusion ^ n).hasFDerivAt.comp_hasDerivAt t (hd n t)).congr_of_eventuallyEq
      (.of_forall fun s => (hlift n s).symm)).deriv.symm
  choose q hq using fun t => exists_coe_eq hT hlow fun n => ⟨_, hdown n t⟩
  have hqe : ∀ n, deriv (fun s => hT.embed n (p s)) = fun t => hT.embed n (q t) := fun n =>
    funext fun t => hT.injective_inclusion_pow n
      (((hdown n t).trans (hq t).symm).trans (inclusion_pow_embed_self hT n (q t)).symm)
  refine ⟨q, fun n => hqe n ▸ forall_isBddSmooth_deriv (hp n),
    fun n t => congrFun (hqe n) t ▸ hd n t, fun t => ?_⟩
  obtain ⟨F, hF0, -, hFd, -⟩ := exists_smoothFamily_of_lifts hT hlow
    (u := fun t => (p t : Completion (PairFields e))) hlift hsm
  obtain rfl : F 0 = p := funext fun t => Completion.coe_injective _ (hF0 t)
  have hval : ∀ x, (F 1 t : PairFields e) x = q t x := fun x => by
    obtain ⟨n, C, hC⟩ := exists_jetEval hT hlow []
    obtain ⟨L, -, hL⟩ := hC x
    have h1 : HasDerivAt (fun s => F 0 s x) (L (hT.embed n (q t))) t := by
      have h := L.hasFDerivAt.comp_hasDerivAt t (hd n t)
      rw [congrFun (hqe n) t] at h
      exact h.congr_of_eventuallyEq (.of_forall fun s => (hL (F 0 s) _ (hlift n s)).symm)
    rw [(hFd 0 t x).unique h1, hL (q t) _ (inclusion_pow_embed_self hT n (q t))]
    rfl
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show _ = (q t x : PairValue) 0
    rw [← hval]
    exact (((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).comp
      imaginaryValues.subtypeL).hasFDerivAt.comp_hasDerivAt t (hFd 0 t x)).deriv.trans rfl
  · show _ = (q t x : PairValue) a.succ
    rw [← hval]
    exact (((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ).comp
      imaginaryValues.subtypeL).hasFDerivAt.comp_hasDerivAt t (hFd 0 t x)).deriv.trans rfl

omit hlow hp

omit [ConnectedSpace M] in
/-- The orders of the scale of an extended Hessian bound the jet norms. -/
theorem exists_jetNorm_le_extendedHessian {A : Form M} (hA : IsConnection A) (m : ℕ) :
    ∃ (n : ℕ) (C : ℝ), ∀ u : PairFields e, jetNorm e.toFun m ⇑u ≤
      C * ‖((solvableOperator_extendedHessianEnd hA).shiftEquiv ^ n) u‖ := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  obtain ⟨C, -, hC⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD (solvableOperator_extendedHessianEnd hA) m
  exact ⟨m, C, hC⟩

/-- **The converse bridge for an extended Hessian.** -/
theorem isBddPairPath_toPair {A : Form M} (hA : IsConnection A) {p : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd hA) p) :
    IsBddPairPath e fun t => toPair (p t) :=
  hp.isBddPairPath_toPair_of_lowerBound _ (exists_jetNorm_le_extendedHessian hA)

end FarTopology.InstantonClosed.Cylinder
