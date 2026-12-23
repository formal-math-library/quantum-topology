/-
Operators which are small far out on the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Cuttable
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.TwoNecks

/-!
# Operators which are small far out

An operator over a manifold with ends may not see the sections which live far out, and its values
may be small there.  For example, it is a limit of operators of finite rank, or it vanishes off a
compact set.  If the manifold is cut far out on an end, such an operator stays on the first half.

## Main definition

* `FurtherProofs.Orbifold.IsSmallFarOut hs U`: the operator `U` is small far out.

## Main results

* `FurtherProofs.Orbifold.isSmallFarOut_of_mem_approximable`,
  `FurtherProofs.Orbifold.isSmallFarOut_of_isCompact`: examples.
* `FurtherProofs.Orbifold.IsEndSystem.isSplitting_of_isSmallFarOut`: the limit at the ends is
  zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (IsSplitting Pieces coeFn_tailLp neckSlope tailLp)

open FurtherProofs.InstantonKnot (tendsto_comp_of_mem_approximable tendsto_tailLp translate)

/-- Operators which tend to zero at every point do so on the values of a limit of operators of
finite rank. -/
private theorem eventually_norm_comp_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : X →L[ℝ] Y} (hK : K ∈ approximable X Y) {A : ℝ → Y →L[ℝ] Z} (hC : ∀ a, ‖A a‖ ≤ 1)
    (hA : ∀ w, Tendsto (fun a => A a w) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in atTop, ∀ x, ‖A a (K x)‖ ≤ ε * ‖x‖ := by
  have h1 := tendsto_comp_of_mem_approximable hK (A₀ := 0) (.of_forall hC) hA
  rw [ContinuousLinearMap.zero_comp] at h1
  filter_upwards [Metric.tendsto_nhds.1 h1 ε hε] with a ha x
  exact ContinuousLinearMap.le_of_opNorm_le _ ((dist_zero_right _).symm.trans_le ha.le) x

/-- An operator stays on the first half if it does not see the change by a cut. -/
private theorem isSplit_of_near {E F E₀ F₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {P : Pieces E F (E × E₀) (F × F₀)} {U : E →L[ℝ] F}
    {ε : ℝ} (hε : 0 ≤ ε) (h₁ : ∀ u, ‖U ((P.cut u).1 - u)‖ ≤ ε * ‖u‖)
    (h₂ : ∀ v, ‖U (P.glue v - v.1)‖ ≤ ε * ‖v‖) (h₃ : ∀ u, ‖P.cutF (U u) - (U u, 0)‖ ≤ ε * ‖u‖)
    (h₄ : ∀ u, ‖P.glueF (U u, 0) - U u‖ ≤ ε * ‖u‖) : P.IsSplit U (U.prodMap 0) (2 * ε) where
  comm_cut u := by
    have h1 : (U.prodMap 0) (P.cut u) - P.cutF (U u) =
        (U ((P.cut u).1 - u), 0) - (P.cutF (U u) - (U u, 0)) := by
      rw [map_sub, show (U.prodMap 0) (P.cut u) = (U (P.cut u).1, (0 : F₀)) from rfl]
      exact Prod.ext (by simp) (by simp)
    have h2 : ‖(U ((P.cut u).1 - u), (0 : F₀))‖ ≤ ε * ‖u‖ :=
      norm_prod_le_iff.2 ⟨h₁ u, norm_zero.trans_le ((norm_nonneg _).trans (h₁ u))⟩
    rw [h1]
    linarith [norm_sub_le (U ((P.cut u).1 - u), (0 : F₀)) (P.cutF (U u) - (U u, 0)), h₃ u]
  comm_glue v := by
    have h1 : U (P.glue v) - P.glueF ((U.prodMap 0) v) =
        U (P.glue v - v.1) - (P.glueF (U v.1, 0) - U v.1) := by
      rw [map_sub]
      exact (sub_sub_sub_cancel_right _ _ _).symm
    have h2 := mul_le_mul_of_nonneg_left (norm_fst_le v) hε
    rw [h1]
    linarith [norm_sub_le (U (P.glue v - v.1)) (P.glueF (U v.1, 0) - U v.1), h₂ v, h₄ v.1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']

section Time

variable {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {s : M → ℝ}
  {s' : N → ℝ} {r : ℝ} {X : LongNeck T s T' s' T r}

omit [I.Boundaryless] [I'.Boundaryless] in
/-- One of the two cut-offs vanishes where the other one is one. -/
private theorem LongNeck.swap_eq_zero {y : M}
    (hy : neckLeft (X.time y / r) = 1) : neckLeft (X.swap.time y / r) = 0 := by
  have h2 := X.neckLeft_sq_add y
  rwa [hy, one_pow, add_eq_left, sq_eq_zero_iff] at h2

omit [I.Boundaryless] [I'.Boundaryless] in
/-- The cut-off of the first half is one before the neck. -/
private theorem time_eventuallyEq_one (hX : X.IsSelf) {x : M} (hx : s x < r / 2) :
    (fun y => neckLeft (X.time y / r)) =ᶠ[𝓝 x] fun _ => 1 := by
  have h1 := (X.isSharedCutoff.eventuallyEq_one (X.eventuallyEq_one hx)).2
  rwa [hX.left_apply] at h1

end Time

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section Far

variable {n : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V} {s : M → ℝ} (hs : Measurable s)
  {U : F.jets →L[ℝ] Lp W 2 T.volume}

/-- The operator `U` does not see the sections which live far out, and its values are small there.
The function `s` says how far out a point is. -/
def IsSmallFarOut (U : F.jets →L[ℝ] Lp W 2 T.volume) : Prop := ∀ ε > 0, ∀ᶠ a in atTop,
  (∀ J ∈ F.supportedJets {x | s x < a}ᶜ, ‖U J‖ ≤ ε * ‖J‖) ∧ ∀ J, ‖tailLp hs a (U J)‖ ≤ ε * ‖J‖

/-- The part of a square integrable function far out, as an operator. -/
private def tailL (hs : Measurable s) (a : ℝ) : Lp W 2 T.volume →L[ℝ] Lp W 2 T.volume :=
  LinearMap.mkContinuous
    { toFun := tailLp hs a
      map_add' f g := by
        refine Lp.ext ?_
        filter_upwards [coeFn_tailLp hs a (f + g), coeFn_tailLp hs a f, coeFn_tailLp hs a g,
          Lp.coeFn_add f g, Lp.coeFn_add (tailLp hs a f) (tailLp hs a g)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, indicator_apply, indicator_apply, indicator_apply, h4]
        split_ifs
        · rfl
        · rw [add_zero]
      map_smul' c f := by
        refine Lp.ext ?_
        filter_upwards [coeFn_tailLp hs a (c • f), coeFn_tailLp hs a f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (tailLp hs a f)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, indicator_apply, indicator_apply, h3]
        split_ifs
        · rfl
        · rw [smul_zero] } 1 fun f => by
    rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_tailLp hs a f] with x h1
    rw [LinearMap.coe_mk, AddHom.coe_mk, h1]
    exact norm_indicator_le_norm_self _ _

omit [I.Boundaryless] in
/-- **Limits of operators of finite rank** are small far out. -/
theorem isSmallFarOut_of_mem_approximable (hU : U ∈ approximable F.jets (Lp W 2 T.volume)) :
    IsSmallFarOut hs U := fun ε hε => by
  refine .and ?_ ?_
  · obtain ⟨R, hR, hUR⟩ := (Metric.mem_closure_iff (α := F.jets →L[ℝ] Lp W 2 T.volume)).1 hU
      (ε / 2) (half_pos hε)
    have := mem_finiteRank_iff.1 hR
    filter_upwards [eventually_norm_le_of_mem hs (R.codRestrict R.range fun x => ⟨x, rfl⟩)
      (half_pos hε)] with a ha J hJ
    have h1 : ‖R J‖ ≤ ε / 2 * ‖J‖ := ha J hJ
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ ((dist_eq_norm U R).symm.trans_le hUR.le) J
    have h3 := norm_le_norm_sub_add (U J) (R J)
    rw [sub_apply] at h2
    linarith
  · exact eventually_norm_comp_le hU (A := tailL hs)
      (fun a => LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (fun f => tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_tailLp hs f)) hε

omit [I.Boundaryless] in
/-- **Operators which vanish off a compact set** are small far out. -/
theorem isSmallFarOut_of_isCompact (hc : Continuous s) {K : Set M} (hK : IsCompact K)
    (h0 : ∀ J ∈ F.supportedJets Kᶜ, U J = 0) (h1 : ∀ J, ∀ᵐ x ∂T.volume, x ∉ K → U J x = 0) :
    IsSmallFarOut hs U := fun ε hε => by
  obtain ⟨b, hb⟩ := hK.bddAbove_image hc.continuousOn
  filter_upwards [eventually_gt_atTop b] with a ha
  have h2 : K ⊆ {x | s x < a} := fun x hx => (hb (mem_image_of_mem s hx)).trans_lt ha
  refine ⟨fun J hJ => ?_, fun J => ?_⟩
  · rw [h0 J (MetricBundle.supportedJets_mono (compl_subset_compl.2 h2) hJ), norm_zero]
    positivity
  · have h3 : tailLp hs a (U J) = 0 := by
      refine Lp.ext ?_
      filter_upwards [coeFn_tailLp hs a (U J), h1 J, Lp.coeFn_zero W 2 T.volume] with x h3 h4 h5
      rw [h3, h5]
      exact indicator_apply_eq_zero.2 fun hx => h4 fun h6 => not_lt.2 (show a ≤ s x from hx) (h2 h6)
    rw [h3, norm_zero]
    positivity

end Far

section Neck

variable [SigmaCompactSpace M] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I' N] [MeasurableSpace N] [BorelSpace N] [SigmaCompactSpace N]
  [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : MetricBundle T V}
  {F' : MetricBundle T' V} {s : M → ℝ} {s' : N → ℝ} {r : ℝ}

omit [SigmaCompactSpace M] in
/-- A function changes only where the cut-off is not one if it stays on the manifold. -/
private theorem norm_cutLp_sub_le {j : OpenPartialHomeomorph M M} {δ : ℝ} {χ χ' : M → ℝ}
    (h : T.IsSharedCutoff T j δ χ χ') (hj : ∀ x, j x = x) (hs : Measurable s)
    (hχ : ∀ x, s x < r → χ x = 1) (f : Lp W 2 T.volume) :
    ‖h.cutLp W f - f‖ ≤ 2 * ‖tailLp hs r f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (h.cutLp W f) f, h.coeFn_cutLp f, coeFn_tailLp hs r f]
    with x h1 h2 h3
  rw [h1, h3, Pi.sub_apply, h2, hj]
  by_cases hx : r ≤ s x
  · rw [indicator_of_mem (by exact hx)]
    have h5 := mul_le_mul_of_nonneg_right (h.abs_le_left x) (norm_nonneg (f x))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith
  · rw [hχ x (not_le.1 hx), one_smul, sub_self, norm_zero]
    positivity

variable [T2Space M]

omit [SigmaCompactSpace M] in
/-- A section does not change where the cut-off is one if it stays on the manifold. -/
private theorem cutJets_sub_mem {j : OpenPartialHomeomorph M M} {δ : ℝ} {χ χ' : M → ℝ}
    (h : T.IsSharedCutoff T j δ χ χ') (hF : F.IsIdentification F j) (hj : ∀ x, j x = x)
    {K : Set M} (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) (J : F.jets) :
    h.cutJets hF J - J ∈ F.supportedJets Kᶜ := by
  rw [MetricBundle.mem_supportedJets, map_sub, map_sub, h.jetValue_cutJets]
  filter_upwards [h.coeFn_cutLp (F.jetValue J), h.coeFn_jetGradient_cutJets hF J,
    Lp.coeFn_sub (h.cutLp V (F.jetValue J)) (F.jetValue J),
    Lp.coeFn_sub (F.jetGradient (h.cutJets hF J)) (F.jetGradient J)] with x h1 h2 h3 h4 hx
  have h5 := hK x (not_not.1 hx)
  rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2, T.tensorDeriv_eq_zero h5, h5.self_of_nhds, hj]
  simp

variable {X : LongNeck T s T' s' T r} (hX : X.IsSelf) (hF : F.IsIdentification F X.left)
  (hF' : F'.IsIdentification F X.right)
include hX

omit [SigmaCompactSpace N] [SigmaCompactSpace M] in
private theorem cut_fst_sub_mem (J : F.jets) :
    ((X.pieces W hF hF').cut J).1 - J ∈ F.supportedJets {x | s x < r / 2}ᶜ :=
  cutJets_sub_mem X.isSharedCutoff hF hX.left_apply (fun _ hx => X.eventuallyEq_one hx) J

omit [SigmaCompactSpace N] [SigmaCompactSpace M] in
/-- Glueing changes a section over the manifold only far out. -/
theorem LongNeck.IsSelf.glue_sub_mem (v : F.jets × F'.jets) :
    (X.pieces W hF hF').glue v - v.1 ∈ F.supportedJets {x | s x < r / 2}ᶜ := by
  have h1 : (X.pieces W hF hF').glue v = X.isSharedCutoff.symm.cutJets hF.symm v.1 +
      X.swap.isSharedCutoff.symm.cutJets hF'.symm v.2 := rfl
  have h2 : (tsupport fun y => neckLeft (X.swap.time y / r)) ⊆ {x | s x < r / 2}ᶜ :=
    fun x hx hx' => notMem_tsupport_iff_eventuallyEq.2
      ((time_eventuallyEq_one hX hx').mono fun y => X.swap_eq_zero) hx
  rw [h1, add_sub_right_comm]
  exact add_mem (cutJets_sub_mem X.isSharedCutoff.symm hF.symm hX.left_symm_apply
    (fun _ => time_eventuallyEq_one hX) v.1) (MetricBundle.supportedJets_mono h2
      (X.swap.isSharedCutoff.symm.cutJets_mem_tsupport hF'.symm v.2))

omit [SigmaCompactSpace N] [SigmaCompactSpace M] in
private theorem norm_cutF_sub_le (hs : Measurable s) (w : Lp W 2 T.volume) :
    ‖(X.pieces W hF hF').cutF w - (w, 0)‖ ≤ 2 * ‖tailLp hs (r / 2) w‖ := by
  refine norm_prod_le_iff.2 ⟨norm_cutLp_sub_le X.isSharedCutoff hX.left_apply hs
    (fun x hx => (X.eventuallyEq_one hx).self_of_nhds) w, ?_⟩
  have h1 : ((X.pieces W hF hF').cutF w - (w, 0)).2 =
      X.swap.isSharedCutoff.cutLp W (tailLp hs (r / 2) w) := by
    refine (sub_zero (X.swap.isSharedCutoff.cutLp W w)).trans (Lp.ext ?_)
    filter_upwards [X.swap.isSharedCutoff.coeFn_cutLp w,
      X.swap.isSharedCutoff.coeFn_cutLp (tailLp hs (r / 2) w),
      X.swap.isSharedCutoff.toIsIdentification.ae_comp (coeFn_tailLp hs (r / 2) w)] with x h1 h2 h3
    rw [h1, h2]
    by_cases hx : neckLeft (s' x / r - 1) = 0
    · rw [hx, zero_smul, zero_smul]
    have hx' : x ∈ X.right.source := not_not.1 fun h => hx (X.swap.isSharedCutoff.eq_zero h)
    rw [h3 hx', indicator_of_mem]
    by_contra h4
    exact hx ((X.swap.isSharedCutoff.apply_eq x hx').symm.trans
      (X.swap_eq_zero (time_eventuallyEq_one hX (not_le.1 h4)).self_of_nhds))
  rw [h1]
  linarith [X.swap.isSharedCutoff.norm_cutLp_le (tailLp hs (r / 2) w),
    norm_nonneg (tailLp hs (r / 2) w)]

omit [SigmaCompactSpace N] [SigmaCompactSpace M] in
private theorem norm_glueF_sub_le (hs : Measurable s) (w : Lp W 2 T.volume) :
    ‖(X.pieces W hF hF').glueF (w, 0) - w‖ ≤ 2 * ‖tailLp hs (r / 2) w‖ := by
  have h1 : (X.pieces W hF hF').glueF (w, 0) = X.isSharedCutoff.symm.cutLp W w :=
    (congrArg (X.isSharedCutoff.symm.cutLp W w + ·)
      (map_zero (X.swap.isSharedCutoff.symm.cutLp W))).trans (add_zero _)
  rw [h1]
  exact norm_cutLp_sub_le X.isSharedCutoff.symm hX.left_symm_apply hs
    (fun x hx => (time_eventuallyEq_one hX hx).self_of_nhds) w

omit [SigmaCompactSpace N] in
/-- An operator which is small far out stays on the first half. -/
private theorem isSplit_of_small (hr : neckSlope ≤ r) (hs : Measurable s) {ε : ℝ}
    {U : F.jets →L[ℝ] Lp W 2 T.volume}
    (h : ∀ J ∈ F.supportedJets {x | s x < r / 2}ᶜ, ‖U J‖ ≤ ε * ‖J‖)
    (h' : ∀ J, ‖tailLp hs (r / 2) (U J)‖ ≤ ε * ‖J‖) (hε : 0 ≤ ε) :
    (X.pieces W hF hF').IsSplit U (U.prodMap 0) (2 * (5 * ε)) := by
  have hP := X.isBoundedBy_pieces (W := W) (hF' := hF) (hF'' := hF') hr
  have h1 {x y : F.jets} {c : ℝ} (hc : ‖x‖ ≤ 4 * c) (hc' : ‖y‖ ≤ c) :
      ε * ‖x - y‖ ≤ 5 * ε * c := by
    have h1 := mul_le_mul_of_nonneg_left ((norm_sub_le x y).trans (add_le_add hc hc')) hε
    linarith
  have h2 (J : F.jets) : 2 * ‖tailLp hs (r / 2) (U J)‖ ≤ 5 * ε * ‖J‖ := by
    have h3 := mul_nonneg hε (norm_nonneg J)
    linarith [h' J]
  exact isSplit_of_near (by positivity)
    (fun J => (h _ (cut_fst_sub_mem (W := W) hX hF hF' J)).trans
      (h1 ((norm_fst_le _).trans (hP.norm_cut J)) le_rfl))
    (fun v => (h _ (hX.glue_sub_mem (W := W) hF hF' v)).trans (h1 (hP.norm_glue v) (norm_fst_le v)))
    (fun J => (norm_cutF_sub_le hX hF hF' hs (U J)).trans (h2 J))
    fun J => (norm_glueF_sub_le hX hF hF' hs (U J)).trans (h2 J)

end Neck

variable [SigmaCompactSpace M] [T2Space M] {n : ℕ} {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
  {F : MetricBundle T V} {k : κ} {F' : MetricBundle (Φ k).frame.cylinder V}
  {U : F.jets →L[ℝ] Lp W 2 T.volume}

/-- **An operator which is small far out has the limit zero** at the ends. -/
theorem IsEndSystem.isSplitting_of_isSmallFarOut
    (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
    (hF : F'.IsIdentification F (Φ k).map)
    (hU : IsSmallFarOut (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous.measurable U) :
    IsSplitting atTop (h.pieces k W hF' hF) (fun _ => U) (U.prodMap 0) := fun ε hε => by
  have h2 : Tendsto (fun r : Ioi (0 : ℝ) => (r : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le
  filter_upwards [Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope,
    h2.eventually (hU (ε / 10) (by positivity))] with r hr ⟨h3, h4⟩
  refine (isSplit_of_small (X := h.neck k r.2) ⟨fun _ => rfl, fun _ => rfl⟩
    (h.isIdentification_neck_left k r.2 F) (h.isIdentification_neck_right k r.2 hF' hF) hr _ h3 h4
      (by positivity)).mono ?_
  linarith

end FurtherProofs.Orbifold
