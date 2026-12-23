/-
A map of a closure to the circle that turns outside a copy of the sutured manifold.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Signed
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Proofs.Rates
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SideCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Context
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The sutured manifold as a side of a closure

A closure of a sutured manifold `M` contains `M` as a side `0 ≤ k`.  The angle of the closure turns
outside of it.  It is squeezed to a smooth map to the circle that is near `-1` on the side.

## Main definitions

* `MonopoleKnot.Sides.IsSide`: such a side and such a map.

## Main results

* `MonopoleKnot.Sides.exists_squeeze`: the squeezed map.
* `MonopoleKnot.Sides.exists_isSide`: a closure of `M` has `M` as a side.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open Manifold (halfLineCoord halfLineMk halfLineMap)
open Sutured (SuturedManifold)
open Canon.Sutured (rateAlong turnRate)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

section Collar

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- A collar has a multiple of its depth for which all points up to the depth `2` lie in a given
neighbourhood of the boundary. -/
theorem exists_scaled_collar (K : BoundaryCollar M) {V : Set M} (hV : IsOpen V)
    (hb : (𝓡∂ 3).boundary M ⊆ V) : ∃ δ > 0, ∃ K' : BoundaryCollar M,
      (∀ t, 0 ≤ t → ∀ m, K'.lift (t, m) = K.lift (δ * t, m)) ∧
        ∀ t ∈ Icc (0 : ℝ) 2, ∀ m, K'.lift (t, m) ∈ V := by
  have hbc : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨u, v, hu, -, h0, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_univ (X := (𝓡∂ 3).boundary M)) (hV.preimage K.continuous_lift) (by
      rintro ⟨_, m⟩ ⟨rfl, -⟩
      rw [mem_preimage, K.lift_zero]
      exact hb m.2)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (h0 rfl)
  have hδ : 0 < ε / 3 := by linarith
  let φ : ℝ → ℝ := fun t => ε / 3 * t
  have hφ0 : φ 0 = 0 := mul_zero _
  have hφm : StrictMono φ := fun a b h => mul_lt_mul_of_pos_left h hδ
  have hφd : ∀ t, 0 < deriv φ t := fun t => by
    rwa [show deriv φ t = ε / 3 from ((hasDerivAt_id t).const_mul (ε / 3)).deriv.trans (mul_one _)]
  have hs : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (Prod.map (halfLineMap φ) (id : (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M)) :=
    Manifold.isLocalDiffeomorph_prodMap_halfLineMap (contDiff_const.mul contDiff_id) hφd hφ0
  have hmap : ∀ {t : ℝ}, 0 ≤ t → halfLineMap φ (halfLineMk t) = halfLineMk (φ t) := fun ht =>
    Manifold.halfLineMap_mk φ ht
  let K' : BoundaryCollar M := {
    toFun := K.toFun ∘ Prod.map (halfLineMap φ) id
    isLocalDiffeomorph := fun q => (hs q).comp _ _ (K.isLocalDiffeomorph _)
    isOpenEmbedding := K.isOpenEmbedding.comp (IsOpenEmbedding.of_continuous_injective_isOpenMap
      hs.contMDiff.continuous ((Manifold.injective_halfLineMap hφm hφ0).prodMap injective_id)
      hs.isOpenMap)
    apply_zero := fun x => by
      rw [comp_apply, Prod.map_apply, hmap le_rfl, hφ0, id, K.apply_zero]
    isInteriorPoint := fun t x ht => K.isInteriorPoint _ _ (by
      rw [← Manifold.halfLineMk_coord t, hmap ht.le, Manifold.halfLineCoord_mk_of_nonneg
        (mul_pos hδ ht).le]
      exact mul_pos hδ ht) }
  have hK : ∀ t, 0 ≤ t → ∀ m, K'.lift (t, m) = K.lift (ε / 3 * t, m) := fun t ht m =>
    congrArg K.toFun (Prod.ext (hmap ht) rfl)
  refine ⟨ε / 3, hδ, K', hK, fun t ht m => ?_⟩
  rw [hK t ht.1]
  exact huv ⟨hεu (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (mul_nonneg hδ.le ht.1)]
    nlinarith [ht.2]), hv trivial⟩

end Collar

section Squeeze

open Complex ComplexConjugate PropertyP

/-- For the parameter `0` the map `cutMap` is constant off `1`. -/
theorem cutMap_zero_zero {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : cutMap 0 0 z = -1 := by
  have h2 : cutRoot 0 0 z = z - 1 := by simp [cutRoot]
  have h3 : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num
  rw [cutMap, h2, div_eq_iff (ofReal_ne_zero.2 (normSq_eq_zero.not.2 (sub_ne_zero.2 h1))),
    ← mul_conj, map_sub, map_one]
  linear_combination (z - 1) * h3

/-- The map `cutMap` is smooth where its root does not vanish. -/
theorem contDiffAt_cutMap_of_ne {c : ℝ} {z : ℂ} (h : cutRoot 0 c z ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => cutMap 0 q.1 q.2) (c, z) := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℂ => cutRoot 0 q.1 q.2 :=
    contDiff_cutRoot.comp (contDiff_const.prodMk contDiff_id)
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => conj q.2 := conjCLE.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => (normSq (cutRoot 0 q.1 q.2) : ℂ) := by
    simp_rw [← mul_conj]
    exact h0.mul (conjCLE.contDiff.comp h0)
  simp only [cutMap, div_eq_mul_inv]
  exact ((h0.pow 2).mul h1).contDiffAt.mul (ContDiffAt.inv h2.contDiffAt
    (ofReal_ne_zero.2 (normSq_eq_zero.not.2 h)))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [CompactSpace N] {k : N → ℝ} {T : N → ℂ}

/-- **Squeezing on a side.**  A map to the circle that is not `1` on the side `0 ≤ k` and smooth for
`k < 1` becomes smooth everywhere and near `-1` on the side.  For `k < 1 / 4` it changes by a change
of the parameter of the circle. -/
theorem exists_squeeze (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hn : ∀ y, ‖T y‖ = 1)
    (hT : ∀ y, k y < 1 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ T y) (h1 : ∀ y, 0 ≤ k y → T y ≠ 1) :
    ∃ F : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F ∧ (∀ y, ‖F y‖ = 1) ∧ (∀ y, 0 ≤ k y → (F y).re < 0) ∧
      (∀ y, F y = 1 ↔ T y = 1) ∧ (∀ y, ∃ r ≥ 0, (F y).im = r * (T y).im) ∧
      (∃ c > 0, ∀ y, k y < 1 / 4 → F y = cutMap 0 c (T y)) ∧
      ∀ y, k y < 1 / 4 → ∃ r > 0, (F y).im = r * (T y).im ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
        turnRate (fun _ => v) F y = r * turnRate (fun _ => v) T y := by
  have hkc := hk.continuous
  obtain ⟨a, ha, hak⟩ : ∃ a > 0, ∀ y, 0 ≤ k y → k y ≤ 3 / 4 → a ≤ normSq (T y - 1) := by
    have hc : IsCompact {y | 0 ≤ k y ∧ k y ≤ 3 / 4} :=
      ((isClosed_le continuous_const hkc).inter (isClosed_le hkc continuous_const)).isCompact
    obtain ⟨a, ha, h2⟩ := hc.exists_forall_le' (f := fun y => normSq (T y - 1)) (a := 0)
      (fun y hy => (continuous_normSq.continuousAt.comp
        ((hT y (by linarith [hy.2])).continuousAt.sub continuousAt_const)).continuousWithinAt)
      fun y hy => normSq_pos.2 (sub_ne_zero.2 (h1 y hy.1))
    exact ⟨a, ha, fun y h3 h4 => h2 y ⟨h3, h4⟩⟩
  obtain ⟨c₀, hc₀, hca⟩ : ∃ c₀ > 0, 4 * c₀ ^ 2 < a := by
    refine ⟨min 1 (a / 8), by positivity, ?_⟩
    nlinarith [min_le_left 1 (a / 8), min_le_right 1 (a / 8), lt_min one_pos (by positivity :
      0 < a / 8)]
  let c : N → ℝ := fun y => c₀ * Real.smoothTransition (3 / 2 - 2 * k y)
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))).contMDiff.comp hk
  have hc0 : ∀ y, 0 ≤ c y ∧ c y ≤ c₀ := fun y =>
    ⟨mul_nonneg hc₀.le (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right hc₀.le (Real.smoothTransition.le_one _)⟩
  have hcout : ∀ y, k y < 1 / 4 → c y = c₀ := fun y hy => by
    simp only [c, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 / 2 - 2 * k y by linarith),
      mul_one]
  have hcin : ∀ y, 3 / 4 ≤ k y → c y = 0 := fun y hy => by
    simp only [c, Real.smoothTransition.zero_of_nonpos (show 3 / 2 - 2 * k y ≤ 0 by linarith),
      mul_zero]
  have hpos : ∀ y, c y = 0 → T y ≠ 1 := fun y hy => h1 y (by
    by_contra! h2
    exact hc₀.ne' ((hcout y (by linarith)).symm.trans hy))
  have hroot : ∀ y, cutRoot 0 (c y) (T y) ≠ 0 := fun y => by
    rcases (hc0 y).1.eq_or_lt with h2 | h2
    · rw [← h2]
      simpa [cutRoot] using sub_ne_zero.2 (hpos y h2.symm)
    · exact cutRoot_ne_zero h2 (hn y)
  have hnorm : ∀ y, 0 < normSq (cutRoot 0 (c y) (T y)) := fun y => normSq_pos.2 (hroot y)
  have him : ∀ y, (cutMap 0 (c y) (T y)).im =
      4 * c y / normSq (cutRoot 0 (c y) (T y)) * (T y).im := fun y => by
    rw [im_cutMap (hn y)]
    ring
  have hr : ∀ y, (cutMap 0 (c y) (T y)).re = (-normSq (T y - 1) + 2 * c y ^ 2 * (1 + (T y).re)) /
      normSq (cutRoot 0 (c y) (T y)) := fun y => by
    rw [re_cutMap (hn y)]
    ring
  refine ⟨fun y => cutMap 0 (c y) (T y), fun y => ?_, fun y => ?_, fun y hy => ?_, fun y => ?_,
    fun y => ⟨_, div_nonneg (mul_nonneg zero_le_four (hc0 y).1) (hnorm y).le, him y⟩,
    ⟨c₀, hc₀, fun y hy => congrArg (cutMap 0 · (T y)) (hcout y hy)⟩,
    fun y hy => ⟨4 * c y / normSq (cutRoot 0 (c y) (T y)), ?_, him y, fun v => ?_⟩⟩
  · rcases lt_or_ge (k y) 1 with h2 | h2
    · exact (contDiffAt_cutMap_of_ne (hroot y)).contMDiffAt.comp (f := fun y => (c y, T y)) y
        ((hc y).prodMk_space (hT y h2))
    · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hkc.continuousAt.eventually_const_lt (show 3 / 4 < k y by linarith)] with z hz
      rw [hcin z hz.le]
      exact cutMap_zero_zero (hn z) (h1 z (by linarith))
  · rcases (hc0 y).1.eq_or_lt with h2 | h2
    · simp only [← h2, cutMap_zero_zero (hn y) (hpos y h2.symm), norm_neg, norm_one]
    · exact norm_cutMap h2 (hn y)
  · rw [hr]
    refine div_neg_of_neg_of_pos ?_ (hnorm y)
    rcases le_total (k y) (3 / 4) with h2 | h2
    · have h3 := hak y hy h2
      have h4 : (T y).re ≤ 1 := (re_le_norm _).trans_eq (hn y)
      nlinarith [mul_self_le_mul_self (hc0 y).1 (hc0 y).2, sq_nonneg (c y)]
    · rw [hcin y h2]
      simpa using sub_ne_zero.2 (h1 y hy)
  · refine ⟨fun h2 => ?_, fun h2 => Complex.ext ?_ ?_⟩
    · have h3 := congrArg re h2
      rw [hr, one_re, div_eq_one_iff_eq (hnorm y).ne', normSq_cutRoot (hn y)] at h3
      exact sub_eq_zero.1 (normSq_eq_zero.1 (by linarith))
    · rw [hr, one_re, div_eq_one_iff_eq (hnorm y).ne', normSq_cutRoot (hn y), h2]
      simp
    · rw [him, h2, one_im, mul_zero]
  · rw [hcout y hy]
    exact div_pos (by positivity) (hcout y hy ▸ hnorm y)
  · have h2 : rateAlong (fun _ => v) c y = 0 := by
      have h3 : c =ᶠ[𝓝 y] fun _ => c₀ :=
        (hkc.continuousAt.eventually_lt_const hy).mono hcout
      rw [rateAlong, h3.mfderiv_eq, mfderiv_const]
      rfl
    have h3 := turnRate_cutMap (X := fun _ => v) (p := fun _ => 0) (c := c) (x := y)
      mdifferentiableAt_const (hc.mdifferentiableAt (by simp))
      ((hT y (by linarith)).mdifferentiableAt (by simp)) (by rw [hcout y hy]; exact hc₀)
      (Eventually.of_forall hn)
    rw [h3, h2, Canon.Sutured.rateAlong_const]
    ring

end Squeeze

section Side

open Complex PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S}

/-- The velocity of a curve. -/
theorem exists_velocity {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {κ : ℝ → N} (hκ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) κ 0) : ∃ v : EuclideanSpace ℝ (Fin 3),
      (∀ {T : N → ℂ} {a : ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) T (κ 0) → ‖T (κ 0)‖ = 1 →
        (∀ᶠ t in 𝓝 0, T (κ t) = exp ((a * t : ℝ) * I) * T (κ 0)) →
          turnRate (fun _ => v) T (κ 0) = a) ∧
      ∀ {k : N → ℝ} {a : ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (κ 0) →
        HasDerivAt (fun t => k (κ t)) a 0 → rateAlong (fun _ => v) k (κ 0) = a := by
  have hexp : ∀ {u : ℝ → ℝ} {a : ℝ}, HasDerivAt u a 0 →
      HasDerivAt (fun t => exp (u t * I)) (a * I * exp (u 0 * I)) 0 := fun hu => by
    simpa [mul_comm] using (hu.ofReal_comp.mul_const I).cexp
  obtain ⟨v, hv⟩ := MonopoleKnot.exists_turnRate_eq hκ
  refine ⟨v, fun {T a} hT hn he => hv hT hn ?_, fun {k a} hk ha => ?_⟩
  · refine HasDerivAt.congr_of_eventuallyEq ?_ he
    simpa using (hexp ((hasDerivAt_id (0 : ℝ)).const_mul a)).mul_const (T (κ 0))
  · rw [← turnRate_exp hk]
    refine hv ?_ (norm_exp_ofReal_mul_I _) (hexp ha)
    exact (((ofRealCLM.contDiff (n := ∞)).mul contDiff_const).cexp.contMDiff.mdifferentiableAt
      (by simp)).comp (g := fun t : ℝ => exp (t * I)) _ hk

/-- The side `0 ≤ k` of a closure is `M` beyond the depth `δ`.  The map `F` turns outside it, where
it is the angle of the closure up to a change of the parameter of the circle. -/
structure IsSide (S : Seam B E E' h) (k : S.Y → ℝ) (F : S.Y → ℂ) (δ : ℝ) : Prop
    extends TurnsOutside k F where
  pos : 0 < δ
  mem_outer : ∀ y, k y < 0 → y ∈ outer S
  height_of_notMem : ∀ y ∉ (fun m => S.jW (B.jA m)) '' (𝓡∂ 3).interior M, k y < 0
  height_lift : ∀ t, 0 < t → ∀ m, k (S.jW (B.jA (K.lift (t, m)))) < 0 ↔ t < δ
  eq_one_iff : ∀ y, F y = 1 ↔ turn S y = 1
  exists_im_eq : ∀ y, ∃ r ≥ 0, (F y).im = r * (turn S y).im
  exists_cutMap : ∃ c > 0, ∀ y, k y < 0 → F y = cutMap 0 c (turn S y)
  exists_rates : ∀ y, k y < 0 → ∃ r > 0, (F y).im = r * (turn S y).im ∧
    ∀ v : EuclideanSpace ℝ (Fin 3),
      turnRate (fun _ => v) F y = r * turnRate (fun _ => v) (turn S) y

/-- **A closure of `M` has `M` as a side**, outside of which a map to the circle turns. -/
theorem exists_isSide (S : Seam B E E' h) [CompactSpace S.Y] (hT : γ.tori = ∅) :
    ∃ (k s : S.Y → ℝ) (e : M → S.Y) (F : S.Y → ℂ) (δ : ℝ), IsSide S k F δ ∧
      γ.IsSideCopy S.orientation k s e ∧
      ∀ y, k y = 0 → (0 < s y ↔ (F y).im < 0) ∧ (s y = 0 ↔ (F y).im = 0) := by
  have hmid : ∀ x : E.S, ((0, x) : ℝ × E.S) ∈ bandOpens E.S := fun x =>
    mem_bandOpens.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨δ, hδ, K', hK, hKV⟩ := exists_scaled_collar K
    ((isOpen_outer S).preimage (S.continuous_inclM hT)) fun m hm => inclM_mem_outer S hT hm
  let j : M → S.Y := fun m => S.jW (B.jA m)
  obtain ⟨k, s, e, hk, he, h1, h2, h3, h4⟩ := exists_isSideCopy (γ := γ) (oY := S.orientation) K' hT
    (j := j) (fun m hm => (B.isLocalDiffeomorphAt_jA m hm).comp _ _ (S.isLocalDiffeomorph_jW _))
    (fun a ha b hb e => B.injOn_jA ha hb (S.isOpenEmbedding_jW.injective e))
    fun m hm => (S.preserves_jW _).comp (B.preservesAt_jA m hm)
      ((S.isLocalDiffeomorph_jW _).contMDiffAt.mdifferentiableAt (by simp))
      ((B.isLocalDiffeomorphAt_jA m hm).contMDiffAt.mdifferentiableAt (by simp))
  have hcol : ∀ m ∈ (𝓡∂ 3).interior M, m ∈ range K'.toFun → ∃ t > 0, ∃ m', K'.lift (t, m') = m := by
    rintro _ hm ⟨⟨p, m⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ halfLineMk t = p :=
      ⟨_, Manifold.halfLineCoord_nonneg p, Manifold.halfLineMk_coord p⟩
    refine ⟨t, ht.lt_of_ne fun e => ?_, m, rfl⟩
    subst e
    exact ((𝓡∂ 3).disjoint_interior_boundary (M := M)).ne_of_mem hm m.2 (K'.apply_zero m)
  have hlev : ∀ x, 0 < x → ∀ m, k (S.jW (B.jA (K.lift (x, m)))) = sideLevel (x / δ) :=
    fun x hx m => by
      have h5 := h1 (x / δ) (div_pos hx hδ) m
      rwa [hK _ (div_pos hx hδ).le, mul_div_cancel₀ _ hδ.ne'] at h5
  -- outside the band and the product piece the side is reached
  have hout : ∀ y, k y < 1 → y ∈ outer S := fun y hy => by
    rcases S.cover y with ⟨w, rfl⟩ | ⟨x, rfl⟩
    swap
    · exact Or.inl ⟨_, hmid x, rfl⟩
    rcases B.cover w with ⟨m, hm, rfl⟩ | ⟨q, hq, rfl⟩
    swap
    · exact Or.inr ⟨q, hq, rfl⟩
    by_cases hmr : m ∈ range K'.toFun
    · obtain ⟨t, ht, m, rfl⟩ := hcol m hm hmr
      rw [← S.inclM_interior hm]
      refine hKV t ⟨ht.le, not_lt.1 fun h5 => hy.ne ?_⟩ m
      exact (h1 t ht m).trans (sideLevel_of_ge (by linarith))
    · exact absurd (h2 m hm hmr) hy.ne
  obtain ⟨F, hF, hn, hre, hF1, him, ⟨c, hc, hFc⟩, hr⟩ := exists_squeeze hk.contMDiff (norm_turn S)
    (fun y hy => contMDiffAt_turn S (hout y hy)) fun y hy h5 => by
      obtain ⟨x, rfl⟩ := (turn_eq_one_iff S).1 h5
      rw [h3 _ fun ⟨m, _, e⟩ => S.jS_zero_ne _ _ e.symm] at hy
      norm_num at hy
  -- the edge
  have hedge : ∀ y, k y = 0 → ∃ m κ W θ, IsLine S δ m κ W θ ∧ κ 0 = y ∧
      s y = γ.boundaryCoordinate m := fun y hy => by
    by_cases hyj : y ∈ j '' (𝓡∂ 3).interior M
    swap
    · rw [h3 y hyj] at hy
      norm_num at hy
    obtain ⟨m, hm, rfl⟩ := hyj
    by_cases hmr : m ∈ range K'.toFun
    swap
    · rw [h2 m hm hmr] at hy
      norm_num at hy
    obtain ⟨t, ht, m, rfl⟩ := hcol m hm hmr
    rw [h1 t ht] at hy
    obtain rfl : t = 1 := by
      rcases lt_trichotomy t 1 with h5 | h5 | h5
      · exact absurd hy ((sideLevel_sign t).1 h5).ne
      · exact h5
      · exact absurd hy ((sideLevel_sign t).2 h5).ne'
    have h5 : j (K'.lift (1, m)) = S.jW (B.jA (K.lift (δ, m))) := by
      rw [hK 1 zero_le_one, mul_one]
    obtain ⟨κ, W, θ, hL⟩ := exists_isLine S hδ (m := m) (hout _ (by
      rw [← h5, h1 1 one_pos, hy]
      exact one_pos))
    exact ⟨m, κ, W, θ, hL, hL.apply_zero.trans h5.symm, (h4 m).1 ▸ (h4 m).2⟩
  refine ⟨k, s, e, F, δ, ⟨⟨hk, hF, hn, hre, fun y hy => ?_⟩, hδ, fun y hy => hout y (by linarith),
    fun y hy => ?_, fun t ht m => ?_, hF1, him, ⟨c, hc, fun y hy => hFc y (by linarith)⟩,
    fun y hy => hr y (by linarith)⟩, he, fun y hy => ?_⟩
  · obtain ⟨r, hr0, hri, hrt⟩ := hr y (by linarith)
    have hd := (contMDiffAt_turn S (hout y (by linarith))).mdifferentiableAt (n := ∞) (by simp)
    rcases hy.eq_or_lt with hy | hy
    · obtain ⟨m, κ, W, θ, hL, rfl, -⟩ := hedge y hy
      have hW := hL.pos
      have hsin := Real.sin_pos_of_pos_of_lt_pi hL.mem_Ioo.1 hL.mem_Ioo.2
      obtain ⟨l, hl0, hl⟩ : ∃ l > 0, l * W = r * δ * Real.sin θ :=
        ⟨r * δ * Real.sin θ / W, by positivity, div_mul_cancel₀ _ hW.ne'⟩
      have hlt : Tendsto (fun t : ℝ => l * t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_mul l).tendsto 0
      obtain ⟨v, hv, hv'⟩ := exists_velocity (κ := fun t => κ (l * t))
        ((hL.contMDiffAt.comp_of_eq (f := fun t : ℝ => l * t)
          (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt (mul_zero l)).mdifferentiableAt
            (by simp))
      simp only [mul_zero] at hv hv'
      refine ⟨v, ?_, fun _ => ?_⟩
      · rw [hrt, hv (a := 2 * l) hd (norm_turn S _)]
        · positivity
        filter_upwards [hlt.eventually hL.eventually_turn] with t ht
        rw [ht, hL.eventually_turn.self_of_nhds, ← exp_add]
        push_cast
        ring_nf
      · have h5 : HasDerivAt (fun t => 2 * (W * Real.sin (θ - l * t) / δ - 1))
            (2 * (W * (Real.cos θ * -l) / δ)) 0 := by
          have h6 : HasDerivAt (fun t => θ - l * t) (-l) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_mul l).const_sub θ
          simpa using (((h6.sin.const_mul W).div_const δ).sub_const 1).const_mul 2
        have h6 : ∀ᶠ t in 𝓝 0, W * Real.sin (θ - l * t) / δ ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
          refine ContinuousAt.eventually_mem (f := fun t => W * Real.sin (θ - l * t) / δ)
            (Continuous.continuousAt (by fun_prop)) (Icc_mem_nhds ?_ ?_) <;>
          · rw [mul_zero, sub_zero, hL.mul_sin, div_self hδ.ne']
            norm_num
        rw [hv' (hk.contMDiff.mdifferentiableAt (by simp)) (h5.congr_of_eventuallyEq ?_), hri,
          hL.im_turn]
        · field_simp
          linear_combination -Real.cos θ * hl
        · filter_upwards [hlt.eventually hL.eventually_exists, h6] with t ⟨m', ht⟩ ht'
          rw [ht, hlev _ ?_ m', sideLevel_of_mem ht']
          have h7 := ht'.1
          rw [le_div_iff₀ hδ] at h7
          linarith
    · obtain ⟨κ, hκ, rfl, hκt⟩ := exists_line S (hout y (by linarith))
      obtain ⟨v, hv, -⟩ := exists_velocity (hκ.mdifferentiableAt (by simp))
      refine ⟨v, ?_, fun h5 => absurd h5 hy.ne⟩
      rw [hrt, hv hd (norm_turn S _) hκt]
      positivity
  · rw [h3 y hy]
    norm_num
  · rw [hlev t ht]
    refine ⟨fun h5 => ?_, fun h5 => (sideLevel_sign _).1 ((div_lt_one hδ).2 h5)⟩
    by_contra! h6
    rcases h6.eq_or_lt with rfl | h6
    · rw [div_self hδ.ne', sideLevel_of_mem (by norm_num)] at h5
      norm_num at h5
    · exact ((sideLevel_sign _).2 ((one_lt_div hδ).2 h6)).not_gt h5
  · obtain ⟨m, κ, W, θ, hL, rfl, hs⟩ := hedge y hy
    obtain ⟨r, hr0, hri, -⟩ := hr (κ 0) (by linarith)
    have h5 : 0 < 2 * r * Real.sin θ := by
      have := Real.sin_pos_of_pos_of_lt_pi hL.mem_Ioo.1 hL.mem_Ioo.2
      positivity
    have h6 : (F (κ 0)).im = -(2 * r * Real.sin θ * Real.cos θ) := by
      rw [hri, hL.im_turn]
      ring
    rw [h6, hs, ← sign_eq_one_iff, ← sign_eq_zero_iff, ← hL.sign_cos, sign_eq_one_iff,
      sign_eq_zero_iff, neg_lt_zero, neg_eq_zero, mul_pos_iff_of_pos_left h5, mul_eq_zero,
      or_iff_right h5.ne']
    exact ⟨Iff.rfl, Iff.rfl⟩

end Side

end FurtherProofs.MonopoleKnot.Sides
