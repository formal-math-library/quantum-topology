/-
Two crossings of a closed curve with a surface are removed.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CurvePieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LocalChange

/-!
# Two crossings are removed

A closed curve is made of straight lines next to a surface.  Two of the lines are cut and turned
back on either side of the surface.

## Main results

* `FurtherProofs.InstantonKnot.exists_turned_pair`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

/-- A smooth function that is negative at zero, `1` off an interval, and regular where it
vanishes. -/
private theorem exists_turn : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ t, 1 ≤ |t| → μ t = 1) ∧
    (∀ t, μ t ≤ 1) ∧ μ 0 < 0 ∧ ∀ t, μ t = 0 → deriv μ t ≠ 0 := by
  let σ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t ^ 2 - 1)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h0 (t : ℝ) (ht : 2 * t ^ 2 ≤ 1) : σ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)
  have h1 (t : ℝ) : 0 ≤ σ t ∧ σ t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h2 (t : ℝ) (ht : 1 ≤ |t|) : σ t = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs t])
  refine ⟨fun t => σ t + (1 - σ t) * (t ^ 2 - 1 / 4), by fun_prop, fun t ht => by simp [h2 t ht],
    fun t => ?_, by norm_num [h0 0 (by norm_num)], fun t ht => ?_⟩
  · rcases le_total 1 |t| with h | h
    · simp [h2 t h]
    · have h3 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
      nlinarith [(h1 t).1, (h1 t).2]
  · have h3 : 2 * t ^ 2 < 1 := by
      by_contra! h3
      have h4 := h1 t
      nlinarith [mul_nonneg (sub_nonneg.2 h4.2) (show 0 ≤ t ^ 2 - 1 / 2 by linarith)]
    have h4 : (fun t => σ t + (1 - σ t) * (t ^ 2 - 1 / 4)) =ᶠ[𝓝 t] fun t => t ^ 2 - 1 / 4 := by
      filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (show t ∈ {t : ℝ | 2 * t ^ 2 < 1} from h3)] with s hs
      simp [h0 s (le_of_lt hs)]
    have h5 : t ^ 2 - 1 / 4 = 0 := h4.eq_of_nhds.symm.trans ht
    have h6 : HasDerivAt (fun t : ℝ => t ^ 2 - 1 / 4) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const (1 / 4)
    rw [h4.deriv_eq, h6.deriv]
    rintro h7
    obtain rfl : t = 0 := by linarith
    norm_num at h5

/-- The curve that turns back on either side of the plane. -/
private theorem isCurveAt_turn {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (h0 : ∀ t, μ t = 0 → deriv μ t ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : IsCurveAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 1 = 0 ∧ p.1 0 ^ 2 = μ p.2} p := by
  let f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ × ℝ := fun p => (p.1 1, p.1 0 ^ 2 - μ p.2)
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have h1 (p) : f p = 0 ↔ p.1 1 = 0 ∧ p.1 0 ^ 2 = μ p.2 := by
    simp [f, Prod.ext_iff, sub_eq_zero]
  by_cases hp : f p = 0
  · refine .inr ⟨f, hf.contMDiff.contMDiffAt, ?_, .of_forall fun p => (h1 p).symm⟩
    let L (i : Fin 2) : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (.fst ℝ _ _)
    have h2 := (hasDerivAt_pow 2 (p.1 0)).comp_hasFDerivAt p (L 0).hasFDerivAt
    have h3 := (hμ.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt
    have h4 : HasFDerivAt f _ p := (L 1).hasFDerivAt.prodMk (h2.sub h3)
    have key (a b x t : ℝ) (h : 2 * p.1 0 * x - deriv μ p.2 * t = b) :
        fderiv ℝ f p (!₂[x, a], t) = (a, b) := by
      rw [h4.fderiv]
      refine Prod.ext rfl ?_
      rw [← h]
      change ((2 : ℕ) * p.1 0 ^ (2 - 1)) * x - deriv μ p.2 * t = _
      norm_num
    rw [mfderiv_eq_fderiv]
    rintro ⟨a, b⟩
    by_cases h5 : p.1 0 = 0
    · have h6 := h0 p.2 (by simpa [h5] using ((h1 p).1 hp).2.symm)
      exact ⟨_, key a b 0 (-b / deriv μ p.2) (by field_simp; ring)⟩
    · exact ⟨_, key a b (b / (2 * p.1 0)) 0 (by field_simp; ring)⟩
  · left
    filter_upwards [hf.continuous.continuousAt.eventually_ne hp] with q hq h
    exact hq ((h1 q).2 h)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [ConnectedSpace S]

/-- The two points of the plane. -/
private theorem pair_iff (y : EuclideanSpace ℝ (Fin 2)) :
    y 1 = 0 ∧ y 0 ^ 2 = 1 ↔ y = !₂[1, 0] ∨ y = !₂[-1, 0] := by
  refine ⟨fun h => (sq_eq_one_iff.1 h.2).imp (fun h' => ?_) fun h' => ?_, ?_⟩
  · ext j
    fin_cases j
    exacts [h', h.1]
  · ext j
    fin_cases j
    exacts [h', h.1]
  · rintro (rfl | rfl) <;> norm_num

/-- Two points of a finite subset of a surface in the plane of a chart. -/
private theorem exists_chart_pair {P : Set S} (hP : P.Finite) {p q : S} (hp : p ∈ P) (hq : q ∈ P)
    (hpq : p ≠ q) : ∃ e : EuclideanSpace ℝ (Fin 2) → S, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e ∧
      Injective e ∧ e !₂[1, 0] = p ∧ e !₂[-1, 0] = q ∧
        ∀ y, ‖y‖ < 3 → (e y ∈ P ↔ y = !₂[1, 0] ∨ y = !₂[-1, 0]) := by
  obtain ⟨i, hi, hi', rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) p
  obtain ⟨R, hR, hRP⟩ := Metric.eventually_nhds_iff.1
    (hi.contMDiff.continuous.continuousAt.eventually
      ((hP.subset (sdiff_subset (t := {i 0}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  have hRP' (z : EuclideanSpace ℝ (Fin 2)) (hz : ‖z‖ < R) : i z ∈ P ↔ z = 0 := by
    refine ⟨fun h => hi' (by_contra fun h' => ?_), fun h => h ▸ hp⟩
    exact hRP (by simpa using hz) ⟨h, h'⟩
  have ha : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp [EuclideanSpace.norm_eq]
  obtain ⟨c, rfl⟩ : ∃ c, R = 5 * c := ⟨R / 5, by ring⟩
  have hc : 0 < c := by linarith
  let D : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    { toFun y := c • (y - !₂[1, 0])
      invFun y := c⁻¹ • y + !₂[1, 0]
      left_inv y := by simp [smul_smul, hc.ne']
      right_inv y := by simp [smul_smul, hc.ne']
      contMDiff_toFun := ContDiff.contMDiff (by fun_prop)
      contMDiff_invFun := ContDiff.contMDiff
        ((contDiff_id.const_smul c⁻¹).add contDiff_const) }
  have hDy (y) : D y = c • (y - !₂[1, 0]) := rfl
  have hD (y) (hy : ‖y‖ < 3) : ‖D y‖ < 5 * c := by
    have := norm_sub_le y !₂[1, 0]
    rw [hDy, norm_smul, Real.norm_of_nonneg hc.le]
    nlinarith
  have hD1 : D !₂[1, 0] = 0 := by simp [hDy]
  have hb : ‖(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp [EuclideanSpace.norm_eq]
  have hab : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 0] := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) 0
    norm_num at this
  have hbP : i (D !₂[-1, 0]) ∉ P := fun h =>
    hab (D.injective (((hRP' _ (hD _ (by rw [hb]; norm_num))).1 h).trans hD1.symm))
  obtain ⟨φ, hφ, -, hφP, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_finite (I := 𝓡 2)
    (by simp) isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (hP.subset (sdiff_subset (t := {q}))) (a := i (D !₂[-1, 0])) (b := q)
    ⟨trivial, fun h => hbP h.1⟩ ⟨trivial, fun h => h.2 rfl⟩
  have h1 : φ (i (D !₂[1, 0])) = i 0 := by
    rw [hD1]
    exact hφP _ ⟨hp, hpq⟩
  refine ⟨φ ∘ i ∘ D, φ.isLocalDiffeomorph.comp (hi.comp D.isLocalDiffeomorph),
    φ.injective.comp (hi'.comp D.injective), h1, hφ, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases h2 : φ (i (D y)) = q
    · exact .inr (D.injective (hi' (φ.injective (h2.trans hφ.symm))))
    · have h3 : i (D y) = φ (i (D y)) := φ.injective (hφP _ ⟨h, h2⟩).symm
      exact .inl (D.injective (((hRP' _ (hD y hy)).1 (h3 ▸ h)).trans hD1.symm))
  · rcases h with rfl | rfl
    exacts [mem_of_eq_of_mem h1 hp, mem_of_eq_of_mem hφ hq]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {w : Set N} {n : ℕ}
  {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {u : S × ℝ → N}

/-- **Two crossings are removed**: a closed curve of straight lines next to a surface has the class
modulo two of a closed curve without two of the lines. -/
theorem IsCircles.exists_turned_pair (hc : IsCircles w c)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) (hi : Injective u) {P : Set S}
    (hP : P.Finite) (hw : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, u (s, t) ∈ w ↔ s ∈ P) {p q : S} (hp : p ∈ P)
    (hq : q ∈ P) (hpq : p ≠ q) :
    ∃ (v : Set N) (m : ℕ) (b : Fin m → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles v b ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, u (s, t) ∈ v ↔ s ∈ P \ {p, q}) ∧
        (∀ x ∉ range u, x ∈ v ↔ x ∈ w) ∧
          ∀ (ρ : PathTransport N ℤˣ) (ε : ℤˣ), HasSign ρ w ε → HasSign ρ v ε := by
  obtain ⟨e, he, hei, rfl, rfl, heP⟩ := exists_chart_pair hP hp hq hpq
  obtain ⟨μ, hμ, hμ1, hμ2, hμ0, hμr⟩ := exists_turn
  obtain ⟨η, hη, hηw⟩ := Metric.eventually_nhds_iff.1 hw
  let F : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (η / 2) (by positivity))
  let B : EuclideanSpace ℝ (Fin 2) × ℝ → N := u ∘ Prod.map e F
  have hB : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) ∞ B := by
    have h := hu.comp (he.prodMap F.toDiffeomorph.isLocalDiffeomorph)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hBi : Injective B := hi.comp (hei.prodMap F.injective)
  let Γ := {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 1 = 0 ∧ p.1 0 ^ 2 = μ p.2}
  let K : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := closedBall 0 2 ×ˢ Icc (-1) 1
  let D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := ball 0 3 ×ˢ Ioo (-2) 2
  let v : Set N := {x | x ∈ B '' (Γ ∩ K) ∨ x ∈ w ∧ x ∉ B '' K}
  have hK : IsClosed (B '' K) :=
    (((isCompact_closedBall 0 2).prod isCompact_Icc).image hB.contMDiff.continuous).isClosed
  have hKD : K ⊆ D := prod_mono (closedBall_subset_ball (by norm_num))
    (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hD : IsOpen D := isOpen_ball.prod isOpen_Ioo
  have h1 (x) (hx : x ∉ B '' K) : x ∈ v ↔ x ∈ w :=
    ⟨fun h => (h.resolve_left fun h => hx (image_mono inter_subset_right h)).1,
      fun h => .inr ⟨h, hx⟩⟩
  have h2 (x) (hx : x ∈ D) : B x ∈ v ↔ x ∈ Γ := by
    have h3 : B x ∈ w ↔ x.1 1 = 0 ∧ x.1 0 ^ 2 = 1 := by
      rw [pair_iff, ← heP _ (by simpa using hx.1)]
      refine hηw (y := F x.2) ?_ _
      have h4 : |x.2| < 2 := abs_lt.2 hx.2
      have h5 : F x.2 = η / 2 * x.2 := rfl
      rw [dist_zero_right, h5, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      nlinarith
    change B x ∈ B '' (Γ ∩ K) ∨ B x ∈ w ∧ B x ∉ B '' K ↔ _
    rw [hBi.mem_set_image, hBi.mem_set_image, h3]
    by_cases h4 : 1 ≤ |x.2|
    · change (x.1 1 = 0 ∧ x.1 0 ^ 2 = μ x.2) ∧ x ∈ K ∨ _ ↔ x.1 1 = 0 ∧ x.1 0 ^ 2 = μ x.2
      rw [hμ1 _ h4]
      tauto
    · have h5 (h : x.1 1 = 0) (h' : x.1 0 ^ 2 ≤ 1) : x ∈ K := by
        refine ⟨?_, abs_le.1 (not_le.1 h4).le⟩
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, h]
        exact Real.sqrt_le_iff.2 (by norm_num; linarith)
      exact ⟨fun h => h.elim And.left fun h => absurd (h5 h.1.1 h.1.2.le) h.2,
        fun h => .inl ⟨h, h5 h.1 (h.2.trans_le (hμ2 _))⟩⟩
  have h3 (x) : IsCurveAt (𝓡 3) v x := by
    by_cases hx : x ∈ B '' K
    · obtain ⟨x, hx, rfl⟩ := hx
      exact (isCurveAt_turn hμ hμr x).of_isLocalDiffeomorphAt (hB x)
        (eventually_of_mem (hD.mem_nhds (hKD hx)) h2)
    · exact (hc.isCurveAt x).congr (eventually_of_mem (hK.isOpen_compl.mem_nhds hx) h1)
  obtain ⟨m, b, hb⟩ := exists_isCircles_of_isCurveAt h3
  refine ⟨v, m, b, hb, ?_, fun x hx => h1 x fun ⟨p, _, h⟩ => hx ⟨_, h⟩, fun ρ ε h => ?_⟩
  · have h4 : Tendsto F.symm (𝓝 0) (𝓝 0) := by
      simpa using F.symm.continuous.tendsto 0
    filter_upwards [hw, h4.eventually (hμ.continuous.continuousAt.eventually_lt_const hμ0),
      h4.eventually (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1) 1 by simp))] with t ht ht' ht1 s
    by_cases hs : s ∈ e '' closedBall 0 2
    · obtain ⟨y, hy, rfl⟩ := hs
      have h5 : u (e y, t) = B (y, F.symm t) := by simp [B]
      rw [h5, h2 (y, F.symm t) (hKD ⟨hy, ht1.1.le, ht1.2.le⟩)]
      refine iff_of_false (fun h => ?_) fun h => ?_
      · exact ((sq_nonneg (y 0)).trans_eq h.2).not_gt ht'
      · have h6 := mem_ball_zero_iff.1 (closedBall_subset_ball (ε₂ := 3) (by norm_num) hy)
        exact h.2 (((heP y h6).1 h.1).imp (congrArg e) (congrArg e))
    · have h5 (a : ℝ) (ha : a ^ 2 = 1) : s ≠ e !₂[a, 0] := fun h =>
        hs ⟨_, by simp [EuclideanSpace.norm_eq, ha], h.symm⟩
      rw [h1 _ fun ⟨x, hx, h⟩ => hs ⟨x.1, hx.1, congrArg Prod.fst (hi h)⟩, ht]
      exact ⟨fun h => ⟨h, fun h' => h'.elim (h5 _ (by norm_num)) (h5 _ (by norm_num))⟩, And.left⟩
  · have : ContractibleSpace D := ((convex_ball 0 3).prod (convex_Ioo _ _)).contractibleSpace
      ⟨0, by simp [D]⟩
    have := (hB.isLocalHomeomorph.isOpenEmbedding_of_injective hBi).isEmbedding.homeomorphImage D
    have := this.symm.contractibleSpace
    exact h.of_simplyConnectedSpace hc hb (hB.isOpenMap _ hD) hK (image_mono hKD) h1

/-- Pairs of crossings of a straight curve are removed. -/
theorem IsCircles.exists_odd_straight (hc : IsCircles w c)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) (hi : Injective u) {P : Set S}
    (hw : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, u (s, t) ∈ w ↔ s ∈ P) (hP : Odd P.ncard) :
    ∃ (v : Set N) (m : ℕ) (b : Fin m → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) (p : S), IsCircles v b ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, u (s, t) ∈ v ↔ s = p) ∧ (∀ x ∉ range u, x ∈ v ↔ x ∈ w) ∧
        ∀ (ρ : PathTransport N ℤˣ) (ε : ℤˣ), HasSign ρ w ε → HasSign ρ v ε := by
  obtain ⟨k, hk⟩ := hP
  induction k generalizing w n P with
  | zero =>
    obtain ⟨p, rfl⟩ := ncard_eq_one.1 hk
    exact ⟨w, n, c, p, hc, hw, fun _ _ => .rfl, fun _ _ h => h⟩
  | succ k ih =>
    have hP : P.Finite := finite_of_ncard_pos (by omega)
    obtain ⟨p, hp, q, hq, hpq⟩ := (one_lt_ncard hP).1 (by omega)
    obtain ⟨v, m, b, hb, hv, hx, h1⟩ := hc.exists_turned_pair hu hi hP hw hp hq hpq
    obtain ⟨v', m', b', r, hb', hv', hx', h2⟩ := ih hb hv (by
      have h3 := ncard_sdiff (pair_subset hp hq) (toFinite _)
      rw [ncard_pair hpq] at h3
      omega)
    exact ⟨v', m', b', r, hb', hv', fun x h => (hx' x h).trans (hx x h),
      fun ρ ε h => h2 ρ ε (h1 ρ ε h)⟩

end FurtherProofs.InstantonKnot

end
