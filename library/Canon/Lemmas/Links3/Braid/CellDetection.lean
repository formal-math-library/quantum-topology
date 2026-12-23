import Canon.Lemmas.Braid.Homological.Rel.CellTorsion

/-!
# Detection of lifted triangles of pairs of real numbers

A singular triangle of the Lawrence–Krammer cover that lies above the pairs `{x, y}` of real numbers
with `(x, y)` in a triangle of the plane has a class of infinite order modulo the complement of the
fibre over one point of the triangle.
-/

open Braid Braid.LKCover AlgebraicTopology Set

namespace Published3.LawrenceKrammer

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The smaller and the larger real part of the two points below a point of the cover. -/
noncomputable def realParts : C(LKCover P, ℝ × ℝ) where
  toFun z := (PairConfig.reMin P (proj P z), PairConfig.reMax P (proj P z))
  continuous_toFun := ((PairConfig.continuous_reMin P).comp (continuous_proj P)).prodMk
    ((PairConfig.continuous_reMax P).comp (continuous_proj P))

variable {P} in
/-- The real parts of the two points below a point of the cover above `{x, y}`. -/
theorem realParts_eq {w : LKCover P} {x y : Metric.closedBall (0 : ℂ) 1} {hx hy hxy}
    (h : proj P w = PairConfig.mk P x y hx hy hxy) :
    realParts P w = (min (x : ℂ).re (y : ℂ).re, max (x : ℂ).re (y : ℂ).re) :=
  congrArg (fun c => (PairConfig.reMin P c, PairConfig.reMax P c)) h

/-- **A linear form that detects a lifted triangle.**  The standard triangle has an inner point `b`
with the following property.  If a singular triangle `s` of the cover lies above the pairs of real
numbers that form a non-degenerate triangle of the plane, then an integral linear form on the
relative homology modulo the points that do not lie above the point of that triangle with the
barycentric coordinates `b` has the value `1` on the class of `s`. -/
theorem exists_linearMap_ofSimplex_eq_one :
    ∃ b : stdSimplex ℝ (Fin 3), (∀ i, b i ≠ 0) ∧
      ∀ (P : Finset (Metric.ball (0 : ℂ) 1)) (s : C(stdSimplex ℝ (Fin 3), LKCover P))
        (v : Fin 3 → ℝ × ℝ), triDet v ≠ 0 → (∀ l, realParts P (s l) = triPoint v l) →
        ∃ F : relativeHomology ℤ univ (realParts P ⁻¹' {triPoint v b}ᶜ) (subset_univ _) 2 →ₗ[ℤ] ℤ,
          F (relativeHomology.ofSimplex ℤ univ (realParts P ⁻¹' {triPoint v b}ᶜ)
            (subset_univ _) 2 s) = 1 := by
  obtain ⟨b, hb, h⟩ := relativeHomology.exists_linearMap_ofSimplex_eq_one.{0} 1
  refine ⟨b, hb, fun P s v hv hs => ?_⟩
  let f : C(LKCover P, Fin 2 → ℝ) := ⟨fun z => triCoord v (realParts P z), by
    have h1 : Continuous fun z => (realParts P z).1 := continuous_fst.comp (realParts P).continuous
    have h2 : Continuous fun z => (realParts P z).2 := continuous_snd.comp (realParts P).continuous
    refine continuous_pi fun i => ?_
    fin_cases i
    · show Continuous fun z => (((realParts P z).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
        ((realParts P z).2 - (v 0).2) * ((v 2).1 - (v 0).1)) / triDet v
      fun_prop
    · show Continuous fun z => (((v 1).1 - (v 0).1) * ((realParts P z).2 - (v 0).2) -
        ((v 1).2 - (v 0).2) * ((realParts P z).1 - (v 0).1)) / triDet v
      fun_prop⟩
  have hf (l : stdSimplex ℝ (Fin 3)) : f (s l) = simplexChart l := by
    show triCoord v (realParts P (s l)) = _
    rw [hs]
    exact triCoord_triPoint hv l.2.2
  have hfs : f.comp s = simplexChart := ContinuousMap.ext hf
  have hface (i : Fin 3) (x : stdSimplex ℝ (Fin 2)) :
      s (stdFace i x) ∈ realParts P ⁻¹' {triPoint v b}ᶜ := fun hx => by
    have h1 : triPoint v (stdFace i x) = triPoint v b := (hs _).symm.trans hx
    have h2 := (triCoord_triPoint hv (stdFace i x).2.2).symm.trans
      ((congrArg (triCoord v) h1).trans (triCoord_triPoint hv b.2.2))
    have e1 : (stdFace i x).1 1 = b.1 1 := congrFun h2 0
    have e2 : (stdFace i x).1 2 = b.1 2 := congrFun h2 1
    have s1 := (stdFace i x).2.2
    have s2 := b.2.2
    rw [Fin.sum_univ_three] at s1 s2
    have e0 : (stdFace i x).1 0 = b.1 0 := by linarith
    refine hb i ((?_ : (stdFace i x).1 i = b.1 i).symm.trans (stdFace_apply_self i x))
    fin_cases i
    exacts [e0, e1, e2]
  obtain ⟨F, hF, -⟩ := h s f univ (realParts P ⁻¹' {triPoint v b}ᶜ) isOpen_univ
    (fun _ => mem_univ _)
    (hfs ▸ isEmbedding_simplexChart) (by rw [hfs, hf]; exact range_simplexChart_mem_nhds hb)
    (isClosed_univ.inter (isClosed_singleton.preimage f.continuous))
    (disjoint_left.2 fun z hz hz' => hz (eq_triPoint_of_triCoord_eq hv b.2.2 (hz'.2.trans (hf b))))
    hface
  exact ⟨F, hF⟩

open TupleComplex

/-- **A class that covers a point once has infinite order.**  Let `Φ` lift a convex set `Q` of pairs
of real numbers to the cover, and let `c` be a chain of affine triangles of `Q` that consists of a
non-degenerate triangle `v` and of triangles that miss its point with the barycentric coordinates
`b`. If no point of `B` lies above that point, the class of `c` modulo `B` has infinite order. -/
theorem exists_forall_smul_ofAffineChain_eq_zero_imp :
    ∃ b : stdSimplex ℝ (Fin 3), (∀ i, 0 < b i) ∧
      ∀ {P : Finset (Metric.ball (0 : ℂ) 1)} {Q : Set (ℝ × ℝ)} (hQ : Convex ℝ Q)
        (Φ : C(Q, LKCover P)), (∀ z, realParts P (Φ z) = z) →
        ∀ {B : Set (LKCover P)} {c : Chain Q 3}, bdry Q 2 c ∈ thinChains hQ Φ B 1 →
        ∀ v : Fin 3 → Q, triDet (fun i => v i) ≠ 0 →
        (∀ w ∈ B, realParts P w ≠ ∑ i, b i • (v i : ℝ × ℝ)) →
        c - Finsupp.single v 1 ∈
          relAffineBoundaries hQ Φ (realParts P ⁻¹' {∑ i, b i • (v i : ℝ × ℝ)}ᶜ) 1 →
        ∀ k : ℤ, k • relativeHomology.ofAffineChain ℤ hQ univ B (subset_univ _) Φ 2 c = 0 →
          k = 0 := by
  obtain ⟨b, hb, h⟩ := exists_linearMap_ofSimplex_eq_one
  refine ⟨b, fun i => lt_of_le_of_ne (b.2.1 i) (hb i).symm,
    fun {P Q} hQ Φ hΦ B c hc v hv hB hr k hk => ?_⟩
  rw [← triPoint_eq_sum_smul] at hr hB
  obtain ⟨F, hF⟩ := h P (Φ.comp (affineSimplex hQ v)) (fun i => v i) hv fun l => by
    rw [triPoint_eq_sum_smul]
    exact (hΦ _).trans (affineSimplex_apply_coe hQ v l)
  have h1 := relativeHomology.map_ofAffineChain ℤ hQ (subset_univ B) (ContinuousMap.id _)
    (subset_univ (realParts P ⁻¹' {triPoint (fun i => (v i : ℝ × ℝ)) b}ᶜ)) (mapsTo_univ _ _)
    (fun w hw => hB w hw) (fun _ => mem_univ _) hc
  have h2 := (relativeHomology.ofAffineChain_eq_of_sub_mem ℤ hQ (subset_univ _) hr).trans
    (relativeHomology.ofAffineChain_single ℤ hQ (subset_univ _) (fun _ => mem_univ _) v)
  have h3 := congrArg F (h1.trans h2)
  rw [hF] at h3
  have h4 := congrArg (fun z => F ((relativeHomology.map ℤ (ContinuousMap.id _) (subset_univ B)
    (subset_univ (realParts P ⁻¹' {triPoint (fun i => (v i : ℝ × ℝ)) b}ᶜ)) (mapsTo_univ _ _)
    (fun w hw => hB w hw) 2).hom z)) hk
  simp only [map_zsmul, map_zero] at h4
  rw [h3] at h4
  simpa using h4

/-! ### The pairs near the ends of an edge -/

variable {n : ℕ} {ε : ℝ}

/-- The pairs of points near each other form a convex set. -/
theorem convex_sub_le (ε : ℝ) : Convex ℝ {z : ℝ × ℝ | z.2 - z.1 ≤ ε} :=
  (convex_Iic ε).linear_preimage (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ)

/-- The pairs with the first point near a given one form a convex set. -/
theorem convex_fst_abs_le (c ε : ℝ) : Convex ℝ {z : ℝ × ℝ | |z.1 - c| ≤ ε} := by
  have h : {z : ℝ × ℝ | |z.1 - c| ≤ ε} = LinearMap.fst ℝ ℝ ℝ ⁻¹' Metric.closedBall c ε := rfl
  rw [h]
  exact (convex_closedBall c ε).linear_preimage _

/-- The pairs with the second point near a given one form a convex set. -/
theorem convex_snd_abs_le (c ε : ℝ) : Convex ℝ {z : ℝ × ℝ | |z.2 - c| ≤ ε} := by
  have h : {z : ℝ × ℝ | |z.2 - c| ≤ ε} = LinearMap.snd ℝ ℝ ℝ ⁻¹' Metric.closedBall c ε := rfl
  rw [h]
  exact (convex_closedBall c ε).linear_preimage _

/-- A number moved to the right by at most `ε`. -/
theorem abs_add_sub_le {c e : ℝ} (he : e ∈ Icc 0 ε) : |c + e - c| ≤ ε := by
  rw [add_sub_cancel_left, abs_of_nonneg he.1]
  exact he.2

/-- A number moved to the left by at most `ε`. -/
theorem abs_sub_sub_le {c e : ℝ} (he : e ∈ Icc 0 ε) : |c - e - c| ≤ ε := by
  rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg he.1]
  exact he.2

/-- A pair of real numbers is near the ends when its numbers are at distance at most `ε` or one of
them is at distance at most `ε` from a standard puncture. -/
def IsNear (n : ℕ) (ε : ℝ) (z : ℝ × ℝ) : Prop :=
  z.2 - z.1 ≤ ε ∨ ∃ j : Fin n, |z.1 - standardCoord n j| ≤ ε ∨ |z.2 - standardCoord n j| ≤ ε

/-- A configuration of two points that are near each other, or of which one is near a puncture, lies
above a pair of real parts that is near the ends. -/
theorem isNear_realParts {w : LKCover (standardPunctures n)} {x y : Metric.closedBall (0 : ℂ) 1}
    {hx hy hxy} (h : proj _ w = PairConfig.mk _ x y hx hy hxy)
    (hd : dist x y ≤ ε ∨ ∃ p ∈ standardPunctures n, dist (x : ℂ) p ≤ ε ∨ dist (y : ℂ) p ≤ ε) :
    IsNear n ε (realParts _ w) := by
  have hre (z z' : ℂ) : |z.re - z'.re| ≤ dist z z' := by
    rw [Complex.dist_eq, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  rw [realParts_eq h]
  rcases hd with hd | ⟨p, hp, hd⟩
  · left
    rw [max_sub_min_eq_abs']
    exact (hre _ _).trans hd
  · obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 ⟨p, hp, rfl⟩
    have hj' : (p : ℂ).re = standardCoord n j := by rw [← hj, Complex.ofReal_re]
    refine Or.inr ⟨j, ?_⟩
    rw [← hj']
    have h1 := hre x p
    have h2 := hre y p
    rcases le_total (x : ℂ).re (y : ℂ).re with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact hd.imp h1.trans h2.trans
    · rw [min_eq_right h, max_eq_left h]
      exact hd.symm.imp h2.trans h1.trans

/-- A number between two neighbouring punctures, away from both, is away from all punctures. -/
theorem lt_abs_sub_standardCoord {a : ℕ} {x : ℝ} (h1 : standardCoord n a + ε < x)
    (h2 : x < standardCoord n (a + 1) - ε) (j : Fin n) : ε < |x - standardCoord n j| := by
  rcases Nat.lt_or_ge a j with h | h
  · have h3 := standardCoord_le_standardCoord n (Nat.succ_le_of_lt h)
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · have h3 := standardCoord_le_standardCoord n h
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- **The class of the triangle of the pairs of points of one edge has infinite order**, for any
lift of the triangle and modulo any set that lies above the pairs near the ends. -/
theorem smul_ofTriangle_eq_zero_imp {a : ℕ} (ha : a + 1 < n)
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3))
    {Q : Set (ℝ × ℝ)} (hQ : Convex ℝ Q) (Φ : C(Q, LKCover (standardPunctures n)))
    (hΦ : ∀ z, realParts _ (Φ z) = z) {B : Set (LKCover (standardPunctures n))}
    (hB : ∀ z : Q, IsNear n ε z → Φ z ∈ B) (hB' : ∀ w ∈ B, IsNear n ε (realParts _ w)) {u v w : Q}
    (hu : (u : ℝ × ℝ) = (standardCoord n a + ε, standardCoord n a + 2 * ε))
    (hv : (v : ℝ × ℝ) = (standardCoord n (a + 1) - 2 * ε, standardCoord n (a + 1) - ε))
    (hw : (w : ℝ × ℝ) = (standardCoord n a + ε, standardCoord n (a + 1) - ε)) {k : ℤ}
    (hk : k • relativeHomology.ofTriangle ℤ hQ univ B (subset_univ _) Φ u v w = 0) : k = 0 := by
  obtain ⟨b, hb, h⟩ := exists_forall_smul_ofAffineChain_eq_zero_imp
  have he : ε ∈ Icc 0 ε := ⟨hε.1.le, le_rfl⟩
  have h1 := standardCoord_succ n a
  have h2 := (lt_div_iff₀ three_pos).1 hε.2
  have hs := b.2.2
  rw [Fin.sum_univ_three] at hs
  have hs' : b 0 + b 1 + b 2 = 1 := hs
  have hd : 0 < standardCoord n (a + 1) - standardCoord n a - 3 * ε := by linarith
  rw [relativeHomology.ofTriangle_eq_ofAffineChain ℤ hQ _ (fun _ => mem_univ _)] at hk
  refine h hQ Φ hΦ (bdry_tri_mem_thinChains hQ ?_ ?_ ?_) ![u, v, w] ?_ (fun z hz e => ?_) ?_ k hk
  · refine SegmentMapsTo.of_convex (convex_sub_le ε) ?_ ?_ fun z hz => hB z (Or.inl hz)
    · rw [hu, mem_ofPred_eq]
      linarith
    · rw [hv, mem_ofPred_eq]
      linarith
  · refine SegmentMapsTo.of_convex (convex_snd_abs_le (standardCoord n (a + 1)) ε) ?_ ?_
      fun z hz => hB z (Or.inr ⟨⟨a + 1, ha⟩, Or.inr hz⟩)
    · rw [hv]
      exact abs_sub_sub_le he
    · rw [hw]
      exact abs_sub_sub_le he
  · refine SegmentMapsTo.of_convex (convex_fst_abs_le (standardCoord n a) ε) ?_ ?_
      fun z hz => hB z (Or.inr ⟨⟨a, by omega⟩, Or.inl hz⟩)
    · rw [hu]
      exact abs_add_sub_le he
    · rw [hw]
      exact abs_add_sub_le he
  · have hdet : triDet (fun i => (![u, v, w] i : ℝ × ℝ)) =
        (standardCoord n (a + 1) - standardCoord n a - 3 * ε) ^ 2 := by
      show ((v : ℝ × ℝ).1 - (u : ℝ × ℝ).1) * ((w : ℝ × ℝ).2 - (u : ℝ × ℝ).2) -
        ((v : ℝ × ℝ).2 - (u : ℝ × ℝ).2) * ((w : ℝ × ℝ).1 - (u : ℝ × ℝ).1) = _
      rw [hu, hv, hw]
      ring
    rw [hdet]
    exact pow_ne_zero 2 hd.ne'
  · have e1 := hB' z hz
    have e2 : realParts _ z = (standardCoord n a + ε +
        b 1 * (standardCoord n (a + 1) - standardCoord n a - 3 * ε), standardCoord n (a + 1) - ε -
          b 0 * (standardCoord n (a + 1) - standardCoord n a - 3 * ε)) := by
      rw [e, Fin.sum_univ_three]
      show b 0 • (u : ℝ × ℝ) + b 1 • (v : ℝ × ℝ) + b 2 • (w : ℝ × ℝ) = _
      rw [hu, hv, hw]
      have h0 : b 2 = 1 - b 0 - b 1 := by linarith
      rw [h0]
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    rw [e2] at e1
    have p0 := mul_pos (hb 0) hd
    have p1 := mul_pos (hb 1) hd
    have p2 := mul_pos (hb 2) hd
    have p3 : b 0 * (standardCoord n (a + 1) - standardCoord n a - 3 * ε) +
        b 1 * (standardCoord n (a + 1) - standardCoord n a - 3 * ε) +
        b 2 * (standardCoord n (a + 1) - standardCoord n a - 3 * ε) =
      standardCoord n (a + 1) - standardCoord n a - 3 * ε := by
      rw [← add_mul, ← add_mul, hs', one_mul]
    have p4 := hε.1
    rcases e1 with e1 | ⟨j, e1 | e1⟩ <;> simp only at e1
    · linarith
    · exact absurd e1 (lt_abs_sub_standardCoord (a := a) (by linarith) (by linarith) j).not_ge
    · exact absurd e1 (lt_abs_sub_standardCoord (a := a) (by linarith) (by linarith) j).not_ge
  · rw [sub_eq_zero.2 rfl]
    exact Submodule.zero_mem _

/-- **The class of the rectangle of the pairs of points of two edges has infinite order**, for any
lift of the rectangle and modulo any set that lies above the pairs near the ends. -/
theorem smul_ofSquare_eq_zero_imp {a c : ℕ} (hac : a < c) (hc : c + 1 < n)
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) {Q : Set (ℝ × ℝ)} (hQ : Convex ℝ Q)
    (Φ : C(Q, LKCover (standardPunctures n))) (hΦ : ∀ z, realParts _ (Φ z) = z)
    {B : Set (LKCover (standardPunctures n))} (hB : ∀ z : Q, IsNear n ε z → Φ z ∈ B)
    (hB' : ∀ w ∈ B, IsNear n ε (realParts _ w)) {u v w t : Q}
    (hu : (u : ℝ × ℝ) = (standardCoord n a + ε, standardCoord n c + ε))
    (hv : (v : ℝ × ℝ) = (standardCoord n (a + 1) - ε, standardCoord n c + ε))
    (hw : (w : ℝ × ℝ) = (standardCoord n (a + 1) - ε, standardCoord n (c + 1) - ε))
    (ht : (t : ℝ × ℝ) = (standardCoord n a + ε, standardCoord n (c + 1) - ε)) {k : ℤ}
    (hk : k • relativeHomology.ofSquare ℤ hQ univ B (subset_univ _) Φ u v w t = 0) : k = 0 := by
  obtain ⟨b, hb, h⟩ := exists_forall_smul_ofAffineChain_eq_zero_imp
  have he : ε ∈ Icc 0 ε := ⟨hε.1.le, le_rfl⟩
  have h1 := standardCoord_succ n a
  have h1' := standardCoord_succ n c
  have h2 := (lt_div_iff₀ three_pos).1 hε.2
  have h3 := standardCoord_le_standardCoord n (Nat.succ_le_of_lt hac)
  have h4 := hε.1
  have hs : b 0 + b 1 + b 2 = 1 := (Fin.sum_univ_three b.1).symm.trans b.2.2
  have h0 : b 0 = 1 - b 1 - b 2 := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = 2 / ((n : ℝ) + 1) - 2 * ε := ⟨_, rfl⟩
  have hd : 0 < D := by linarith
  have p0 := mul_pos (hb 0) hd
  have p1 := mul_pos (hb 1) hd
  have p2 := mul_pos (hb 2) hd
  have p3 : b 0 * D + b 1 * D + b 2 * D = D := by rw [← add_mul, ← add_mul, hs, one_mul]
  have hpt : ∑ i, b i • (![u, v, w] i : ℝ × ℝ) =
      (standardCoord n a + ε + (b 1 * D + b 2 * D), standardCoord n c + ε + b 2 * D) := by
    rw [Fin.sum_univ_three]
    show b 0 • (u : ℝ × ℝ) + b 1 • (v : ℝ × ℝ) + b 2 • (w : ℝ × ℝ) = _
    rw [hu, hv, hw, h0, h1, h1', hD]
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  refine h hQ Φ hΦ (bdry_quad_mem_thinChains hQ ?_ ?_ ?_ ?_) ![u, v, w] ?_ (fun z hz e => ?_) ?_
    k hk
  · refine SegmentMapsTo.of_convex (convex_snd_abs_le (standardCoord n c) ε) ?_ ?_
      fun z hz => hB z (Or.inr ⟨⟨c, by omega⟩, Or.inr hz⟩)
    · rw [hu]
      exact abs_add_sub_le he
    · rw [hv]
      exact abs_add_sub_le he
  · refine SegmentMapsTo.of_convex (convex_fst_abs_le (standardCoord n (a + 1)) ε) ?_ ?_
      fun z hz => hB z (Or.inr ⟨⟨a + 1, by omega⟩, Or.inl hz⟩)
    · rw [hv]
      exact abs_sub_sub_le he
    · rw [hw]
      exact abs_sub_sub_le he
  · refine SegmentMapsTo.of_convex (convex_snd_abs_le (standardCoord n (c + 1)) ε) ?_ ?_
      fun z hz => hB z (Or.inr ⟨⟨c + 1, hc⟩, Or.inr hz⟩)
    · rw [hw]
      exact abs_sub_sub_le he
    · rw [ht]
      exact abs_sub_sub_le he
  · refine SegmentMapsTo.of_convex (convex_fst_abs_le (standardCoord n a) ε) ?_ ?_
      fun z hz => hB z (Or.inr ⟨⟨a, by omega⟩, Or.inl hz⟩)
    · rw [hu]
      exact abs_add_sub_le he
    · rw [ht]
      exact abs_add_sub_le he
  · have hdet : triDet (fun i => (![u, v, w] i : ℝ × ℝ)) = D ^ 2 := by
      show ((v : ℝ × ℝ).1 - (u : ℝ × ℝ).1) * ((w : ℝ × ℝ).2 - (u : ℝ × ℝ).2) -
        ((v : ℝ × ℝ).2 - (u : ℝ × ℝ).2) * ((w : ℝ × ℝ).1 - (u : ℝ × ℝ).1) = _
      rw [hu, hv, hw, h1, h1', hD]
      ring
    rw [hdet]
    exact pow_ne_zero 2 hd.ne'
  · have e1 := hB' z hz
    rw [e, hpt] at e1
    rcases e1 with e1 | ⟨j, e1 | e1⟩ <;> simp only at e1
    · linarith
    · exact absurd e1 (lt_abs_sub_standardCoord (a := a) (by linarith) (by linarith) j).not_ge
    · exact absurd e1 (lt_abs_sub_standardCoord (a := c) (by linarith) (by linarith) j).not_ge
  · rw [show quad u v w t - Finsupp.single ![u, v, w] 1 = tri u w t from add_sub_cancel_left _ _]
    have hK : Convex ℝ {z : ℝ × ℝ | z.1 - z.2 ≤ standardCoord n a - standardCoord n c} :=
      (convex_Iic _).linear_preimage (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ)
    refine single_mem_relAffineBoundaries (AffineMapsTo.of_convex hK (fun i => ?_) fun z hz => ?_) 1
    · fin_cases i
      · show (u : ℝ × ℝ).1 - (u : ℝ × ℝ).2 ≤ _
        rw [hu]
        linarith
      · show (w : ℝ × ℝ).1 - (w : ℝ × ℝ).2 ≤ _
        rw [hw]
        linarith
      · show (t : ℝ × ℝ).1 - (t : ℝ × ℝ).2 ≤ _
        rw [ht]
        linarith
    · refine fun e => ?_
      have e' : (z : ℝ × ℝ) = _ := (hΦ z).symm.trans (Eq.trans e hpt)
      rw [e', mem_ofPred_eq] at hz
      linarith

end Published3.LawrenceKrammer
