/-
Moving a flat edge along a free simple polygon.
-/
import Canon.Lemmas.Knot.FlatEdgeTranslate

/-!
# The journey of a flat edge along a polygon

A flat edge of a closed set `F` at the first vertex of a simple polygon, whose segments meet `F`
only there, is moved along the polygon by a family of diffeomorphisms
(`Knot.IsFlatEdge.exists_journey`). Each step moves the edge along one segment
(`Knot.IsFlatEdge.exists_translate`) and then jogs it by a small multiple of `-W`, so that the
moved set stays away from the rest of the polygon.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n : ℕ}

/-! ### Positive distances and half-planes -/

/-- A diffeomorphism that is the identity off `N` maps a set `F` into `F ∪ N`. -/
private theorem image_subset_union_of_fix
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
        {F N : Set (EuclideanSpace ℝ (Fin 3))}
    (hΦ : ∀ x ∉ N, Φ x = x) : Φ '' F ⊆ F ∪ N := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxN : x ∈ N
  · refine Or.inr (by_contra fun hy => ?_)
    have h : Φ x = x := Φ.injective (hΦ _ hy)
    rw [h] at hy
    exact hy hxN
  · rw [hΦ x hxN]
    exact Or.inl hx

/-- The image of a closed set under a diffeomorphism is closed. -/
private theorem isClosed_image_diffeo
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
        {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F) :
    IsClosed (Φ '' F) :=
  Φ.toHomeomorph.isClosed_image.2 hF

/-- Segments are compact. -/
private theorem isCompact_segment' (a b : EuclideanSpace ℝ (Fin 3)) : IsCompact (segment ℝ a b) :=
    by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- A compact set that misses a closed set is at positive distance from it. -/
private theorem exists_pos_le_dist {K C : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hC : IsClosed C)
    (hKC : ∀ x ∈ K, x ∉ C) : ∃ ε > 0, ∀ x ∈ K, ∀ y ∈ C, ε ≤ dist x y := by
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hK hC (disjoint_left.2 hKC)
  refine ⟨r, hr, fun x hx y hy => ?_⟩
  have := h x hx y hy
  rw [edist_dist] at this
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 (by simpa using this.le)

/-- Finitely many segments that miss a closed set are at positive distance from it. -/
private theorem exists_pos_le_dist_segments {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C)
    (A B : ℕ → EuclideanSpace ℝ (Fin 3)) (M : ℕ)
    (h : ∀ k < M, ∀ x ∈ segment ℝ (A k) (B k), x ∉ C) :
    ∃ ε > 0, ∀ k < M, ∀ x ∈ segment ℝ (A k) (B k), ∀ y ∈ C, ε ≤ dist x y := by
  induction M with
  | zero => exact ⟨1, one_pos, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ M ih =>
    obtain ⟨ε, hε, h1⟩ := ih fun k hk => h k (hk.trans M.lt_succ_self)
    obtain ⟨ε', hε', h2⟩ := exists_pos_le_dist (isCompact_segment' (A M) (B M)) hC
      (h M M.lt_succ_self)
    refine ⟨min ε ε', lt_min hε hε', fun k hk x hx y hy => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact (min_le_left _ _).trans (h1 k hk x hx y hy)
    · exact (min_le_right _ _).trans (h2 x hx y hy)

/-- A point lies on a translated segment if and only if its translate lies on the segment. -/
private theorem mem_segment_sub_iff (a b w x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ segment ℝ (a - w) (b - w) ↔ x + w ∈ segment ℝ a b := by
  rw [← mem_segment_translate ℝ w, add_sub_cancel, add_sub_cancel, add_comm]

/-- The zero vector lies in every half-plane through the origin. -/
private theorem zero_mem_halfPlane (T W : EuclideanSpace ℝ (Fin 3)) : (0 : EuclideanSpace ℝ (Fin 3))
    ∈ halfPlane 0 T W :=
  ⟨0, 0, le_rfl, by simp⟩

/-- If a positive multiple of `x` has a non-negative `W`-coefficient in the plane of `T` and `W`,
then `x` lies in the half-plane through the origin. -/
private theorem mem_halfPlane_of_pos_smul {T W x : EuclideanSpace ℝ (Fin 3)} {s a b : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a)
    (e : s • x = a • W + b • T) : x ∈ halfPlane 0 T W :=
  ⟨a / s, b / s, div_nonneg ha hs.le, by
    rw [zero_add, div_eq_inv_mul, div_eq_inv_mul, ← smul_smul, ← smul_smul, ← smul_add, ← e,
      smul_smul, inv_mul_cancel₀ hs.ne', one_smul]⟩

/-- The `W`-coefficient of a vanishing combination of the orthonormal vectors `W`, `T` is zero. -/
private theorem coeff_eq_zero_of_combination {T W : EuclideanSpace ℝ (Fin 3)} (hW : ‖W‖ = 1)
    (hTW : inner ℝ T W = 0)
    {a b : ℝ} (e : a • W + b • T = 0) : a = 0 := by
  have h := congrArg (fun v => inner ℝ v W) e
  simpa [inner_add_left, inner_smul_left, hTW, hW] using h

/-! ### One step: a segment and a jog -/

/-- The choice of the jog: a length `δ₀` and a radius `r` such that the polygon from the second
vertex on, pushed by `-δ₀ • W`, stays away from `F`, from `D`, from the first segment and, except
for its first segment, from the ball about the second vertex. -/
private theorem exists_jog {F D : Set (EuclideanSpace ℝ (Fin 3))} {T W : EuclideanSpace ℝ (Fin 3)}
    (hW : ‖W‖ = 1) (N : ℕ) (V : ℕ → EuclideanSpace ℝ (Fin 3))
    (hF : IsClosed F) (hD : IsClosed D)
    (hfree : ∀ k ≤ N + 1, ∀ x ∈ segment ℝ (V k) (V (k + 1)), x ∈ F → x = V 0)
    (hsimple : ∀ k l, k < l → l ≤ N + 1 → ∀ x ∈ segment ℝ (V k) (V (k + 1)),
      x ∈ segment ℝ (V l) (V (l + 1)) → l = k + 1 ∧ x = V l)
    (hdir : ∀ k ≤ N + 1, V (k + 1) - V k ∉ halfPlane 0 T W)
    (hgen : ∀ k < N + 1, ∀ s σ : ℝ, 0 ≤ s → 0 ≤ σ →
      s • (V (k + 2) - V (k + 1)) + σ • (V (k + 1) - V k) ≠ W)
    (hPD : ∀ k < N + 1, ∀ x ∈ segment ℝ (V k) (V (k + 1)), x ∉ D) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ r : ℝ, 0 < δ₀ ∧ δ₀ < η ∧ 0 < r ∧
      (∀ y ∈ F ∪ D, 2 * δ₀ < dist (V 1) y) ∧
      (∀ k ≤ N, ∀ x ∈ segment ℝ (V (k + 1) - δ₀ • W) (V (k + 2) - δ₀ • W), x ∉ F) ∧
      (∀ k < N, ∀ x ∈ segment ℝ (V (k + 1) - δ₀ • W) (V (k + 2) - δ₀ • W), x ∉ D) ∧
      (∀ k ≤ N, 1 ≤ k → ∀ x ∈ segment ℝ (V (k + 1) - δ₀ • W) (V (k + 2) - δ₀ • W),
        2 * δ₀ ≤ dist x (V 1)) ∧
      (∀ k ≤ N, ∀ x ∈ segment ℝ (V (k + 1) - δ₀ • W) (V (k + 2) - δ₀ • W),
        ∀ y ∈ segment ℝ (V 0) (V 1), r ≤ dist x y) ∧
      ∀ x ∈ D, ∀ y ∈ segment ℝ (V 0) (V 1), r ≤ dist x y := by
  have h01 : V 1 ≠ V 0 := fun h0 => hdir 0 (Nat.zero_le _) (by
    rw [zero_add, h0, sub_self]
    exact zero_mem_halfPlane T W)
  have hV0 : V 0 ∈ segment ℝ (V 0) (V 1) := left_mem_segment ℝ _ _
  have hV1 : V 1 ∈ segment ℝ (V 0) (V 1) := right_mem_segment ℝ _ _
  have hS₀ : IsClosed (segment ℝ (V 0) (V 1)) := (isCompact_segment' _ _).isClosed
  -- the segments after the first one miss `F`
  have hSF : ∀ k < N + 1, ∀ x ∈ segment ℝ (V (k + 1)) (V (k + 2)), x ∉ F := by
    intro k hk x hx hxF
    have hx0 := hfree (k + 1) (by omega) x hx hxF
    rw [hx0] at hx
    obtain ⟨hk1, h2⟩ := hsimple 0 (k + 1) (Nat.succ_pos k) (by omega) (V 0) hV0 hx
    have hk0 : k = 0 := by omega
    subst hk0
    exact h01 h2.symm
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_le_dist_segments hF (fun k => V (k + 1))
    (fun k => V (k + 2)) (N + 1) hSF
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_le_dist_segments hD (fun k => V (k + 1))
    (fun k => V (k + 2)) N fun k hk => hPD (k + 1) (by omega)
  obtain ⟨ε₃, hε₃, h3⟩ := exists_pos_le_dist_segments hS₀ (fun k => V (k + 2))
    (fun k => V (k + 3)) N fun k hk x hx hx0 => by
      have := (hsimple 0 (k + 2) (by omega) (by omega) x hx0 hx).1
      omega
  obtain ⟨ε₄, hε₄, h4⟩ := exists_pos_le_dist (K := {V 1}) isCompact_singleton (hF.union hD) (by
    rintro x rfl (hx | hx)
    · exact h01 (hfree 0 (Nat.zero_le _) _ hV1 hx)
    · exact hPD 0 (Nat.succ_pos N) _ hV1 hx)
  obtain ⟨δ₀, hδ₀, hδη, hδ1, hδ2, hδ3, hδ4⟩ :
      ∃ δ₀ > 0, δ₀ < η ∧ δ₀ < ε₁ ∧ δ₀ < ε₂ ∧ 3 * δ₀ < ε₃ ∧ 2 * δ₀ < ε₄ := by
    have hm : 0 < min η (min ε₁ (min ε₂ (min ε₃ ε₄))) :=
      lt_min hη (lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)))
    have hmη := min_le_left η (min ε₁ (min ε₂ (min ε₃ ε₄)))
    have hm' := min_le_right η (min ε₁ (min ε₂ (min ε₃ ε₄)))
    have hm1 := min_le_left ε₁ (min ε₂ (min ε₃ ε₄))
    have hm1' := min_le_right ε₁ (min ε₂ (min ε₃ ε₄))
    have hm2 := min_le_left ε₂ (min ε₃ ε₄)
    have hm2' := min_le_right ε₂ (min ε₃ ε₄)
    have hm3 := min_le_left ε₃ ε₄
    have hm4 := min_le_right ε₃ ε₄
    exact ⟨min η (min ε₁ (min ε₂ (min ε₃ ε₄))) / 4, by positivity, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  have hdist : ∀ x : EuclideanSpace ℝ (Fin 3), dist (x + δ₀ • W) x = δ₀ := fun x => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hW, mul_one, Real.norm_of_nonneg hδ₀.le]
  -- the pushed polygon misses the first segment
  have hS : ∀ k < N + 1, ∀ x ∈ segment ℝ (V (k + 1) - δ₀ • W) (V (k + 2) - δ₀ • W),
      x ∉ segment ℝ (V 0) (V 1) := by
    intro k hk x hx hx0
    rw [mem_segment_sub_iff] at hx
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [segment_eq_image'] at hx
      rw [segment_symm, segment_eq_image'] at hx0
      obtain ⟨s, hs, hs'⟩ := hx
      obtain ⟨σ, hσ, hσ'⟩ := hx0
      have e1 : δ₀ • W = s • (V 2 - V 1) + σ • (V 1 - V 0) := by
        linear_combination (norm := module) hσ' - hs'
      refine hgen 0 (Nat.succ_pos N) (s / δ₀) (σ / δ₀) (div_nonneg hs.1 hδ₀.le)
        (div_nonneg hσ.1 hδ₀.le) ?_
      rw [div_eq_inv_mul, div_eq_inv_mul, ← smul_smul, ← smul_smul, ← smul_add]
      change δ₀⁻¹ • (s • (V 2 - V 1) + σ • (V 1 - V 0)) = W
      rw [← e1, smul_smul, inv_mul_cancel₀ hδ₀.ne', one_smul]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
      have := h3 k (by omega) _ hx x hx0
      rw [hdist] at this
      linarith
  obtain ⟨r₁, hr₁, h5⟩ := exists_pos_le_dist_segments hS₀ (fun k => V (k + 1) - δ₀ • W)
    (fun k => V (k + 2) - δ₀ • W) (N + 1) hS
  obtain ⟨r₂, hr₂, h6⟩ := exists_pos_le_dist (isCompact_segment' (V 0) (V 1)) hD
    (hPD 0 (Nat.succ_pos N))
  refine ⟨δ₀, min r₁ r₂, hδ₀, hδη, lt_min hr₁ hr₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact hδ4.trans_le (h4 _ rfl y hy)
  · intro k hk x hx hxF
    rw [mem_segment_sub_iff] at hx
    have := h1 k (by omega) _ hx x hxF
    rw [hdist] at this
    linarith
  · intro k hk x hx hxD
    rw [mem_segment_sub_iff] at hx
    have := h2 k hk _ hx x hxD
    rw [hdist] at this
    linarith
  · intro k hk hk1 x hx
    rw [mem_segment_sub_iff] at hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk1)
    have h := h3 k (by omega) _ hx (V 1) hV1
    have htri := dist_triangle (x + δ₀ • W) x (V 1)
    rw [hdist] at htri
    linarith
  · intro k hk x hx y hy
    exact (min_le_left _ _).trans (h5 k (by omega) x hx y hy)
  · intro x hx y hy
    rw [dist_comm]
    exact (min_le_right _ _).trans (h6 y hy x hx)

/-- One step of the journey: the flat edge is moved along the first segment of the polygon and
then jogged by `-δ₀ • W`; the polygon from the second vertex on, pushed by `-δ₀ • W`, meets the
moved set only at the new position of the edge, and still misses `D`. -/
private theorem IsFlatEdge.exists_step {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n}
    {T W : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (N : ℕ) (V : ℕ → EuclideanSpace ℝ (Fin 3))
        (h : IsFlatEdge L F j (V 0) T W ρ)
    (hF : IsClosed F)
    (hfree : ∀ k ≤ N + 1, ∀ x ∈ segment ℝ (V k) (V (k + 1)), x ∈ F → x = V 0)
    (hsimple : ∀ k l, k < l → l ≤ N + 1 → ∀ x ∈ segment ℝ (V k) (V (k + 1)),
      x ∈ segment ℝ (V l) (V (l + 1)) → l = k + 1 ∧ x = V l)
    (hdir : ∀ k ≤ N + 1, V (k + 1) - V k ∉ halfPlane 0 T W)
    (hgen : ∀ k < N + 1, ∀ s σ : ℝ, 0 ≤ s → 0 ≤ σ →
      s • (V (k + 2) - V (k + 1)) + σ • (V (k + 1) - V k) ≠ W)
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsClosed D)
    (hPD : ∀ k < N + 1, ∀ x ∈ segment ℝ (V k) (V (k + 1)), x ∉ D) {η : ℝ} (hη : 0 < η) :
    ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (δ₀ ρ' : ℝ),
        IsDiffeoFamily ψ ∧ 0 < δ₀ ∧ δ₀ < η ∧
      (∀ x ∈ D, ψ 1 x = x) ∧
      IsFlatEdge (L.mapDiffeo (ψ 1)) (ψ 1 '' F) j (V 1 - δ₀ • W) T W ρ' ∧
      (∀ k ≤ N, ∀ x ∈ segment ℝ (V (k + 1) - δ₀ • W) (V (k + 2) - δ₀ • W),
        x ∈ ψ 1 '' F → x = V 1 - δ₀ • W) ∧
      ∀ k < N, ∀ x ∈ segment ℝ (V (k + 1) - δ₀ • W) (V (k + 2) - δ₀ • W), x ∉ D := by
  obtain ⟨δ₀, r, hδ₀, hδη, hr, hball, hjF, hjD, hjB, hjS, hDS⟩ :=
    exists_jog h.norm_W N V hF hD hfree hsimple hdir hgen hPD hη
  have h01 : V 1 ≠ V 0 := fun h0 => hdir 0 (Nat.zero_le _) (by
    rw [zero_add, h0, sub_self]
    exact zero_mem_halfPlane T W)
  have hV1 : V 0 + (V 1 - V 0) = V 1 := add_sub_cancel _ _
  have hS₀ : ∀ τ ∈ Icc (0 : ℝ) 1, V 0 + τ • (V 1 - V 0) ∈ segment ℝ (V 0) (V 1) := fun τ hτ => by
    rw [segment_eq_image']
    exact ⟨τ, hτ, rfl⟩
  -- the main move, along the first segment, inside a thin tube about it
  have hfree₁ : ∀ τ ∈ Ioc (0 : ℝ) 1, V 0 + τ • (V 1 - V 0) ∉ F := by
    intro τ hτ hmem
    have h0 := hfree 0 (Nat.zero_le _) _ (hS₀ τ ⟨hτ.1.le, hτ.2⟩) hmem
    rw [add_eq_left, smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hτ.1.ne' h0
    · exact h01 (sub_eq_zero.1 h0)
  obtain ⟨ψ₁, ρ₁, hψ₁, hfix₁, hflat₁, hsub₁⟩ := h.exists_translate hF (V 1 - V 0) hfree₁
    (N := thickening r (segment ℝ (V 0) (V 1))) isOpen_thickening
    fun τ hτ => self_subset_thickening hr _ (hS₀ τ hτ)
  rw [hV1] at hflat₁ hsub₁
  have hF₁cl : IsClosed (ψ₁ 1 '' F) := isClosed_image_diffeo _ hF
  have hF₁N : ψ₁ 1 '' F ⊆ F ∪ thickening r (segment ℝ (V 0) (V 1)) :=
    image_subset_union_of_fix hfix₁
  -- the jog by `-δ₀ • W`, inside the ball about the second vertex
  have hnorm : ∀ τ : ℝ, 0 ≤ τ → ‖τ • (-δ₀ • W)‖ = τ * δ₀ := fun τ hτ => by
    rw [norm_smul, norm_smul, h.norm_W, mul_one, Real.norm_of_nonneg hτ, norm_neg,
      Real.norm_of_nonneg hδ₀.le]
  have hfree₂ : ∀ τ ∈ Ioc (0 : ℝ) 1, V 1 + τ • (-δ₀ • W) ∉ ψ₁ 1 '' F := by
    intro τ hτ hmem
    have hτδ : 0 < τ * δ₀ := mul_pos hτ.1 hδ₀
    rcases hsub₁ hmem with hmemF | ⟨a, b, σ, ha, hσ, heq⟩
    · have hlt := hball _ (Or.inl hmemF)
      rw [dist_self_add_right, hnorm τ hτ.1.le] at hlt
      nlinarith [hτ.2]
    · have e : σ • (V 1 - V 0) = (a + τ * δ₀) • W + b • T := by
        linear_combination (norm := module) heq
      rcases hσ.eq_or_lt with hσ0 | hσ0
      · rw [← hσ0, zero_smul] at e
        have := coeff_eq_zero_of_combination h.norm_W h.inner_TW e.symm
        linarith
      · exact hdir 0 (Nat.zero_le _) (mem_halfPlane_of_pos_smul hσ0 (by positivity) e)
  obtain ⟨ψ₂, ρ₂, hψ₂, hfix₂, hflat₂, hsub₂⟩ := hflat₁.exists_translate hF₁cl (-δ₀ • W) hfree₂
    (N := ball (V 1) (2 * δ₀)) isOpen_ball fun τ hτ => by
      rw [mem_ball, dist_comm, dist_self_add_right, hnorm τ hτ.1]
      nlinarith [hτ.2]
  have hc₂ : V 1 + -δ₀ • W = V 1 - δ₀ • W := by rw [neg_smul, sub_eq_add_neg]
  rw [hc₂] at hflat₂ hsub₂
  have hL : L.mapDiffeo ((ψ₁ 1).trans (ψ₂ 1)) = (L.mapDiffeo (ψ₁ 1)).mapDiffeo (ψ₂ 1) :=
    Link.ext fun i t => rfl
  have hI : (ψ₁ 1).trans (ψ₂ 1) '' F = ψ₂ 1 '' (ψ₁ 1 '' F) := by
    rw [image_image]
    rfl
  refine ⟨fun u => (ψ₁ u).trans (ψ₂ u), δ₀, ρ₂, hψ₁.trans hψ₂, hδ₀, hδη, ?_, ?_, ?_,
    hjD⟩
  · intro x hx
    have hx1 : x ∉ thickening r (segment ℝ (V 0) (V 1)) := by
      rw [mem_thickening_iff]
      rintro ⟨z, hz, hlt⟩
      exact (hDS x hx z hz).not_gt hlt
    have hx2 : x ∉ ball (V 1) (2 * δ₀) := by
      rw [mem_ball, not_lt, dist_comm]
      exact (hball x (Or.inr hx)).le
    change ψ₂ 1 (ψ₁ 1 x) = x
    rw [hfix₁ x hx1, hfix₂ x hx2]
  · change IsFlatEdge (L.mapDiffeo ((ψ₁ 1).trans (ψ₂ 1))) ((ψ₁ 1).trans (ψ₂ 1) '' F) j _ T W ρ₂
    rw [hL, hI]
    exact hflat₂
  · intro k hk x hx hxF₂
    change x ∈ (ψ₁ 1).trans (ψ₂ 1) '' F at hxF₂
    rw [hI] at hxF₂
    have hxN₁ : x ∉ thickening r (segment ℝ (V 0) (V 1)) := by
      rw [mem_thickening_iff]
      rintro ⟨z, hz, hlt⟩
      exact (hjS k hk x hx z hz).not_gt hlt
    have hx₁ : x ∉ ψ₁ 1 '' F := fun hx₁ => (hF₁N hx₁).elim (hjF k hk x hx) hxN₁
    have hxN₂ : x ∈ ball (V 1) (2 * δ₀) :=
      (image_subset_union_of_fix hfix₂ hxF₂).resolve_left hx₁
    obtain ⟨a, b, σ, ha, hσ, heq⟩ := (hsub₂ hxF₂).resolve_left hx₁
    have hk0 : k = 0 := by
      by_contra hk0
      have := hjB k hk (Nat.one_le_iff_ne_zero.2 hk0) x hx
      rw [mem_ball] at hxN₂
      linarith
    subst hk0
    rw [segment_eq_image'] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have e : s • (V 2 - V 1) = (a + σ * δ₀) • W + b • T := by
      linear_combination (norm := module) heq
    rcases hs.1.eq_or_lt with hs0 | hs0
    · rw [← hs0]
      simp
    · exact absurd (mem_halfPlane_of_pos_smul hs0 (by positivity) e) (hdir 1 (by omega))

/-! ### The journey along a polygon -/

/-- A flat edge at the first vertex `V 0` of a polygon is moved along the segments
`[V k, V (k + 1)]`, `k < N`, by a family of diffeomorphisms fixing `D`: it ends at
`V N - δ • W` with `0 ≤ δ < η`, and the translate of the last segment that starts there is free
of the moved set. The segments meet `F` only at `V 0`, meet each other only at common vertices,
avoid `D` (except the last one) and satisfy the direction conditions `hdir`, `hgen`. -/
theorem IsFlatEdge.exists_journey {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n}
    {T W : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (N : ℕ) (V : ℕ → EuclideanSpace ℝ (Fin 3))
        (h : IsFlatEdge L F j (V 0) T W ρ)
    (hF : IsClosed F)
    (hfree : ∀ k ≤ N, ∀ x ∈ segment ℝ (V k) (V (k + 1)), x ∈ F → x = V 0)
    (hsimple : ∀ k l, k < l → l ≤ N → ∀ x ∈ segment ℝ (V k) (V (k + 1)),
      x ∈ segment ℝ (V l) (V (l + 1)) → l = k + 1 ∧ x = V l)
    (hdir : ∀ k ≤ N, V (k + 1) - V k ∉ halfPlane 0 T W)
    (hgen : ∀ k < N, ∀ s σ : ℝ, 0 ≤ s → 0 ≤ σ →
      s • (V (k + 2) - V (k + 1)) + σ • (V (k + 1) - V k) ≠ W)
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsClosed D)
    (hPD : ∀ k < N, ∀ x ∈ segment ℝ (V k) (V (k + 1)), x ∉ D) {η : ℝ} (hη : 0 < η) :
    ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (δ ρ' : ℝ),
        IsDiffeoFamily ψ ∧ 0 ≤ δ ∧ δ < η ∧
      (∀ x ∈ D, ψ 1 x = x) ∧
      IsFlatEdge (L.mapDiffeo (ψ 1)) (ψ 1 '' F) j (V N - δ • W) T W ρ' ∧
      ∀ τ ∈ Ioc (0 : ℝ) 1, V N - δ • W + τ • (V (N + 1) - V N) ∉ ψ 1 '' F := by
  induction N generalizing L F V ρ η with
  | zero =>
    have hL : L.mapDiffeo (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞) = L := Link.ext fun
        i t => rfl
    have hI : Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ '' F = F := by simp
    refine ⟨fun _ => Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞, 0, ρ, IsDiffeoFamily.refl,
        le_rfl, hη,
      fun x _ => rfl, ?_, ?_⟩
    · rw [hL, hI, zero_smul, sub_zero]
      exact h
    · intro τ hτ hmem
      rw [hI, zero_smul, sub_zero] at hmem
      have h0 := hfree 0 le_rfl _ (by
        rw [segment_eq_image']
        exact ⟨τ, ⟨hτ.1.le, hτ.2⟩, rfl⟩) hmem
      rw [add_eq_left, smul_eq_zero] at h0
      rcases h0 with h0 | h0
      · exact hτ.1.ne' h0
      · exact hdir 0 le_rfl (h0 ▸ zero_mem_halfPlane T W)
  | succ N ih =>
    obtain ⟨ψ₀, δ₀, ρ₀, hψ₀, hδ₀, hδη, hfix₀, hflat₀, hfree₀, hPD₀⟩ :=
      h.exists_step N V hF hfree hsimple hdir hgen hD hPD hη
    -- the polygon from the second vertex on, pushed by `-δ₀ • W`
    have hsimple' : ∀ k l, k < l → l ≤ N →
        ∀ x ∈ segment ℝ (V (k + 1) - δ₀ • W) (V (k + 1 + 1) - δ₀ • W),
          x ∈ segment ℝ (V (l + 1) - δ₀ • W) (V (l + 1 + 1) - δ₀ • W) →
            l = k + 1 ∧ x = V (l + 1) - δ₀ • W := by
      intro k l hkl hl x hx hx'
      rw [mem_segment_sub_iff] at hx hx'
      obtain ⟨h1, h2⟩ := hsimple (k + 1) (l + 1) (by omega) (by omega) _ hx hx'
      exact ⟨by omega, eq_sub_of_add_eq h2⟩
    have hdir' : ∀ k ≤ N, V (k + 1 + 1) - δ₀ • W - (V (k + 1) - δ₀ • W) ∉ halfPlane 0 T W := by
      intro k hk
      rw [sub_sub_sub_cancel_right]
      exact hdir (k + 1) (by omega)
    have hgen' : ∀ k < N, ∀ s σ : ℝ, 0 ≤ s → 0 ≤ σ →
        s • (V (k + 2 + 1) - δ₀ • W - (V (k + 1 + 1) - δ₀ • W)) +
          σ • (V (k + 1 + 1) - δ₀ • W - (V (k + 1) - δ₀ • W)) ≠ W := by
      intro k hk s σ hs hσ
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact hgen (k + 1) (by omega) s σ hs hσ
    obtain ⟨ψ', δ', ρ', hψ', hδ', hδ'η, hfix', hflat', hlast'⟩ :=
      ih (fun k => V (k + 1) - δ₀ • W) hflat₀ (isClosed_image_diffeo _ hF) hfree₀ hsimple' hdir'
        hgen' hPD₀ (sub_pos.2 hδη)
    have hL : L.mapDiffeo ((ψ₀ 1).trans (ψ' 1)) = (L.mapDiffeo (ψ₀ 1)).mapDiffeo (ψ' 1) :=
      Link.ext fun i t => rfl
    have hI : (ψ₀ 1).trans (ψ' 1) '' F = ψ' 1 '' (ψ₀ 1 '' F) := by
      rw [image_image]
      rfl
    have hc : V (N + 1) - (δ₀ + δ') • W = V (N + 1) - δ₀ • W - δ' • W := by
      rw [add_smul, sub_sub]
    refine ⟨fun u => (ψ₀ u).trans (ψ' u), δ₀ + δ', ρ', hψ₀.trans hψ', by positivity,
      by linarith, ?_, ?_, ?_⟩
    · intro x hx
      change ψ' 1 (ψ₀ 1 x) = x
      rw [hfix₀ x hx, hfix' x hx]
    · change IsFlatEdge (L.mapDiffeo ((ψ₀ 1).trans (ψ' 1))) ((ψ₀ 1).trans (ψ' 1) '' F) j _ T W ρ'
      rw [hL, hI, hc]
      exact hflat'
    · intro τ hτ
      change _ ∉ (ψ₀ 1).trans (ψ' 1) '' F
      rw [hI, hc]
      have := hlast' τ hτ
      rwa [sub_sub_sub_cancel_right] at this

end Knot
