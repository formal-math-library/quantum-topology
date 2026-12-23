/-
Homotopy invariance of the index of two squares.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Kernel
import Canon.Lemmas.Matrix.DetPosConnected
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant

/-!
# Invariance of the index of two squares

The index of two squares, for small kernels, is unchanged along continuous paths of pairs of
squares in which the edges of each miss the other.  So it is natural in maps of positive Jacobian
that are injective on a convex open set, and changes sign under those of negative Jacobian.

## Main definitions

* `Lasagna.GlTwo.IsSquare`, `Lasagna.GlTwo.EdgesApart`: squares, and pairs of them whose edges
  miss the other square.

## Main results

* `Lasagna.GlTwo.exists_index_eq_of_path`: invariance along paths.
* `Lasagna.GlTwo.exists_index_map_eq`: naturality.
-/

open scoped BoundedContinuousFunction ContDiff Matrix
open Set Function Filter Topology

noncomputable section

namespace Lasagna.GlTwo

/-- A twice continuously differentiable square of period `2π` in the angle. -/
structure IsSquare (F : ℝ × ℝ → R4) : Prop where
  /-- It is smooth enough. -/
  contDiff : ContDiff ℝ 2 F
  /-- It is periodic. -/
  periodic : ∀ r θ, F (r, θ + (2 * Real.pi)) = F (r, θ)

/-- The two edges of a square as a current. -/
def squareEdges (F : ℝ × ℝ → R4) : Current₁ :=
  loopCurrent (fun θ => F (1, θ)) - loopCurrent fun θ => F (0, θ)

/-- The edges of `F` are at least `μ` away from `G`, and those of `G` from `F`. -/
def EdgesApartBy (μ : ℝ) (F G : ℝ × ℝ → R4) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ θ', ∀ s : ℝ, s = 0 ∨ s = 1 →
    μ ≤ dist (F (s, θ)) (G (r, θ')) ∧ μ ≤ dist (G (s, θ)) (F (r, θ'))

/-- The edges of each of the squares miss the other. -/
def EdgesApart (F G : ℝ × ℝ → R4) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ θ', ∀ s : ℝ, s = 0 ∨ s = 1 →
    F (s, θ) ≠ G (r, θ') ∧ G (s, θ) ≠ F (r, θ')

theorem IsSquare.hasBoundary {F : ℝ × ℝ → R4} (h : IsSquare F) :
    HasBoundary (squareCurrent F) (squareEdges F) :=
  hasBoundary_squareCurrent h.contDiff h.periodic

theorem isCarried_squareEdges (F : ℝ × ℝ → R4) :
    IsCarried₁ (squareEdges F) {x | ∃ θ, x = F (1, θ) ∨ x = F (0, θ)} := by
  intro j g hg
  rw [squareEdges, Pi.sub_apply, sub_apply,
    isCarried_loopCurrent (S := {x | ∃ θ, x = F (1, θ) ∨ x = F (0, θ)})
      (fun θ => ⟨θ, Or.inl rfl⟩) j g hg,
    isCarried_loopCurrent (S := {x | ∃ θ, x = F (1, θ) ∨ x = F (0, θ)})
      (fun θ => ⟨θ, Or.inr rfl⟩) j g hg, sub_zero]

/-- A small change of one square does not change the index. -/
theorem index_eq_of_dist_le {F₀ F₁ G : ℝ × ℝ → R4} (h₀ : IsSquare F₀) (h₁ : IsSquare F₁)
    (hG : IsSquare G) {μ δ : ℝ} (hap : EdgesApartBy (2 * μ) F₀ G)
    (hd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ, dist (F₀ (r, θ)) (F₁ (r, θ)) ≤ μ) (hδ : δ ≤ μ) :
    index δ (squareCurrent F₁) (squareCurrent G) =
      index δ (squareCurrent F₀) (squareCurrent G) := by
  obtain ⟨f', hf'⟩ := exists_isTest_kernel δ
  let P : ℝ × (ℝ × ℝ) → R4 := fun q => F₀ q.2 + q.1 • (F₁ q.2 - F₀ q.2)
  have hP : ContDiff ℝ 2 P := (h₀.contDiff.comp contDiff_snd).add
    (contDiff_fst.smul ((h₁.contDiff.comp contDiff_snd).sub (h₀.contDiff.comp contDiff_snd)))
  have hfar : ∀ t ∈ uIcc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ y, 2 * μ ≤ dist (F₀ (r, θ)) y →
      kernel δ (P (t, r, θ) - y) = 0 := by
    intro t ht r hr θ y hy
    rw [uIcc_of_le zero_le_one] at ht
    have hstep : dist (P (t, r, θ)) (F₀ (r, θ)) ≤ μ := by
      rw [dist_eq_norm, show P (t, r, θ) - F₀ (r, θ) = t • (F₁ (r, θ) - F₀ (r, θ)) by simp [P],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, ← dist_eq_norm, dist_comm]
      exact (mul_le_of_le_one_left dist_nonneg ht.2).trans (hd r hr θ)
    have := dist_triangle_left (F₀ (r, θ)) y (P (t, r, θ))
    exact kernel_eq_zero δ (by rw [← dist_eq_norm]; linarith [dist_comm (P (t, r, θ)) (F₀ (r, θ))])
  have key := pairing_squareCurrent_eq hG.hasBoundary
    (isCarried_squareCurrent (S := G '' (Icc 0 1 ×ˢ univ))
      fun r hr θ => ⟨(r, θ), ⟨hr, mem_univ θ⟩, rfl⟩)
    (isCarried_squareEdges G) hf' hP
    (fun t r θ => by simp [P, h₀.periodic, h₁.periodic]) (a := 0) (b := 1) ?_ ?_
  · simp only [P, zero_smul, add_zero, one_smul, add_sub_cancel] at key
    simp only [index, key]
  · rintro t ht r hr θ y ⟨θ', hy⟩
    refine hfar t ht r hr θ y ?_
    rcases hy with rfl | rfl
    · rw [dist_comm]; exact (hap r hr θ' θ 1 (Or.inr rfl)).2
    · rw [dist_comm]; exact (hap r hr θ' θ 0 (Or.inl rfl)).2
  · rintro t ht θ y ⟨⟨r, θ'⟩, ⟨hr, -⟩, rfl⟩
    exact ⟨hfar t ht 0 (left_mem_Icc.2 zero_le_one) θ _ (hap r hr θ θ' 0 (Or.inl rfl)).1,
      hfar t ht 1 (right_mem_Icc.2 zero_le_one) θ _ (hap r hr θ θ' 1 (Or.inr rfl)).1⟩

/-- An angle in `[0, 2π]` at which a periodic family of squares has the same values. -/
theorem exists_angle_eq {F : ℝ × ℝ → R4} (h : ∀ r θ, F (r, θ + (2 * Real.pi)) = F (r, θ)) (θ : ℝ) :
    ∃ θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ r, F (r, θ) = F (r, θ₀) := by
  refine ⟨toIcoMod Real.two_pi_pos 0 θ, Ico_subset_Icc_self
    (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ), fun r => ?_⟩
  have hp : Periodic (fun θ => F (r, θ)) (2 * Real.pi) := h r
  have e := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ
  conv_lhs => rw [← e]
  exact hp.zsmul _ _

/-- The edges of a continuous path of pairs are uniformly apart, if apart at every time. -/
theorem exists_edgesApartBy {F G : ℝ × (ℝ × ℝ) → R4} (hF : Continuous F) (hG : Continuous G)
    (hFp : ∀ t r θ, F (t, r, θ + (2 * Real.pi)) = F (t, r, θ))
    (hGp : ∀ t r θ, G (t, r, θ + (2 * Real.pi)) = G (t, r, θ))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, EdgesApart (fun p => F (t, p)) fun p => G (t, p)) :
    ∃ μ > 0, ∀ t ∈ Icc (0 : ℝ) 1, EdgesApartBy μ (fun p => F (t, p)) fun p => G (t, p) := by
  have key : ∀ {F G : ℝ × (ℝ × ℝ) → R4}, Continuous F → Continuous G →
      (∀ t r θ, F (t, r, θ + (2 * Real.pi)) = F (t, r, θ)) →
      (∀ t r θ, G (t, r, θ + (2 * Real.pi)) = G (t, r, θ)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ θ', ∀ s ∈ ({0, 1} : Set ℝ),
        F (t, s, θ) ≠ G (t, r, θ')) →
      ∃ μ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ θ', ∀ s ∈ ({0, 1} : Set ℝ),
        μ ≤ dist (F (t, s, θ)) (G (t, r, θ')) := by
    intro F G hF hG hFp hGp hne
    let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
      Icc 0 1 ×ˢ ({0, 1} ×ˢ (Icc 0 (2 * Real.pi) ×ˢ (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi))))
    have hK : IsCompact K := isCompact_Icc.prod ((toFinite _).isCompact.prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
    let d : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q =>
      dist (F (q.1, q.2.1, q.2.2.1)) (G (q.1, q.2.2.2.1, q.2.2.2.2))
    have hd : Continuous d := by
      have c₂ : Continuous fun q : ℝ × ℝ × ℝ × ℝ × ℝ => q.2 := continuous_snd
      have c₃ := continuous_snd.comp c₂
      have c₄ := continuous_snd.comp c₃
      exact (hF.comp (continuous_fst.prodMk ((continuous_fst.comp c₂).prodMk
        (continuous_fst.comp c₃)))).dist (hG.comp (continuous_fst.prodMk
        ((continuous_fst.comp c₄).prodMk (continuous_snd.comp c₄))))
    have hK0 : K.Nonempty := ⟨(0, 0, 0, 0, 0), by simp [K, Real.pi_pos.le]⟩
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hK0 hd.continuousOn
    refine ⟨d q, dist_pos.2 (hne q.1 hq.1 _ hq.2.2.2.1 _ _ _ hq.2.1), fun t ht r hr θ θ' s hs => ?_⟩
    obtain ⟨a, ha, ea⟩ := exists_angle_eq (F := fun p => F (t, p)) (hFp t) θ
    obtain ⟨b, hb, eb⟩ := exists_angle_eq (F := fun p => G (t, p)) (hGp t) θ'
    rw [ea s, eb r]
    exact isMinOn_iff.1 hmin (t, s, a, r, b) ⟨ht, hs, ha, hr, hb⟩
  have hs : ∀ s : ℝ, s ∈ ({0, 1} : Set ℝ) ↔ s = 0 ∨ s = 1 := fun s => by simp
  obtain ⟨μ, hμ, h1⟩ := key hF hG hFp hGp fun t ht r hr θ θ' s hs' =>
    (h t ht r hr θ θ' s ((hs s).1 hs')).1
  obtain ⟨ν, hν, h2⟩ := key hG hF hGp hFp fun t ht r hr θ θ' s hs' =>
    (h t ht r hr θ θ' s ((hs s).1 hs')).2
  exact ⟨min μ ν, lt_min hμ hν, fun t ht r hr θ θ' s hs' =>
    ⟨(min_le_left _ _).trans (h1 t ht r hr θ θ' s ((hs s).2 hs')),
      (min_le_right _ _).trans (h2 t ht r hr θ θ' s ((hs s).2 hs'))⟩⟩

/-- **Invariance along paths of pairs of squares.** -/
theorem exists_index_eq_of_path {F G : ℝ × (ℝ × ℝ) → R4} (hF : Continuous F) (hG : Continuous G)
    (hFs : ∀ t ∈ Icc (0 : ℝ) 1, IsSquare fun p => F (t, p))
    (hGs : ∀ t ∈ Icc (0 : ℝ) 1, IsSquare fun p => G (t, p))
    (hFp : ∀ t r θ, F (t, r, θ + (2 * Real.pi)) = F (t, r, θ))
    (hGp : ∀ t r θ, G (t, r, θ + (2 * Real.pi)) = G (t, r, θ))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, EdgesApart (fun p => F (t, p)) fun p => G (t, p)) :
    ∃ δ₀ > 0, ∀ δ < δ₀,
      index δ (squareCurrent fun p => F (1, p)) (squareCurrent fun p => G (1, p)) =
        index δ (squareCurrent fun p => F (0, p)) (squareCurrent fun p => G (0, p)) := by
  obtain ⟨μ, hμ, hap⟩ := exists_edgesApartBy hF hG hFp hGp h
  let K : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨η₁, hη₁, u₁⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) (μ / 4) (by positivity)
  obtain ⟨η₂, hη₂, u₂⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hG.continuousOn) (μ / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / min η₁ η₂)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hclose : ∀ {P : ℝ × (ℝ × ℝ) → R4} {η : ℝ}, min η₁ η₂ ≤ η →
      (∀ x ∈ K, ∀ y ∈ K, dist x y < η → dist (P x) (P y) < μ / 4) →
      (∀ t r θ, P (t, r, θ + (2 * Real.pi)) = P (t, r, θ)) →
      ∀ i : ℕ, i < N → ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ,
        dist (P ((i : ℝ) / N, r, θ)) (P (((i : ℝ) + 1) / N, r, θ)) ≤ μ / 4 := by
    intro P η hη hu hp i hi r hr θ
    have hmem : ∀ j : ℝ, 0 ≤ j → j ≤ N → j / N ∈ Icc (0 : ℝ) 1 := fun j h0 h1 =>
      ⟨by positivity, (div_le_one hN0).2 h1⟩
    obtain ⟨a, ha, ea⟩ := exists_angle_eq (F := fun p => P ((i : ℝ) / N, p)) (hp _) θ
    have hτ : ∀ s, Periodic (fun θ => P (s, r, θ)) (2 * Real.pi) := fun s θ => hp s r θ
    have e : ∀ s, P (s, r, θ) = P (s, r, toIcoMod Real.two_pi_pos 0 θ) := fun s => by
      conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ]
      exact (hτ s).zsmul _ _
    have hm : toIcoMod Real.two_pi_pos 0 θ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ico_subset_Icc_self
      (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ)
    rw [e, e]
    refine (hu _ ⟨hmem _ (by positivity) (by exact_mod_cast hi.le), hr, hm⟩ _
      ⟨hmem _ (by positivity) (by exact_mod_cast hi), hr, hm⟩ ?_).le
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self, max_self]
    rw [max_eq_left dist_nonneg, Real.dist_eq, show (i : ℝ) / N - ((i : ℝ) + 1) / N = -(1 / N) by
      ring, abs_neg, abs_of_pos (by positivity)]
    refine lt_of_lt_of_le ?_ hη
    rw [div_lt_iff₀ hN0]
    rw [div_lt_iff₀ (lt_min hη₁ hη₂)] at hN
    linarith
  refine ⟨μ / 4, by positivity, fun δ hδ => ?_⟩
  have key : ∀ i : ℕ, i ≤ N →
      index δ (squareCurrent fun p => F ((i : ℝ) / N, p))
        (squareCurrent fun p => G ((i : ℝ) / N, p)) =
      index δ (squareCurrent fun p => F (0, p)) (squareCurrent fun p => G (0, p)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have ht : ∀ j : ℕ, j ≤ N → (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun j hj =>
        ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hj)⟩
      have h0 := ht i (Nat.le_of_succ_le hi)
      have h1 : ((i : ℝ) + 1) / N ∈ Icc (0 : ℝ) 1 := by simpa using ht (i + 1) hi
      rw [← ih (Nat.le_of_succ_le hi), Nat.cast_succ]
      -- first the second square is moved, then the first
      have s1 : index δ (squareCurrent fun p => G (((i : ℝ) + 1) / N, p))
          (squareCurrent fun p => F ((i : ℝ) / N, p)) =
          index δ (squareCurrent fun p => G ((i : ℝ) / N, p))
            (squareCurrent fun p => F ((i : ℝ) / N, p)) :=
        index_eq_of_dist_le (hGs _ h0) (hGs _ h1) (hFs _ h0) (μ := μ / 4)
          (fun r hr θ θ' s hs => ⟨by linarith [(hap _ h0 r hr θ θ' s hs).2],
            by linarith [(hap _ h0 r hr θ θ' s hs).1]⟩)
          (hclose (min_le_right _ _) u₂ hGp i hi) hδ.le
      have hap' : EdgesApartBy (2 * (μ / 4)) (fun p => F ((i : ℝ) / N, p))
          (fun p => G (((i : ℝ) + 1) / N, p)) := by
        intro r hr θ θ' s hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
        have a := (hap _ h0 r hr θ θ' s hs).1
        have b := (hap _ h0 r hr θ θ' s hs).2
        have c := hclose (min_le_right _ _) u₂ hGp i hi r hr θ'
        have d := hclose (min_le_right _ _) u₂ hGp i hi s hs' θ
        constructor
        · have := dist_triangle (F ((i : ℝ) / N, s, θ)) (G (((i : ℝ) + 1) / N, r, θ'))
            (G ((i : ℝ) / N, r, θ'))
          rw [dist_comm (G (((i : ℝ) + 1) / N, r, θ'))] at this
          linarith
        · have := dist_triangle_left (G ((i : ℝ) / N, s, θ)) (F ((i : ℝ) / N, r, θ'))
            (G (((i : ℝ) + 1) / N, s, θ))
          rw [dist_comm (G (((i : ℝ) + 1) / N, s, θ)) (G ((i : ℝ) / N, s, θ))] at this
          linarith
      have s2 := index_eq_of_dist_le (hFs _ h0) (hFs _ h1) (hGs _ h1) hap'
        (hclose (min_le_left _ _) u₁ hFp i hi) hδ.le
      rw [s2, index_squareCurrent_comm ((hFs _ h0).contDiff.of_le one_le_two),
        s1, ← index_squareCurrent_comm ((hFs _ h0).contDiff.of_le one_le_two)]
  have := key N le_rfl
  rwa [div_self hN0.ne'] at this

/-- The change of sign of the second coordinate. -/
def flipAxis : R4 →L[ℝ] R4 :=
  ContinuousLinearMap.id ℝ R4 -
    (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (axis4 1)

theorem flipAxis_apply (z : R4) (i : Fin 4) : flipAxis z i = if i = 1 then -z i else z i := by
  by_cases h : i = 1
  · subst h
    simp [flipAxis, axis4]
    ring
  · simp [flipAxis, axis4, h]

theorem kernel_flipAxis (δ : ℝ) (z : R4) : kernel δ (flipAxis z) = kernel δ z := by
  by_cases hδ : 0 < δ
  · simp [kernel_apply hδ, kernelFun, spatialSq, flipAxis_apply]
  · simp [kernel, hδ]

/-- The reflection in a coordinate changes the sign of the index. -/
theorem index_flipAxis (δ : ℝ) {F G : ℝ × ℝ → R4} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    index δ (squareCurrent (flipAxis ∘ F)) (squareCurrent (flipAxis ∘ G)) =
      -index δ (squareCurrent F) (squareCurrent G) := by
  let σ : Fin 4 → ℝ := fun i => if i = 1 then -1 else 1
  have hj : ∀ {F : ℝ × ℝ → R4}, ContDiff ℝ 1 F → ∀ i j p,
      squareJac (flipAxis ∘ F) i j p = σ i * σ j * squareJac F i j p := by
    intro F hF i j p
    have hd : fderiv ℝ (flipAxis ∘ F) p = flipAxis.comp (fderiv ℝ F p) :=
      (flipAxis.hasFDerivAt.comp p (hF.differentiable one_ne_zero p).hasFDerivAt).fderiv
    simp only [squareJac, hd, ContinuousLinearMap.comp_apply, flipAxis_apply, σ]
    split_ifs <;> ring
  have hc : ∀ {F : ℝ × ℝ → R4}, ContDiff ℝ 1 F → ContDiff ℝ 1 (flipAxis ∘ F) := fun hF =>
    flipAxis.contDiff.comp hF
  have hB : ∀ k l x, conv (squareCurrent (flipAxis ∘ G) k l) (uniformContinuous_kernel δ)
      (flipAxis x) = σ k * σ l * conv (squareCurrent G k l) (uniformContinuous_kernel δ) x := by
    intro k l x
    rw [conv_apply, conv_apply, squareCurrent_apply (hc hG), squareCurrent_apply hG,
      ← boxIntegral_const_mul]
    refine congrArg boxIntegral (funext fun p => ?_)
    rw [hj hG, comp_apply, shift_apply, shift_apply, ← map_sub, kernel_flipAxis]
    exact mul_left_comm _ _ _
  have hA : ∀ i j k l,
      squareCurrent (flipAxis ∘ F) i j
        (conv (squareCurrent (flipAxis ∘ G) k l) (uniformContinuous_kernel δ)) =
      σ i * σ j * σ k * σ l *
        squareCurrent F i j (conv (squareCurrent G k l) (uniformContinuous_kernel δ)) := by
    intro i j k l
    rw [squareCurrent_apply (hc hF), squareCurrent_apply hF, ← boxIntegral_const_mul]
    refine congrArg boxIntegral (funext fun p => ?_)
    rw [comp_apply, hB, hj hF]
    ring
  rw [index, index, ← neg_div]
  congr 1
  simp [pairing, hA, σ]
  ring

/-- The linear map of a matrix. -/
def matrixMap (M : Matrix (Fin 4) (Fin 4) ℝ) : R4 →L[ℝ] R4 :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

theorem matrixMap_one (z : R4) : matrixMap 1 z = z := by
  simp [matrixMap]

theorem matrixMap_mul (M N : Matrix (Fin 4) (Fin 4) ℝ) (z : R4) :
    matrixMap (M * N) z = matrixMap M (matrixMap N z) := by
  simp [matrixMap]

theorem continuous_matrixMap :
    Continuous fun q : Matrix (Fin 4) (Fin 4) ℝ × R4 => matrixMap q.1 q.2 := by
  simp only [matrixMap, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  fun_prop

theorem matrixMap_injective {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.det ≠ 0) :
    Injective (matrixMap M) := fun x y h => by
  have := congrArg (matrixMap M⁻¹) h
  rwa [← matrixMap_mul, ← matrixMap_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM),
    matrixMap_one, matrixMap_one] at this

theorem EdgesApart.map {F G : ℝ × ℝ → R4} (h : EdgesApart F G) {Φ : R4 → R4} {U : Set R4}
    (hΦ : U.InjOn Φ) (hF : ∀ p, F p ∈ U) (hG : ∀ p, G p ∈ U) :
    EdgesApart (fun p => Φ (F p)) fun p => Φ (G p) := fun r hr θ θ' s hs =>
  ⟨fun e => (h r hr θ θ' s hs).1 (hΦ (hF _) (hG _) e),
    fun e => (h r hr θ θ' s hs).2 (hΦ (hG _) (hF _) e)⟩

/-- Linear maps of positive determinant and translations keep the index. -/
theorem exists_index_affine_eq {F G : ℝ × ℝ → R4} (hF : IsSquare F) (hG : IsSquare G)
    (h : EdgesApart F G) {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : 0 < M.det) (a b : R4) :
    ∃ δ₀ > 0, ∀ δ < δ₀,
      index δ (squareCurrent fun p => matrixMap M (F p - a) + b)
          (squareCurrent fun p => matrixMap M (G p - a) + b) =
        index δ (squareCurrent F) (squareCurrent G) := by
  have hj := Matrix.joinedIn_detPos_one (A := M) hM
  let γ : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t => hj.somePath.extend (1 - t)
  have hγ : Continuous γ := hj.somePath.continuous_extend.comp (continuous_const.sub continuous_id)
  have hγm : ∀ t, 0 < (γ t).det := fun t => by
    obtain ⟨u, hu⟩ : γ t ∈ range hj.somePath := by
      rw [← Path.extend_range]
      exact mem_range_self _
    exact hu ▸ hj.somePath_mem u
  have hγ0 : γ 0 = 1 := by simp [γ]
  have hγ1 : γ 1 = M := by simp [γ]
  let P : (ℝ × ℝ → R4) → ℝ × (ℝ × ℝ) → R4 := fun H q =>
    matrixMap (γ q.1) (H q.2 - q.1 • a) + q.1 • b
  have hPc : ∀ {H}, IsSquare H → Continuous (P H) := fun {H} hH =>
    (continuous_matrixMap.comp ((hγ.comp continuous_fst).prodMk
      ((hH.contDiff.continuous.comp continuous_snd).sub
        (continuous_fst.smul continuous_const)))).add
      (continuous_fst.smul continuous_const)
  have hPs : ∀ {H}, IsSquare H → ∀ t, IsSquare fun p => P H (t, p) := fun {H} hH t =>
    ⟨(((matrixMap (γ t)).contDiff (n := 2)).comp
      (hH.contDiff.sub (contDiff_const (c := t • a)))).add (contDiff_const (c := t • b)),
      fun r θ => by simp [P, hH.periodic]⟩
  obtain ⟨δ₀, hδ₀, e⟩ := exists_index_eq_of_path (hPc hF) (hPc hG) (fun t _ => hPs hF t)
    (fun t _ => hPs hG t) (fun t r θ => by simp [P, hF.periodic])
    (fun t r θ => by simp [P, hG.periodic])
    fun t _ => h.map (U := univ) (Φ := fun x => matrixMap (γ t) (x - t • a) + t • b)
      (fun x _ y _ e => sub_left_injective (matrixMap_injective (hγm t).ne' (add_right_cancel e)))
      (fun _ => mem_univ _) fun _ => mem_univ _
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  simpa [P, hγ0, hγ1, matrixMap_one] using e δ hδ

/-- **Naturality of the index.**  An injective map of a convex open set with Jacobians of one
sign multiplies the index of two squares in it, for small kernels, by that sign. -/
theorem exists_index_map_eq {F G : ℝ × ℝ → R4} (hF : IsSquare F) (hG : IsSquare G)
    (h : EdgesApart F G) {U : Set R4} (hU : IsOpen U) (hUc : Convex ℝ U) (hFU : ∀ p, F p ∈ U)
    (hGU : ∀ p, G p ∈ U) {Φ : R4 → R4} (hΦ : ContDiffOn ℝ 2 Φ U) (hinj : U.InjOn Φ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hdet : ∀ x ∈ U, 0 < σ * LinearMap.det (fderiv ℝ Φ x).toLinearMap) :
    ∃ δ₀ > 0, ∀ δ < δ₀,
      index δ (squareCurrent fun p => Φ (F p)) (squareCurrent fun p => Φ (G p)) =
        σ * index δ (squareCurrent F) (squareCurrent G) := by
  set q := F (0, 0) with hqdef
  have hq : q ∈ U := hFU _
  set L := fderiv ℝ Φ q with hL
  have hLd : HasFDerivAt Φ L q :=
    ((hΦ.differentiableOn two_ne_zero q hq).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hclamp : ∀ t, clamp t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let S : ℝ × R4 → R4 := fun z =>
    if z.1 = 0 then L z.2 else z.1⁻¹ • (Φ (q + z.1 • z.2) - Φ q)
  let P : (ℝ × ℝ → R4) → ℝ × (ℝ × ℝ) → R4 := fun H w => S (clamp w.1, H w.2 - q)
  have hmemU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, q + t • (x - q) ∈ U := fun t ht x hx =>
    hUc.add_smul_sub_mem hq hx ht
  have hSc : ∀ z : ℝ × R4, q + z.1 • z.2 ∈ U → ContinuousAt S z := by
    intro z hz
    rcases eq_or_ne z.1 0 with hz0 | hz0
    · rw [ContinuousAt, show S z = L z.2 by simp [S, hz0]]
      have hlim : Tendsto (fun w : ℝ × R4 => w.1 • w.2) (𝓝 z) (𝓝 0) := by
        exact (continuous_fst.smul continuous_snd).tendsto' z 0 (by simp [hz0])
      rw [Metric.tendsto_nhds]
      intro ε hε
      set c := ε / (2 * (‖z.2‖ + 1)) with hc
      have hcp : 0 < c := by positivity
      filter_upwards [hlim.eventually
          ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hLd).def hcp),
        (continuous_snd.tendsto z).eventually (Metric.ball_mem_nhds z.2 one_pos),
        ((L.continuous.comp continuous_snd).tendsto z).eventually
          (Metric.ball_mem_nhds _ (half_pos hε))] with w hw hw2 hw3
      have hwn : ‖w.2‖ ≤ ‖z.2‖ + 1 := by
        have : dist w.2 z.2 < 1 := hw2
        rw [dist_eq_norm] at this
        linarith [norm_le_norm_add_norm_sub' w.2 z.2]
      have h3 : dist (L w.2) (L z.2) < ε / 2 := hw3
      rcases eq_or_ne w.1 0 with hw0 | hw0
      · rw [show S w = L w.2 by simp [S, hw0]]
        exact h3.trans_le (half_le_self hε.le)
      · have h4 : dist (S w) (L w.2) ≤ ε / 2 := by
          rw [dist_eq_norm, show S w = w.1⁻¹ • (Φ (q + w.1 • w.2) - Φ q) by simp [S, hw0],
            show w.1⁻¹ • (Φ (q + w.1 • w.2) - Φ q) - L w.2 =
              w.1⁻¹ • (Φ (q + w.1 • w.2) - Φ q - L (w.1 • w.2)) by
              rw [smul_sub w.1⁻¹ _ (L _), map_smul, inv_smul_smul₀ hw0], norm_smul, norm_inv]
          calc ‖w.1‖⁻¹ * ‖Φ (q + w.1 • w.2) - Φ q - L (w.1 • w.2)‖
              ≤ ‖w.1‖⁻¹ * (c * ‖w.1 • w.2‖) := mul_le_mul_of_nonneg_left hw (by positivity)
            _ = c * ‖w.2‖ := by
                rw [norm_smul]
                have : ‖w.1‖ ≠ 0 := norm_ne_zero_iff.2 hw0
                field_simp
            _ ≤ c * (‖z.2‖ + 1) := mul_le_mul_of_nonneg_left hwn hcp.le
            _ = ε / 2 := by rw [hc]; field_simp
        linarith [dist_triangle (S w) (L w.2) (L z.2)]
    · have he : ∀ᶠ w in 𝓝 z, S w = w.1⁻¹ • (Φ (q + w.1 • w.2) - Φ q) :=
        ((continuous_fst.tendsto z).eventually (eventually_ne_nhds hz0)).mono
          fun w hw => by simp [S, hw]
      refine ContinuousAt.congr ?_ (he.mono fun _ h => h.symm)
      exact (continuousAt_fst.inv₀ hz0).smul
        ((((hΦ.continuousOn _ hz).continuousAt (hU.mem_nhds hz)).comp
          (f := fun w : ℝ × R4 => q + w.1 • w.2) (by fun_prop)).sub continuousAt_const)
  have hPc : ∀ {H}, IsSquare H → (∀ p, H p ∈ U) → Continuous (P H) := fun {H} hH hHU =>
    continuous_iff_continuousAt.2 fun w => by
      have hf : Continuous fun w : ℝ × (ℝ × ℝ) => (clamp w.1, H w.2 - q) :=
        (continuous_const.max (continuous_const.min continuous_fst)).prodMk
          ((hH.contDiff.continuous.comp continuous_snd).sub continuous_const)
      exact ContinuousAt.comp (g := S) (f := fun w : ℝ × (ℝ × ℝ) => (clamp w.1, H w.2 - q))
        (hSc (clamp w.1, H w.2 - q) (hmemU _ (hclamp _) _ (hHU _))) hf.continuousAt
  have hid : ∀ t ∈ Icc (0 : ℝ) 1, clamp t = t := fun t ht => by simp [clamp, ht.1, ht.2]
  have hPs : ∀ {H}, IsSquare H → (∀ p, H p ∈ U) → ∀ t ∈ Icc (0 : ℝ) 1,
      IsSquare fun p => P H (t, p) := by
    intro H hH hHU t ht
    refine ⟨?_, fun r θ => by simp [P, hH.periodic]⟩
    rcases eq_or_ne t 0 with ht0 | ht0
    · subst ht0
      have e : (fun p => P H (0, p)) = fun p => L (H p - q) := funext fun p => by simp [P, S, clamp]
      rw [e]
      exact L.contDiff.comp (hH.contDiff.sub contDiff_const)
    · simp only [P, S, hid t ht, if_neg ht0]
      exact ((hΦ.comp_contDiff (contDiff_const.add ((hH.contDiff.sub contDiff_const).const_smul t))
        fun p => hmemU t ht _ (hHU p)).sub contDiff_const).const_smul _
  have hLdet : 0 < σ * LinearMap.det L.toLinearMap := hdet q hq
  have hLinj : Injective L := by
    refine LinearMap.ker_eq_bot.1 ?_
    by_contra hne
    have : LinearMap.det L.toLinearMap = 0 :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.2 hne
    rw [this, mul_zero] at hLdet
    exact lt_irrefl _ hLdet
  obtain ⟨δ₁, hδ₁, e₁⟩ := exists_index_eq_of_path (hPc hF hFU) (hPc hG hGU) (hPs hF hFU)
    (hPs hG hGU) (fun t r θ => by simp [P, hF.periodic]) (fun t r θ => by simp [P, hG.periodic])
    fun t ht => by
      simp only [P, hid t ht]
      show EdgesApart (fun p => S (t, F p - q)) fun p => S (t, G p - q)
      rcases eq_or_ne t 0 with ht0 | ht0
      · simp only [S, if_pos ht0]
        exact h.map (U := univ) (Φ := fun x => L (x - q))
          (fun x _ y _ e => sub_left_injective (hLinj e))
          (fun _ => mem_univ _) fun _ => mem_univ _
      · simp only [S, if_neg ht0]
        exact h.map (U := U) (Φ := fun x => t⁻¹ • (Φ (q + t • (x - q)) - Φ q))
          (fun x hx y hy e => by
          have e' := sub_left_injective
            (smul_right_injective R4 (inv_ne_zero ht0) e)
          exact sub_left_injective (smul_right_injective R4 ht0
            (add_left_cancel (hinj (hmemU t ht x hx) (hmemU t ht y hy) e')))) hFU hGU
  have hP0 : ∀ (H : ℝ × ℝ → R4) p, P H (0, p) = L (H p - q) := fun H p => by simp [P, S, clamp]
  have hP1 : ∀ (H : ℝ × ℝ → R4) p, P H (1, p) = Φ (H p) - Φ q := fun H p => by
    simp [P, S, clamp]
  simp only [hP0, hP1] at e₁
  have hmap : ∀ {H : ℝ × ℝ → R4}, IsSquare H → (∀ p, H p ∈ U) → IsSquare fun p => Φ (H p) :=
    fun {H} hH hHU => ⟨hΦ.comp_contDiff hH.contDiff hHU, fun r θ => by simp [hH.periodic]⟩
  -- translate back to the values of the map
  have hsubs : ∀ {H : ℝ × ℝ → R4}, IsSquare H → (∀ p, H p ∈ U) →
      IsSquare fun p => Φ (H p) - Φ q := fun {H} hH hHU =>
    ⟨(hmap hH hHU).contDiff.sub contDiff_const, fun r θ => by simp [hH.periodic]⟩
  obtain ⟨δ₂, hδ₂, e₂⟩ := exists_index_affine_eq (hsubs hF hFU) (hsubs hG hGU)
    (h.map (U := U) (Φ := fun x => Φ x - Φ q)
      (fun x hx y hy e => hinj hx hy (sub_left_injective e)) hFU hGU)
    (M := 1) (by simp) 0 (Φ q)
  simp only [sub_zero, matrixMap_one, sub_add_cancel] at e₂
  -- the linear map, after a reflection if it reverses
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.toEuclideanLin.symm
    (if σ = 1 then L.toLinearMap else flipAxis.toLinearMap ∘ₗ L.toLinearMap)
  have hflip : LinearMap.det flipAxis.toLinearMap = -1 := by
    have e : flipAxis.toLinearMap =
        Matrix.toEuclideanLin (Matrix.diagonal fun i : Fin 4 => if i = 1 then (-1 : ℝ) else 1) := by
      refine LinearMap.ext fun z => ?_
      ext i
      rw [Matrix.toLpLin_apply]
      show flipAxis z i = _
      rw [flipAxis_apply]
      by_cases h : i = 1 <;> simp [h, Matrix.mulVec_diagonal]
    rw [e, LinearMap.det_toLpLin, Matrix.det_diagonal, Fin.prod_univ_four]
    simp
  have hMd : 0 < M.det := by
    rw [← LinearMap.det_toLpLin 2 M]
    simp only [M, LinearEquiv.apply_symm_apply]
    rcases hσ with rfl | rfl
    · simpa using hLdet
    · rw [if_neg (by norm_num), LinearMap.det_comp, hflip]
      exact hLdet
  obtain ⟨δ₃, hδ₃, e₃⟩ := exists_index_affine_eq hF hG h hMd q 0
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun δ hδ => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hδ
  rw [e₂ δ hδ.1.2, e₁ δ hδ.1.1, ← e₃ δ hδ.2]
  simp only [add_zero, matrixMap, M, LinearEquiv.apply_symm_apply]
  have hsq : ∀ {H : ℝ × ℝ → R4}, IsSquare H → ContDiff ℝ 1 fun p => L (H p - q) := fun hH =>
    L.contDiff.comp ((hH.contDiff.of_le one_le_two).sub contDiff_const)
  rcases hσ with rfl | rfl
  · simp
  · rw [if_neg (by norm_num)]
    have := index_flipAxis δ (hsq hF) (hsq hG)
    simp only [Function.comp_def] at this
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    rw [this]
    ring

end Lasagna.GlTwo

end
