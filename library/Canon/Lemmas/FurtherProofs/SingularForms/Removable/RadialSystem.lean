/-
Radial frames around a submanifold of codimension two.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.ConvexFrames
import Canon.Lemmas.FurtherProofs.SingularForms.Removable.FrameCurvature
import Canon.Lemmas.FurtherProofs.SingularForms.Removable.ParallelCurvature
import Canon.Lemmas.FurtherProofs.SingularForms.Removable.RadialChange

/-!
# Radial frames around a submanifold of codimension two

Four balls which touch the subspace `X × 0` of `X × ℂ` at the origin cover a neighbourhood of the
origin in the complement of the subspace.  A connection on the complement whose curvature has a
parallel direction has a radial frame on each of them, and these frames differ by constants.

## Main definition

* `FurtherProofs.InstantonKnot.HasConstantChanges`: four such frames.

## Main result

* `FurtherProofs.InstantonKnot.exists_hasConstantChanges`: existence.
-/

open Set Metric Filter Topology Module Manifold
open FurtherProofs.PropertyP.Local (formCurvature)
open scoped ContDiff Quaternion Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open Complex in
/-- Four discs which touch the origin cover a punctured neighbourhood. -/
private theorem exists_norm_sub_lt {R : ℝ} {w : ℂ} (hw : w ≠ 0) (hR : ‖w‖ < R) :
    ∃ j : Fin 4, ‖w - R * I ^ (j : ℕ)‖ < R := by
  have hR0 : 0 < R := (norm_pos_iff.2 hw).trans hR
  have h1 (c : ℂ) (h : (w.re - c.re) ^ 2 + (w.im - c.im) ^ 2 < R ^ 2) : ‖w - c‖ < R := by
    rwa [← sq_lt_sq₀ (norm_nonneg _) hR0.le, ← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq, sub_re,
      sub_im]
  have h2 : w.re ≠ 0 ∨ w.im ≠ 0 := by
    by_contra! h
    exact hw (Complex.ext h.1 h.2)
  obtain ⟨h3, h4⟩ := abs_lt.1 ((abs_re_le_norm w).trans_lt hR)
  obtain ⟨h5, h6⟩ := abs_lt.1 ((abs_im_le_norm w).trans_lt hR)
  obtain h | h := le_total (w.im ^ 2) (w.re ^ 2)
  · have h7 : w.re ≠ 0 := h2.elim id fun h8 h9 => h8 (by nlinarith)
    obtain h7 | h7 := lt_or_gt_of_ne h7
    · exact ⟨2, h1 _ (by simp; nlinarith)⟩
    · exact ⟨0, h1 _ (by simp; nlinarith)⟩
  · have h7 : w.im ≠ 0 := h2.elim (fun h8 h9 => h8 (by nlinarith)) id
    obtain h7 | h7 := lt_or_gt_of_ne h7
    · exact ⟨3, h1 _ (by simp [pow_succ]; nlinarith)⟩
    · exact ⟨1, h1 _ (by simp; nlinarith)⟩

/-- Frames with smooth potentials on vector spaces. -/
theorem isSmoothFrame_of_potential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α b : E → E →L[ℝ] ℍ[ℝ]} {D : Set E} {r : E → automorphisms} {x : E}
    (h : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ b z ∧
      (z ∈ D → IsFrameChange (I := 𝓘(ℝ, E)) z (b z) (α z) r)) :
    IsSmoothFrame (I := 𝓘(ℝ, E)) α D r x := by
  refine ⟨id, b, h.mono fun z hz => ⟨contMDiffAt_id, hz.1, fun hzD => ?_⟩⟩
  rw [mfderiv_id]
  exact hz.2 hzD

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {α : X × ℂ → X × ℂ →L[ℝ] ℍ[ℝ]} {D : Set (X × ℂ)} {δ₀ : ℝ}
  {Ω : X × ℂ → X × ℂ →L[ℝ] X × ℂ →L[ℝ] ℝ} {n : X × ℂ → ℍ[ℝ]}

/-- Near the origin the connection `α`, given on `D`, has frames `s i` on open sets `U i` which
cover the complement of the subspace `X × 0`.  Their potentials `B i` are smooth also on this
subspace, and the frames differ by constants. -/
structure HasConstantChanges (α : X × ℂ → X × ℂ →L[ℝ] ℍ[ℝ]) (D : Set (X × ℂ)) (δ : ℝ)
    (U : Fin 4 → Set (X × ℂ)) (s : Fin 4 → X × ℂ → automorphisms)
    (B : Fin 4 → X × ℂ → X × ℂ →L[ℝ] ℍ[ℝ]) : Prop where
  isOpen (i) : IsOpen (U i)
  exists_mem {z} : z ∈ ball 0 δ → z.2 ≠ 0 → ∃ i, z ∈ U i
  contDiffOn (i) : ContDiffOn ℝ ∞ (B i) (ball 0 δ)
  re (i) {z} (v) : z ∈ ball 0 δ → (B i z v).re = 0
  isFrameChange (i) {z} : z ∈ U i → z ∈ ball 0 δ → z ∈ D →
    IsFrameChange (I := 𝓘(ℝ, X × ℂ)) z (B i z) (α z) (s i)
  exists_norm_le : ∃ C, ∀ i, ∀ z ∈ ball (0 : X × ℂ) δ, ‖B i z‖ ≤ C
  exists_eq_mul (i j) : ∃ g, ∀ z ∈ U i, z ∈ U j → z ∈ ball 0 δ → z ∈ D → s j z = s i z * g

set_option maxSynthPendingDepth 3 in
/-- **Frames with constant changes** exist near the origin, if there are smooth frames off `X × 0`,
which are unique up to smooth functions, and the curvature has a parallel direction. -/
theorem exists_hasConstantChanges (hDo : IsOpen D) (hD : Dense D) (hδ₀ : 0 < δ₀)
    (hα : ContDiffOn ℝ ∞ α (ball 0 δ₀ ∩ D)) (hα0 : ∀ z ∈ ball 0 δ₀ ∩ D, ∀ v, (α z v).re = 0)
    (h : ∀ z ∈ ball (0 : X × ℂ) δ₀, z.2 ≠ 0 → ∃ r, IsSmoothFrame (I := 𝓘(ℝ, X × ℂ)) α D r z)
    (h' : ∀ z ∈ ball (0 : X × ℂ) δ₀, z.2 ≠ 0 → ∀ r s, IsSmoothFrame (I := 𝓘(ℝ, X × ℂ)) α D r z →
      IsSmoothFrame (I := 𝓘(ℝ, X × ℂ)) α D s z → HasSmoothChange 𝓘(ℝ, X × ℂ) D r s z)
    (hΩ : ContDiffOn ℝ ∞ Ω (ball 0 δ₀)) (hn : ∀ z ∈ ball 0 δ₀ ∩ D, ContDiffAt ℝ ∞ n z ∧ ‖n z‖ = 1 ∧
      (∀ v w, formCurvature α z v w = Ω z v w • n z) ∧
        (Ω z ≠ 0 → ∀ v, fderiv ℝ n z v + ⁅α z v, n z⁆ = 0)) :
    ∃ δ > 0, ∃ U s B, HasConstantChanges α D δ U s B := by
  set R := δ₀ / 3 with hR
  have hR0 : 0 < R := by positivity
  let c (i : Fin 4) : X × ℂ := (0, R * Complex.I ^ (i : ℕ))
  have hc2 (i) : ‖(c i).2‖ = R := by
    simp [c, abs_of_pos hR0]
  have hc1 (i) : ‖(c i).1‖ < R := by simpa [c] using hR0
  have hcn (i) : ‖c i‖ = R := by
    rw [Prod.norm_def, hc2, max_eq_right (hc1 i).le]
  have hK (i) : closedBall (c i) R ⊆ ball 0 δ₀ := fun z hz => by
    rw [mem_ball_zero_iff]
    have h1 := mem_closedBall_iff_norm.1 hz
    have h2 := norm_add_le (z - c i) (c i)
    rw [sub_add_cancel, hcn] at h2
    linarith
  have hz2 (i) (z) (hz : z ∈ ball (c i) R) : z.2 ≠ 0 := fun h0 => by
    have h1 := (norm_snd_le (z - c i)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Prod.snd_sub, h0, zero_sub, norm_neg, hc2] at h1
    exact h1.false
  choose r b hb hb0 hr using fun i => exists_frame_of_convex (α := α) hDo hD
    (isOpen_ball : IsOpen (ball (c i) R)) (convex_ball _ _)
    (fun z hz => h z (hK i (ball_subset_closedBall hz)) (hz2 i z hz))
    (fun z hz => h' z (hK i (ball_subset_closedBall hz)) (hz2 i z hz))
  have hF (i) (v w l) : ∃ C, ∀ x ∈ ball (c i) R,
      ‖iteratedCovDeriv (b i) (fun y => formCurvature (b i) y v w) l x‖ ≤ C := by
    have h1 : ball (c i) R ∩ D ⊆ ball 0 δ₀ ∩ D :=
      inter_subset_inter_left _ (ball_subset_closedBall.trans (hK i))
    refine exists_norm_iteratedCovDeriv_le isOpen_ball hDo hD isOpen_ball
      (isCompact_closedBall (c i) R) ball_subset_closedBall (hK i) (hb i) (hα.mono h1)
      (fun z hz hzD => hr i z ⟨hz, hzD⟩) (fun z hz => (hn z (h1 hz)).1.contDiffWithinAt)
      (fun z hz hzD => (hn z (h1 ⟨hz, hzD⟩)).2.1)
      (f := fun z => Ω z v w) ((hΩ.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
      (contDiffOn_formCurvature isOpen_ball (hb i) v w) (fun z hz hzD => ?_)
      (fun z hz hzD h0 => (hn z (h1 ⟨hz, hzD⟩)).2.2.2 fun h2 => h0 (by rw [h2]; rfl)) l
    rw [← (hn z (h1 ⟨hz, hzD⟩)).2.2.1]
    exact IsFrameChange.apply_formCurvature (isOpen_ball.inter hDo) ((hb i).mono inter_subset_left)
      (hα.mono h1) (fun z hz => hb0 i z hz.1) (fun z hz => hα0 z (h1 hz)) (fun z hz => hr i z hz)
      ⟨hz, hzD⟩ v w
  choose δ hδ s B hB hB0 hs using fun i => exists_isFrameChange_radial (hc1 i) (hc2 i) (hb i)
    (hb0 i) (hF i) fun z hz hzD => hr i z ⟨hz, hzD⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min δ
  have h1 : 0 < min (δ i₀) R := lt_min (hδ i₀) hR0
  obtain ⟨ε, hε, hε'⟩ := exists_between h1
  rw [lt_min_iff] at hε'
  have h2 (i) : closedBall (0 : X × ℂ) ε ⊆ ball 0 (δ i) :=
    closedBall_subset_ball (hε'.1.trans_le (hi₀ i))
  have h3 (i) : ball (0 : X × ℂ) ε ⊆ ball 0 (δ i) := ball_subset_closedBall.trans (h2 i)
  choose C hC using fun i => (isCompact_closedBall (0 : X × ℂ) ε).exists_bound_of_continuousOn
    ((hB i).continuousOn.mono (h2 i))
  refine ⟨ε, hε, fun i => ball (c i) R, s, B, ⟨fun i => isOpen_ball, fun {z} hz hz0 => ?_,
    fun i => (hB i).mono (h3 i),
    fun i z v hz => (hB0 i z (h3 i hz)).2 v, fun i z hz hzε hzD => hs i z hz (h3 i hzε) hzD,
    ⟨∑ i, |C i|, fun i z hz => ((hC i z (ball_subset_closedBall hz)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))⟩,
    fun i j => ?_⟩⟩
  · have h4 := max_lt_iff.1 ((Prod.norm_def z).symm.trans_lt
      ((mem_ball_zero_iff.1 hz).trans hε'.2))
    obtain ⟨j, hj⟩ := exists_norm_sub_lt hz0 h4.2
    refine ⟨j, mem_ball_iff_norm.2 ?_⟩
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨by simpa [c] using h4.1, hj⟩
  · have h4 (i) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (z) (hz : z ∈ ball (c i) R) :
        t • z ∈ ball (c i) R := by
      rw [mem_ball_iff_norm] at hz ⊢
      have h5 : t • z - c i = t • (z - c i) - (1 - t) • c i := by module
      have h6 := norm_sub_le (t • (z - c i)) ((1 - t) • c i)
      rw [norm_smul, norm_smul, hcn, Real.norm_of_nonneg ht.1.le,
        Real.norm_of_nonneg (sub_nonneg.2 ht.2)] at h6
      rw [h5]
      nlinarith [mul_lt_mul_of_pos_left hz ht.1]
    have h5 (i) (z) (hz : z ∈ ball (c i) R) (hzε : z ∈ ball 0 ε) :
        IsSmoothFrame (I := 𝓘(ℝ, X × ℂ)) α D (s i) z :=
      isSmoothFrame_of_potential (b := B i) (eventually_of_mem ((isOpen_ball.inter
        isOpen_ball).mem_nhds ⟨hz, hzε⟩) fun w hw => ⟨(hB i).contDiffAt (isOpen_ball.mem_nhds
          (h3 i hw.2)), hs i w hw.1 (h3 i hw.2)⟩)
    have h6 (z) (hz : z ∈ ball (0 : X × ℂ) ε) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
        t • z ∈ ball (0 : X × ℂ) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.1 hz)
    obtain ⟨g, hg⟩ := exists_forall_eq_mul_of_radial (α := α) (C := max (C i) (C j)) (r := s i)
      (s := s j) (B := B i) (B' := B j) (U := ball (c i) R ∩ ball (c j) R ∩ ball 0 ε)
      ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
      (((convex_ball _ _).inter (convex_ball _ _)).inter (convex_ball _ _))
      (fun z hz t ht => ⟨⟨h4 i t ht z hz.1.1, h4 j t ht z hz.1.2⟩, h6 z hz.2 t ht⟩) hDo hD
      ((hB i).continuousOn.mono fun z hz => h3 i hz.2)
      ((hB j).continuousOn.mono fun z hz => h3 j hz.2)
      (fun z hz => ⟨(hB0 i z (h3 i hz.2)).1, (hC i z (ball_subset_closedBall hz.2)).trans
        (le_max_left _ _)⟩)
      (fun z hz => ⟨(hB0 j z (h3 j hz.2)).1, (hC j z (ball_subset_closedBall hz.2)).trans
        (le_max_right _ _)⟩)
      (fun z hz => hs i z hz.1.1 (h3 i hz.2)) (fun z hz => hs j z hz.1.2 (h3 j hz.2))
      (fun z hz => h' z (hK i (ball_subset_closedBall hz.1.1)) (hz2 i z hz.1.1) _ _
        (h5 i z hz.1.1 hz.2) (h5 j z hz.1.2 hz.2))
    exact ⟨g, fun z h1 h2 h3 h4 => hg z ⟨⟨h1, h2⟩, h3⟩ h4⟩

end FurtherProofs.InstantonKnot
