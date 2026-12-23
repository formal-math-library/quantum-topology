/-
General position of a relative framed link against a segment of the disc of a column.
-/
import Canon.Lemmas.FurtherNotions.Column.Slide.Defs
import Canon.Lemmas.Skein.Relative.OffCocores
import Canon.Lemmas.Skein.Wall.WallSard
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# General position of a relative framed link against a segment of the disc

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold.  The *shadow* of a curve in `W` is its
plane coordinate, where the curve lies in the column.  For a parametrised relative framed link no
centre line of which meets the vertical line over `w`, and points `w ≠ w'` of the open unit disc,
there are points `w''` as near to `w'` as we like such that the shadows of the centre lines cross
the segment from `w` to `w''` transversally: finitely often, never at an end of a rectangle, and
with a velocity which is not parallel to the segment.

The lines through `w` form a pencil, and a point of the plane off `w` lies on the line of the
parameter `μ` when a function of the point which is affine in `μ` vanishes.  So the assertion is
Sard's lemma for a pencil of functions on the line.

## Main results

* `FurtherNotions.Column.ae_forall_inner_deriv_ne_zero`: Sard's lemma for the pencil of lines through a
  point.
* `FurtherNotions.Column.IsColumn.exists_transverse_segment`: the shadows of the centre lines of a
  relative framed link cross a segment of the disc transversally, after moving one end of the
  segment slightly.
* `FurtherNotions.Column.IsColumn.exists_transverse_segment_of_disjoint`: the case of a link which
  misses the cocores over the two ends of the segment, in a part of the region with a dent. -/

open Set Function MeasureTheory Skein
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherNotions.Column

/-- **Sard's lemma for the pencil of lines through a point.**  Let `e` and `n` be orthogonal
vectors of the same nonzero length, and let `ζ k` be countably many curves.  For almost every
real number `μ`, wherever a curve `ζ k` is differentiable and passes through a point other than
`w` of the line through `w` with the direction `e + μ n`, its velocity is not orthogonal to the
normal `n - μ e` of that line. -/
theorem ae_forall_inner_deriv_ne_zero {ι V : Type*} [Countable ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ζ : ι → ℝ → V) (w : V) {e n : V} (he : e ≠ 0)
    (hperp : ⟪e, n⟫ = 0) (hnorm : ‖n‖ = ‖e‖) :
    ∀ᵐ μ ∂(volume : Measure ℝ), ∀ k s, DifferentiableAt ℝ (ζ k) s → ∀ τ : ℝ, τ ≠ 0 →
      ζ k s = w + τ • (e + μ • n) → ⟪deriv (ζ k) s, n - μ • e⟫ ≠ 0 := by
  rw [ae_all_iff]
  intro k
  have hee : ⟪e, e⟫ ≠ 0 := fun h => he (inner_self_eq_zero.1 h)
  have hnn : ⟪n, n⟫ = ⟪e, e⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]
  have hne : ⟪n, e⟫ = 0 := by rw [real_inner_comm]; exact hperp
  have hd : ∀ (v : V) (s : ℝ), DifferentiableAt ℝ (ζ k) s →
      HasDerivAt (fun t => ⟪ζ k t - w, v⟫) ⟪deriv (ζ k) s, v⟫ s := by
    intro v s hs
    have h1 := (hs.hasDerivAt.sub_const w).inner ℝ (hasDerivAt_const s v)
    simpa using h1
  have key := KRel.ae_forall_deriv_add_mul_ne_zero (x := fun s => ⟪ζ k s - w, n⟫)
    (f := fun s => -⟪ζ k s - w, e⟫)
    (O := {s | DifferentiableAt ℝ (ζ k) s ∧ ⟪ζ k s - w, e⟫ ≠ 0})
    (fun s hs => (hd n s hs.1).differentiableAt) (fun s hs => (hd e s hs.1).differentiableAt.neg)
    (fun s hs => neg_ne_zero.2 hs.2)
  filter_upwards [key] with μ hμ s hs τ hτ hq
  have h1 : ζ k s - w = τ • (e + μ • n) := by rw [hq, add_sub_cancel_left]
  have hmem : s ∈ {s | DifferentiableAt ℝ (ζ k) s ∧ ⟪ζ k s - w, e⟫ ≠ 0} := by
    refine ⟨hs, ?_⟩
    rw [h1, real_inner_smul_left, inner_add_left, real_inner_smul_left, hne, mul_zero, add_zero]
    exact mul_ne_zero hτ hee
  have hzero : ⟪ζ k s - w, n⟫ + μ * -⟪ζ k s - w, e⟫ = 0 := by
    rw [h1, real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hne, hperp, hnn]
    ring
  have hderiv : deriv (fun t => ⟪ζ k t - w, n⟫ + μ * -⟪ζ k t - w, e⟫) s =
      ⟪deriv (ζ k) s, n - μ • e⟫ := by
    have h2 : HasDerivAt (fun t => ⟪ζ k t - w, n⟫ + μ * -⟪ζ k t - w, e⟫)
        (⟪deriv (ζ k) s, n⟫ + μ * -⟪deriv (ζ k) s, e⟫) s :=
      (hd n s hs).add (((hd e s hs).neg).const_mul μ)
    rw [h2.deriv, inner_sub_right, real_inner_smul_right]
    ring
  have := hμ s hmem hzero
  rwa [hderiv] at this

section Segment

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

namespace IsColumn

/-- **General position against a segment.**  Let `w ≠ w'` be points of the open unit disc of a
column.  Suppose that no centre line of a parametrised relative framed link of a region meets the
vertical line over `w`, and that the ends of the centre lines of its rectangles do not lie over the
open unit disc.  Then there are points `w''` of the open unit disc, as near to `w'` as we like, such
that the centre lines pass over the segment from `w` to `w''` for finitely many parameters only,
none of them an end of a rectangle, and there the velocity of the plane coordinate is not a multiple
of `w'' - w`. -/
theorem exists_transverse_segment [T2Space W] [IsManifold I ∞ W] (hΦ : IsColumn I Φ)
    {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) {w w' : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw' : w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hne : w ≠ w')
    (hbw : ∀ i s, b i (s, 0) ∉ line Φ w) (haw : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∉ line Φ w)
    (hends : ∀ j, a j (0, 0) ∈ outer Φ ∧ a j (1, 0) ∈ outer Φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w'' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, dist w'' w' < ε ∧ w'' ≠ w ∧
      (∀ i, {s | s ∈ Icc (0 : ℝ) 1 ∧ b i (s, 0) ∈ wall Φ w w''}.Finite) ∧
      (∀ j, {s | s ∈ Icc (0 : ℝ) 1 ∧ a j (s, 0) ∈ wall Φ w w''}.Finite) ∧
      (∀ i s, b i (s, 0) ∈ wall Φ w w'' →
        ∀ c : ℝ, deriv (fun s => shadow Φ (b i (s, 0))) s ≠ c • (w'' - w)) ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ wall Φ w w'' →
        s ∈ Ioo (0 : ℝ) 1 ∧
          ∀ c : ℝ, deriv (fun s => shadow Φ (a j (s, 0))) s ≠ c • (w'' - w) := by
  have hinj : Injective Φ := hΦ.injective
  set e : EuclideanSpace ℝ (Fin 2) := w' - w with he
  have he0 : e ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  obtain ⟨n₀, hperp, hnorm⟩ : ∃ n₀ : EuclideanSpace ℝ (Fin 2), ⟪e, n₀⟫ = 0 ∧ ‖n₀‖ = ‖e‖ :=
    ⟨turn e, inner_turn e, norm_turn e⟩
  have hee : ⟪e, e⟫ ≠ 0 := fun h0 => he0 (inner_self_eq_zero.1 h0)
  have hnn : ⟪n₀, n₀⟫ = ⟪e, e⟫ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]
  have hne' : ⟪n₀, e⟫ = 0 := by rw [real_inner_comm]; exact hperp
  -- the shadows of the centre lines, and a generic line of the pencil through `w`
  set ζ : Fin n ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin 2) := fun κ s =>
    Sum.elim (fun i => shadow Φ (b i (s, 0))) (fun j => shadow Φ (a j (s, 0))) κ with hζ
  have hae := ae_forall_inner_deriv_ne_zero ζ w he0 hperp hnorm
  have hw'1 : ‖w'‖ < 1 := mem_ball_zero_iff.1 hw'
  set δ : ℝ := min ε (1 - ‖w'‖) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith)
  have hU : IsOpen {μ : ℝ | ‖μ • n₀‖ < δ} :=
    isOpen_lt (continuous_norm.comp (continuous_id.smul continuous_const)) continuous_const
  obtain ⟨μ, hμ, hμU⟩ := (Measure.dense_of_ae hae).exists_mem_open hU ⟨0, by simpa using hδ0⟩
  have hμδ : ‖μ • n₀‖ < δ := hμU
  set w'' : EuclideanSpace ℝ (Fin 2) := w' + μ • n₀ with hw''
  set d : EuclideanSpace ℝ (Fin 2) := e + μ • n₀ with hd
  set ν : EuclideanSpace ℝ (Fin 2) := n₀ - μ • e with hν
  have hdw : w'' - w = d := by rw [hw'', hd, he]; abel
  have hdν : ⟪d, ν⟫ = 0 := by
    rw [hd, hν, inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hperp, hne', hnn]
    ring
  have hw''ball : w'' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, hw'']
    have := norm_add_le w' (μ • n₀)
    have := min_le_right ε (1 - ‖w'‖)
    linarith
  have hseg : segment ℝ w w'' ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (convex_ball 0 1).segment_subset hw hw''ball
  have hclosed : IsClosed (wall Φ w w'') := hΦ.isClosed_wall w w''
  -- a point over the segment
  have hcross : ∀ x : W, x ∈ wall Φ w w'' → x ∈ range Φ ∧
      ⟪shadow Φ x - w, ν⟫ = 0 ∧ (x ∉ line Φ w → ∃ τ : ℝ, τ ≠ 0 ∧ shadow Φ x = w + τ • d) := by
    rintro _ ⟨⟨q, t⟩, ⟨hq, -⟩, rfl⟩
    change q ∈ segment ℝ w w'' at hq
    rw [segment_eq_image'] at hq
    obtain ⟨τ, -, rfl⟩ := hq
    simp only [hdw, shadow_apply hinj]
    refine ⟨mem_range_self _, ?_, fun hx => ⟨τ, ?_, rfl⟩⟩
    · rw [add_sub_cancel_left, real_inner_smul_left, hdν, mul_zero]
    · rintro rfl
      exact hx ⟨_, ⟨by simp, mem_univ _⟩, rfl⟩
  -- a crossing at which the velocity is not orthogonal to the normal is isolated
  have hiso : ∀ (γ : ℝ → W) (s₀ : ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s₀ → γ s₀ ∈ wall Φ w w'' →
      ⟪deriv (fun s => shadow Φ (γ s)) s₀, ν⟫ ≠ 0 →
      ∀ᶠ s in 𝓝[≠] s₀, γ s ∉ wall Φ w w'' := by
    intro γ s₀ hγ hs₀ hder
    have hdiff : DifferentiableAt ℝ (fun s => shadow Φ (γ s)) s₀ :=
      (hΦ.contDiffAt_shadow hγ (hcross _ hs₀).1).differentiableAt (by simp)
    have h1 : HasDerivAt (fun s => ⟪shadow Φ (γ s) - w, ν⟫)
        ⟪deriv (fun s => shadow Φ (γ s)) s₀, ν⟫ s₀ := by
      have h2 := (hdiff.hasDerivAt.sub_const w).inner ℝ (hasDerivAt_const s₀ ν)
      simpa using h2
    filter_upwards [h1.eventually_ne (c := 0) hder] with s hs hmem
    exact hs (hcross _ hmem).2.1
  -- transversality at the crossings of the closed bands and of the rectangles
  have hband : ∀ i s, b i (s, 0) ∈ wall Φ w w'' →
      ⟪deriv (fun s => shadow Φ (b i (s, 0))) s, ν⟫ ≠ 0 := by
    intro i s hs
    obtain ⟨hr, -, hτ⟩ := hcross _ hs
    obtain ⟨τ, hτ0, hτ⟩ := hτ (hbw i s)
    exact hμ (Sum.inl i) s ((hΦ.contDiffAt_shadow (h.contMDiff_bandCore i s)
      hr).differentiableAt (by simp)) τ hτ0 hτ
  have hIoo : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ wall Φ w w'' →
      s ∈ Ioo (0 : ℝ) 1 := by
    intro j s hs hmem
    have hball : a j (s, 0) ∉ outer Φ := not_not.2 (image_mono (prod_mono hseg subset_rfl) hmem)
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      exact hball (hends j).1
    · rintro rfl
      exact hball (hends j).2
  have harc : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ wall Φ w w'' →
      ⟪deriv (fun s => shadow Φ (a j (s, 0))) s, ν⟫ ≠ 0 := by
    intro j s hs hmem
    obtain ⟨hr, -, hτ⟩ := hcross _ hmem
    obtain ⟨τ, hτ0, hτ⟩ := hτ (haw j s hs)
    exact hμ (Sum.inr j) s ((hΦ.contDiffAt_shadow
      (h.contMDiffAt_arcCore j (hIoo j s hs hmem)) hr).differentiableAt (by simp)) τ hτ0 hτ
  have hpar : ∀ (v : EuclideanSpace ℝ (Fin 2)), ⟪v, ν⟫ ≠ 0 → ∀ c : ℝ, v ≠ c • (w'' - w) := by
    rintro v hv c rfl
    rw [hdw, real_inner_smul_left, hdν, mul_zero] at hv
    exact hv rfl
  refine ⟨w'', hw''ball, ?_, ?_, fun i => ?_, fun j => ?_,
    fun i s hs => hpar _ (hband i s hs),
    fun j s hs hmem => ⟨hIoo j s hs hmem, hpar _ (harc j s hs hmem)⟩⟩
  · rw [dist_eq_norm, hw'', add_sub_cancel_left]
    exact hμδ.trans_le (min_le_left _ _)
  · intro h0
    have h1 : d = 0 := by rw [← hdw, h0, sub_self]
    have h2 : ⟪d, e⟫ = ⟪e, e⟫ := by
      rw [hd, inner_add_left, real_inner_smul_left, hne', mul_zero, add_zero]
    rw [h1, inner_zero_left] at h2
    exact hee h2.symm
  · have hcomp : IsCompact {s | s ∈ Icc (0 : ℝ) 1 ∧ b i (s, 0) ∈ wall Φ w w''} :=
      isCompact_Icc.inter_right (hclosed.preimage (h.contMDiff_bandCore i).continuous)
    refine hcomp.finite (isDiscrete_iff_nhdsNE.2 fun s₀ hs₀ => Filter.inf_principal_eq_bot.2 ?_)
    filter_upwards [hiso _ s₀ (h.contMDiff_bandCore i s₀) hs₀.2 (hband i s₀ hs₀.2)] with s hs hmem
    exact hs hmem.2
  · have hcomp : IsCompact {s | s ∈ Icc (0 : ℝ) 1 ∧ a j (s, 0) ∈ wall Φ w w''} :=
      isCompact_Icc.of_isClosed_subset ((h.continuousOn_arcCore j).preimage_isClosed_of_isClosed
        isClosed_Icc hclosed) fun s hs => hs.1
    refine hcomp.finite (isDiscrete_iff_nhdsNE.2 fun s₀ hs₀ => Filter.inf_principal_eq_bot.2 ?_)
    filter_upwards [hiso _ s₀ (h.contMDiffAt_arcCore j (hIoo j s₀ hs₀.1 hs₀.2)) hs₀.2
      (harc j s₀ hs₀.1 hs₀.2)] with s hs hmem
    exact hs hmem.2

/-- The points `q` of the plane such that a compact subset of the manifold misses the cocore over
`q` form an open set. -/
theorem isOpen_setOf_disjoint_cocore [T2Space W] (hΦ : IsColumn I Φ) {L : Set W}
    (hL : IsCompact L) : IsOpen {q : EuclideanSpace ℝ (Fin 2) | Disjoint L (cocore Φ q)} := by
  have hK : IsClosed (Φ ⁻¹' L ∩ {p | 3 / 4 ≤ ((p.2 : unitInterval) : ℝ)}) :=
    (hL.isClosed.preimage hΦ.contMDiff.continuous).inter (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))
  have heq : {q : EuclideanSpace ℝ (Fin 2) | Disjoint L (cocore Φ q)} =
      (Prod.fst '' (Φ ⁻¹' L ∩ {p | 3 / 4 ≤ ((p.2 : unitInterval) : ℝ)}))ᶜ := by
    ext q
    rw [mem_ofPred_eq, Set.disjoint_right, mem_compl_iff]
    constructor
    · rintro hq ⟨p, ⟨hpL, hp⟩, rfl⟩
      exact hq ⟨p, ⟨rfl, hp⟩, rfl⟩ hpL
    · rintro hq _ ⟨p, ⟨rfl, hp⟩, rfl⟩ hpL
      exact hq ⟨p, ⟨hpL, hp⟩, rfl⟩
  rw [heq]
  exact (isClosedMap_fst_of_compactSpace _ hK).isOpen_compl

/-- **General position between two cocores.**  Let `N` be a part of the region with a dent, with
framed points which do not lie over the open unit disc.  Let a parametrised relative framed link of
`N` miss the cocores over two points `w ≠ w'` of the open unit disc.  Then there is a point `w''` of
the open unit disc such that the link misses the cocore over every point of the segment from `w''`
to `w'`, and its centre lines pass over the segment from `w` to `w''` for finitely many parameters
only, none of them an end of a rectangle, and there the velocity of the plane coordinate is not a
multiple of `w'' - w`. -/
theorem exists_transverse_segment_of_disjoint [T2Space W] [IsManifold I ∞ W]
    (hΦ : IsColumn I Φ)
    {N : Set W} (hN : N ⊆ dented Φ) {k n m : ℕ}
    {ξ : Fin k → ℝ → W}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ outer Φ)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) {w w' : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw' : w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hne : w ≠ w')
    (hdw : Disjoint (bandSet b ∪ arcSet a) (cocore Φ w))
    (hdw' : Disjoint (bandSet b ∪ arcSet a) (cocore Φ w')) :
    ∃ w'' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, w'' ≠ w ∧
      (∀ q ∈ segment ℝ w'' w', Disjoint (bandSet b ∪ arcSet a) (cocore Φ q)) ∧
      (∀ i, {s | s ∈ Icc (0 : ℝ) 1 ∧ b i (s, 0) ∈ wall Φ w w''}.Finite) ∧
      (∀ j, {s | s ∈ Icc (0 : ℝ) 1 ∧ a j (s, 0) ∈ wall Φ w w''}.Finite) ∧
      (∀ i s, b i (s, 0) ∈ wall Φ w w'' →
        ∀ c : ℝ, deriv (fun s => shadow Φ (b i (s, 0))) s ≠ c • (w'' - w)) ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ wall Φ w w'' →
        s ∈ Ioo (0 : ℝ) 1 ∧
          ∀ c : ℝ, deriv (fun s => shadow Φ (a j (s, 0))) s ≠ c • (w'' - w) := by
  have hsub : bandSet b ∪ arcSet a ⊆ N := h.subset
  have hline : ∀ x ∈ bandSet b ∪ arcSet a, x ∉ line Φ w := by
    rintro _ hx ⟨p, ⟨rfl, -⟩, rfl⟩
    exact Set.disjoint_left.1 hdw hx ((apply_mem_cocore_iff hΦ.injective).2
      ⟨rfl, ((apply_mem_dented_iff hΦ.injective).1 (hN (hsub hx))).resolve_left
        (not_le.2 (mem_ball_zero_iff.1 hw))⟩)
  have hbw : ∀ i s, b i (s, 0) ∉ line Φ w := fun i s =>
    hline _ (Or.inl ⟨i, s, 0, by simp, rfl⟩)
  have haw : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∉ line Φ w := fun j s hs =>
    hline _ (Or.inr ⟨j, s, 0, hs.1, hs.2, by simp, rfl⟩)
  have hends : ∀ j, a j (0, 0) ∈ outer Φ ∧ a j (1, 0) ∈ outer Φ := by
    intro j
    obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
    have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [(hi 0 h00).1, (hi 0 h00).2]
    exact ⟨hc i (-0) (by simp), hc i' 0 h00⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (hΦ.isOpen_setOf_disjoint_cocore h.isCompact_union) w' hdw'
  obtain ⟨w'', hw''b, hdist, hne'', hfb, hfa, htb, hta⟩ :=
    exists_transverse_segment hΦ h hw hw' hne hbw haw hends hr
  exact ⟨w'', hw''b, hne'', fun q hq => hball ((convex_ball w' r).segment_subset
    (Metric.mem_ball.2 hdist) (Metric.mem_ball_self hr) hq), hfb, hfa, htb, hta⟩

end IsColumn

end Segment

end FurtherNotions.Column
