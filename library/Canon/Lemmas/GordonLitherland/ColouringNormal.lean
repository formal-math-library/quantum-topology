/-
The unit normal of a surface that points into one colour.
-/
import Canon.Lemmas.GordonLitherland.ColouringForms
import Canon.Lemmas.Knot.ChartNormal
import Canon.Lemmas.Knot.GordonLitherland.TangentCone

/-!
# The normal of a coloured surface

Away from the other surface a colouring puts different colours on the two sides of each surface.
Hence there is exactly one unit normal pointing into the second colour; it is smooth and, on a
compact set, a short step along it stays in that colour.

## Main results

* `Knot.GordonLitherland.IsColouring.exists_normal`.
* `Knot.GordonLitherland.IsCrossedPair.isSurfaceAt_of_notMem`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Metric

noncomputable section

namespace Knot.GordonLitherland

/-- A unit normal at a point with the second colour in front and the first behind. -/
private def PointsInto (F B C : Set E3) (q v : E3) : Prop :=
  ‖v‖ = 1 ∧ (∀ w ∈ tangentConeAt ℝ F q, ⟪v, w⟫ = 0) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), q + ε • v ∈ C ∧ q - ε • v ∈ B

variable {F S B C : Set E3}

/-- In a plane form there is a smooth field whose short translates fall into the colours. -/
private theorem exists_local_field {φ : OpenPartialHomeomorph E3 E3}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3)
    (hF : φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0})
    (hC : φ '' (φ.source ∩ C) = φ.target ∩ {y | 0 < y 0})
    (hB : φ '' (φ.source ∩ B) = φ.target ∩ {y | y 0 < 0}) :
    ∃ g : E3 → E3, ContDiffOn ℝ ∞ g φ.source ∧ (∀ q ∈ φ.source ∩ F, ‖g q‖ = 1 ∧
      ∀ v : E3, (∀ w ∈ tangentConeAt ℝ F q, ⟪v, w⟫ = 0) ↔ ∃ a : ℝ, v = a • g q) ∧
      ∀ q ∈ φ.source ∩ F, ∃ δ > (0 : ℝ), ∃ W ∈ 𝓝[F] q, ∀ x ∈ W, ∀ ε ∈ Ioo 0 δ,
        x + ε • g x ∈ C ∧ x - ε • g x ∈ B := by
  set G : E3 → E3 := fun x => gradient (fun y => φ y 0) x with hG
  have hsm : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have hGs : ContDiffOn ℝ ∞ G φ.source :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hsm
        ).fderiv_of_isOpen φ.open_source (by simp))
  have hG0 : ∀ x ∈ φ.source, ‖G x‖ ≠ 0 := fun x hx =>
    norm_ne_zero_iff.2 (gradient_chart_zero_ne_zero hφ hx)
  set g : E3 → E3 := fun x => ‖G x‖⁻¹ • G x with hg
  have hgs : ContDiffOn ℝ ∞ g φ.source :=
    ((hGs.norm ℝ fun x hx => norm_ne_zero_iff.1 (hG0 x hx)).inv hG0).smul hGs
  have hg1 : ∀ x ∈ φ.source, ‖g x‖ = 1 := fun x hx => by
    rw [hg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hG0 x hx)]
  have hgi : ∀ x ∈ φ.source, ∀ w, ⟪g x, w⟫ = ‖G x‖⁻¹ * fderiv ℝ φ x w 0 := fun x hx w => by
    rw [hg, real_inner_smul_left, inner_gradient_chart_zero hφ hx]
  refine ⟨g, hgs, fun q hq => ⟨hg1 q hq.1, fun v => ?_⟩, fun q hq => ?_⟩
  · have hcone : ∀ w, w ∈ tangentConeAt ℝ F q ↔ ⟪g q, w⟫ = 0 := fun w => by
      rw [mem_tangentConeAt_iff_of_surfaceChart hφ hF hq.1 hq.2, hgi q hq.1]
      simp [hG0 q hq.1]
    constructor
    · intro hv
      refine ⟨⟪g q, v⟫, ?_⟩
      have hperp : ⟪g q, v - ⟪g q, v⟫ • g q⟫ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hg1 q hq.1]
        ring
      have h1 := hv _ ((hcone _).2 hperp)
      refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      rw [inner_sub_left, h1, real_inner_smul_left, hperp]
      ring
    · rintro ⟨a, rfl⟩ w hw
      rw [real_inner_smul_left, (hcone w).1 hw, mul_zero]
  -- the height grows along the field
  set z : E3 × ℝ → E3 := fun p => p.1 + p.2 • g p.1 with hz
  have hgc : ContinuousAt (fun p : E3 × ℝ => g p.1) (q, 0) :=
    (hgs.continuousOn.continuousAt (φ.open_source.mem_nhds hq.1)).comp_of_eq
      continuous_fst.continuousAt rfl
  have hzc : ContinuousAt z (q, 0) := continuousAt_fst.add (continuousAt_snd.smul hgc)
  have hz0 : z (q, 0) = q := by simp [hz]
  set d : E3 × ℝ → ℝ := fun p => fderiv ℝ φ (z p) (g p.1) 0 with hd
  have hdc : ContinuousAt d (q, 0) := by
    have h1 : ContinuousAt (fun p => fderiv ℝ φ (z p)) (q, 0) :=
      ((continuousOn_fderiv_chart hφ).continuousAt (φ.open_source.mem_nhds hq.1)).comp_of_eq hzc hz0
    exact (PiLp.continuous_apply 2 _ (0 : Fin 3)).continuousAt.comp (h1.clm_apply hgc)
  have hd0 : 0 < d (q, 0) := by
    have h1 := hgi q hq.1 (g q)
    rw [real_inner_self_eq_norm_sq, hg1 q hq.1, one_pow] at h1
    rw [hd]
    dsimp only
    rw [hz0]
    by_contra hle
    nlinarith [mul_nonneg (inv_nonneg.2 (norm_nonneg (G q))) (neg_nonneg.2 (not_lt.1 hle))]
  have hev : ∀ᶠ p in 𝓝 (q, (0 : ℝ)), 0 < d p ∧ z p ∈ φ.source :=
    (hdc.eventually (eventually_gt_nhds hd0)).and
      (hzc.eventually_mem (φ.open_source.mem_nhds (by rw [hz0]; exact hq.1)))
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨δ, hδ, {x | pa x} ∩ F, inter_mem (nhdsWithin_le_nhds hpa) self_mem_nhdsWithin,
    fun x hx ε hε => ?_⟩
  have habs : ∀ t ∈ Ioo (-δ) δ, 0 < d (x, t) ∧ z (x, t) ∈ φ.source := fun t ht =>
    hab hx.1 (hδb (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht))
  set u : ℝ → ℝ := fun t => φ (z (x, t)) 0 with hu
  have hder : ∀ t ∈ Ioo (-δ) δ, HasDerivAt u (d (x, t)) t := fun t ht => by
    have h1 : HasDerivAt (fun s => z (x, s)) (g x) t := by
      simpa [hz] using ((hasDerivAt_id t).smul_const (g x)).const_add x
    exact (hasFDerivAt_chart_zero hφ (habs t ht).2).comp_hasDerivAt t h1
  have hmono : StrictMonoOn u (Ioo (-δ) δ) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => by
        rw [interior_Ioo] at ht
        rw [(hder t ht).deriv]
        exact (habs t ht).1
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hxs : x ∈ φ.source := by simpa [hz] using (habs 0 h0).2
  have hu0 : u 0 = 0 := by
    simpa [hu, hz] using (mem_iff_of_image_eq hF hxs).1 hx.2
  have he : ε ∈ Ioo (-δ) δ := ⟨by linarith [hε.1], hε.2⟩
  have he' : -ε ∈ Ioo (-δ) δ := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  constructor
  · refine (mem_iff_of_image_eq hC (habs ε he).2).2 ?_
    exact hu0 ▸ hmono h0 he hε.1
  · have hb := (mem_iff_of_image_eq hB (habs _ he').2).2
      (hu0 ▸ hmono he' h0 (by linarith [hε.1]) : u (-ε) < 0)
    simpa [hz, sub_eq_add_neg] using hb

/-- The unit normal of the first surface that points into the second colour. -/
theorem IsColouring.exists_normal (hc : IsColouring F S B C) (hS : IsClosed S)
    (hF : ∀ p ∈ F \ S, IsSurfaceAt F p) :
    ∃ nC : E3 → E3,
      (∀ q ∈ F \ S, ‖nC q‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, ⟪nC q, w⟫ = 0) ∧
      (∀ p ∈ F \ S, ∃ (U : Set E3) (g : E3 → E3), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
        ∀ q ∈ U ∩ (F \ S), nC q = g q) ∧
      ∀ K ⊆ F \ S, IsCompact K → ∃ δ > (0 : ℝ), ∀ q ∈ K, ∀ ε ∈ Ioo 0 δ,
        q + ε • nC q ∈ C ∧ q - ε • nC q ∈ B := by
  classical
  let nC : E3 → E3 := fun q => if h : ∃ v, PointsInto F B C q v then h.choose else 0
  have key : ∀ p ∈ F \ S, ∃ (U : Set E3) (g : E3 → E3), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      (∀ q ∈ U ∩ (F \ S), nC q = g q ∧ PointsInto F B C q (g q)) ∧
      ∃ δ > (0 : ℝ), ∃ W ∈ 𝓝[F] p, ∀ x ∈ W, ∀ ε ∈ Ioo 0 δ,
        x + ε • g x ∈ C ∧ x - ε • g x ∈ B := by
    intro p hp
    obtain ⟨φ, hφ, r, -, hps, -, -, -, -, hF', hC', hB'⟩ :=
      hc.exists_plane_form hS hp (hF p hp) univ_mem
    obtain ⟨g, hgs, hgn, hgδ⟩ := exists_local_field hφ hF' hC' hB'
    refine ⟨φ.source, g, φ.open_source, hps, hgs, fun q hq => ?_, hgδ p ⟨hps, hp.1⟩⟩
    obtain ⟨δ, hδ, W, hW, hWδ⟩ := hgδ q ⟨hq.1, hq.2.1⟩
    have hin : PointsInto F B C q (g q) :=
      ⟨(hgn q ⟨hq.1, hq.2.1⟩).1, ((hgn q ⟨hq.1, hq.2.1⟩).2 _).2 ⟨1, (one_smul ℝ _).symm⟩, by
        filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        exact hWδ q (mem_of_mem_nhdsWithin hq.2.1 hW) ε hε⟩
    refine ⟨?_, hin⟩
    have hex : ∃ v, PointsInto F B C q v := ⟨_, hin⟩
    obtain ⟨hv1, hv2, hv3⟩ := hex.choose_spec
    rw [show nC q = hex.choose from dif_pos hex]
    obtain ⟨a, ha⟩ := ((hgn q ⟨hq.1, hq.2.1⟩).2 _).1 hv2
    have habs : |a| = 1 := by
      rw [ha, norm_smul, hin.1, mul_one] at hv1
      exact hv1
    rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
    · rw [ha, one_smul]
    · obtain ⟨ε, h1, h2⟩ := (hv3.and hin.2.2).exists
      refine absurd h1.1 (disjoint_left.1 hc.disjoint ?_)
      rw [ha, neg_smul, one_smul, smul_neg, ← sub_eq_add_neg]
      exact h2.2
  refine ⟨nC, fun q hq => ?_, fun p hp => ?_, fun K hK hKc => ?_⟩
  · obtain ⟨U, g, -, hqU, -, h, -⟩ := key q hq
    obtain ⟨he, hi⟩ := h q ⟨hqU, hq⟩
    exact he.symm ▸ ⟨hi.1, hi.2.1⟩
  · obtain ⟨U, g, hU, hpU, hg, h, -⟩ := key p hp
    exact ⟨U, g, hU, hpU, hg, fun q hq => (h q hq).1⟩
  · refine hKc.induction_on (p := fun T => ∃ δ > (0 : ℝ), ∀ q ∈ T ∩ K, ∀ ε ∈ Ioo 0 δ,
      q + ε • nC q ∈ C ∧ q - ε • nC q ∈ B) ⟨1, one_pos, by simp⟩
      (fun s t hst h => ?_) (fun s t hs ht => ?_) (fun x hx => ?_) |>.imp
      fun δ h => ⟨h.1, fun q hq => h.2 q ⟨hq, hq⟩⟩
    · obtain ⟨δ, hδ, h⟩ := h
      exact ⟨δ, hδ, fun q hq => h q ⟨hst hq.1, hq.2⟩⟩
    · obtain ⟨δ, hδ, h⟩ := hs
      obtain ⟨δ', hδ', h'⟩ := ht
      exact ⟨min δ δ', lt_min hδ hδ', fun q hq ε hε => hq.1.elim
        (fun h₁ => h q ⟨h₁, hq.2⟩ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩)
        fun h₁ => h' q ⟨h₁, hq.2⟩ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩⟩
    · obtain ⟨U, g, hU, hxU, -, h, δ, hδ, W, hW, hWδ⟩ := key x (hK hx)
      exact ⟨W ∩ U, inter_mem (nhdsWithin_mono _ (hK.trans sdiff_subset) hW)
        (nhdsWithin_le_nhds (hU.mem_nhds hxU)), δ, hδ, fun q hq ε hε => by
        rw [(h q ⟨hq.1.2, hK hq.2⟩).1]; exact hWδ q hq.1.1 ε hε⟩

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m}

/-- The two surfaces of a crossed pair satisfy the hypotheses of `IsColouring.exists_normal`. -/
theorem IsCrossedPair.isSurfaceAt_of_notMem (h : IsCrossedPair L c F S) :
    (∀ p ∈ F \ S, IsSurfaceAt F p) ∧ ∀ p ∈ S \ F, IsSurfaceAt S p :=
  ⟨fun p hp => h.isSurfaceAt_left p ⟨hp.1, fun hL => hp.2 (h.inter_eq.symm.subset (.inl hL)).2⟩,
    fun p hp => h.isSurfaceAt_right p ⟨hp.1, fun hL => hp.2 (h.inter_eq.symm.subset (.inl hL)).1⟩⟩

end Knot.GordonLitherland
