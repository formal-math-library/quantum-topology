/-
Frames of a diagram are joined to standard ones by paths and agreements near the content.
-/
import Canon.Lemmas.Lasagna.EmptyLink
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainFrame
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainPole
import Canon.Lemmas.Lasagna.GlTwo.Coned.ToReading
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereCongr

/-!
# Chains of frames

A frame is joined by a path of frames, with the image of the pole standing still, to one that
agrees with the standard frame of that point near the content and, on the spheres, round the links.
Two standard frames are joined by a path of rotations.  So any two frames are the ends of a chain of
paths that agree near the content and round the links where they meet.

## Main results

* `Lasagna.GlTwo.exists_path_standardFrame`: the path to a standard frame.
* `Lasagna.GlTwo.exists_standardFrame_path`: paths of standard frames.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Finite ι]
  {L : ι → SphereLink} {T : SphereLink} (D : Lasagna.Diagram L T)

/-- Two points of the sphere are joined by a path. -/
theorem exists_spherePath (a b : S3) :
    ∃ γ : ℝ → S3, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧ γ 0 = a ∧ γ 1 = b := by
  have he : ∀ x : S3, x ∉ (OrientedFramedLink.empty (𝓡 3) S3).carrier := fun x h => by
    rw [(OrientedFramedLink.eq_empty_iff_carrier_eq_empty _).1 rfl] at h
    exact h
  obtain ⟨γ, h1, -, h2, h3⟩ := exists_polePath _ (he a) (he b)
  exact ⟨γ, h1, h2, h3⟩

theorem isCompact_segments_carrier (K : SphereLink) : IsCompact (segments K.carrier) := by
  obtain ⟨n, M, hM⟩ := exists_link_carrier K
  exact ((isCompact_Icc.prod (hM ▸ Knot.Link.isCompact_carrier M)).image
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).insert 0

theorem isClosed_sphereLink_carrier (K : SphereLink) : IsClosed K.carrier := by
  obtain ⟨n, M, hM⟩ := exists_link_carrier K
  exact hM ▸ (Knot.Link.isCompact_carrier M).isClosed

/-- A closed set of the sphere that misses a point lies outside a round cap about it. -/
theorem exists_cap {S : Set S3} (hS : IsClosed S) {x : S3} (hx : x ∉ S) :
    ∃ ε, 0 < ε ∧ ε < 2 ∧ ∀ z ∈ S, ε < dist z x := by
  obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.1 hS.isOpen_compl x hx
  refine ⟨min (δ / 2) 1, by positivity, (min_le_right _ _).trans_lt one_lt_two, fun z hz => ?_⟩
  by_contra h
  exact hδS ((le_of_not_gt h).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))) hz

/-- The unit sphere outside a cap, as a set of space-time. -/
def outsideCap (x : S3) (ε : ℝ) : Set E4 := sphere 0 1 ∩ {u | ε ≤ dist u x}

theorem isClosed_outsideCap (x : S3) (ε : ℝ) : IsClosed (outsideCap x ε) :=
  Metric.isClosed_sphere.inter (isClosed_le continuous_const (continuous_id.dist continuous_const))

theorem outsideCap_subset (x : S3) (ε : ℝ) : outsideCap x ε ⊆ closedBall 0 1 :=
  inter_subset_left.trans sphere_subset_closedBall

theorem center_notMem_outsideCap {x : S3} {ε : ℝ} (hε : 0 < ε) : (x : E4) ∉ outsideCap x ε :=
  fun h => hε.not_ge (le_of_le_of_eq h.2 (dist_self (x : E4)))

theorem coe_mem_outsideCap {x z : S3} {ε : ℝ} (h : ε < dist z x) : (z : E4) ∈ outsideCap x ε :=
  ⟨z.2, h.le⟩

/-- The coordinates of one ball are joined to some that move nothing near the segments and round
the link. -/
theorem exists_coordPath (c : BallChange P) (p₀ : P) (K : SphereLink) :
    ∃ d : BallChange ℝ, (∀ y, d.coord (0, y) = c.coord (p₀, y)) ∧
      (∀ y ∈ segments (d.sphereDiffeo 1 ⁻¹' K.carrier), ∀ᶠ v in 𝓝 y, d.coord (1, v) = v) ∧
      AgreeRound (d.sphereDiffeo 1) id K.carrier := by
  set w : S3 := c.sphereDiffeo p₀ Pole.pole
  set h : BallChange ℝ := (c.comap (fun _ : ℝ => p₀) contDiff_const).trans
    (BallChange.rotation (γ := fun _ => w) contMDiff_const).symm
  have hh : ∀ y, h.coord (0, y) = Pole.turn w (c.coord (p₀, y)) := fun y => by
    rw [BallChange.trans_coord, BallChange.symm_coord, BallChange.rotation_coordInv,
      BallChange.comap_coord]
  have hq : h.coord (0, (Pole.pole : E4)) = Pole.pole := (hh _).trans (Pole.turn_self w)
  obtain ⟨x, hxK, hx⟩ := exists_notMem_carrier_of_finite K (finite_singleton Pole.pole)
  have hK1 : segments K.carrier ⊆ closedBall 0 1 := fun u hu =>
    mem_closedBall_zero_iff.2 (norm_le_one_of_mem_segments hu)
  have hxC : (x : E4) ∉ segments K.carrier := by
    rintro (e | ⟨⟨r, v⟩, ⟨hr, hv⟩, e⟩)
    · simpa [e] using mem_sphere_zero_iff_norm.1 x.2
    · have hn := congrArg (fun z : E4 => ‖z‖) e
      simp only [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mem_sphere_zero_iff_norm.1 x.2, mul_one,
        Real.norm_of_nonneg hr.1] at hn
      simp only [hn, one_smul] at e
      exact hxK (Subtype.ext e ▸ hv)
  obtain ⟨ε, hε, hε', hcap⟩ := exists_cap (isClosed_sphereLink_carrier K) hxK
  obtain ⟨B, h0, -, U, hU, hCU, h1⟩ := h.exists_join_id 0 (q := Pole.pole) (q' := x)
    (fun e => hx e) hq ((isCompact_segments_carrier K).isClosed.union (isClosed_outsideCap x ε))
    (union_subset hK1 (outsideCap_subset x ε))
    (fun e => e.elim hxC (center_notMem_outsideCap hε))
  obtain ⟨γ, hγ, e0, e1⟩ := exists_spherePath w Pole.pole
  set d := B.trans (BallChange.rotation hγ)
  have hd : ∀ u y, d.coord (u, y) = (Pole.turn (γ u)).symm (B.coord (u, y)) := fun _ _ => rfl
  have hd1 : ∀ y ∈ U, d.coord (1, y) = y := fun y hy => by
    rw [hd, e1, Pole.turn_pole, h1 y hy]
    rfl
  refine ⟨d, fun y => ?_, fun y hy => ?_, .of_cap x hε hε' (fun z hz => Subtype.ext ?_) hcap⟩
  · rw [hd, e0, h0, hh, LinearIsometryEquiv.symm_apply_apply]
  · have key : ∀ v ∈ K.carrier, d.sphereDiffeo 1 v = v := fun v hv =>
      Subtype.ext (hd1 v (hCU (Or.inl (coe_mem_segments hv))))
    have hpre : d.sphereDiffeo 1 ⁻¹' K.carrier = K.carrier := by
      ext v
      show d.sphereDiffeo 1 v ∈ K.carrier ↔ v ∈ K.carrier
      refine ⟨fun hv => ?_, fun hv => (key v hv).symm ▸ hv⟩
      have e : d.sphereDiffeo 1 v = v := (d.sphereDiffeo 1).injective (key _ hv)
      rwa [e] at hv
    rw [hpre] at hy
    filter_upwards [hU.mem_nhds (hCU (Or.inl hy))] using hd1
  · exact hd1 z (hCU (Or.inr (coe_mem_outsideCap hz)))

/-- **A frame is joined to one that agrees with a standard frame near the content and round the
links.** -/
theorem exists_path_standardFrame (A : BallChange P) (c : ι → BallChange P) (p₀ : P) :
    ∃ Γ : BallFrame ℝ D, (frameOf D A c).SameAt Γ p₀ 0 ∧
      (∀ s, Γ.view.output s Pole.pole = A.sphereDiffeo p₀ Pole.pole) ∧
      Γ.AgreesAt (standardFrame D (γ := fun _ : ℝ => A.sphereDiffeo p₀ Pole.pole) contMDiff_const)
        1 0 ∧
      (∀ i, AgreeRound (Γ.sphereCoord i 1)
        ((standardFrame D (γ := fun _ : ℝ => A.sphereDiffeo p₀ Pole.pole)
          contMDiff_const).sphereCoord i (0 : ℝ))
        ((standardFrame D (γ := fun _ : ℝ => A.sphereDiffeo p₀ Pole.pole)
          contMDiff_const).sphereCoord i (0 : ℝ) ⁻¹' (L i).carrier)) ∧
      AgreeRound (Γ.view.output 1)
        ((standardFrame D (γ := fun _ : ℝ => A.sphereDiffeo p₀ Pole.pole)
          contMDiff_const).view.output (0 : ℝ))
        ((standardFrame D (γ := fun _ : ℝ => A.sphereDiffeo p₀ Pole.pole)
          contMDiff_const).view.output (0 : ℝ) ⁻¹' T.carrier) := by
  set q := A.sphereDiffeo p₀ Pole.pole
  set R : BallChange ℝ := BallChange.rotation (γ := fun _ => q) contMDiff_const
  set r : E4 ≃ₗᵢ[ℝ] E4 := (Pole.turn q).symm
  have hR : ∀ x, R.coord x = r x.2 := fun x => BallChange.rotation_coord _ x
  set A' := A.comap (fun _ : ℝ => p₀) contDiff_const
  set h : BallChange ℝ := A'.trans R.symm
  have hh : ∀ y, h.coord (0, y) = r.symm (A.coord (p₀, y)) := fun y => by
    rw [BallChange.trans_coord, BallChange.symm_coord, BallChange.rotation_coordInv,
      BallChange.comap_coord]
    rfl
  have hq : h.coord (0, (Pole.pole : E4)) = Pole.pole := by
    rw [hh, show A.coord (p₀, (Pole.pole : E4)) = q from rfl]
    exact Pole.turn_self q
  obtain ⟨x, hxT, hxq⟩ := exists_notMem_carrier_of_finite T (finite_singleton q)
  set q' : S3 := Manifold.sphereEquiv r.symm x
  have hne : q' ≠ Pole.pole := fun e => hxq (by
    refine Subtype.ext (r.symm.injective ?_)
    exact (congrArg Subtype.val e).trans (Pole.turn_self q).symm)
  set S : Set S3 := R.sphereDiffeo 0 ⁻¹' T.carrier
  have hq'S : q' ∉ S := fun e => hxT (by
    rwa [mem_preimage, show R.sphereDiffeo 0 q' = x from
      Subtype.ext ((hR (0, (q' : E4))).trans (r.apply_symm_apply _))] at e)
  obtain ⟨ε, hε, hε', hcap⟩ := exists_cap
    ((isClosed_sphereLink_carrier T).preimage (R.sphereDiffeo 0).continuous) hq'S
  set C : Set E4 := r ⁻¹' content D
  have hsub := content_subset D
  have hcomp : IsCompact (content D) := (Surface.isCompact_points D.surface).union
    (isCompact_iUnion fun i => by
      obtain ⟨he, hs, hd, -, -⟩ := ballChart_spec (D.ball i)
      exact (isCompact_closedBall (0 : E4) 1).image_of_continuousOn
        ((he ▸ hd).continuousOn.mono hs))
  have hC : IsClosed C := hcomp.isClosed.preimage r.continuous
  have hC1 : C ⊆ closedBall 0 1 := fun y hy => by
    rw [mem_closedBall_zero_iff, ← r.norm_map]
    exact mem_closedBall_zero_iff.1 (hsub hy)
  have hq'C : (q' : E4) ∉ C := fun hy => by
    have hy' : (x : E4) ∈ content D := by
      have : r (r.symm (x : E4)) ∈ content D := hy
      rwa [r.apply_symm_apply] at this
    rcases hy' with hS | hB
    · exact hxT ((coe_mem_carrier_iff D x).1 hS)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hB
      have hlt := mem_ball_zero_iff.1 (D.image_subset' i hi)
      rw [mem_sphere_zero_iff_norm.1 x.2] at hlt
      exact lt_irrefl _ hlt
  obtain ⟨B, h0, hfix, U, hU, hCU, h1⟩ := h.exists_join_id 0 hne hq
    (hC.union (isClosed_outsideCap q' ε)) (union_subset hC1 (outsideCap_subset q' ε))
    (fun e => e.elim hq'C (center_notMem_outsideCap hε))
  choose d hd0 hd1 hdA using fun i => exists_coordPath (c i) p₀ (L i)
  have hV : ∀ u y, (B.trans R).coord (u, y) = r (B.coord (u, y)) :=
    fun u y => hR (u, B.coord (u, y))
  refine ⟨frameOf D (B.trans R) d,
    sameAt_frameOf (Eventually.of_forall fun y => ?_) fun i => Eventually.of_forall (hd0 i),
    fun s => Subtype.ext ?_, agreesAt_frameOf (fun y hy hyc => ?_) fun i y hy => ?_,
    fun i => hdA i, .of_cap q' hε hε' (fun z hz => Subtype.ext ?_) hcap⟩
  · rw [hV, h0, hh, r.apply_symm_apply]
  · show (B.trans R).coord (s, (Pole.pole : E4)) = q
    rw [hV, hfix]
    exact (LinearIsometryEquiv.symm_apply_eq _).2 (Pole.turn_self q).symm
  · rw [hV] at hyc
    set v := B.coord (1, y)
    have hv : B.coord (1, v) = v := h1 v (hCU (Or.inl hyc))
    have hvy : v = y := by
      have hv1 := B.norm_coord_le 1 hy
      conv_lhs => rw [← B.coordInv_coord (B.mem_source' 1 v hv1), hv]
      exact B.coordInv_coord (B.mem_source' 1 y hy)
    filter_upwards [hU.mem_nhds (hCU (Or.inl (hvy ▸ hyc)))] with u hu
    rw [hV, h1 u hu]
    exact hR _
  · exact (hd1 i y hy).mono fun v hv => hv.symm
  · show (B.trans R).coord (1, (z : E4)) = R.coord (0, (z : E4))
    rw [hV, h1 z (hCU (Or.inr (coe_mem_outsideCap hz))), hR]

/-- **Standard frames of two points off the outer link are joined by a path of standard ones.** -/
theorem exists_standardFrame_path {a b : S3} (ha : a ∉ T.carrier) (hb : b ∉ T.carrier) :
    ∃ Γ : BallFrame ℝ D, (∀ s, Γ.view.output s Pole.pole ∉ T.carrier) ∧
      (standardFrame D (γ := fun _ : ℝ => a) contMDiff_const).SameAt Γ 0 0 ∧
      (standardFrame D (γ := fun _ : ℝ => b) contMDiff_const).SameAt Γ 0 1 := by
  obtain ⟨γ, hγ, hoff, e0, e1⟩ := exists_polePath T ha hb
  have key : ∀ (x : S3) (u : ℝ), γ u = x →
      (standardFrame D (γ := fun _ : ℝ => x) contMDiff_const).SameAt (standardFrame D hγ) 0 u :=
    fun x u e => sameAt_frameOf (Eventually.of_forall fun y => by
      rw [BallChange.rotation_coord, BallChange.rotation_coord, e])
      fun _ => Eventually.of_forall fun _ => rfl
  exact ⟨standardFrame D hγ,
    fun s => (BallChange.sphereDiffeo_rotation_pole hγ s).symm ▸ hoff s,
    key a 0 e0, key b 1 e1⟩

end Lasagna.GlTwo

end
