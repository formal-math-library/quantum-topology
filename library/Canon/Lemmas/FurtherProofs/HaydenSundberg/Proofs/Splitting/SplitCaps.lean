/-
Split caps with the same boundary are isotopic.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FloerApplications.HaydenSundberg.TopologicalIsotopy
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Topology.DiscHomeomorph
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Splitting.HalfBalls
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Splitting.Uniqueness

/-!
# Uniqueness of split caps

Two split caps are carried to pairs of cones by homeomorphisms of the ball.  If the caps have the
same boundary then the two homeomorphisms differ on the sphere by one which carries the bases of
the cones to each other.  As splitting spheres are unique it can be changed, relative to a
neighbourhood of the bases, until it keeps the equator; then it extends to the ball linearly on the
cones.

## Main results

* `FurtherProofs.HaydenSundberg.topologicallyIsotopicRelBoundary_of_isSplitCap`
-/

open Set Metric Filter Function Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg

open HandleCalculus (core)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section Equator

/-- The height of the inverse stereographic projection. -/
private theorem stereoInv_three (x : E3) :
    (Knot.stereoInv x : E4) 3 = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  rw [Knot.stereoInv_apply]
  rfl

private theorem continuous_height : Continuous fun u : S3 => (u : E4) 3 :=
  (show Continuous fun x : E4 => x 3 by fun_prop).comp continuous_subtype_val

/-- The equator has a bicollar. -/
private theorem exists_equator :
    ∃ c : S2 × ℝ → S3, IsOpenEmbedding c ∧ core c = {u : S3 | (u : E4) 3 = 0} := by
  obtain ⟨P, hP, hPv, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  refine ⟨Knot.stereoInv ∘ P, Knot.isOpenEmbedding_stereoInv.comp hP, ?_⟩
  have hP0 : ∀ v : S2, P (v, 0) = v := fun v => by rw [hPv, Real.exp_zero, one_smul]
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    show (Knot.stereoInv (P (v, 0)) : E4) 3 = 0
    rw [hP0, stereoInv_three, mem_sphere_zero_iff_norm.1 v.2]
    norm_num
  · intro hu
    have hu' : u ∈ range Knot.stereoInv := by
      rw [Knot.range_stereoInv]
      exact fun h1 => zero_ne_one ((show (u : E4) 3 = 0 from hu).symm.trans h1)
    obtain ⟨x, rfl⟩ := hu'
    have hx : ‖x‖ = 1 := by
      have h1 : (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) = 0 := (stereoInv_three x).symm.trans hu
      rw [div_eq_zero_iff, or_iff_left (by positivity)] at h1
      nlinarith [norm_nonneg x]
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, congrArg Knot.stereoInv (hP0 _)⟩

/-- The equator separates the points of the two halves of the sphere. -/
private theorem separates_equator {x y : S3} (hx : (x : E4) 3 < 0) (hy : 0 < (y : E4) 3) :
    Separates {u : S3 | (u : E4) 3 = 0} x y := fun _ hW hxW hyW =>
  hW.intermediate_value hxW hyW continuous_height.continuousOn ⟨hx.le, hy.le⟩

/-- A homeomorphism of the sphere which keeps the equator keeps or exchanges the two halves. -/
private theorem sign_of_equator {g : S3 ≃ₜ S3} (hg : ∀ u : S3, (g u : E4) 3 = 0 ↔ (u : E4) 3 = 0) :
    (∀ u : S3, ((g u : E4) 3 < 0 ↔ (u : E4) 3 < 0) ∧ (0 < (g u : E4) 3 ↔ 0 < (u : E4) 3)) ∨
      ∀ u : S3, ((g u : E4) 3 < 0 ↔ 0 < (u : E4) 3) ∧ (0 < (g u : E4) 3 ↔ (u : E4) 3 < 0) := by
  have hconst : ∀ U : Set S3, IsPreconnected U → (∀ u ∈ U, (u : E4) 3 ≠ 0) →
      (∀ u ∈ U, (g u : E4) 3 < 0) ∨ ∀ u ∈ U, 0 < (g u : E4) 3 := fun U hU h0 => by
    by_contra! h
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := h
    obtain ⟨c, hc, hc'⟩ := hU.intermediate_value hb ha
      (continuous_height.comp g.continuous).continuousOn ⟨hb', ha'⟩
    exact h0 c hc ((hg c).1 hc')
  have hlow : IsPreconnected {u : S3 | (u : E4) 3 < 0} := by
    convert (convex_ball (0 : E3) 1).isPreconnected.image Knot.stereoInv
      Knot.isOpenEmbedding_stereoInv.continuous.continuousOn
    ext u
    constructor
    · intro (hu : (u : E4) 3 < 0)
      obtain ⟨x, rfl⟩ := Knot.range_stereoInv.superset
        (show (u : E4) 3 ≠ 1 from (hu.trans zero_lt_one).ne)
      rw [stereoInv_three, div_neg_iff] at hu
      have : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
      refine ⟨x, mem_ball_zero_iff.2 ?_, rfl⟩
      rcases hu with hu | hu <;> nlinarith [hu.1, hu.2, norm_nonneg x]
    · rintro ⟨x, hx, rfl⟩
      show (Knot.stereoInv x : E4) 3 < 0
      rw [stereoInv_three]
      exact div_neg_of_neg_of_pos
        (by nlinarith [mem_ball_zero_iff.1 hx, norm_nonneg x]) (by positivity)
  have hup : IsPreconnected {u : S3 | 0 < (u : E4) 3} := by
    convert hlow.image (fun u => -u) continuous_neg.continuousOn
    ext u
    refine ⟨fun hu => ⟨-u, ?_, neg_neg u⟩, ?_⟩
    · show (-(u : E4)) 3 < 0
      exact neg_neg_of_pos hu
    · rintro ⟨v, (hv : (v : E4) 3 < 0), rfl⟩
      exact neg_pos.2 hv
  have hpole : ∀ a : ℝ, |a| = 1 → ∃ u : S3, (g u : E4) 3 = a := fun a ha => by
    obtain ⟨u, hu⟩ := g.surjective
      ⟨poleAxis a, mem_sphere_zero_iff_norm.2 ((norm_poleAxis a).trans ha)⟩
    exact ⟨u, by rw [hu]; rfl⟩
  rcases hconst _ hlow fun _ h => ne_of_lt h with h1 | h1 <;>
    rcases hconst _ hup fun _ h => ne_of_gt h with h2 | h2
  · obtain ⟨u, hu⟩ := hpole 1 (by norm_num)
    rcases lt_trichotomy ((u : E4) 3) 0 with h | h | h
    · linarith [h1 u h]
    · linarith [(hg u).2 h]
    · linarith [h2 u h]
  · refine .inl fun u => ?_
    rcases lt_trichotomy ((u : E4) 3) 0 with h | h | h
    · have := h1 u h
      exact ⟨iff_of_true this h, iff_of_false this.not_gt h.not_gt⟩
    · rw [(hg u).2 h, h]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have := h2 u h
      exact ⟨iff_of_false this.not_gt h.not_gt, iff_of_true this h⟩
  · refine .inr fun u => ?_
    rcases lt_trichotomy ((u : E4) 3) 0 with h | h | h
    · have := h1 u h
      exact ⟨iff_of_false this.not_gt h.not_gt, iff_of_true this h⟩
    · rw [(hg u).2 h, h]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have := h2 u h
      exact ⟨iff_of_true this h, iff_of_false this.not_gt h.not_gt⟩
  · obtain ⟨u, hu⟩ := hpole (-1) (by norm_num)
    rcases lt_trichotomy ((u : E4) 3) 0 with h | h | h
    · linarith [h1 u h]
    · linarith [(hg u).2 h]
    · linarith [h2 u h]

end Equator

section Cones

/-- The cones over a set in the two halves of the ball. -/
private def cones (A : Set E4) : Set E4 := {y | ∃ x ∈ A, ∃ t ∈ Icc (0 : ℝ) 1, conePoint x t = y}

private theorem convexJoin_eq {M M' : Set E4} (hM : ∀ x ∈ M, ‖x‖ = 1 ∧ x 3 < 0)
    (hM' : ∀ x ∈ M', ‖x‖ = 1 ∧ 0 < x 3) :
    convexJoin ℝ {poleAxis (-1 / 2)} M ∪ convexJoin ℝ {poleAxis (1 / 2)} M' = cones (M ∪ M') := by
  ext y
  simp only [convexJoin_singleton_left, segment_eq_image', mem_union, mem_iUnion₂, cones,
    mem_ofPred_eq, or_and_right, exists_or, mem_image, exists_prop]
  refine or_congr (exists_congr fun x => and_congr_right fun hx => ?_)
    (exists_congr fun x => and_congr_right fun hx => ?_)
  · simp only [conePoint, if_pos (hM x hx).2]
  · simp only [conePoint, if_neg (hM' x hx).2.not_gt]

private theorem isClosed_convexJoin {M : Set E4} (hM : IsClosed M) (hMn : ∀ x ∈ M, ‖x‖ = 1)
    (a : E4) : IsClosed (convexJoin ℝ {a} M) := by
  have hc : IsCompact M := (isCompact_sphere 0 1).of_isClosed_subset hM fun x hx =>
    mem_sphere_zero_iff_norm.2 (hMn x hx)
  have h : convexJoin ℝ {a} M =
      (fun p : E4 × ℝ => a + p.2 • (p.1 - a)) '' M ×ˢ Icc (0 : ℝ) 1 := by
    ext y
    simp [convexJoin_singleton_left, segment_eq_image', and_assoc]
  rw [h]
  exact ((hc.prod isCompact_Icc).image (by fun_prop)).isClosed

private theorem norm_conePoint_le {x : E4} (hx : ‖x‖ = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖conePoint x t‖ ≤ (1 - t) * (1 / 2) + t := by
  set a := poleAxis (if x 3 < 0 then -1 / 2 else 1 / 2) with ha
  have ha2 : ‖a‖ = 1 / 2 := by
    rw [ha, norm_poleAxis]
    split_ifs <;> norm_num [abs_of_pos]
  have h1 : conePoint x t = (1 - t) • a + t • x := by
    rw [conePoint, ← ha, smul_sub, sub_smul, one_smul]
    abel
  have h2 := norm_add_le ((1 - t) • a) (t • x)
  rwa [← h1, norm_smul, norm_smul, hx, ha2, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.2 ht.2), mul_one] at h2

/-- The cones over a part of the sphere meet the sphere in this part. -/
private theorem mem_cones_iff {A : Set E4} (hA : ∀ x ∈ A, ‖x‖ = 1) {u : E4} (hu : ‖u‖ = 1) :
    u ∈ cones A ↔ u ∈ A := by
  refine ⟨?_, fun h => ⟨u, h, 1, ⟨zero_le_one, le_rfl⟩, conePoint_one u⟩⟩
  rintro ⟨x, hx, t, ht, rfl⟩
  have ht1 : t = 1 := ht.2.antisymm (by linarith [norm_conePoint_le (hA x hx) ht])
  rwa [ht1, conePoint_one]

/-- Near the sphere a closed subset of the ball lies over any neighbourhood of its trace. -/
private theorem exists_radius {C : Set E4} (hC : IsClosed C) {V : Set S3} (hV : IsOpen V)
    (h : ∀ u : S3, (u : E4) ∈ C → u ∈ V) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧ ∀ (u : S3) (r : ℝ), r₀ < r → r ≤ 1 → r • (u : E4) ∈ C → u ∈ V := by
  let Z : Set (S3 × ℝ) := Vᶜ ×ˢ Icc 0 1 ∩ {p | p.2 • (p.1 : E4) ∈ C}
  have hZ : IsCompact Z := (hV.isClosed_compl.isCompact.prod isCompact_Icc).inter_right
    (hC.preimage (by fun_prop))
  rcases Z.eq_empty_or_nonempty with h0 | h0
  · refine ⟨0, le_rfl, one_pos, fun u r hr hr1 hC => by_contra fun hu => ?_⟩
    exact h0.subset (show (u, r) ∈ Z from ⟨⟨hu, hr.le, hr1⟩, hC⟩)
  · obtain ⟨⟨u₀, r₀⟩, ⟨⟨hu₀, hr₀⟩, hC₀⟩, hmax⟩ := hZ.exists_isMaxOn h0 continuous_snd.continuousOn
    refine ⟨r₀, hr₀.1, hr₀.2.lt_of_ne fun h1 => hu₀ (h u₀ ?_), fun u r hr hr1 hC =>
      by_contra fun hu => ?_⟩
    · rwa [mem_ofPred_eq, h1, one_smul] at hC₀
    · exact (hmax (show (u, r) ∈ Z from ⟨⟨hu, hr₀.1.trans hr.le, hr1⟩, hC⟩)).not_gt hr

end Cones

/-- A homeomorphism of the ball keeps the interior. -/
private theorem norm_lt_one_of_homeomorph (θ : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1)
    {p : closedBall (0 : E4) 1} (hp : ‖(p : E4)‖ < 1) : ‖(θ p : E4)‖ < 1 := by
  classical
  let f : E4 → E4 := fun v => if hv : v ∈ closedBall (0 : E4) 1 then θ ⟨v, hv⟩ else 0
  have hf : ∀ v (hv : v ∈ closedBall (0 : E4) 1), f v = θ ⟨v, hv⟩ := fun v hv => dif_pos hv
  have hsub : ball (0 : E4) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp θ.continuous).congr fun v => (hf v v.2).symm
  have hop : IsOpen (f '' ball (0 : E4) 1) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball (hc.mono hsub) fun v hv w hw e => by
      rw [hf v (hsub hv), hf w (hsub hw)] at e
      exact congrArg Subtype.val (θ.injective (Subtype.ext e))
  have himage : f '' ball (0 : E4) 1 ⊆ closedBall 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hf v (hsub hv)]
    exact (θ _).2
  have := interior_maximal himage hop ⟨p, mem_ball_zero_iff.2 hp, hf p p.2⟩
  rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this

/-- A homeomorphism of the ball keeps the sphere. -/
private theorem norm_eq_one_of_homeomorph (θ : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1)
    (p : closedBall (0 : E4) 1) (hp : ‖(p : E4)‖ = 1) : ‖(θ p : E4)‖ = 1 := by
  refine (mem_closedBall_zero_iff.1 (θ p).2).antisymm (not_lt.1 fun h => ?_)
  have := norm_lt_one_of_homeomorph θ.symm h
  rw [θ.symm_apply_apply] at this
  exact this.ne hp

/-- A homeomorphism of the sphere which carries two pieces in its halves to two such pieces extends
to the ball so that the cones over the pieces go to each other. -/
private theorem exists_extension_of_cones {g : S3 ≃ₜ S3} {M M₁ N N₁ : Set E4}
    (hM : IsPreconnected M ∧ ∀ x ∈ M, ‖x‖ = 1 ∧ x 3 < 0)
    (hM₁ : IsPreconnected M₁ ∧ ∀ x ∈ M₁, ‖x‖ = 1 ∧ 0 < x 3)
    (hN : IsClosed N ∧ IsConnected N ∧ ∀ x ∈ N, ‖x‖ = 1 ∧ x 3 < 0)
    (hN₁ : IsClosed N₁ ∧ IsConnected N₁ ∧ ∀ x ∈ N₁, ‖x‖ = 1 ∧ 0 < x 3)
    (hg : ∀ u : S3, (u : E4) ∈ M ∪ M₁ ↔ (g u : E4) ∈ N ∪ N₁) :
    ∃ G : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1,
      (∀ (x : closedBall (0 : E4) 1) (u : S3), (x : E4) = u → (G x : E4) = g u) ∧
      ∀ x : closedBall (0 : E4) 1, (x : E4) ∈ cones (M ∪ M₁) ↔ (G x : E4) ∈ cones (N ∪ N₁) := by
  have hA : ∀ u : S3, (u : E4) ∈ M ∪ M₁ → (u : E4) 3 ≠ 0 := fun u hu =>
    hu.elim (fun h => (hM.2 _ h).2.ne) fun h => (hM₁.2 _ h).2.ne'
  have hA' : ∀ u : S3, (u : E4) ∈ N ∪ N₁ → (u : E4) 3 ≠ 0 := fun u hu =>
    hu.elim (fun h => (hN.2.2 _ h).2.ne) fun h => (hN₁.2.2 _ h).2.ne'
  have hpre : ∀ {Q : Set E4}, IsPreconnected Q → (∀ x ∈ Q, ‖x‖ = 1) →
      IsPreconnected (Subtype.val ⁻¹' Q : Set S3) := fun {Q} hQ hn => by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 fun x hx => mem_sphere_zero_iff_norm.2 (hn x hx)]
    exact hQ
  obtain ⟨x, hx⟩ := hN.2.1.nonempty
  obtain ⟨y, hy⟩ := hN₁.2.1.nonempty
  lift x to S3 using mem_sphere_zero_iff_norm.2 (hN.2.2 x hx).1
  lift y to S3 using mem_sphere_zero_iff_norm.2 (hN₁.2.2 y hy).1
  obtain ⟨c, hc, hcE⟩ := exists_equator
  have hgc : core (g ∘ c) = g '' core c := range_comp g fun v => c (v, 0)
  have hsep : Separates (core (g ∘ c)) x y := by
    have hmem : ∀ z : S3, (z : E4) ∈ N ∪ N₁ → (g.symm z : E4) ∈ M ∪ M₁ := fun z hz =>
      (hg _).2 (by rwa [g.apply_symm_apply])
    -- a connected piece does not meet both sides
    have hno : ∀ Q : Set E4, IsPreconnected Q → (∀ x ∈ Q, ‖x‖ = 1) → Q ⊆ M ∪ M₁ →
        (g.symm x : E4) ∈ Q → (g.symm y : E4) ∉ Q := fun Q hQ hn hQA h1 h2 => by
      obtain ⟨_, ⟨u, hu, rfl⟩, h3⟩ := separates_equator (hN.2.2 _ hx).2 (hN₁.2.2 _ hy).2 _
        ((hpre hQ hn).image g g.continuous.continuousOn) ⟨_, h1, g.apply_symm_apply x⟩
        ⟨_, h2, g.apply_symm_apply y⟩
      exact hA' _ ((hg u).1 (hQA hu)) h3
    intro W hW hxW hyW
    have hW' : IsPreconnected (g ⁻¹' W) := g.isPreconnected_preimage.2 hW
    have hxW' : g.symm x ∈ g ⁻¹' W := by rwa [mem_preimage, g.apply_symm_apply]
    have hyW' : g.symm y ∈ g ⁻¹' W := by rwa [mem_preimage, g.apply_symm_apply]
    obtain ⟨u, hu, hu0⟩ : (g ⁻¹' W ∩ {u : S3 | (u : E4) 3 = 0}).Nonempty := by
      rcases hmem x (.inl hx) with h1 | h1 <;> rcases hmem y (.inr hy) with h2 | h2
      · exact absurd h2 (hno M hM.1 (fun z hz => (hM.2 z hz).1) subset_union_left h1)
      · exact separates_equator (hM.2 _ h1).2 (hM₁.2 _ h2).2 _ hW' hxW' hyW'
      · exact separates_equator (hM.2 _ h2).2 (hM₁.2 _ h1).2 _ hW' hyW' hxW'
      · exact absurd h2 (hno M₁ hM₁.1 (fun z hz => (hM₁.2 z hz).1) subset_union_right h1)
    exact ⟨g u, hu, hgc ▸ mem_image_of_mem g (hcE ▸ hu0)⟩
  obtain ⟨θ, V, hV, hNV, hθ, hθc⟩ := exists_isotopy_of_separates (g.isOpenEmbedding.comp hc) hc
    (hN.1.preimage continuous_subtype_val) (hN₁.1.preimage continuous_subtype_val)
    (hpre hN.2.1.isPreconnected fun x hx => (hN.2.2 x hx).1)
    (hpre hN₁.2.1.isPreconnected fun x hx => (hN₁.2.2 x hx).1) hx hy
    (disjoint_left.2 fun z hz hzc => by
      rw [hgc] at hzc
      obtain ⟨u, hu, rfl⟩ := hzc
      exact hA u ((hg u).2 hz) (hcE.subset hu))
    (disjoint_left.2 fun z hz hzc => hA' z hz (hcE.subset hzc)) hsep
    (hcE ▸ separates_equator (hN.2.2 _ hx).2 (hN₁.2.2 _ hy).2)
  have hfix : ∀ u : S3, (u : E4) ∈ N ∪ N₁ → θ u = u := fun u hu =>
    let ⟨_, _, _, hF1, hFA⟩ := hθ
    congrArg Prod.snd ((hF1 u).symm.trans (hFA 1 u (hNV hu)))
  obtain ⟨G, hGs, hGc⟩ := exists_extension_of_equator (g := g.trans θ) (sign_of_equator fun u => by
    have h1 : θ (g u) ∈ core c ↔ u ∈ core c := by
      conv_lhs => rw [← hθc, hgc, θ.injective.mem_set_image, g.injective.mem_set_image]
    rwa [hcE] at h1)
  have hC : IsClosed (cones (N ∪ N₁)) := by
    rw [← convexJoin_eq hN.2.2 hN₁.2.2]
    exact (isClosed_convexJoin hN.1 (fun x hx => (hN.2.2 x hx).1) _).union
      (isClosed_convexJoin hN₁.1 (fun x hx => (hN₁.2.2 x hx).1) _)
  obtain ⟨r₀, hr0, hr1, hr⟩ := exists_radius hC hV fun u hu => hNV <|
    (mem_cones_iff (fun x hx => hx.elim (fun h => (hN.2.2 x h).1) fun h => (hN₁.2.2 x h).1)
      (mem_sphere_zero_iff_norm.1 u.2)).1 hu
  obtain ⟨Θ, hΘn, hΘs, hΘ0, hΘV⟩ := exists_collarExtension hθ hr1
  have hΘC : ∀ x : E4, ‖x‖ ≤ 1 → x ∈ cones (N ∪ N₁) → Θ x = x := fun x hx hxC => by
    rcases le_or_gt ‖x‖ r₀ with h | h
    · exact hΘ0 x h
    · have h0 : x ≠ 0 := norm_pos_iff.1 (hr0.trans_lt h)
      let u : S3 := Homeomorph.unitDir x h0
      have hu : ‖x‖ • (u : E4) = x := by
        show ‖x‖ • ‖x‖⁻¹ • x = x
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
      rw [← hu]
      exact hΘV u (hr u ‖x‖ h hx (hu.symm ▸ hxC)) _ (norm_nonneg x)
  let ΘB : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1 := Θ.subtype fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, hΘn]
  have hΘB : ∀ x, (ΘB x : E4) = Θ x := fun _ => rfl
  have hB : ∀ x : closedBall (0 : E4) 1, ‖(x : E4)‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 x.2
  refine ⟨G.trans ΘB.symm, fun x u hxu => ?_, fun x => ?_⟩
  · have h1 : ΘB ⟨g u, sphere_subset_closedBall (g u).2⟩ = G x :=
      Subtype.ext ((hΘs (g u)).trans (hGs x u hxu).symm)
    show (ΘB.symm (G x) : E4) = g u
    rw [← h1, ΘB.symm_apply_apply]
  · have h1 : ∀ z, (ΘB.symm z : E4) ∈ cones (N ∪ N₁) ↔ (z : E4) ∈ cones (N ∪ N₁) := fun z => by
      obtain ⟨w, rfl⟩ := ΘB.surjective z
      rw [ΘB.symm_apply_apply]
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · rwa [hΘB, hΘC w (hB w) hw]
      · rw [← Θ.injective (hΘC _ (hB (ΘB w)) hw)]
        exact hw
    show _ ↔ (ΘB.symm (G x) : E4) ∈ _
    rw [h1]
    constructor
    · rintro ⟨u, hu, t, ht, hx⟩
      lift u to S3 using mem_sphere_zero_iff_norm.2
        (hu.elim (fun h => (hM.2 u h).1) fun h => (hM₁.2 u h).1)
      have hu' := (hg u).1 hu
      refine ⟨g u, hu', t, ht, ?_⟩
      rw [hGc x u (hA u hu) t ht hx.symm]
      exact congrArg (fun v : S3 => conePoint v t) (hfix _ hu').symm
    · rintro ⟨v, hv, t, ht, hx⟩
      lift v to S3 using mem_sphere_zero_iff_norm.2
        (hv.elim (fun h => (hN.2.2 v h).1) fun h => (hN₁.2.2 v h).1)
      have hu : (g.symm v : E4) ∈ M ∪ M₁ := (hg _).2 (by rwa [g.apply_symm_apply])
      refine ⟨g.symm v, hu, t, ht, ?_⟩
      have hn : ‖conePoint (g.symm v) t‖ ≤ 1 :=
        (norm_conePoint_le (mem_sphere_zero_iff_norm.1 (g.symm v).2) ht).trans (by linarith [ht.2])
      have h2 := hGc ⟨_, mem_closedBall_zero_iff.2 hn⟩ (g.symm v) (hA _ hu) t ht rfl
      rw [show g.trans θ (g.symm v) = v by
        show θ (g (g.symm v)) = v
        rw [g.apply_symm_apply, hfix v hv], hx] at h2
      exact congrArg Subtype.val (G.injective (Subtype.ext h2))

/-- **Uniqueness of split caps.** Two split caps with the same boundary are topologically isotopic
rel boundary. -/
theorem topologicallyIsotopicRelBoundary_of_isSplitCap {T T' : Set E4} (hT : IsSplitCap T)
    (hT' : IsSplitCap T') (h : T ∩ sphere 0 1 = T' ∩ sphere 0 1) :
    Knot.TopologicallyIsotopicRelBoundary T T' := by
  obtain ⟨hTB, H, M, M₁, hM, hM₁, hH⟩ := hT
  obtain ⟨hTB', H', N, N₁, hN, hN₁, hH'⟩ := hT'
  rw [convexJoin_eq hM.2.2 hM₁.2.2] at hH
  rw [convexJoin_eq hN.2.2 hN₁.2.2] at hH'
  have hmem : ∀ {T A : Set E4} {H : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1},
      (fun x => (H x : E4)) '' (Subtype.val ⁻¹' T) = cones A → ∀ x : closedBall (0 : E4) 1,
      (x : E4) ∈ T ↔ (H x : E4) ∈ cones A := fun {T A H} h x => by
    rw [← h]
    exact ((Subtype.val_injective.comp H.injective).mem_set_image (s := Subtype.val ⁻¹' T)).symm
  let g : S3 ≃ₜ S3 := Homeomorph.sphereRestrict (H.symm.trans H') (norm_eq_one_of_homeomorph _)
    (norm_eq_one_of_homeomorph (H.symm.trans H').symm)
  obtain ⟨G, hGs, hGc⟩ := exists_extension_of_cones (g := g) ⟨hM.2.1.isPreconnected, hM.2.2⟩
    ⟨hM₁.2.1.isPreconnected, hM₁.2.2⟩ hN hN₁ fun u => by
      let v : closedBall (0 : E4) 1 := ⟨u, sphere_subset_closedBall u.2⟩
      have hv : ‖(H.symm v : E4)‖ = 1 :=
        norm_eq_one_of_homeomorph H.symm v (mem_sphere_zero_iff_norm.1 u.2)
      have hTT : (H.symm v : E4) ∈ T ↔ (H.symm v : E4) ∈ T' := by
        have h1 := Set.ext_iff.1 h (H.symm v)
        rwa [mem_inter_iff, mem_inter_iff, and_iff_left (mem_sphere_zero_iff_norm.2 hv),
          and_iff_left (mem_sphere_zero_iff_norm.2 hv)] at h1
      rw [hmem hH, hmem hH', H.apply_symm_apply] at hTT
      rwa [mem_cones_iff (fun x hx => hx.elim (fun h => (hM.2.2 x h).1) fun h => (hM₁.2.2 x h).1)
        (mem_sphere_zero_iff_norm.1 u.2), mem_cones_iff (fun x hx => hx.elim
          (fun h => (hN.2.2 x h).1) fun h => (hN₁.2.2 x h).1)
        (norm_eq_one_of_homeomorph H' _ hv)] at hTT
  rw [FarFloer.HaydenSundberg.topologicallyIsotopicRelBoundary_iff_exists_homeomorph]
  refine ⟨hTB, hTB', (H.trans G).trans H'.symm, fun x hx => ?_, ?_⟩
  · show H'.symm (G (H x)) = x
    rw [H'.symm_apply_eq]
    refine Subtype.ext ((hGs (H x) ⟨H x, mem_sphere_zero_iff_norm.2
      (norm_eq_one_of_homeomorph H x hx)⟩ rfl).trans ?_)
    show (H' (H.symm (H x)) : E4) = H' x
    rw [H.symm_apply_apply]
  · have key : ∀ x : closedBall (0 : E4) 1, (x : E4) ∈ T ↔ (H'.symm (G (H x)) : E4) ∈ T' :=
      fun x => by rw [hmem hH, hmem hH', H'.apply_symm_apply, hGc]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (key x).1 hx
    · obtain ⟨x, hx⟩ := ((H.trans G).trans H'.symm).surjective ⟨y, hTB' hy⟩
      have hx' : (H'.symm (G (H x)) : E4) = y := congrArg Subtype.val hx
      exact ⟨x, (key x).2 (hx'.symm ▸ hy), hx'⟩

end FurtherProofs.HaydenSundberg
