/-
An arc in a closed disc of a planar surface has a side in the disc near each of its points.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.TopManifold.FlatModels

/-!
# A side of an arc in a disc

A closed disc in a subspace of the plane contains, near each point of an arc in it, one of the two
sides of the arc.  For a homeomorphism of the plane makes the disc round, and near a point of the
circle the outside of the round disc is connected, so it lies on one side of the arc.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_homeomorph_image_eq_closedBall`: closed discs in the plane are
  round up to a homeomorphism of the plane.
* `FurtherTheorems.GraphLikeBasis.exists_side_mem`: the side of the arc.
-/

open Set Metric Filter Topology

namespace FurtherTheorems.GraphLikeBasis

/-- A closed disc in the plane is the unit disc, up to a homeomorphism of the plane. -/
theorem exists_homeomorph_image_eq_closedBall {K : Set ℂ}
    (φ : K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ Ψ : ℂ ≃ₜ ℂ, Ψ '' K = closedBall 0 1 := by
  classical
  set χ := Complex.closedBallHomeomorphEuclidean.trans φ.symm
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, ∀ z : closedBall (0 : ℂ) 1, H z = χ z :=
    ⟨fun z => if h : z ∈ closedBall (0 : ℂ) 1 then χ ⟨z, h⟩ else 0, fun z => dif_pos z.2⟩
  have hc : ContinuousOn H (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp χ.continuous).congr fun z => (hH z).symm
  have hi : InjOn H (closedBall 0 1) := fun x hx y hy h => by
    rw [hH ⟨x, hx⟩, hH ⟨y, hy⟩] at h
    exact congrArg Subtype.val (χ.injective (Subtype.ext h))
  have himg : H '' closedBall 0 1 = K := by
    rw [image_eq_range, funext hH]
    exact (χ.surjective.range_comp Subtype.val).trans Subtype.range_coe
  obtain ⟨R, hR, hsub⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isBounded.subset_ball_lt 1 0
  obtain ⟨Ψ, -, hΨ⟩ := Jordan.exists_homeomorph_image_ball one_pos hR hc hi
    fun z hz => hsub (mem_image_of_mem H hz)
  exact ⟨Ψ, by rw [← himg, Jordan.image_closedBall_eq_closure hc, Ψ.image_closure, hΨ,
    closure_ball (0 : ℂ) one_ne_zero]⟩

/-- The map `w ↦ p (1 - w) / (1 + w)` takes the left half-plane out of the unit disc, near zero. -/
theorem notMem_closedBall_iff_re_neg {p w : ℂ} (hp : ‖p‖ = 1) (hw : ‖w‖ < 1) :
    p * (1 - w) / (1 + w) ∉ closedBall (0 : ℂ) 1 ↔ w.re < 0 := by
  have hpos : 0 < ‖1 + w‖ := norm_pos_iff.2 fun h => by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hw
    exact hw.false
  rw [mem_closedBall_zero_iff, not_le, norm_div, norm_mul, hp, one_mul, one_lt_div hpos,
    ← sq_lt_sq₀ hpos.le (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im]
  constructor <;> intro h <;> nlinarith

/-- **Near each point of the unit disc its outside is connected**: a preconnected set in a given
neighbourhood contains all near points outside the disc. -/
theorem exists_isPreconnected_diff_closedBall {p : ℂ} (hp : p ∈ closedBall (0 : ℂ) 1) {N : Set ℂ}
    (hN : N ∈ 𝓝 p) : ∃ S ⊆ N \ closedBall 0 1, IsPreconnected S ∧
      ∀ᶠ z in 𝓝 p, z ∉ closedBall (0 : ℂ) 1 → z ∈ S := by
  obtain hlt | heq := (mem_closedBall_zero_iff.1 hp).lt_or_eq
  · refine ⟨∅, empty_subset _, isPreconnected_empty, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)] with z hz h
    exact absurd (ball_subset_closedBall hz) h
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (heq ▸ one_ne_zero)
  set m : ℂ → ℂ := fun w => p * (1 - w) / (1 + w)
  have hm : ContinuousAt m 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have hN' : ∀ᶠ w in 𝓝 (0 : ℂ), m w ∈ N := hm.eventually (by simpa [m] using hN)
  obtain ⟨c, hc, hcN⟩ := Metric.eventually_nhds_iff_ball.1
    (hN'.and (ball_mem_nhds (0 : ℂ) one_pos))
  have hne : ∀ w ∈ ball (0 : ℂ) c, 1 + w ≠ 0 := fun w hw h => by
    have := mem_ball_zero_iff.1 (hcN w hw).2
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at this
    exact this.false
  refine ⟨m '' (ball 0 c ∩ {w | w.re < 0}), ?_, ?_, ?_⟩
  · rintro _ ⟨w, ⟨hw, hre⟩, rfl⟩
    exact ⟨(hcN w hw).1,
      (notMem_closedBall_iff_re_neg heq (mem_ball_zero_iff.1 (hcN w hw).2)).2 hre⟩
  · refine ((convex_ball (0 : ℂ) c).inter (convex_halfSpace_re_lt 0)).isPreconnected.image m ?_
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => hne w hw.1
  · have hpp : p + p ≠ 0 := by simpa [← two_mul] using hp0
    have hk : ContinuousAt (fun z => (p - z) / (p + z)) p :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hpp
    have hk0 : ∀ᶠ z in 𝓝 p, (p - z) / (p + z) ∈ ball (0 : ℂ) c :=
      hk.eventually (by beta_reduce; rw [sub_self, zero_div]; exact ball_mem_nhds 0 hc)
    have hk1 : ∀ᶠ z in 𝓝 p, p + z ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne hpp
    filter_upwards [hk0, hk1] with z hz hz1 hout
    have hmz : m ((p - z) / (p + z)) = z := by
      have h1 : 1 - (p - z) / (p + z) = 2 * z / (p + z) := by field_simp; ring
      have h2 : 1 + (p - z) / (p + z) = 2 * p / (p + z) := by field_simp; ring
      show p * _ / _ = z
      rw [h1, h2]
      field_simp
    exact ⟨_, ⟨hz, (notMem_closedBall_iff_re_neg heq (mem_ball_zero_iff.1 (hcN _ hz).2)).1
      (by rwa [show p * (1 - (p - z) / (p + z)) / (1 + (p - z) / (p + z)) = z from hmz])⟩, hmz⟩

/-- **An arc in a closed disc of a planar surface has a side in the disc**, near each of its
points. -/
theorem exists_side_mem {F : Type*} [TopologicalSpace F] {U : Set ℂ} (e : F ≃ₜ U) {D : Set F}
    (hD : Nonempty (D ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) {γ : ℝ × ℝ → F}
    {s₀ δ : ℝ} (hδ : 0 < δ) (hγ : ContinuousOn γ (ball (s₀, 0) δ))
    (hi : InjOn γ (ball (s₀, 0) δ)) (hm : ∀ s, |s - s₀| < δ → γ (s, 0) ∈ D) :
    ∃ ε > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ s t, |s - s₀| < ε → 0 ≤ t → t < ε → γ (s, σ * t) ∈ D := by
  obtain ⟨φ⟩ := hD
  have hemb : IsEmbedding fun x : F => (e x : ℂ) := IsEmbedding.subtypeVal.comp e.isEmbedding
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_image_eq_closedBall
    ((hemb.homeomorphImage D).symm.trans φ)
  set g : ℝ × ℝ → ℂ := fun q => Ψ (e (γ q))
  have hgD : ∀ q, g q ∈ closedBall (0 : ℂ) 1 ↔ γ q ∈ D := fun q => by
    rw [← hΨ, Ψ.injective.mem_set_image, hemb.injective.mem_set_image]
  have hgc : ContinuousOn g (ball (s₀, 0) δ) :=
    (Ψ.continuous.comp hemb.continuous).comp_continuousOn hγ
  have hgi : InjOn g (ball (s₀, 0) δ) := fun q hq q' hq' h =>
    hi hq hq' (hemb.injective (Ψ.injective h))
  have hc : (s₀, (0 : ℝ)) ∈ ball (s₀, (0 : ℝ)) δ := mem_ball_self hδ
  -- the box is embedded as an open set
  set f : ball (s₀, (0 : ℝ)) δ → ℂ := fun q => g q
  have hf : IsOpenMap f := fun V hV => by
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    rw [show f = g ∘ Subtype.val from rfl, image_comp, Subtype.image_preimage_coe]
    exact isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two (by simp)
      Complex.finrank_real_complex (isOpen_ball.inter hW) (hgc.mono inter_subset_left)
      (hgi.mono inter_subset_left)
  have hopen : IsOpen (range f) := hf.isOpen_range
  obtain ⟨S, hS, hSc, hev⟩ := exists_isPreconnected_diff_closedBall
    ((hgD _).2 (hm s₀ (by simpa using hδ))) (hopen.mem_nhds ⟨⟨_, hc⟩, rfl⟩)
  -- the outside of the disc lies on one side of the arc
  have hpre : IsPreconnected (f ⁻¹' S) := hSc.preimage_of_isOpenMap
    (fun q q' h => Subtype.ext (hgi q.2 q'.2 h)) hf (hS.trans sdiff_subset)
  obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ q ∈ f ⁻¹' S, σ * q.1.2 < 0 := by
    have hcont : Continuous fun q : ball (s₀, (0 : ℝ)) δ => q.1.2 := by fun_prop
    have hcover : f ⁻¹' S ⊆ {q | q.1.2 < 0} ∪ {q | 0 < q.1.2} := fun q hq => by
      obtain ⟨⟨s, t⟩, hst⟩ := q
      refine lt_or_gt_of_ne (fun h0 : t = 0 => (hS hq).2 ((hgD _).2 ?_))
      subst h0
      rw [← ball_prod_same] at hst
      exact hm s hst.1
    rcases hpre.subset_or_subset (isOpen_lt hcont continuous_const)
      (isOpen_lt continuous_const hcont)
      (disjoint_left.2 fun q (h : q.1.2 < 0) h' => lt_asymm h h') hcover with h | h
    · exact ⟨1, .inl rfl, fun q hq => by simpa using h hq⟩
    · exact ⟨-1, .inr rfl, fun q hq => by simpa using h hq⟩
  have hnear : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), q ∈ ball (s₀, (0 : ℝ)) δ ∧
      (g q ∉ closedBall (0 : ℂ) 1 → g q ∈ S) :=
    (isOpen_ball.eventually_mem hc).and
      ((hgc.continuousAt (isOpen_ball.mem_nhds hc)).eventually hev)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  refine ⟨ε, hε, σ, hσ, fun s t hs ht htε => by_contra fun hD => ?_⟩
  have hst : (s, σ * t) ∈ ball (s₀, (0 : ℝ)) ε := by
    rw [← ball_prod_same]
    refine ⟨hs, ?_⟩
    rcases hσ with rfl | rfl <;> simpa [abs_of_nonneg ht] using htε
  have h : σ * (σ * t) < 0 :=
    hside ⟨_, (hball _ hst).1⟩ ((hball _ hst).2 fun h => hD ((hgD _).1 h))
  rcases hσ with rfl | rfl <;> linarith

end FurtherTheorems.GraphLikeBasis
