/-
Two balls of a diagram put into one.
-/
import Canon.Lemmas.Lasagna.Twist.Base.SplitCentre
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Many.Dumbbell
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Many.Generated
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Many.Divide
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Many.Position
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Many.RoundCut

/-!
# Two balls of a diagram put into one

Two balls of a diagram are brought to an axis, where the surface is a cone about each, and a ball
is put around them and a thin neck between them that misses the surface.  So the diagram is the
result of inserting a split diagram, with further diagrams in its two balls, into a diagram with
one ball fewer.

## Main results

* `Lasagna.Theory.keeps_of_two_balls`: submodules kept by the parts are kept by the diagram.
* `Lasagna.Theory.keeps_of_generators`: submodules kept by the empty diagrams, those with one ball
  and the split ones are kept by all.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Metric

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {k : Type} [CommRing k] {N : ℕ}

/-- The derivative of a map that is a similarity on a half space, at the points of the half
space. -/
private theorem fderiv_of_eq_on_halfSpace {J : E4 → E4} (hJ : Differentiable ℝ J) {c : E4}
    (hc : c ≠ 0) {s r : ℝ} {e : E4}
    (h : ∀ x, s ≤ 2 * inner ℝ c x → J x = e + r • (x - c)) {p : E4} (hp : s ≤ 2 * inner ℝ c p)
    (a : E4) : fderiv ℝ J p a = r • a := by
  let H : Set E4 := {x | s ≤ 2 * inner ℝ c x}
  have hlin : IsLinearMap ℝ fun x => 2 * inner ℝ c x :=
    ⟨fun x y => by rw [inner_add_right, mul_add], fun t x => by
      rw [real_inner_smul_right, smul_eq_mul]; ring⟩
  have hint : (interior H).Nonempty := by
    refine ⟨((|s| + 1) / ‖c‖ ^ 2) • c, mem_interior.2 ⟨{x | s < 2 * inner ℝ c x},
      fun x (hx : s < 2 * inner ℝ c x) => hx.le, isOpen_lt continuous_const (by fun_prop), ?_⟩⟩
    show s < 2 * inner ℝ c (((|s| + 1) / ‖c‖ ^ 2) • c)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hc))]
    linarith [le_abs_self s, abs_nonneg s]
  have hu : UniqueDiffWithinAt ℝ H p := uniqueDiffOn_convex (convex_halfSpace_ge hlin s) hint p hp
  have h1 : HasFDerivWithinAt J (r • ContinuousLinearMap.id ℝ E4) H p :=
    ((((hasFDerivAt_id p).sub_const c).const_smul r).const_add e).hasFDerivWithinAt.congr
      (fun x hx => h x hx) (h p hp)
  rw [hu.eq (hJ p).hasFDerivAt.hasFDerivWithinAt h1]
  rfl

/-- **Two balls put into one.** -/
theorem Theory.keeps_of_two_balls (P : Theory.{0} k N) {G : ∀ K p, Submodule k (P.space K p)}
    (hone : ∀ (K T : SphereLink) (E : Diagram (fun _ : Unit => K) T), P.Keeps G E)
    (hsplit : ∀ (L : Bool → SphereLink) (T : SphereLink) (E : Diagram L T), E.IsSplit →
      P.Keeps G E)
    {κ : Type} [Fintype κ]
    (ih : ∀ (L : Option κ → SphereLink) (T : SphereLink) (E : Diagram L T), P.Keeps G E)
    {L : Bool ⊕ κ → SphereLink} {T : SphereLink} (D : Diagram L T) : P.Keeps G D := by
  classical
  obtain ⟨L₁, L₂, rfl⟩ : ∃ L₁ L₂, L = Sum.elim L₁ L₂ :=
    ⟨L ∘ Sum.inl, L ∘ Sum.inr, (Sum.elim_comp_inl_inr L).symm⟩
  obtain ⟨D', M, hval, hM, hfar, hnear, hcone⟩ := @Diagram.exists_axial_position k _ N P κ _
    (LinearOrder.lift' (Fintype.equivFin (Bool ⊕ κ)) (Fintype.equivFin _).injective) _ _ D
  refine Theory.Keeps.of_values (D' := D') ?_ _ hval
  clear hval
  obtain ⟨J, hJo, hJb, hJs, hJS⟩ := D'.surface.exists_dumbbell hM fun b p t ht =>
    hcone b p t ⟨(by norm_num : (1 / 96 : ℝ) ≤ 1 / 48).trans ht.1, ht.2⟩
  let β := Ball.standard.push J hJo
  have hJd : Differentiable ℝ J := J.contMDiff.contDiff.differentiable (by simp)
  have hc0 : ∀ b, splitCentre b ≠ 0 := fun b h => by
    have := norm_splitCentre b
    rw [h, norm_zero] at this
    norm_num at this
  have hinner : ∀ b (x : E4), inner ℝ (splitCentre b) x =
      1 / 4 + inner ℝ (splitCentre b) (x - splitCentre b) := fun b x => by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_splitCentre]
    ring
  -- the small balls come from balls about the centres
  have hsmall : ∀ b (x : E4), J x ∈ Metric.ball ((1 / 2 : ℝ) • splitCentre b) (1 / 96) →
      x ∈ Metric.ball (splitCentre b) (1 / 8) := by
    intro b x hx
    have h0 := mem_ball_iff_norm.1 hx
    let y : E4 := splitCentre b + (12 : ℝ) • (J x - (1 / 2 : ℝ) • splitCentre b)
    have hy : ‖y - splitCentre b‖ < 1 / 8 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have h1 := (abs_le.1 (abs_real_inner_le_norm (splitCentre b) (y - splitCentre b))).1
    rw [norm_splitCentre] at h1
    have h2 : J y = J x := by
      rw [hJs b y (by rw [hinner]; linarith), add_sub_cancel_left, smul_smul,
        show (1 / 12 : ℝ) * 12 = 1 by norm_num, one_smul, add_sub_cancel]
    exact J.injective h2 ▸ mem_ball_iff_norm.2 hy
  have hball : ∀ b, Metric.ball (splitCentre b) (1 / 8) ⊆ Metric.ball 0 1 := fun b x hx => by
    have h1 := norm_le_norm_add_norm_sub' x (splitCentre b)
    rw [norm_splitCentre] at h1
    rw [mem_ball_zero_iff]
    linarith [mem_ball_iff_norm.1 hx]
  -- the surface is met near the ends only
  have hfront : ∀ x : E4, ‖x‖ ≤ 1 → J x ∈ D'.surface.carrier →
      ∃ b, 1 / 4 ≤ 2 * inner ℝ (splitCentre b) x := fun x hx h => by
    by_contra! h1
    exact hJS x (mem_closedBall_zero_iff.2 hx) h1 h
  -- the radial field
  let σ : E4 → Bool := fun x => decide (InSplitHemisphere true x)
  have hσ : ∀ b (x : E4), ‖x - (1 / 2 : ℝ) • splitCentre b‖ < 1 / 8 → σ x = b := fun b x hx => by
    have h1 := (abs_le.1 (abs_real_inner_le_norm (splitCentre b)
      (x - (1 / 2 : ℝ) • splitCentre b))).1
    have h2 : InSplitHemisphere b x := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_splitCentre] at h1
      rw [InSplitHemisphere]
      linarith
    cases b
    · exact decide_eq_false fun h => by simpa using eq_of_inSplitHemisphere h h2
    · exact decide_eq_true h2
  let u : E4 → E4 := fun x => x - (1 / 2 : ℝ) • splitCentre (σ x)
  have hu : ∀ b (x : E4), ‖x - (1 / 2 : ℝ) • splitCentre b‖ < 1 / 8 →
      u x = x - (1 / 2 : ℝ) • splitCentre b := fun b x hx => by
    show x - (1 / 2 : ℝ) • splitCentre (σ x) = _
    rw [hσ b x hx]
  let O : Set E4 := ⋃ b, {x | 1 / 96 < ‖x - (1 / 2 : ℝ) • splitCentre b‖ ∧
    ‖x - (1 / 2 : ℝ) • splitCentre b‖ < 1 / 8}
  have hcont : ∀ b, Continuous fun x : E4 => ‖x - (1 / 2 : ℝ) • splitCentre b‖ := fun b =>
    (continuous_id.sub continuous_const).norm
  have hbd : Disjoint D'.surface.boundary (range β.sphereMap) := by
    rw [disjoint_left, D'.boundary_eq']
    rintro _ hx ⟨p, rfl⟩
    have hp : β.sphereMap p ∈ J '' closedBall 0 1 := ⟨p, sphere_subset_closedBall p.2, rfl⟩
    rcases hx with ⟨q, -, hq⟩ | hx
    · have h1 := mem_ball_zero_iff.1 (hJb hp)
      rw [← hq] at h1
      have h2 : ‖(q : E4)‖ = 1 := norm_eq_of_mem_sphere q
      have h3 : ‖(q : E4)‖ < 1 / 2 := h1
      linarith
    · obtain ⟨b | i, q, -, hq⟩ := mem_iUnion.1 hx
      · have h1 := hball b (hsmall b p (hnear b ⟨q, sphere_subset_closedBall q.2, hq⟩))
        exact (mem_ball_zero_iff.1 h1).ne (norm_eq_of_mem_sphere p)
      · exact disjoint_left.1 (hfar i) ⟨q, sphere_subset_closedBall q.2, hq⟩
          (ball_subset_closedBall (hJb hp))
  obtain ⟨D'', K, hb, hc, -, hiso, hK⟩ := D'.exists_crosses β (O := O) (u := u)
    (isOpen_iUnion fun b => (isOpen_lt continuous_const (hcont b)).inter
      (isOpen_lt (hcont b) continuous_const))
    (fun x hx => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 hx
      refine ((contDiff_id.sub contDiff_const).contDiffAt.congr_of_eventuallyEq
        (f := fun x => x - (1 / 2 : ℝ) • splitCentre b) ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt (hcont b) continuous_const).mem_nhds hb.2] with y hy
        using hu b y hy)
    (fun q hq hqO => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 hqO
      rw [hu b _ hb.2]
      exact Surface.sub_mem_span_of_cone (by norm_num) (hcone b) hq hb.1 hb.2) hbd
    fun p hp => by
      have hp1 : ‖(p : E4)‖ = 1 := norm_eq_of_mem_sphere p
      obtain ⟨b, hb⟩ := hfront p hp1.le hp
      have h1 : β.sphereMap p = (1 / 2 : ℝ) • splitCentre b + (1 / 12 : ℝ) • (p - splitCentre b) :=
        hJs b p hb
      have h2 : ‖β.sphereMap p - (1 / 2 : ℝ) • splitCentre b‖ = 1 / 12 * ‖p - splitCentre b‖ := by
        rw [h1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h3 := norm_sub_sq_real (p : E4) (splitCentre b)
      rw [hp1, norm_splitCentre, real_inner_comm] at h3
      have h4 := norm_sub_norm_le (p : E4) (splitCentre b)
      rw [hp1, norm_splitCentre] at h4
      have h5 : ‖(p : E4) - splitCentre b‖ ≤ 1 := by
        nlinarith [norm_nonneg ((p : E4) - splitCentre b)]
      have h6 : ‖β.sphereMap p - (1 / 2 : ℝ) • splitCentre b‖ < 1 / 8 := by linarith
      refine ⟨mem_iUnion.2 ⟨b, by linarith, h6⟩, (p : E4) - splitCentre b, ?_, ?_⟩
      · have h7 := abs_le.1 (abs_real_inner_le_norm (p : E4) (splitCentre b))
        rw [hp1, norm_splitCentre] at h7
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hp1]
        linarith [h7.2]
      · rw [hu b _ h6, h1, add_sub_cancel_left]
        exact (fderiv_of_eq_on_halfSpace hJd (hc0 b) (hJs b) hb _).symm
  refine @Theory.Keeps.of_isIsotopicRel k _ N P G _ _ _ _ D' D'' ?_ hiso
  obtain ⟨D₁, D₂, hins, hn, -, -, -, -, hcar, -⟩ := D''.exists_insertion_of_crosses β K
    (hJb.trans (ball_subset_ball (by norm_num))) (fun b x hx => by
      rw [hb] at hx
      refine ⟨J.symm x, hball b (hsmall b _ ?_), J.apply_symm_apply x⟩
      rw [J.apply_symm_apply]
      exact hnear b hx) (fun i => by
      rw [hb]
      exact (hfar i).mono_right (hJb.trans ball_subset_closedBall)) hK
  refine Theory.Keeps.of_isInsertion ?_ (ih _ _ D₂) hins
  refine Theory.keeps_of_cones P hone hsplit D₁ hM (fun b => ?_) fun x hx hxd => ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine hsmall b _ (hnear b ⟨p, hp, ?_⟩)
    rw [← hb, hins.1 b p hp, hn]
    rfl
  · have h1 : x ∈ D₁.surface.carrier ↔ J x ∈ D'.surface.carrier := by
      rw [← hc]
      refine ⟨fun h => (hcar.subset ⟨x, h, rfl⟩).1, fun h => ?_⟩
      obtain ⟨y, hy, hyx⟩ := hcar.superset ⟨h, x, hx, rfl⟩
      exact J.injective hyx ▸ hy
    rw [h1]
    constructor
    · intro h
      obtain ⟨b, hb⟩ := hfront x (mem_closedBall_zero_iff.1 hx) h
      have ht : 1 / 8 ≤ ‖x - splitCentre b‖ := (hxd b).trans_eq (dist_eq_norm _ _)
      obtain ⟨p, hp⟩ := exists_eq_add_smul (c := splitCentre b) (x := x) (by linarith)
      have h2 := norm_sub_le x (splitCentre b)
      rw [norm_splitCentre] at h2
      refine ⟨b, p, (hcone b p (1 / 12 * ‖x - splitCentre b‖) ⟨by linarith, ?_⟩).1 ?_, _, ht, hp⟩
      · linarith [mem_closedBall_zero_iff.1 hx]
      · rw [← smul_smul, ← sub_eq_of_eq_add' hp, ← hJs b x hb]
        exact h
    · rintro ⟨b, p, hp, t, ht, rfl⟩
      have h2 : 0 < inner ℝ (splitCentre b) (p : E4) := hM b p hp
      have h3 : ‖t • (p : E4)‖ = t := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
      have h4 := norm_sub_le (splitCentre b + t • (p : E4)) (splitCentre b)
      rw [add_sub_cancel_left, h3, norm_splitCentre] at h4
      rw [hJs b _ (by
        rw [hinner, add_sub_cancel_left, real_inner_smul_right]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t) h2.le]), add_sub_cancel_left, smul_smul]
      exact (hcone b p _ ⟨by linarith, by linarith [mem_closedBall_zero_iff.1 hx]⟩).2 hp

/-- **The diagrams are generated** by the empty ones, those with one ball and the split ones. -/
theorem Theory.keeps_of_generators (P : Theory.{0} k N) {G : ∀ K p, Submodule k (P.space K p)}
    (hempty : ∀ (T : SphereLink) (E : Diagram (fun e : Empty => (e.elim : SphereLink)) T),
      E.surface.carrier = ∅ → P.Keeps G E)
    (hone : ∀ (K T : SphereLink) (E : Diagram (fun _ : Unit => K) T), P.Keeps G E)
    (hsplit : ∀ (L : Bool → SphereLink) (T : SphereLink) (E : Diagram L T), E.IsSplit →
      P.Keeps G E)
    {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink} (D : Diagram L T) :
    P.Keeps G D :=
  keeps_of_merge hempty hone
    (fun _ _ ih _ _ E => P.keeps_of_two_balls hone hsplit ih E) D

end Lasagna

end
