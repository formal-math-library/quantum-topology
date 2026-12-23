/-
Two-ball diagrams whose surface is two cones.
-/
import Canon.Lemmas.Lasagna.Twist.Base.SplitCentre
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Proofs.Many.RoundCut

/-!
# Diagrams made of two cones

If beyond two small balls the surface of a diagram is two cones, one about each centre of a split
diagram and on its side, then the diagram is cut along the two round balls about the centres into
two diagrams with one ball and a split diagram.

## Main results

* `Lasagna.Theory.keeps_of_cones`: what the parts keep, the diagram keeps.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Metric

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {k : Type} [CommRing k] {N : ℕ}

/-- A point on the side of a centre is far from the other centre. -/
theorem half_lt_dist_splitCentre_not {b : Bool} {x : E4} (h : InSplitHemisphere b x) :
    1 / 2 < dist x (splitCentre (!b)) := by
  rw [splitCentre_not, dist_eq_norm, sub_neg_eq_add]
  have h1 := real_inner_le_norm (splitCentre b) (x + splitCentre b)
  rw [inner_add_right, real_inner_self_eq_norm_sq, norm_splitCentre] at h1
  rw [InSplitHemisphere] at h
  linarith

theorem dist_splitCentre_add_smul (b : Bool) (p : S3) {t : ℝ} (ht : 0 ≤ t) :
    dist (splitCentre b + t • (p : E4)) (splitCentre b) = t := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg ht]

/-- Points near a centre are on its side. -/
theorem inSplitHemisphere_of_dist_lt {b : Bool} {x : E4} (h : dist x (splitCentre b) < 1 / 2) :
    InSplitHemisphere b x := by
  have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (splitCentre b) (x - splitCentre b))
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_splitCentre, ← dist_eq_norm] at h1
  rw [InSplitHemisphere]
  linarith

/-- **Diagrams with two balls whose surface is two cones.** -/
theorem Theory.keeps_of_cones (P : Theory.{0} k N) {G : ∀ K p, Submodule k (P.space K p)}
    (hone : ∀ (K T : SphereLink) (E : Diagram (fun _ : Unit => K) T), P.Keeps G E)
    (hsplit : ∀ (L : Bool → SphereLink) (T : SphereLink) (E : Diagram L T), E.IsSplit →
      P.Keeps G E)
    {L : Bool → SphereLink} {T : SphereLink} (D : Diagram L T) {M : Bool → Set S3}
    (hM : ∀ b, ∀ p ∈ M b, InSplitHemisphere b p)
    (hb : ∀ b, (D.ball b).image ⊆ ball (splitCentre b) (1 / 8))
    (hD : ∀ x ∈ closedBall (0 : E4) 1, (∀ b, 1 / 8 ≤ dist x (splitCentre b)) →
      (x ∈ D.surface.carrier ↔ ∃ b, ∃ p ∈ M b, ∃ t : ℝ, 1 / 8 ≤ t ∧
        x = splitCentre b + t • (p : E4))) :
    P.Keeps G D := by
  -- near a centre the surface is the cone over its set
  have hfar : ∀ {b : Bool} {x : E4}, dist x (splitCentre b) < 1 / 2 →
      1 / 2 < dist x (splitCentre !b) := fun h =>
    half_lt_dist_splitCentre_not (inSplitHemisphere_of_dist_lt h)
  have hcone : ∀ b, ∀ p : S3, ∀ t ∈ Icc (1 / 8 : ℝ) (3 / 8),
      splitCentre b + t • (p : E4) ∈ D.surface.carrier ↔ p ∈ M b := by
    intro b p t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hd := dist_splitCentre_add_smul b p ht0
    have hnear := inSplitHemisphere_of_dist_lt (hd.trans_lt (by linarith [ht.2]))
    have hnot := hfar (hd.trans_lt (by linarith [ht.2]))
    rw [hD _ (mem_closedBall_zero_iff.2 ?_) fun b' => ?_]
    · constructor
      · rintro ⟨b', p', hp', t', ht', e⟩
        have h' := inSplitHemisphere_add_smul (hM b' p' hp') (t := t') (by linarith)
        obtain rfl := eq_of_inSplitHemisphere hnear (e ▸ h')
        have hd' := dist_splitCentre_add_smul b p' (t := t') (by linarith)
        obtain rfl : t = t' := by rw [← hd, e, hd']
        obtain rfl : p = p' := Subtype.ext
          (smul_right_injective E4 (by linarith [ht.1] : t ≠ 0) (add_left_cancel e))
        exact hp'
      · exact fun hp => ⟨b, p, hp, t, ht.1, rfl⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_splitCentre, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht0]
      linarith [ht.2]
    · by_cases h : b' = b
      · subst h
        exact ht.1.trans hd.ge
      · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
        linarith
  have hin : ∀ b, closedBall (splitCentre b) (1 / 4) ⊆ Metric.ball (0 : E4) 1 := fun b x hx => by
    have h1 := norm_add_le (x - splitCentre b) (splitCentre b)
    rw [sub_add_cancel, norm_splitCentre, ← dist_eq_norm] at h1
    exact mem_ball_zero_iff.2 (by linarith [mem_closedBall.1 hx])
  have hquarter : ∀ b, (D.ball b).image ⊆ Metric.ball (splitCentre b) (1 / 4) := fun b =>
    (hb b).trans (ball_subset_ball (by norm_num))
  have hdis : ∀ b, Disjoint (closedBall (splitCentre !b) (1 / 4))
      (closedBall (splitCentre b) (1 / 4)) := fun b => disjoint_left.2 fun x h1 h2 => by
      linarith [hfar ((mem_closedBall.1 h2).trans_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
        mem_closedBall.1 h1]
  -- the two cuts
  obtain ⟨D₀, hD₀, hD₀s⟩ := D.exists_relabel (e := Equiv.boolEquivPUnitSumPUnit.symm)
    (L' := Sum.elim (fun _ : Unit => L false) fun _ : Unit => L true) fun i => by
      rcases i with _ | _ <;> rfl
  obtain ⟨K₁, D₁, D₂, hK₁, hk₁, hr₁, hl₁, hc₁⟩ := D₀.exists_cut_round (k := k) (N := N)
    (c := splitCentre false) (a := 1 / 8) (r := 1 / 4) (b := 3 / 8) (by norm_num) (by norm_num)
    (by norm_num) (M := M false) (by rw [hD₀s]; exact hcone false)
    (by rw [hD₀]; exact hquarter false)
    (by rw [hD₀]; exact (hdis false).mono_left ((hquarter true).trans ball_subset_closedBall))
    (hin false)
  obtain ⟨K₂, D₃, D₄, hK₂, hk₂, hr₂, hl₂, hc₂⟩ := D₂.exists_cut_round (k := k) (N := N)
    (c := splitCentre true) (a := 1 / 8) (r := 1 / 4) (b := 3 / 8) (by norm_num) (by norm_num)
    (by norm_num) (M := M true) (fun p t ht => by
      rw [hc₁, hD₀s, Set.mem_sdiff, hcone true p t ht, and_iff_left]
      intro h
      have h1 := hfar ((dist_splitCentre_add_smul true p (by linarith [ht.1])).trans_lt
        (by linarith [ht.2] : t < 1 / 2))
      rw [Bool.not_true] at h1
      linarith [mem_ball.1 h])
    (by rw [hl₁, hD₀]; exact hquarter true)
    (by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ h
      refine disjoint_left.1 (hdis true) ?_ h
      rw [hr₁, mem_closedBall, dist_eq_norm, Bool.not_true, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hp])
    (hin true)
  obtain ⟨D₅, hD₅, hD₅s⟩ := D₄.exists_relabel (e := Equiv.boolEquivPUnitSumPUnit)
    (L' := fun b => bif b then K₂ else K₁) fun b => by cases b <;> rfl
  intro o
  refine Theory.Keeps.of_relabel (hk₁ P G (hone _ _ _) (hk₂ P G (hone _ _ _)
    (Theory.Keeps.of_relabel (hsplit _ _ D₅ ⟨fun b p hp => ?_, fun b => ?_, ?_⟩) _
      (fun b => by cases b <;> rfl) hD₅ hD₅s))) _ (fun i => by rcases i with _ | _ <;> rfl) hD₀ hD₀s
  · rw [hD₅]
    cases b
    · exact (congrArg (fun β : Ball _ => β.toFun p) hl₂).trans (hr₁ p)
    · exact hr₂ p
  · cases b
    exacts [hK₁ ▸ hM false, hK₂ ▸ hM true]
  · rw [hD₅s, hc₂, hc₁, hD₀s]
    have hK : ∀ b, (bif b then K₂ else K₁).carrier = M b := fun b => by
      cases b
      exacts [hK₁, hK₂]
    ext x
    constructor
    · rintro ⟨⟨hx, h1⟩, h2⟩
      have h3 : ∀ b, 1 / 4 ≤ dist x (splitCentre b) := fun b => by
        cases b
        exacts [not_lt.1 h1, not_lt.1 h2]
      have h4 := D.carrier_subset' hx
      obtain ⟨b, p, hp, t, ht, rfl⟩ := (hD x h4 fun b => by linarith [h3 b]).1 hx
      refine ⟨b, p, (hK b).symm ▸ hp, mem_closedBall_zero_iff.1 h4, t, ?_, rfl⟩
      rw [← dist_splitCentre_add_smul b p (by linarith : 0 ≤ t)]
      exact h3 b
    · rintro ⟨b, p, hp, hx1, t, ht, rfl⟩
      have hp' : p ∈ M b := hK b ▸ hp
      have h1 := dist_splitCentre_add_smul b p (by linarith : 0 ≤ t)
      have h2 := half_lt_dist_splitCentre_not (inSplitHemisphere_add_smul (hM b p hp')
        (by linarith : 0 ≤ t))
      have h3 : ∀ b', 1 / 4 ≤ dist (splitCentre b + t • (p : E4)) (splitCentre b') := fun b' => by
        by_cases h : b' = b
        · subst h
          exact ht.trans h1.ge
        · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
          linarith
      exact ⟨⟨(hD _ (mem_closedBall_zero_iff.2 hx1) fun b' => by linarith [h3 b']).2
        ⟨b, p, hp', t, by linarith, rfl⟩, not_lt.2 (h3 false)⟩, not_lt.2 (h3 true)⟩

end Lasagna

end
