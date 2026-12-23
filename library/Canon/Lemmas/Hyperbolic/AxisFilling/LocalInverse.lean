/-
Local inverses of a local isometry to the cone of infinite angle.
-/
import Canon.Lemmas.Hyperbolic.AxisFilling.ShortLifts
import Canon.Lemmas.Hyperbolic.ConeModel
import Canon.Lemmas.Hyperbolic.InfiniteCone.Folding
import Canon.Lemmas.Hyperbolic.IsometryExtension

/-!
# Local inverses of a local isometry

A map from a ball of hyperbolic space to hyperbolic space that keeps distances is the restriction of
an isometry, so it maps the ball onto a ball.  Hence a local isometry from a space of hyperbolic
balls to the cone of infinite angle, with values off the axis, has local inverses on balls.

## Main results

* `Hyperbolic.exists_openPartialHomeomorph_of_dist_eq`, `Hyperbolic.exists_hasInverse`.
-/

open Set Metric Topology

namespace Hyperbolic

/-- A map that keeps the distances of a ball and maps it onto a ball is a homeomorphism there. -/
theorem exists_openPartialHomeomorph_ball {X Y : Type*} [MetricSpace X] [MetricSpace Y] {G : Y → X}
    {y : Y} {ε : ℝ} (h1 : ∀ a ∈ ball y ε, ∀ b ∈ ball y ε, dist (G a) (G b) = dist a b)
    (h2 : G '' ball y ε = ball (G y) ε) : ∃ ψ : OpenPartialHomeomorph Y X,
      ψ.source = ball y ε ∧ ψ.target = ball (G y) ε ∧ ⇑ψ = G := by
  have hinj : InjOn G (ball y ε) := fun a ha b hb h => by
    rw [← dist_eq_zero, ← h1 a ha b hb, h, dist_self]
  have hbij : BijOn G (ball y ε) (ball (G y) ε) := h2 ▸ hinj.bijOn_image
  have : Nonempty Y := ⟨y⟩
  have hinv := hbij.invOn_invFunOn
  have hmaps : MapsTo (Function.invFunOn G (ball y ε)) (ball (G y) ε) (ball y ε) :=
    hbij.surjOn.mapsTo_invFunOn
  refine ⟨⟨⟨⟨G, Function.invFunOn G (ball y ε), ball y ε, ball (G y) ε, hbij.mapsTo, hmaps,
    hinv.1, hinv.2⟩, ?_, ?_⟩, isOpen_ball, isOpen_ball⟩, rfl, rfl, rfl⟩
  · exact (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => by
      rw [h1 a ha b hb, NNReal.coe_one, one_mul]).continuousOn
  · refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => ?_).continuousOn
    rw [← h1 _ (hmaps ha) _ (hmaps hb), hinv.2 ha, hinv.2 hb, NNReal.coe_one, one_mul]

open ConeModel InfiniteCone

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {e : E → Y} {F : E → InfiniteCone}

/-- A local isometry off the axis is a homeomorphism from a neighbourhood of a point to a ball. -/
theorem exists_openPartialHomeomorph_of_dist_eq (he : IsLocalHomeomorph e) {p : E}
    (hF : ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, dist (F a) (F b) = dist (e a) (e b))
    (hrad : 0 < (F p).rad) (hs : HasSmoothChart Y (e p)) :
    ∃ ε > 0, ∃ ψ : OpenPartialHomeomorph E InfiniteCone, p ∈ ψ.source ∧ ψ.target = ball (F p) ε ∧
      EqOn F ψ ψ.source ∧ ∀ a ∈ ψ.source, ∀ b ∈ ψ.source, dist (F a) (F b) = dist (e a) (e b) := by
  obtain ⟨U, hU, hUF⟩ := hF
  obtain ⟨c, hp, rfl⟩ := he p
  have hS : IsOpen (c '' (c.source ∩ interior U)) :=
    c.isOpen_image_of_subset_source (c.open_source.inter isOpen_interior) inter_subset_left
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hS (c p)
    (mem_image_of_mem _ ⟨hp, mem_interior_iff_mem_nhds.2 hU⟩)
  obtain ⟨ε, hε, hle, f, f1, f2⟩ := hs.exists_le (lt_min hε₀ hrad)
  have hc : ∀ x ∈ ball (c p) ε, x ∈ c.target ∧ c.symm x ∈ c.source ∧ c.symm x ∈ U := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := hball (ball_subset_ball (hle.trans (min_le_left _ _)) hx)
    exact ⟨c.map_source ha.1, by rw [c.left_inv ha.1]; exact ⟨ha.1, interior_subset ha.2⟩⟩
  set G : Y → InfiniteCone := F ∘ c.symm with hG
  have hGp : G (c p) = F p := congrArg F (c.left_inv hp)
  have h1 : ∀ a ∈ ball (c p) ε, ∀ b ∈ ball (c p) ε, dist (G a) (G b) = dist a b :=
      fun a ha b hb => by
    rw [hG, Function.comp_apply, Function.comp_apply, hUF _ (hc a ha).2.2 _ (hc b hb).2.2,
      c.right_inv (hc a ha).1, c.right_inv (hc b hb).1]
  have hmem : ∀ a ∈ ball (c p) ε, G a ∈ ball (F p) ε := fun a ha => by
    rw [mem_ball, ← hGp, h1 a ha _ (mem_ball_self hε)]
    exact ha
  have h2 : G '' ball (c p) ε = ball (G (c p)) ε := by
    refine Subset.antisymm (image_subset_iff.2 fun a ha => hGp ▸ hmem a ha) fun v hv => ?_
    rw [hGp] at hv
    obtain ⟨ψ, ψ1, ψ2, ψ3⟩ := exists_openPartialHomeomorph_ball f1 f2
    have hψ : ∀ a ∈ ball (f (c p)) ε, ψ.symm a ∈ ball (c p) ε ∧ f (ψ.symm a) = a := fun a ha => by
      rw [← ψ2] at ha
      exact ⟨ψ1 ▸ ψ.map_target ha, ψ3 ▸ ψ.right_inv ha⟩
    have hfold : ∀ a ∈ ball (F p) ε, ∀ b ∈ ball (F p) ε,
        dist (toHalfSpace a) (toHalfSpace b) = dist a b := fun a ha b hb =>
      dist_toHalfSpace_of_mem_ball (hle.trans (min_le_right _ _)) ha hb
    obtain ⟨g, hg⟩ := UpperHalfSpace.exists_isometryEquiv_eqOn isOpen_ball
      ⟨f (c p), mem_ball_self hε⟩ (φ := fun a => toHalfSpace (G (ψ.symm a))) fun a ha b hb => by
        rw [hfold _ (hmem _ (hψ a ha).1) _ (hmem _ (hψ b hb).1), h1 _ (hψ a ha).1 _ (hψ b hb).1,
          ← f1 _ (hψ a ha).1 _ (hψ b hb).1, (hψ a ha).2, (hψ b hb).2]
    have hgp : g (f (c p)) = toHalfSpace (F p) := by
      rw [← hg _ (mem_ball_self hε), ← ψ3, ψ.left_inv (ψ1 ▸ mem_ball_self hε), hGp]
    have hw : g.symm (toHalfSpace v) ∈ ball (f (c p)) ε := by
      rw [mem_ball, ← g.dist_eq, g.apply_symm_apply, hgp]
      exact (dist_toHalfSpace_le _ _).trans_lt hv
    refine ⟨_, (hψ _ hw).1, ?_⟩
    rw [← dist_eq_zero, ← hfold _ (hmem _ (hψ _ hw).1) _ hv, dist_eq_zero]
    exact (hg _ hw).trans (g.apply_symm_apply _)
  obtain ⟨ψ, ψ1, ψ2, ψ3⟩ := exists_openPartialHomeomorph_ball h1 h2
  have hsrc : ∀ a ∈ (c.trans ψ).source, a ∈ c.source ∧ c a ∈ ball (c p) ε := fun a ha => by
    rwa [c.trans_source, ψ1] at ha
  refine ⟨ε, hε, c.trans ψ, ?_, ?_, fun a ha => ?_, fun a ha b hb => ?_⟩
  · rw [c.trans_source, ψ1]
    exact ⟨hp, mem_ball_self hε⟩
  · rw [c.trans_target, ψ2, hGp]
    refine inter_eq_left.2 fun v hv => (hc _ ?_).1
    rw [← hGp, ← ψ2] at hv
    exact ψ1 ▸ ψ.map_target hv
  · rw [OpenPartialHomeomorph.coe_trans, ψ3, Function.comp_apply, hG, Function.comp_apply,
      c.left_inv (hsrc a ha).1]
  · have := h1 _ (hsrc a ha).2 _ (hsrc b hb).2
    rwa [hG, Function.comp_apply, Function.comp_apply, c.left_inv (hsrc a ha).1,
      c.left_inv (hsrc b hb).1] at this

/-- **Local inverses.** -/
theorem exists_hasInverse (he : IsLocalHomeomorph e) {p : E}
    (hF : ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, dist (F a) (F b) = dist (e a) (e b))
    (hrad : 0 < (F p).rad) (hs : HasSmoothChart Y (e p)) :
    ∃ η > 0, ∃ U ∈ 𝓝 p, ∀ q ∈ U, HasInverse e F η q := by
  obtain ⟨ε, hε, ψ, h1, h2, h3, h4⟩ := exists_openPartialHomeomorph_of_dist_eq he hF hrad hs
  refine ⟨ε / 2, half_pos hε, ψ.source ∩ ψ ⁻¹' ball (F p) (ε / 2), ?_, fun q hq => ?_⟩
  · refine (ψ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨h1, ?_⟩
    rw [mem_preimage, ← h3 h1]
    exact mem_ball_self (half_pos hε)
  · have hsub : ball (F q) (ε / 2) ⊆ ψ.target := by
      rw [h2]
      refine ball_subset_ball' ?_
      have h5 : dist (ψ q) (F p) < ε / 2 := hq.2
      rw [h3 hq.1]
      linarith
    have hF : ∀ v ∈ ball (F q) (ε / 2), F (ψ.symm v) = v := fun v hv => by
      rw [h3 (ψ.map_target (hsub hv)), ψ.right_inv (hsub hv)]
    refine ⟨ψ.symm, ψ.continuousOn_symm.mono hsub, ?_, hF, fun v hv w hw => ?_⟩
    · rw [h3 hq.1, ψ.left_inv hq.1]
    · rw [← h4 _ (ψ.map_target (hsub hv)) _ (ψ.map_target (hsub hw)), hF v hv, hF w hw]

end Hyperbolic
