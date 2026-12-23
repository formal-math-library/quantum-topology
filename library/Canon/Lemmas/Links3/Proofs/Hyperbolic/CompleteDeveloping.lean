/-
A hyperbolic structure with cusps at all its ends is complete.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CompactCentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.DevelopedCount
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Lemmas.Topology.SectionCovering
import Canon.Other.Proofs.Manifold.Hyperbolic.DeformedVolume
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Structures with a cusp at their only end are complete

Let the interior `U` of a compact space with one boundary torus be the quotient of hyperbolic
3-space by a group, and let a developing map describe another hyperbolic structure on `U`. If the
end of `U` is a cusp of this structure, then the structure is complete: its developing map is a
bijection of hyperbolic space. So the volume of the structure, counted in the developing image, is
a hyperbolic volume of `U`.

## Main results

* `bijective_developingMap`: the developing map is bijective.
* `hasHyperbolicVolume_of_hasDevelopedVolume`: the volume of a structure with a bijective developing
  map is a hyperbolic volume.
-/

open MeasureTheory Set Topology
open Canon Canon.UpperHalfSpace3
open scoped ENNReal MatrixGroups

namespace Published3.Links.DeformedVolume

variable {M : Type*} [TopologicalSpace M] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {e : Unit → Torus → M} {U : Set M} {φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

/-- If a set of hyperbolic space gives a neighbourhood of the torus, then the points without a
translate in it have translates in a compact set. -/
theorem exists_isCompact_of_cuspRegion_mem [CompactSpace M] (hU : U = (range (e ()))ᶜ)
    {B : Set UpperHalfSpace3} (hB : cuspRegion e φ (fun _ => B) () ∈ 𝓝ˢ (range (e ()))) :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧
      ∀ p : UpperHalfSpace3, ∃ γ : Γ, γ • p ∈ K ∨ γ • p ∈ B := by
  obtain ⟨W, hWo, hWe, hWB⟩ := mem_nhdsSet_iff_exists.1 hB
  set mk : UpperHalfSpace3 → MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
    Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) with hmk
  have hC : IsCompact (φ '' (Subtype.val ⁻¹' Wᶜ : Set U)) := by
    refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 hWo.isClosed_compl.isCompact
      |>.image φ.continuous
    intro x hx
    rw [Subtype.range_coe, hU]
    exact fun h => hx (hWe h)
  have hopen : IsOpenMap mk := isOpenMap_quotient_mk'_mul
  obtain ⟨n, hn⟩ := hC.elim_directed_cover (fun n : ℕ => mk '' Metric.ball default n)
    (fun n => hopen _ Metric.isOpen_ball) (fun x _ => by
      obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨n, hn⟩ := exists_nat_gt (dist p default)
      exact mem_iUnion.2 ⟨n, p, hn, rfl⟩)
    (Monotone.directed_le fun a b hab =>
      image_mono (Metric.ball_subset_ball (by exact_mod_cast hab)))
  refine ⟨Metric.closedBall default n, isCompact_closedBall _ _, fun p => ?_⟩
  have horbit : ∀ q, mk q = mk p → ∃ γ : Γ, γ • p = q := fun q hq =>
    MulAction.orbitRel_apply.1 (Quotient.exact' hq)
  by_cases hp : (φ.symm (mk p) : M) ∈ W
  · rcases hWB hp with h | ⟨y, ⟨b, hb, hby⟩, hy⟩
    · exact absurd h (hU.subset (φ.symm (mk p)).2)
    · have hyp : y = φ.symm (mk p) := Subtype.ext hy
      obtain ⟨γ, hγ⟩ := horbit b (by rw [hyp, φ.apply_symm_apply] at hby; exact hby)
      exact ⟨γ, Or.inr (hγ ▸ hb)⟩
  · obtain ⟨q, hq, hqp⟩ := hn ⟨φ.symm (mk p), hp, φ.apply_symm_apply _⟩
    obtain ⟨γ, hγ⟩ := horbit q hqp
    exact ⟨γ, Or.inl (hγ ▸ Metric.ball_subset_closedBall hq)⟩

/-- The height of a point at distance less than one from another is more than `exp (-1)` times its
height. -/
theorem lt_height_of_dist_lt_one {p q : UpperHalfSpace3} {h : ℝ} (hp : 4 * h < p.height)
    (hpq : dist p q < 1) : h < q.height := by
  have h1 := height_le q p
  rw [dist_comm] at h1
  have h2 : Real.cosh (dist p q) ≤ 2 := by
    have h3 : Real.cosh (dist p q) ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.2 (by rw [abs_of_nonneg dist_nonneg, abs_one]; exact hpq.le)
    refine h3.trans ?_
    rw [Real.cosh_eq]
    have := Real.exp_one_lt_d9
    have h4 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith
  nlinarith [q.height_pos]

/-- **A structure with a cusp at its only end is complete**: its developing map is bijective. -/
theorem bijective_developingMap [CompactSpace M] (hU : U = (range (e ()))ᶜ)
    {D : HyperbolicDevelopingPair Γ} {m l : Γ} (h : HasCuspEnd e φ D () m l) :
    Function.Bijective D.developingMap := by
  obtain ⟨g, t, a, b, ψ, ht, -, hψ, hD, -, hnhds⟩ := h
  obtain ⟨K, hK, hcov⟩ := exists_isCompact_of_cuspRegion_mem hU (hnhds (4 * t) (by linarith))
  obtain ⟨r, hr, hball⟩ := D.isLocalHomeomorph.exists_ball_subset_image hK
  have : LocallyPathConnectedSpace UpperHalfSpace3 :=
    isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  refine (D.isLocalHomeomorph.isCoveringMap_of_ball_subset_image (T2Space.isSeparatedMap _)
    (lt_min hr one_pos) fun x => ?_).bijective_of_simplyConnected
  -- the claim is invariant under the group
  suffices hx : ∃ γ : Γ, ∃ W : Set UpperHalfSpace3, IsOpen W ∧ γ • x ∈ W ∧
      InjOn D.developingMap W ∧
      Metric.ball (D.developingMap (γ • x)) (min r 1) ⊆ D.developingMap '' W by
    obtain ⟨γ, W, hW, hxW, hinj, hsub⟩ := hx
    refine ⟨(fun p => γ • p) ⁻¹' W, hW.preimage (continuous_const_smul γ), hxW,
      fun p hp q hq hpq => smul_left_cancel γ (hinj hp hq ?_), fun y hy => ?_⟩
    · rw [D.map_smul, D.map_smul, hpq]
    · obtain ⟨w, hw, hwy⟩ := hsub (show D.holonomy γ y ∈ _ by
        rw [D.map_smul, Metric.mem_ball, (D.holonomy γ).isometry.dist_eq]
        exact hy)
      refine ⟨γ⁻¹ • w, by simpa using hw, (D.holonomy γ).injective ?_⟩
      rw [← D.map_smul, smul_inv_smul, hwy]
  obtain ⟨γ, hγ | ⟨q, hq, hqx⟩⟩ := hcov x
  · obtain ⟨W, hW, hxW, hinj, hsub⟩ := hball _ hγ
    exact ⟨γ, W, hW, hxW, hinj, (Metric.ball_subset_ball (min_le_left _ _)).trans hsub⟩
  · have hhigh : Metric.ball q 1 ⊆ {p | t < p.height} := fun p hp =>
      lt_height_of_dist_lt_one hq (by rw [dist_comm]; exact hp)
    have hemb : IsOpenEmbedding ((Metric.ball q 1).domRestrict ψ) :=
      D.isLocalHomeomorph.isOpenEmbedding_of_comp
        (by
          rw [show D.developingMap ∘ (Metric.ball q 1).domRestrict ψ =
            (fun p => g • p) ∘ Subtype.val from funext fun p => (hD p.1 (hhigh p.2)).1]
          exact (Homeomorph.smul g).isOpenEmbedding.comp
            Metric.isOpen_ball.isOpenEmbedding_subtypeVal)
        (hψ.mono hhigh).domRestrict
    refine ⟨γ, ψ '' Metric.ball q 1, ?_, hqx ▸ mem_image_of_mem ψ (Metric.mem_ball_self one_pos),
      ?_, fun y hy => ?_⟩
    · rw [← range_domRestrict]
      exact hemb.isOpen_range
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ hpp
      rw [(hD p (hhigh hp)).1, (hD p' (hhigh hp')).1] at hpp
      rw [smul_left_cancel g hpp]
    · rw [← hqx, (hD q (hhigh (Metric.mem_ball_self one_pos))).1] at hy
      have hy' : g⁻¹ • y ∈ Metric.ball q 1 := by
        rw [Metric.mem_ball, ← dist_smul g, smul_inv_smul]
        exact (Metric.mem_ball.1 hy).trans_le (min_le_right _ _)
      exact ⟨_, mem_image_of_mem ψ hy', by rw [(hD _ (hhigh hy')).1, smul_inv_smul]⟩

/-- **The volume of a structure with a bijective developing map** is a hyperbolic volume of the
space that the group uniformizes. -/
theorem hasHyperbolicVolume_of_hasDevelopedVolume {X : Type*} [TopologicalSpace X]
    (hX : IsUniformizingGroup Γ X) {D : HyperbolicDevelopingPair Γ}
    (hD : Function.Bijective D.developingMap) {v : ℝ} (hv : HasDevelopedVolume D v) :
    HasHyperbolicVolume X v := by
  obtain ⟨h0, s, hs, hs', hsv⟩ := hv
  let F : UpperHalfSpace3 ≃ₜ UpperHalfSpace3 := D.isLocalHomeomorph.toHomeomorphOfBijective hD
  let Γ' := D.holonomy.range
  let θ : Γ →* Γ' := D.holonomy.rangeRestrict
  have hθ : ∀ γ' : Γ', ∃ γ, θ γ = γ' := D.holonomy.rangeRestrict_surjective
  have hact : ∀ (γ : Γ) (p : UpperHalfSpace3), θ γ • F p = F (γ • p) := fun γ p =>
    (D.map_smul γ p).symm
  have hU := hX.properlyDiscontinuous
  obtain ⟨ψ⟩ := hX.nonempty_homeomorph
  have hFs : MeasurableSet (F '' s) := F.toMeasurableEquiv.measurableSet_image.2 hs
  refine ⟨h0, Γ', ⟨⟨fun {K L} hK hL => ?_⟩, fun γ' p hp => ?_, ⟨ψ.trans
    (Homeomorph.Quotient.congr F fun p q => ?_)⟩⟩, F '' s,
    .mk' hFs.nullMeasurableSet fun p => ?_, ?_⟩
  · refine ((hU.finite_disjoint_inter_image (F.isCompact_preimage.2 hK)
      (F.isCompact_preimage.2 hL)).image θ).subset fun γ' hγ' => ?_
    obtain ⟨γ, rfl⟩ := hθ γ'
    obtain ⟨_, ⟨x, hx, rfl⟩, hxL⟩ := hγ'
    obtain ⟨y, rfl⟩ := F.surjective x
    exact ⟨γ, ⟨γ • y, ⟨y, hx, rfl⟩, by rw [mem_preimage, ← hact]; exact hxL⟩, rfl⟩
  · obtain ⟨γ, rfl⟩ := hθ γ'
    obtain ⟨q, rfl⟩ := F.surjective p
    rw [hact] at hp
    rw [hX.eq_one_of_smul_eq γ q (F.injective hp), map_one]
  · constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨θ γ, hact γ q⟩
    · rintro ⟨γ', hγ'⟩
      obtain ⟨γ, rfl⟩ := hθ γ'
      exact ⟨γ, F.injective ((hact γ q).symm.trans hγ')⟩
  · obtain ⟨q, rfl⟩ := F.surjective p
    obtain ⟨γ, hγ, huniq⟩ := hs' q
    refine ⟨θ γ, ⟨γ • q, hγ, (hact γ q).symm⟩, fun γ' hγ' => ?_⟩
    obtain ⟨δ, rfl⟩ := hθ γ'
    rw [huniq δ]
    rw [hact] at hγ'
    exact F.injective.mem_set_image.1 hγ'
  · rw [← hsv, ← lintegral_indicator_one hFs]
    exact lintegral_congr fun y => (congrFun (fiberCount_of_injective hD.injective s) y).symm

end Published3.Links.DeformedVolume
