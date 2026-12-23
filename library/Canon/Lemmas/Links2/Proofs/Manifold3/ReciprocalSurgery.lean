/-
Surgery with coefficient `1 / n` on a knot: the gluings of the proofs and the official relation.
-/
import Canon.Bridge.Proofs.Knot.CoreStraightening.Degrees
import Canon.Bridge.Proofs.Surgery.OrientedDehnSurgery
import Canon.DehnSurgery.Knot
import Canon.Lemmas.Links2.Proofs.Knot.SeifertFramedTube

/-!
# Surgery with coefficient `1 / n`

`Canon.IsReciprocalGluing o o' K n τ σ ψ` says that maps `τ`, `σ` and `ψ` exhibit an oriented
3-manifold as the result of surgery with coefficient `1 / n` on a knot `K`.  Officially,
`DehnSurgery.IsReciprocalSurgery` is a relation between oriented 3-manifolds, for a given tube.  It
holds exactly when such maps exist for the tube.

## Main results

* `Published2.Links.ReciprocalSurgery.exists_isReciprocalGluing_iff`: the comparison, for every
  oriented tube of a knot in an oriented 3-manifold.
* `Published2.Links.ReciprocalSurgery.t2Space_of_isReciprocalGluing`: the surgered manifold is
  Hausdorff, which only the official relation asks.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.ReciprocalSurgery

open Canon (IsOrientedTube IsReciprocalGluing reciprocalTwist ManifoldOrientation)

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {K : Set M} {n : ℤ} {τ : Circle × ℂ → M} {σ : Circle × ℂ → N} {ψ : M → N}

/-- The result of surgery with coefficient `1 / n`, in the sense of the proofs, on a knot in a
Hausdorff manifold is Hausdorff. -/
theorem t2Space_of_isReciprocalGluing (h : IsReciprocalGluing o o' K n τ σ ψ) : T2Space N := by
  obtain ⟨hτ, -⟩ := h.tube
  have hK : IsOpen Kᶜ := by
    rw [← hτ.range_core]
    exact (isCompact_range (hτ.isOpenEmbedding.continuous.comp (by fun_prop))).isClosed.isOpen_compl
  have hψ : ∀ W ⊆ Kᶜ, IsOpen W → IsOpen (ψ '' W) := fun W hWK hW => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have : Nonempty M := ⟨x⟩
    rw [← (Canon.map_nhds_and_contMDiffAt_invFunOn hK h.contMDiffOn h.injOn (hWK hx)
      (h.orientation x (hWK hx)).bijective).1]
    exact Filter.image_mem_map (hW.mem_nhds hx)
  have hσ := h.newTube_isOpenEmbedding
  have hcore : ∀ y ∉ ψ '' Kᶜ, ∃ z, σ (z, 0) = y := fun y hy => by
    rw [h.image_compl] at hy
    exact not_not.1 hy
  have hB : IsClosed (τ '' (univ ×ˢ Metric.closedBall 0 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hτ.isOpenEmbedding.continuous).isClosed
  -- a point off the new solid torus and any other point
  have key : ∀ x y, x ≠ y → x ∉ range σ → ∃ U V : Set N, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      Disjoint U V := fun x y hxy hxσ => by
    obtain ⟨x, hx, rfl⟩ : x ∈ ψ '' Kᶜ := by
      by_contra hx
      obtain ⟨z, hz⟩ := hcore x hx
      exact hxσ ⟨_, hz⟩
    by_cases hy : y ∈ ψ '' Kᶜ
    · obtain ⟨y, hy, rfl⟩ := hy
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation fun e => hxy (congrArg ψ e)
      refine ⟨_, _, hψ _ inter_subset_left (hK.inter hU), hψ _ inter_subset_left (hK.inter hV),
        ⟨x, ⟨hx, hxU⟩, rfl⟩, ⟨y, ⟨hy, hyV⟩, rfl⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨u, ⟨hu, huU⟩, rfl⟩ ⟨v, ⟨hv, hvV⟩, e⟩
      exact disjoint_left.1 hUV huU (h.injOn hv hu e ▸ hvV)
    obtain ⟨z, rfl⟩ := hcore y hy
    refine ⟨_, _, hψ _ inter_subset_left (hK.inter hB.isOpen_compl),
      hσ.isOpenMap _ (isOpen_univ.prod (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))),
      ⟨x, ⟨hx, ?_⟩, rfl⟩, ⟨_, ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, rfl⟩,
      disjoint_left.2 ?_⟩
    · rintro ⟨⟨u, w⟩, -, rfl⟩
      exact hxσ ⟨_, (h.gluing u w fun h0 => hx (hτ.range_core ▸ ⟨u, h0 ▸ rfl⟩)).symm⟩
    · rintro _ ⟨v, ⟨hv, hvB⟩, rfl⟩ ⟨⟨u, w⟩, ⟨-, hw⟩, e⟩
      by_cases h0 : w = 0
      · subst h0
        exact h.image_compl.subset ⟨v, hv, rfl⟩ ⟨u, e⟩
      · have hg := h.gluing (u * Circle.exp w.arg ^ n) w h0
        rw [reciprocalTwist, zpow_neg, mul_inv_cancel_right, e] at hg
        exact hvB ⟨(u * Circle.exp w.arg ^ n, w), ⟨mem_univ _, Metric.ball_subset_closedBall hw⟩,
          h.injOn (hτ.notMem (p := (u * Circle.exp w.arg ^ n, w)) h0) hv hg⟩
  refine ⟨fun x y hxy => ?_⟩
  by_cases hx : x ∈ range σ
  · by_cases hy : y ∈ range σ
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      obtain ⟨U, V, hU, hV, hp, hq, hUV⟩ := t2_separation fun e => hxy (congrArg σ e)
      exact ⟨_, _, hσ.isOpenMap U hU, hσ.isOpenMap V hV, ⟨_, hp, rfl⟩, ⟨_, hq, rfl⟩,
        disjoint_image_of_injective hσ.injective hUV⟩
    · obtain ⟨U, V, hU, hV, hyU, hxV, hUV⟩ := key y x hxy.symm hy
      exact ⟨V, U, hV, hU, hxV, hyU, hUV.symm⟩
  · exact key x y hxy hx

/-- **Surgery with coefficient `1 / n`.**  Let `τ` be an oriented tube of a knot in an oriented
Hausdorff 3-manifold.  Maps that exhibit an oriented manifold as the result of surgery with
coefficient `1 / n` along `τ`, in the sense of the proofs, exist exactly when the official relation
holds for that manifold and the tube `τ` with its angle unrolled. -/
theorem exists_isReciprocalGluing_iff (hτ : IsOrientedTube o K τ) (n : ℤ) :
    (∃ σ ψ, IsReciprocalGluing o o' K n τ σ ψ) ↔
      DehnSurgery.IsReciprocalSurgery (Manifold.Orientation.ofOther o) hτ.tube n
        (Manifold.Orientation.ofOther o') := by
  constructor
  · rintro ⟨σ, ψ, h⟩
    have := t2Space_of_isReciprocalGluing h
    exact ⟨(SeifertFramedTube.isSeifertFramedTube_iff_isZeroFramed hτ).1 h.tube,
      h.isOrientedDehnSurgery hτ⟩
  · rintro ⟨h0, h⟩
    have h1 (a : ℤ) : (fun _ : Fin 1 => a) = ![a] := funext fun i => by simp
    rw [h1, h1] at h
    obtain ⟨σ, ψ, hσ, hσd, hψ, hinj, him, ho, e, f, hdet, hg⟩ := h.exists_openGluing
    rw [hτ.range_link] at hψ hinj him ho
    rw [hτ.circleTube_tube] at hg
    -- the new solid torus with its discs turned
    let R := Canon.CoreStraightening.turn (.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) (-f) 1
    have hR (p : Circle × ℂ) : R p = (p.1, ((p.1 ^ (-f) : Circle) : ℂ) * p.2) := by
      simp [R, Canon.CoreStraightening.turn_apply, Canon.CoreStraightening.signConj]
    refine ⟨σ ∘ R, ψ, (SeifertFramedTube.isSeifertFramedTube_iff_isZeroFramed hτ).2 h0,
      hσ.comp R.toHomeomorph.isOpenEmbedding, fun p => (R.isLocalDiffeomorph p).comp _ _ (hσd _),
      hψ, hinj, ?_, ho, fun z x hx => ?_⟩
    · rw [him]
      refine congrArg (fun g => (range g)ᶜ) (funext fun z => ?_)
      rw [Function.comp_apply, hR, mul_zero]
    · obtain ⟨u, hu⟩ : ∃ u, u = Circle.exp x.arg := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = z * u ^ (-n) := ⟨_, rfl⟩
      have hxu : x = (‖x‖ : ℂ) * u := by
        rw [hu, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      have h2 : y ^ e * (y ^ (-f) * u) ^ n = z := by
        rw [mul_zpow, ← mul_assoc, ← zpow_mul, ← zpow_add,
          show e + -f * n = 1 by linear_combination hdet, zpow_one, hy, mul_assoc, ← zpow_add,
          neg_add_cancel, zpow_zero, mul_one]
      have h3 : y ^ f * (y ^ (-f) * u) ^ (1 : ℤ) = u := by
        rw [zpow_one, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
      have h4 := hg y (y ^ (-f) * u) ‖x‖ (norm_pos_iff.2 hx)
      rw [h2, h3, ← hxu] at h4
      rw [← h4, Function.comp_apply, reciprocalTwist, hR, ← hu, ← hy]
      refine congrArg σ (Prod.ext rfl ?_)
      rw [Circle.coe_mul, mul_left_comm, ← hxu]

end Published2.Links.ReciprocalSurgery
