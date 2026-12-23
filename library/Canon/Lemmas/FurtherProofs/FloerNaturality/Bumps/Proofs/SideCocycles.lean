/-
Local cocycles of the closed sides of a bend.
-/
import Canon.Lemmas.FloerAnalysis.MOV.StarPotential
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SideReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CocyclesOn
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.FlatDisc
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.WindingCocycle

/-!
# Local cocycles of the sides of a bend

A circle that bounds a disc in a set kills the local cocycles of the set. In the ball of a bend the
closed side before it kills its local cocycles as well, but the closed side after it has a cocycle
which winds along the handle.

## Main results

* `FurtherProofs.FloerNaturality.BoundsIn.killed`: circles that bound discs.
* `FurtherProofs.FloerNaturality.killed_closure_of_isBendIn`: the closed side before a bend.
* `FurtherProofs.FloerNaturality.exists_windingCocycle_of_isBendIn`: the closed side after it.
-/

noncomputable section

open Set Filter Function Metric Canon FloerAnalysis IsLocalCocycle FurtherTheory.FloerNaturality
  BirthModel Bridge.Stable
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {G : Type} [Group G]

/-! ### Circles that bound discs -/

section Discs

variable {F : BasedSurface} {M : Type*} [TopologicalSpace M]

/-- A circle that bounds a disc in a set kills the local cocycles of the set. -/
theorem BoundsIn.killed {i : C(F, M)} {γ : SimpleClosedCurve (𝓡 2) F} {A : Set M}
    (h : BoundsIn i γ A) {φ : M → M → G} (hφ : IsCocycleOn φ A) :
    Killed (fun x y => φ (i x) (i y)) γ.range := by
  obtain ⟨D, hD, hDA, hDγ⟩ := h
  obtain ⟨ν, hν⟩ := exists_follows_starConvex (hφ.comap hD hDA)
    ((convex_closedBall 0 1).starConvex (mem_closedBall_self zero_le_one)) continuous_id
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hper : Periodic (fun θ : ℝ => γ (θ / (2 * Real.pi))) (2 * Real.pi) := fun θ => by
    simp only [add_div, div_self h2π, γ.periodic (θ / (2 * Real.pi))]
  set c : Circle → F := Manifold.circleDescent fun θ : ℝ => γ (θ / (2 * Real.pi))
  have hc : ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = γ t := fun t =>
    (Manifold.circleDescent_exp hper _).trans (congrArg γ (mul_div_cancel_left₀ t h2π))
  have hexp : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * Real.pi), congrArg Circle.exp (mul_div_cancel₀ _ h2π)⟩
  have hi : ∀ z : Circle, i (c z) = D z := fun z => by
    obtain ⟨t, rfl⟩ := hexp z
    rw [hc, hDγ]
  have hcc : Continuous c := (Manifold.contMDiff_circleDescent (n := ∞) (J := 𝓡 2)
    (γ.contMDiff_toFun.comp (contDiff_id.div_const _).contMDiff) hper).continuous
  have hinj : Injective c := fun z w hzw => by
    obtain ⟨t, rfl⟩ := hexp z
    obtain ⟨s, rfl⟩ := hexp w
    rw [hc, hc] at hzw
    obtain ⟨n, rfl⟩ := γ.injective_mod _ _ hzw
    rw [mul_add, mul_comm _ (n : ℝ)]
    exact (Circle.periodic_exp.int_mul n _).symm
  have hr : range c = γ.range := by
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_) (range_subset_iff.2 fun t => ⟨_, hc t⟩)
    obtain ⟨t, rfl⟩ := hexp z
    exact ⟨t, (hc t).symm⟩
  have hb : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => by simp [Circle.norm_coe]
  rw [← hr]
  refine killed_range (hcc.isClosedEmbedding hinj).isEmbedding (ν := fun z => ν ⟨z, hb z⟩)
    fun z => ?_
  filter_upwards [hν.comp (f := fun z : Circle => ⟨(z : ℂ), hb z⟩) (by fun_prop) z] with w hw
  simpa [hi] using hw

end Discs

/-! ### The sides of a bend -/

variable {X : BasedThreeManifold} {V W : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}

/-- In a ball about which the side is flat its closure kills its local cocycles. -/
theorem killed_closure_of_isBendIn (hψ : IsBendIn ψ V.carrier W.carrier) {r : ℝ}
    (hr : closedBall 0 r ⊆ ψ.target) {φ : X.carrier → X.carrier → G}
    (hφ : IsCocycleOn φ (closure V.carrier ∩ ψ.symm '' ball 0 r)) :
    Killed φ (closure V.carrier ∩ ψ.symm '' ball 0 r) := by
  have hcl : ∀ x ∈ ψ.source, x ∈ closure V.carrier ↔ flat 1 (-1) (ψ x) ≤ 0 := fun x hx =>
    mem_closure_iff_nonpos hψ.mem_maximalAtlas (contDiff_flat 1 (-1))
      (fun p _ => fderiv_flat_ne_zero p) (fun y hy => (hψ.mem_iff y hy).1) hx
  have ht : ∀ p : {p : E3 | flat 1 (-1) p ∈ Iic 0 ∧ ‖p‖ < r}, (p : E3) ∈ ψ.target := fun p =>
    hr (mem_closedBall_zero_iff.2 p.2.2.le)
  have hm : ∀ p : {p : E3 | flat 1 (-1) p ∈ Iic 0 ∧ ‖p‖ < r},
      ψ.symm p ∈ closure V.carrier ∩ ψ.symm '' ball 0 r := fun p =>
    ⟨(hcl _ (ψ.map_target (ht p))).2 (by rw [ψ.right_inv (ht p)]; exact p.2.1),
      mem_image_of_mem _ (mem_ball_zero_iff.2 p.2.2)⟩
  have he : Topology.IsEmbedding fun p : {p : E3 | flat 1 (-1) p ∈ Iic 0 ∧ ‖p‖ < r} =>
      ψ.symm p :=
    ψ.symm.isOpenEmbedding_restrict.isEmbedding.comp
      (Topology.IsEmbedding.inclusion fun p hp => ht ⟨p, hp⟩)
  obtain ⟨ν, hν⟩ := exists_follows_flat hφ ((convex_Iic (0 : ℝ)).starConvex self_mem_Iic)
    (g := fun p => ⟨ψ.symm p, hm p⟩) (he.continuous.subtype_mk hm)
  refine (killed_range he hν).mono ?_
  rintro _ ⟨hx, p, hp, rfl⟩
  have hp' := hr (ball_subset_closedBall hp)
  have := (hcl _ (ψ.map_target hp')).1 hx
  rw [ψ.right_inv hp'] at this
  exact ⟨⟨p, this, mem_ball_zero_iff.1 hp⟩, rfl⟩

/-- **The winding cocycle of the closed side after a bend.** -/
theorem exists_windingCocycle_of_isBendIn (hψ : IsBendIn ψ V.carrier W.carrier) :
    ∃ β : X.carrier → X.carrier → Multiplicative ℤ, IsCocycleOn β (closure W.carrier) ∧
      (∀ x ∉ ψ.symm '' closedBall 0 128, ∀ y, β x y = 1 ∧ β y x = 1) ∧
      ∀ {G : Type} [Group G] (g : G),
        Killed (fun x y => zpowersHom G g (β x y)) (frontier W.carrier) → g = 1 := by
  classical
  obtain ⟨Λ, hΛ, h1, hp⟩ := exists_windingCocycle
  obtain ⟨hs, ht⟩ := (isCocycleOn_iff (A := {p : E3 | height 1 (-1) 0 p ≤ 0})).1 hΛ
  have hcl : ∀ x ∈ ψ.source, x ∈ closure W.carrier ↔ height 1 (-1) 0 (ψ x) ≤ 0 := fun x hx =>
    mem_closure_iff_nonpos hψ.mem_maximalAtlas (contDiff_height 1 (-1) 0)
      (fun p hp => fderiv_height_ne_zero hp) (fun y hy => (hψ.mem_iff y hy).2) hx
  have hT : ∀ x ∈ ψ.source,
      Tendsto ψ (𝓝[closure W.carrier] x) (𝓝[{p | height 1 (-1) 0 p ≤ 0}] ψ x) := fun x hx =>
    tendsto_nhdsWithin_iff.2 ⟨(ψ.continuousAt hx).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ψ.open_source.mem_nhds hx)]
        with y hy hy' using (hcl y hy').1 hy⟩
  have hsub : ∀ {p : E3}, ‖p‖ ≤ 128 → p ∈ ψ.target := fun hp =>
    hψ.closedBall_subset (mem_closedBall_zero_iff.2 hp)
  obtain ⟨β, hβ, hβ1⟩ : ∃ β : X.carrier → X.carrier → Multiplicative ℤ,
      (∀ p q, ‖p‖ ≤ 128 → ‖q‖ ≤ 128 → β (ψ.symm p) (ψ.symm q) = Λ p q) ∧
      ∀ x ∉ ψ.symm '' closedBall 0 128, ∀ y, β x y = 1 ∧ β y x = 1 := by
    refine ⟨fun x y => if x ∈ ψ.symm '' closedBall 0 128 ∧ y ∈ ψ.symm '' closedBall 0 128 then
      Λ (ψ x) (ψ y) else 1, fun p q hp hq => ?_, fun x hx y =>
        ⟨if_neg fun h => hx h.1, if_neg fun h => hx h.2⟩⟩
    refine (if_pos ⟨mem_image_of_mem _ (mem_closedBall_zero_iff.2 hp),
      mem_image_of_mem _ (mem_closedBall_zero_iff.2 hq)⟩).trans ?_
    rw [ψ.right_inv (hsub hp), ψ.right_inv (hsub hq)]
  -- the cocycle is trivial off the smaller ball
  have hfar : ∀ x ∈ closure W.carrier, x ∉ ψ.symm '' closedBall 0 3 →
      ∀ᶠ y in 𝓝[closure W.carrier] x, β x y = 1 := fun x hx hx3 => by
    by_cases hxB : x ∈ ψ.symm '' closedBall 0 128
    · obtain ⟨p, hp, rfl⟩ := hxB
      have hp' := mem_closedBall_zero_iff.1 hp
      have hps := ψ.map_target (hsub hp')
      have h2 := (hcl _ hps).1 hx
      have h3 := hT _ hps
      rw [ψ.right_inv (hsub hp')] at h2 h3
      filter_upwards [h3.eventually (h1 p h2 (not_lt.1 fun h =>
        hx3 (mem_image_of_mem _ (mem_closedBall_zero_iff.2 h.le))))] with y hy
      by_cases hyB : y ∈ ψ.symm '' closedBall 0 128
      · obtain ⟨q, hq, rfl⟩ := hyB
        have hq' := mem_closedBall_zero_iff.1 hq
        rwa [hβ p q hp' hq', ← ψ.right_inv (hsub hq')]
      · exact (hβ1 y hyB _).2
    · exact .of_forall fun y => (hβ1 x hxB y).1
  have hO : IsOpen (ψ.symm '' ball 0 128) := ψ.symm.isOpen_image_of_subset_source isOpen_ball
    fun p hp => hsub (mem_ball_zero_iff.1 hp).le
  have hK : IsClosed (ψ.symm '' closedBall 0 3) := ((isCompact_closedBall 0 3).image_of_continuousOn
    (ψ.continuousOn_symm.mono fun p hp => hsub ((mem_closedBall_zero_iff.1 hp).trans
      (by norm_num)))).isClosed
  refine ⟨β, isCocycleOn_iff.2 ⟨fun x hx => ?_, fun x hx => ?_⟩, hβ1, fun {G} _ g ⟨u, hu⟩ =>
    hp g ⟨u ∘ ψ.symm, fun p ⟨hp0, hp⟩ => ?_⟩⟩
  · by_cases hxB : x ∈ ψ.symm '' closedBall 0 128
    · obtain ⟨p, hp, rfl⟩ := hxB
      have hp' := mem_closedBall_zero_iff.1 hp
      have h2 := (hcl _ (ψ.map_target (hsub hp'))).1 hx
      rw [ψ.right_inv (hsub hp')] at h2
      rw [hβ p p hp' hp', hs p h2]
    · exact (hβ1 x hxB x).1
  · by_cases hx3 : x ∈ ψ.symm '' closedBall 0 3
    · obtain ⟨p, hp, rfl⟩ := hx3
      have hp' := mem_closedBall_zero_iff.1 hp
      have hp₁ : ‖p‖ ≤ 128 := hp'.trans (by norm_num)
      have hps := ψ.map_target (hsub hp₁)
      have h2 := (hcl _ hps).1 hx
      have h3 := hT _ hps
      rw [ψ.right_inv (hsub hp₁)] at h2 h3
      filter_upwards [h3.eventually (ht p h2), nhdsWithin_le_nhds (hO.mem_nhds
        (mem_image_of_mem _ (mem_ball_zero_iff.2 (hp'.trans_lt (by norm_num)))))] with y hy hyO
      obtain ⟨q, hq, rfl⟩ := hyO
      have hq' := (mem_ball_zero_iff.1 hq).le
      rw [ψ.right_inv (hsub hq')] at hy
      have h4 := hT _ (ψ.map_target (hsub hq'))
      rw [ψ.right_inv (hsub hq')] at h4
      filter_upwards [h4.eventually hy,
        nhdsWithin_le_nhds (hO.mem_nhds (mem_image_of_mem _ hq))] with z hz hzO
      obtain ⟨r, hr, rfl⟩ := hzO
      have hr' := (mem_ball_zero_iff.1 hr).le
      rw [ψ.right_inv (hsub hr')] at hz
      rw [hβ p r hp₁ hr', hβ p q hp₁ hq', hβ q r hq' hr', hz]
    · filter_upwards [hfar x hx hx3, eventually_eventually_nhdsWithin.2 (hfar x hx hx3),
        nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hx3), self_mem_nhdsWithin]
        with y hy hy' hy3 hyW
      filter_upwards [hfar y hyW hy3, hy'] with z hz hz'
      rw [hy, hz, hz', one_mul]
  · have hfr : ∀ q, height 1 (-1) 0 q = 0 → ‖q‖ < 128 → ψ.symm q ∈ frontier W.carrier :=
      fun q hq0 hq => by
        have hqs := ψ.map_target (hsub hq.le)
        have h2 := (hψ.mem_iff _ hqs).2
        have h3 := hcl _ hqs
        rw [ψ.right_inv (hsub hq.le), hq0] at h2 h3
        exact ⟨h3.2 le_rfl, fun h => lt_irrefl _ (h2.1 (interior_subset h))⟩
    have h4 : Tendsto ψ.symm (𝓝[{q | height 1 (-1) 0 q = 0 ∧ ‖q‖ < 128}] p)
        (𝓝[frontier W.carrier] ψ.symm p) := tendsto_nhdsWithin_iff.2
      ⟨(ψ.continuousAt_symm (hsub hp.le)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun q hq => hfr q hq.1 hq.2⟩
    filter_upwards [h4.eventually (hu _ (hfr p hp0 hp)), self_mem_nhdsWithin] with q hq hqS
    rwa [hβ p q hp.le hqS.2.le] at hq

end FurtherProofs.FloerNaturality

end
