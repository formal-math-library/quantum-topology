/-
Counting the outer sites of a thick net and the cells around them.
-/
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Drilling

/-!
# Counting

Every cell with an outer site has an outer point of the net among its sites. These points have at
most as many orbits as disjoint balls fit into the volume, and at most a universal number of
sites share a cell with one of them.

## Main results

* `Hyperbolic.ThickTriangulation.ThickNet.exists_outer_representatives`: the representatives.
* `Hyperbolic.ThickTriangulation.exists_neighbour_bound`: the universal bound on neighbours.
-/

noncomputable section

open Matrix MatrixGroups Set Metric

namespace Hyperbolic.ThickTriangulation

open SiteCells

namespace ThickNet

variable {X : Type*} [TopologicalSpace X] {K : Scale} {S : CompleteStructure X}
  (Nt : ThickNet K S) (hΓ : S.Γ ≤ orientationPreserving) (hS : S.volume < ⊤)

/-- A nearest outer point is within three steps. -/
theorem dist_lt_of_isMin_outer {x : Space} (hx : x ∈ future) {a : Nt.Site hΓ}
    (ha : a ∈ Nt.outerSites hΓ) {q : UpperHalfSpace} (hv : a.vec = ofPoint q)
    (hmin : (Nt.sites hΓ hS).IsMin x a) : dist (rayPoint x hx) q < 3 * K.δ := by
  have hl := Nt.isLeast_of_isMin hΓ hS hx hmin
  by_cases hout : OutsideTubes S.matrixGroup K.E (rayPoint x hx)
  · linarith [(Nt.dist_lt_of_isLeast hΓ hl hv).1 hout, K.δ_pos]
  · simp only [OutsideTubes, not_forall, not_not] at hout
    obtain ⟨P, hP, hp⟩ := hout
    obtain ⟨r, -, hr, -, hd, -⟩ := Nt.outer_of_isMin_inTube hΓ hS hx hP hp ha hmin
    rwa [ofPoint_injective (hv.symm.trans hr)]

/-- A cell with several sites, one of them outer, has an outer point of the net. -/
theorem exists_outer_point {A : Finset (Nt.Site hΓ)} (hA : (Nt.sites hΓ hS).IsCell A)
    (h1 : 1 < A.card) (h : ∃ a ∈ A, a ∈ Nt.outerSites hΓ) :
    ∃ a ∈ A, a ∈ Nt.outerSites hΓ ∧ ∃ q ∈ Nt.carrier, a.vec = ofPoint q := by
  obtain ⟨a, ha, hao⟩ := h
  rcases Nt.vec_mem_siteVectors hΓ a with ⟨q, hq, hv⟩ | ⟨P, hP, hv⟩
  · exact ⟨a, ha, hao, q, hq, hv.symm⟩
  obtain ⟨x, hx, rfl⟩ := hA
  obtain ⟨b, hb, q, hq, hw⟩ := Nt.exists_point_minimiser hΓ hS hx
    (fun t ht => ((Nt.sites hΓ hS).mem_minimisers hx).1 ht) h1
  refine ⟨b, hb, .inr ⟨q, hq, hw, by_contra fun hin => ?_⟩, q, hq, hw⟩
  obtain ⟨Q, hQ, hp⟩ := Nt.exists_inTube_of_isLeast hΓ
    (Nt.isLeast_of_isMin hΓ hS hx (((Nt.sites hΓ hS).mem_minimisers hx).1 hb)) hw hin hq
  exact (Nt.inHoroball_of_isLeast hΓ
    (Nt.isLeast_of_isMin hΓ hS hx (((Nt.sites hΓ hS).mem_minimisers hx).1 ha)) hP hv).2 Q hQ hp

/-- **Representatives of the cells with outer sites**, in proportion to the volume. -/
theorem exists_outer_representatives :
    ∃ R : Finset (Nt.Site hΓ),
      (R.card : ℝ) ≤ S.volume.toReal / (ballVolume (K.δ / 2)).toReal ∧
      (∀ a ∈ R, a ∈ Nt.outerSites hΓ ∧ ∃ q ∈ Nt.carrier, a.vec = ofPoint q) ∧
      ∀ A, (Nt.sites hΓ hS).IsCell A → 1 < A.card → (∃ a ∈ A, a ∈ Nt.outerSites hΓ) →
        ∃ a ∈ A, ∃ g : S.Γ, g • a ∈ R := by
  classical
  obtain ⟨hsub, hmeet, hcard⟩ := Nt.representatives_spec hS
  have hex : ∀ r : ↥(Nt.representatives hS), ∃ a : Nt.Site hΓ, a.vec = ofPoint r :=
    fun r => Nt.exists_vec_eq hΓ (.inl ⟨r, hsub r.2, rfl⟩)
  choose f hf using hex
  refine ⟨((Nt.representatives hS).attach.image f).filter (· ∈ Nt.outerSites hΓ),
    le_trans ?_ hcard, fun a ha => ?_, fun A hA h1 h => ?_⟩
  · exact_mod_cast (Finset.card_filter_le _ _).trans
      (Finset.card_image_le.trans (Finset.card_attach).le)
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and] at ha
    obtain ⟨⟨r, rfl⟩, ho⟩ := ha
    exact ⟨ho, r, hsub r.2, hf r⟩
  · obtain ⟨a, ha, hao, q, hq, hv⟩ := Nt.exists_outer_point hΓ hS hA h1 h
    obtain ⟨g, hg, hgR⟩ := hmeet q hq
    refine ⟨a, ha, ⟨g, hg⟩, Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨⟨g q, hgR⟩, Finset.mem_attach _ _, Orbit.vec_injective ?_⟩,
      Nt.smul_mem_outerSites hΓ ⟨g, hg⟩ hao⟩⟩
    rw [hf, Orbit.vec_smul, hv, S.linearAction_ofPoint hΓ]

end ThickNet

/-- **Few sites share a cell with an outer point.** -/
theorem exists_neighbour_bound (K : Scale) :
    ∃ N : ℕ, ∀ (X : Type*) [TopologicalSpace X] (S : CompleteStructure X) (Nt : ThickNet K S)
      (hΓ : S.Γ ≤ orientationPreserving) (hS : S.volume < ⊤),
      ∀ a ∈ Nt.outerSites hΓ, ∀ q, a.vec = ofPoint q →
        ∃ T : Finset (Nt.Site hΓ), T.card ≤ N ∧
          ∀ A, (Nt.sites hΓ hS).IsCell A → a ∈ A → A ⊆ T := by
  obtain ⟨n, hn⟩ := exists_card_le_near K.δ_pos (6 * K.δ)
  refine ⟨n + 1, fun X _ S Nt hΓ hS a ha q hv => ?_⟩
  set U := {b : Nt.Site hΓ | ∃ A, (Nt.sites hΓ hS).IsCell A ∧ a ∈ A ∧ b ∈ A}
  set U₁ := {b : Nt.Site hΓ | ∃ s ∈ Nt.carrier ∩ closedBall q (6 * K.δ), b.vec = ofPoint s}
  set U₂ := {b : Nt.Site hΓ | ∃ P p, (transPart S.matrixGroup P).Nonempty ∧
    b.vec = K.cuspVector S.matrixGroup P ∧ InHoroball S.matrixGroup K.E P p ∧ dist p q < 3 * K.δ}
  have hU : U ⊆ U₁ ∪ U₂ := by
    rintro b ⟨A, ⟨x, hx, rfl⟩, haA, hbA⟩
    rw [(Nt.sites hΓ hS).mem_minimisers hx] at haA hbA
    have hd := Nt.dist_lt_of_isMin_outer hΓ hS hx ha hv haA
    have hl := Nt.isLeast_of_isMin hΓ hS hx hbA
    rcases Nt.vec_mem_siteVectors hΓ b with ⟨s, hs, hw⟩ | ⟨P, hP, hw⟩
    · have hval : polar b.vec (ofPoint (rayPoint x hx)) < 2 * Real.cosh (3 * K.δ) := by
        refine (hl a).trans_lt ?_
        rw [hv, polar_ofPoint, dist_comm]
        have := Real.cosh_lt_cosh.2 (show |dist (rayPoint x hx) q| < |3 * K.δ| by
          rwa [abs_of_nonneg dist_nonneg, abs_of_pos (by linarith [K.δ_pos])])
        linarith
      have hs' := ThickNet.dist_lt_of_value_lt hw.symm (by linarith [K.δ_pos]) hval
      exact .inl ⟨s, ⟨hs, by
        rw [mem_closedBall]
        linarith [dist_triangle s (rayPoint x hx) q, dist_comm s (rayPoint x hx)]⟩, hw.symm⟩
    · exact .inr ⟨P, _, hP, hw, (Nt.inHoroball_of_isLeast hΓ hl hP hw).1, hd⟩
  obtain ⟨hfin, hcard⟩ := hn Nt.carrier Nt.separated q
  have h₁ : U₁.Finite ∧ U₁.ncard ≤ n := by
    have hmaps : Set.MapsTo Orbit.vec U₁ (ofPoint '' (Nt.carrier ∩ closedBall q (6 * K.δ))) :=
      fun b ⟨s, hs, hb⟩ => ⟨s, hs, hb.symm⟩
    refine ⟨((hfin.image _).subset hmaps.image_subset).of_finite_image
      Orbit.vec_injective.injOn, ?_⟩
    rw [← Set.ncard_image_of_injective U₁ Orbit.vec_injective]
    exact (Set.ncard_le_ncard hmaps.image_subset (hfin.image _)).trans
      ((Set.ncard_image_le hfin).trans hcard)
  have h₂ : U₂.Subsingleton := by
    rintro b ⟨P, p, hP, hb, hp, hpd⟩ c ⟨Q, r, hQ, hc, hr, hrd⟩
    refine Orbit.vec_injective ?_
    rw [hb, hc]
    exact (K.cuspVector_eq_of_near (CompleteStructure.isLift_matrixGroup hΓ) hp hr (by
      linarith [dist_triangle p q r, dist_comm q r, K.δ_le])).symm
  have hUf : (U₁ ∪ U₂).Finite := h₁.1.union h₂.finite
  refine ⟨hUf.toFinset, ?_, fun A hA haA b hb => hUf.mem_toFinset.2 (hU ⟨A, hA, haA, hb⟩)⟩
  rw [← Set.ncard_eq_toFinset_card _ hUf]
  exact (Set.ncard_union_le _ _).trans
    (add_le_add h₁.2 ((Set.ncard_le_one h₂.finite).2 fun _ h _ h' => h₂ h h'))

end Hyperbolic.ThickTriangulation
