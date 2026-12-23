/-
Degrees along the two boundary circles of a surface.
-/
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Topology.CircleMaps

/-!
# Degrees along two boundary circles

On a compact orientable surface whose boundary consists of two circles the degrees of a map to the
circle along the two boundary circles agree up to sign.

## Main results

* `FurtherTheorems.BergeKnots.degree_eq_zero_of_boundary_pair`: if the degree along one of the two
  boundary circles vanishes, so does the degree along the other.
-/

open Set Function

namespace FurtherTheorems.BergeKnots

/-- An embedded circle that runs inside another embedded circle runs once around it: it is onto, and
degrees along the two circles agree up to a common sign. -/
theorem range_eq_and_exists_degree_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {a c : C(Circle, X)} (ha : Injective a) (hc : Injective c) (h : range c ⊆ range a) :
    range c = range a ∧ ∃ ε : ℤ, ε * ε = 1 ∧
      ∀ u : C(X, Circle), Circle.degree (u.comp c) = Circle.degree (u.comp a) * ε := by
  let e : Circle ≃ₜ range a :=
    (a.continuous.isClosedEmbedding ha).isEmbedding.toHomeomorph
  let s : C(Circle, Circle) := ⟨fun z => e.symm ⟨c z, h ⟨z, rfl⟩⟩, by fun_prop⟩
  have hs : ∀ z, a (s z) = c z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨c z, h ⟨z, rfl⟩⟩)
  have hinj : Injective s := fun z w hzw => hc (by rw [← hs, ← hs, hzw])
  have hsurj := Circle.surjective_of_continuous_of_injective s.continuous hinj
  refine ⟨h.antisymm ?_, Circle.degree s, ?_, fun u => ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hsurj z
    exact ⟨w, (hs w).symm⟩
  · let t : Circle ≃ₜ Circle :=
      s.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective s ⟨hinj, hsurj⟩)
    rcases Circle.degree_homeomorph t with h | h <;>
      rw [show s = (t : C(Circle, Circle)) from rfl, h] <;> rfl
  · rw [← Circle.degree_comp]
    exact congrArg Circle.degree (ContinuousMap.ext fun z => congrArg u (hs z).symm)

/-- **Degrees along two boundary circles.** The boundary of a compact orientable surface consists of
the two disjoint circles `a` and `b`.  If a map to the circle has degree zero along `b`, then it
has degree zero along `a`. -/
theorem degree_eq_zero_of_boundary_pair {Q : Type*} [TopologicalSpace Q] {g n : ℕ}
    (hQ : Surface.IsOfType Q g n 0) {a b : C(Circle, Q)} (ha : Injective a) (hb : Injective b)
    (hab : Disjoint (range a) (range b))
    (hbd : ∀ y, ¬ Surface.IsPlanarAt y ↔ y ∈ range a ∪ range b) (u : C(Q, Circle))
    (hu : Circle.degree (u.comp b) = 0) : Circle.degree (u.comp a) = 0 := by
  classical
  obtain ⟨N, W, ⟨e⟩⟩ := hQ.exists_bordism
  have := hQ.connectedSpace
  have := hQ.t2Space
  have : ConnectedSpace W.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  let c := fun i => (e : C(W.carrier, Q)).comp (BordismB.endCircles W i)
  have hc : ∀ i j z w, c i z = c j w → i = j ∧ z = w := fun i j z w h =>
    Prod.ext_iff.1 (W.injective_endCircles (a₁ := (i, z)) (a₂ := (j, w)) (e.injective h))
  have hci : ∀ i, Injective (c i) := fun i z w h => (hc i i z w h).2
  have hcr : ∀ i, range (c i) ⊆ range a ∨ range (c i) ⊆ range b := fun i => by
    refine isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range (c i).continuous) _
      _ (isCompact_range a.continuous).isClosed (isCompact_range b.continuous).isClosed ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine (hbd _).1 fun h => W.not_isPlanarAt_endCircles i z ?_
      exact (Surface.isPlanarAt_homeomorph_iff e).1 h
    · rw [hab.inter_eq, inter_empty]
  obtain ⟨i₀, z₀, hz₀⟩ : ∃ i z, c i z = a 1 := by
    obtain ⟨i, z, h⟩ := W.exists_endCircles_eq (x := e.symm (a 1)) fun h =>
      (hbd (a 1)).2 (Or.inl ⟨1, rfl⟩)
        (by simpa using (Surface.isPlanarAt_homeomorph_iff e).2 h)
    exact ⟨i, z, by simp [c, h]⟩
  have h₀ : range (c i₀) ⊆ range a := (hcr i₀).resolve_right fun h =>
    disjoint_left.1 hab ⟨1, rfl⟩ (hz₀ ▸ h ⟨z₀, rfl⟩)
  have hsum : ∑ i, BordismB.endSign (BordismB.ClosedOrientedManifold.empty 1) N i *
      Circle.degree (u.comp (c i)) = 0 := by
    have h := W.range_endDegree.le
      ⟨Bruschlinsky.cls (u.comp (e : C(W.carrier, Q))), rfl⟩
    rwa [LinearMap.mem_ker, BordismB.signedSum_apply] at h
  rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)] at hsum
  · obtain ⟨-, ε, hε, hd⟩ := range_eq_and_exists_degree_eq ha (hci i₀) h₀
    have h1 := BordismB.endSign_mul_self (M := BordismB.ClosedOrientedManifold.empty 1) (N := N) i₀
    rw [hd] at hsum
    rcases mul_eq_zero.1 hsum with h | h
    · simp [h] at h1
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · simp [h] at hε
  · rcases hcr i with h | h
    · have h1 := (range_eq_and_exists_degree_eq ha (hci i) h).1
      obtain ⟨w, hw⟩ := h1.symm.le ⟨1, rfl⟩
      exact absurd (hc i i₀ w z₀ (hw.trans hz₀.symm)).1 hi
    · obtain ⟨-, ε, -, hd⟩ := range_eq_and_exists_degree_eq hb (hci i) h
      rw [hd, hu, zero_mul, mul_zero]

end FurtherTheorems.BergeKnots
