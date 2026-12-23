/-
The coarse picture of a pushed frame is admissible at an inner basepoint.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.LongitudeJump

/-!
# Admissibility at the inner basepoints

At an inner basepoint of the annulus a periodic domain of the pushed lower circles and the coarse
picture takes at the two outer basepoints values of opposite signs, multiples of its jump across
the longitude.  So without negative multiplicity it has no jump there and is a periodic domain of
the pushed lower circles and the meridian system, hence zero for a rational homology sphere.  No
fingers of the lower circles are needed.

## Main results

* `FloerTheory.NegativeDefinite.exists_meridianDomain`: domains without jump across the longitude.
* `FloerTheory.NegativeDefinite.coarse_eq_zero_pushFrame`: admissibility at the inner basepoints.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Winding

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}
  {φ : S → ℤ}

/-- **A domain without jump across the longitude is one of the meridian system.** -/
theorem exists_meridianDomain (hac : IsClosed (circleSet F.lower))
    (hmc : IsClosed (circleSet F.meridianSystem))
    (hlc : IsClosed (range fun u : ℝ => F.torus (u, 0)))
    (hs : IsSplit (circleSet F.lower) (circleSet F.coarseSystem) φ)
    (hN : ∀ u ∈ Ioo (0 : ℝ) 1, F.torus (u, 0) ∉ circleSet F.lower →
      ∃ m, HasSides F φ u m m) :
    ∃ φ' : S → ℤ, IsSplit (circleSet F.lower) (circleSet F.meridianSystem) φ' ∧
      ∀ x ∉ circleSet F.coarseSystem, φ' x = φ x := by
  classical
  set Λ := range fun u : ℝ => F.torus (u, 0) with hΛ
  have hB : circleSet F.coarseSystem = circleSet F.meridianSystem ∪ Λ := by
    rw [TriangleFrame.coarseSystem, circleSet_snoc, F.range_longitude]
    rfl
  have hr := F.radius_pos
  have hr' := F.radius_lt
  -- the sides at every point of the longitude off both families
  have hside : ∀ u : ℝ, F.torus (u, 0) ∉ circleSet F.lower ∪ circleSet F.meridianSystem →
      ∃ m, HasSides F φ u m m := fun u hu => by
    have hnint : ∀ k : ℤ, u ≠ k := fun k hk => hu (Or.inr (by
      rw [F.circleSet_meridianSystem]
      exact Or.inr ⟨0, F.torus_eq_of_sub ⟨-k, by simp [hk]⟩ ⟨0, by simp⟩⟩))
    have e : F.torus (u - ⌊u⌋, 0) = F.torus (u, 0) :=
      F.torus_eq_of_sub ⟨-⌊u⌋, by simp⟩ ⟨0, by simp⟩
    obtain ⟨m, hm⟩ := hN (u - ⌊u⌋) ⟨sub_pos.2 ((Int.floor_le u).lt_of_ne (Ne.symm (hnint _))),
      by linarith [Int.lt_floor_add_one u]⟩ (fun hA => hu (Or.inl (e ▸ hA)))
    exact ⟨m, by simpa using hm.sub_int (-⌊u⌋)⟩
  set φ' : S → ℤ := fun x =>
    if x ∈ Λ then Classical.epsilon fun m => ∃ u, F.torus (u, 0) = x ∧ HasSides F φ u m m
    else φ x with hφ'
  have hval : ∀ u m, HasSides F φ u m m → φ' (F.torus (u, 0)) = m := fun u m hm => by
    simp only [hφ', if_pos (show F.torus (u, 0) ∈ Λ from ⟨u, rfl⟩)]
    obtain ⟨v, hv, hsv⟩ := Classical.epsilon_spec
      (p := fun n => ∃ v, F.torus (v, 0) = F.torus (u, 0) ∧ HasSides F φ v n n) ⟨m, u, rfl, hm⟩
    obtain ⟨⟨k, hk⟩, -⟩ := F.torus_injective _ (F.longitude_mem_cross v) _
      (F.longitude_mem_cross u) hv
    dsimp only at hk
    have := hsv.sub_int k
    rw [show v - (k : ℝ) = u by linarith] at this
    exact (this.unique hm).1
  have hoff : ∀ x ∉ Λ, φ' x = φ x := fun x hx => if_neg hx
  -- continuous off the two families
  have hcont : ∀ x ∉ circleSet F.lower ∪ circleSet F.meridianSystem,
      ∀ᶠ z in 𝓝 x, φ' z = φ' x := by
    intro x hx
    by_cases hxΛ : x ∈ Λ
    swap
    · have hx' : x ∈ (circleSet F.lower ∪ circleSet F.coarseSystem)ᶜ := fun h => by
        rw [hB] at h
        rcases h with h | h | h
        exacts [hx (Or.inl h), hx (Or.inr h), hxΛ h]
      have hopen : IsOpen (circleSet F.lower ∪ circleSet F.coarseSystem)ᶜ := by
        rw [hB]
        exact (hac.union (hmc.union hlc)).isOpen_compl
      filter_upwards [(hs.continuousOn.continuousAt (hopen.mem_nhds hx')).preimage_mem_nhds
        ((isOpen_discrete {φ x}).mem_nhds rfl), hlc.isOpen_compl.mem_nhds hxΛ] with z hz hzΛ
      rw [hoff z hzΛ, hoff x hxΛ]
      exact hz
    obtain ⟨u, rfl⟩ := hxΛ
    obtain ⟨m, hm⟩ := hside u hx
    rw [hval u m hm]
    have hmap := (F.torus_isLocalDiffeomorphAt _ (F.longitude_mem_cross u)).map_nhds_eq'
    rw [← hmap, eventually_map]
    have hsmall : ∀ᶠ y in 𝓝 ((u, 0) : ℝ × ℝ), |y.2| < F.radius :=
      (continuous_snd.abs.tendsto _).eventually (eventually_lt_nhds (by simpa using hr))
    filter_upwards [hm.eventually_nhds, hsmall] with y hy hyr
    rcases eq_or_ne y.2 0 with h0 | h0
    · have hy0 : y = (y.1, 0) := Prod.ext rfl h0
      rw [hy0]
      exact hval _ _ (by rw [hy0] at hy; exact hy)
    · have hnΛ : F.torus y ∉ Λ := by
        rintro ⟨v, hv⟩
        obtain ⟨-, n, hn⟩ := F.torus_injective _ (F.longitude_mem_cross v) _
          (mem_cross.2 (Or.inr ⟨0, by simpa using hyr⟩)) hv
        dsimp only at hn
        obtain ⟨h₁, h₂⟩ := abs_lt.1 hyr
        have a : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
        have b : (n : ℝ) < 1 := by linarith
        have a' : -1 < n := by exact_mod_cast a
        have b' : n < 1 := by exact_mod_cast b
        obtain rfl : n = 0 := by omega
        exact h0 (by simpa using hn)
      rw [hoff _ hnΛ]
      rcases h0.lt_or_gt with h | h
      exacts [hy.self_of_nhds.2 h, hy.self_of_nhds.1 h]
  have hcont' : ContinuousOn φ' (circleSet F.lower ∪ circleSet F.meridianSystem)ᶜ := fun x hx =>
    ((continuousAt_const (y := φ' x)).congr (f := fun _ => φ' x) (g := φ')
      ((hcont x hx).mono fun z hz => hz.symm)).continuousWithinAt
  refine ⟨φ', fun x => ?_, fun x hx => hoff x fun h => hx (hB ▸ Or.inr h)⟩
  by_cases hA : x ∈ circleSet F.lower
  swap
  · exact ⟨(circleSet F.lower)ᶜ, hac.isOpen_compl, hA, fun _ => 0, φ', continuousOn_const,
      hcont'.mono fun z hz h => h.elim hz.1 hz.2, fun z _ => (zero_add _).symm⟩
  by_cases hM : x ∈ circleSet F.meridianSystem
  swap
  · exact ⟨(circleSet F.meridianSystem)ᶜ, hmc.isOpen_compl, hM, φ', fun _ => 0,
      hcont'.mono fun z hz h => h.elim hz.2 hz.1, continuousOn_const, fun z _ => (add_zero _).symm⟩
  have hxΛ : x ∉ Λ := by
    rintro ⟨u, rfl⟩
    rw [F.circleSet_meridianSystem] at hM
    rcases hM with hM | ⟨v, hv⟩
    · obtain ⟨i, s, e⟩ := mem_iUnion.1 hM
      exact F.band_ne_torus i (s, 0) (by simp) _ (F.longitude_mem_cross u) e
    · obtain ⟨⟨k, hk⟩, -⟩ := F.torus_injective _ (F.meridian_mem_cross v) _
        (F.longitude_mem_cross u) hv
      dsimp only at hk
      refine F.lower_avoids (0, 0) (by simp [hr.le]) (by simp [hr.le]) ?_
      rwa [show F.torus (0, 0) = F.torus (u, 0) from F.torus_eq_of_sub ⟨k, hk⟩ ⟨0, by simp⟩]
  obtain ⟨U, hU, hxU, f, g, hf, hg, hfg⟩ := hs x
  refine ⟨U \ Λ, hU.sdiff hlc, ⟨hxU, hxΛ⟩, f, g, hf.mono fun z hz => ⟨hz.1.1, hz.2⟩,
    hg.mono fun z hz => ⟨hz.1.1, ?_⟩, fun z hz => ?_⟩
  · rw [hB]
    rintro (h | h)
    exacts [hz.2 h, hz.1.2 h]
  · rw [hoff z hz.1.2]
    refine hfg z ⟨hz.1.1, ?_⟩
    rw [hB]
    rintro (h | h | h)
    exacts [hz.2 (Or.inl h), hz.2 (Or.inr h), hz.1.2 h]

variable [RiemannSurface S] [CompactSpace S] {a : ℕ} {w : ℝ}

/-- **The coarse picture is admissible at an inner basepoint** of a pushed frame, when the pushed
lower circles and the meridian system have no periodic domain but zero there. -/
theorem coarse_eq_zero_pushFrame (h : IsPush F a w) (ha : 0 < a) {i : ℕ} (hi₀ : 0 < i)
    (hia : i < a)
    (hzero : ∀ ψ, IsPeriodicDomain univ (circleSet (h.frame ha hia.le).lower)
        (circleSet (h.frame ha hia.le).meridianSystem) {(h.frame ha hia.le).base} ψ →
      ∀ v ∈ univ \ (circleSet (h.frame ha hia.le).lower ∪
        circleSet (h.frame ha hia.le).meridianSystem), ψ v = 0) :
    ∀ φ, IsPeriodicDomain univ (circleSet (h.frame ha hia.le).lower)
        (circleSet (h.frame ha hia.le).coarseSystem) {(h.frame ha hia.le).base} φ →
      (∀ v ∈ univ \ (circleSet (h.frame ha hia.le).lower ∪
        circleSet (h.frame ha hia.le).coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet (h.frame ha hia.le).lower ∪
        circleSet (h.frame ha hia.le).coarseSystem), φ v = 0 := by
  intro φ hφ hpos
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set G := h.frame ha hia.le
  obtain ⟨N, hsides, hstep⟩ := exists_step_pushPoint h ha hia.le hφ
  -- the two outer basepoints
  have hends : ∀ j ≤ a, pushPoint F w a j ∈
      univ \ (circleSet G.lower ∪ circleSet G.coarseSystem) := fun j hj => by
    obtain ⟨hl, -⟩ := pushLevel_spec hj ha
    rw [← pushPath_level F w hj ha]
    refine ⟨mem_univ _, ?_⟩
    rintro (hm | hm)
    · exact h.pushPath_notMem hl (Or.inl hm)
    obtain ⟨hI, habs, hcr⟩ := h.coordinate_mem hl
    have hr' := F.radius_lt
    refine F.torus_notMem_coarse (hcr _) (fun n hn => ?_) (fun n hn => ?_)
      (show pushPath F w a (pushLevel a j) ∈ circleSet F.coarseSystem from hm)
    · exact ne_intCast_of_abs_sub_lt (u₀ := w * (2 + pushLevel a j))
        (δ := min (w * (2 + pushLevel a j)) (1 - w * (2 + pushLevel a j))) (min_le_left _ _)
        (min_le_right _ _) (by simpa using ⟨by linarith [hI.1, h.pos],
          by linarith [le_abs_self (w * (2 + pushLevel a j))]⟩) n hn
    · dsimp only at hn
      rw [(pushLevel_spec hj ha).2] at hn
      have h₁ : ((n - j : ℤ) : ℝ) = F.radius / 2 := by push_cast; linarith
      have a' : (0 : ℝ) < ((n - j : ℤ) : ℝ) := by linarith [F.radius_pos]
      have b' : ((n - j : ℤ) : ℝ) < 1 := by linarith
      have : 0 < n - j := by exact_mod_cast a'
      have : n - j < 1 := by exact_mod_cast b'
      omega
  have hN : N = 0 := by
    have hi := hstep i hia.le
    have hb : φ (pushPoint F w a i) = 0 := hφ.2.1 _ rfl
    have h0 := hpos _ (hends 0 (Nat.zero_le a))
    have hA := hpos _ (hends a le_rfl)
    rw [hstep a le_rfl] at hA
    rw [hb] at hi
    have hia' : (i : ℤ) < a := by exact_mod_cast hia
    have hi' : (0 : ℤ) < i := by exact_mod_cast hi₀
    rcases lt_trichotomy N 0 with hlt | h' | hgt
    · have := mul_pos (sub_pos.2 hia') (neg_pos.2 hlt)
      linarith
    · exact h'
    · have := mul_pos hi' hgt
      linarith
  -- a domain of the meridian system
  have hac : IsClosed (circleSet G.lower) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (G.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed
  have hmc : IsClosed (circleSet G.meridianSystem) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (G.isSmoothEmbedding_meridianSystem k).isEmbedding.continuous).isClosed
  have hlc : IsClosed (range fun u : ℝ => G.torus (u, 0)) := by
    rw [← G.range_longitude]
    exact (isCompact_range G.isSmoothEmbedding_longitude.isEmbedding.continuous).isClosed
  have hbc : IsClosed (circleSet G.coarseSystem) := by
    rw [TriangleFrame.coarseSystem, circleSet_snoc, G.range_longitude]
    exact hmc.union hlc
  obtain ⟨Q, K, circ, lo, hi', ch, q, -, hfar⟩ :=
    G.exists_coarseFarData finite_empty (empty_subset _)
  subst hN
  obtain ⟨φ', hsplit, heq⟩ := exists_meridianDomain hac hmc hlc
    (isSplit_of_isPeriodicDomain hac hbc (fun x hx => ⟨_, hfar.chart x hx⟩) hφ)
    fun u hu hA => by simpa using hsides u hu hA
  have hφ' := hzero φ' (isPeriodicDomain_of_isSplit hsplit fun y hy => by
    rw [mem_singleton_iff.1 hy, heq _ G.base_notMem_coarse]
    exact hφ.2.1 _ rfl)
  intro v hv
  have hvB : v ∉ circleSet G.coarseSystem := fun e => hv.2 (Or.inr e)
  rw [← heq v hvB]
  refine hφ' v ⟨mem_univ _, fun e => e.elim (fun e => hv.2 (Or.inl e)) fun e => hvB ?_⟩
  rw [G.circleSet_coarseSystem]
  exact Or.inl e

end FloerTheory.NegativeDefinite

end
