/-
One involution near points of an orbifold whose local groups have order at most two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.FixedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.DoublePoint

/-!
# One involution near a point

Near a point of the manifold over an orbifold whose local group has order at most two one involution
acts, or only the identity.

## Main results

* `FurtherProofs.Orbifold.eventually_eq_of_frequently`: an involution which is the identity near
  points close to a point is the identity near this point.
* `FurtherProofs.Orbifold.IsDoubleAt.exists_involution`: one involution.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- **An involution which is the identity near points close to a point** is the identity near this
point. -/
theorem eventually_eq_of_frequently {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H N]
    [IsManifold I ∞ N] {σ : N → N} {y : N} (hσ : ContMDiffAt I I ∞ σ y)
    (hσσ : ∀ᶠ z in 𝓝 y, σ (σ z) = z) (h : ∃ᶠ u in 𝓝 y, ∀ᶠ z in 𝓝 u, σ z = z) :
    ∀ᶠ z in 𝓝 y, σ z = z := by
  have hy : σ y = y := by
    by_contra hy
    obtain ⟨u, hu, hu'⟩ := (h.and_eventually
      ((hσ.continuousAt.ne_iff_eventually_ne continuousAt_id).1 hy)).exists
    exact hu' hu.self_of_nhds
  set φ := extChartAt I y
  set g : E → E := fun e => φ (σ (φ.symm e)) with hg
  have hg' : writtenInExtChartAt I I y σ = g := by
    rw [writtenInExtChartAt, hy]
    rfl
  have h1 : ContDiffAt ℝ ∞ g (φ y) := by
    have h := (contMDiffAt_iff.1 hσ).2
    rwa [I.range_eq_univ, contDiffWithinAt_univ, hy] at h
  have h2 : (mfderiv I I σ y : E →L[ℝ] E) = fderiv ℝ g (φ y) := by
    rw [(hσ.mdifferentiableAt (by simp)).mfderiv, hg', I.range_eq_univ, fderivWithin_univ]
  refine eventually_eq_of_mfderiv_eq hσ hσσ hy (h2.trans ?_)
  by_contra h3
  have h4 : ∀ᶠ u in 𝓝 y, fderiv ℝ g (φ u) ≠ .id ℝ E :=
    (continuousAt_extChartAt (I := I) y).eventually
      ((h1.fderiv_right (m := 0) (by simp)).continuousAt.eventually_ne h3)
  obtain ⟨u, hu, hu', hus⟩ :=
    (h.and_eventually (h4.and (extChartAt_source_mem_nhds (I := I) y))).exists
  refine hu' (HasFDerivAt.fderiv ((hasFDerivAt_id (φ u)).congr_of_eventuallyEq ?_))
  have h5 : ∀ᶠ e in 𝓝 (φ u), σ (φ.symm e) = φ.symm e :=
    (continuousAt_extChartAt_symm' hus).eventually (by rwa [φ.left_inv hus])
  filter_upwards [h5, extChartAt_target_mem_nhds' (φ.map_source hus)] with e he het
  exact (congrArg φ he).trans (φ.right_inv het)

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Near the point one involution acts**, or only the identity: the moves `e` and `m` give all
points over the same point. -/
theorem IsDoubleAt.exists_involution {y : Cover I X} (h : IsDoubleAt I y)
    {O : Set (Cover I X)} (hO : O ∈ 𝓝 y) : ∃ (W : Set (Cover I X)) (s : Finset (Move I X))
      (e m : Move I X), y ∈ W ∧ W ⊆ O ∧ IsUniformized W s ∧ (∀ k, k ∈ s ↔ k = e ∨ k = m) ∧
        (∀ u ∈ W, move e u = u) ∧ (∀ u ∈ W, move m (move m u) = u) ∧ (m = e ∨ move m y = y) := by
  obtain ⟨W₀, hW₀, h0⟩ := h
  obtain ⟨W, s, hy, hWO, hW⟩ := exists_isUniformized_subset (inter_mem hO hW₀)
  have hc {m} (hm : m ∈ s) {u} (hu : u ∈ W) : ContinuousAt (move m) u :=
    (move m).continuousAt (hW.subset_source hm hu)
  have hcard : s.card ≤ 2 := by
    obtain ⟨u, hur, hu⟩ := dense_regular.inter_nhds_nonempty (hW.isOpen.mem_nhds hy)
    exact_mod_cast (hW.encard_eq hu hur).symm.trans_le ((encard_le_encard
      (inter_subset_inter_left _ fun u hu => (hWO hu).2)).trans (h0 u (hWO hu).2))
  have htwo {a b c} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) : c = a ∨ c = b := by
    by_contra! h
    exact hcard.not_gt (Finset.two_lt_card.2 ⟨a, ha, b, hb, c, hc, hab, h.1.symm, h.2.symm⟩)
  -- the moves are involutions
  have hmm {m} (hm : m ∈ s) {u} (hu : u ∈ W) : move m (move m u) = u := by
    by_contra hne
    obtain ⟨z, -, hz, hzW⟩ := dense_regular.inter_nhds_nonempty
      (((((hc hm (hW.mapsTo hm hu)).comp (hc hm hu)).ne_iff_eventually_ne continuousAt_id).1
        hne).and (hW.isOpen.mem_nhds hu))
    have hz' := hW.mapsTo hm hzW
    obtain ⟨k, hk, hkz⟩ := hW.surjOn hzW ⟨hzW, rfl⟩
    obtain ⟨l, hl, hlz⟩ := hW.surjOn hzW (a := move m (move m z)) ⟨hW.mapsTo hm hz',
      (proj_move m (hW.subset_source hm hz')).trans (proj_move m (hW.subset_source hm hzW))⟩
    change move k z = z at hkz
    change move l z = move m (move m z) at hlz
    refine hz (?_ : move m (move m z) = z)
    obtain rfl | hkm := eq_or_ne k m
    · rw [hkz, hkz]
    obtain rfl | rfl := htwo hk hm hl hkm
    · exact hlz.symm.trans hkz
    · exact hlz.symm.trans ((move l).injOn (hW.subset_source hm hzW)
        (hW.subset_source hm hz') hlz).symm
  -- one of them is the identity near the point
  obtain ⟨e, he, hey⟩ : ∃ e ∈ s, ∀ᶠ u in 𝓝 y, move e u = u := by
    by_contra h1
    have h2 : ∀ᶠ u in 𝓝 y, ∀ e ∈ s, ¬∀ᶠ z in 𝓝 u, move e z = z :=
      (eventually_all_finset s).2 fun e he => not_frequently.1 fun h3 => h1 ⟨e, he,
        eventually_eq_of_frequently ((contMDiffOn_move e).contMDiffAt
          ((move e).open_source.mem_nhds (hW.subset_source he hy)))
            (mem_of_superset (hW.isOpen.mem_nhds hy) fun u hu => hmm he hu) h3⟩
    obtain ⟨u, hur, hu, huW⟩ :=
      dense_regular.inter_nhds_nonempty (h2.and (hW.isOpen.mem_nhds hy))
    obtain ⟨e, he, heu⟩ := hW.surjOn huW ⟨huW, rfl⟩
    have h3 : ∀ᶠ z in 𝓝 u, ∀ m ∈ s, m ≠ e → move m z ≠ z :=
      (eventually_all_finset s).2 fun m hm => eventually_imp_distrib_left.2 fun hme =>
        ((hc hm huW).ne_iff_eventually_ne continuousAt_id).1 fun h =>
          hme (hW.injOn huW hur hm he (h.trans heu.symm))
    refine hu e he ?_
    filter_upwards [h3, hW.isOpen.mem_nhds huW] with z hz hzW
    obtain ⟨m, hm, hmz⟩ := hW.surjOn hzW ⟨hzW, rfl⟩
    obtain rfl : m = e := by_contra fun h => hz m hm h hmz
    exact hmz
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 (hey.and (hW.isOpen.mem_nhds hy))
  by_cases h1 : ∃ m ∈ s, m ≠ e ∧ move m y = y
  · obtain ⟨m, hm, hme, hmy⟩ := h1
    have hs (k) : k ∈ s ↔ k = e ∨ k = m :=
      ⟨fun hk => htwo he hm hk hme.symm, by rintro (rfl | rfl) <;> assumption⟩
    refine ⟨V ∩ move m ⁻¹' V, s, e, m, ⟨hyV, by rwa [mem_preimage, hmy]⟩,
      fun u hu => (hWO (hV u hu.1).2).1, ⟨?_, fun hk u hu => hW.subset_source hk (hV u hu.1).2,
        fun {k} hk u hu => ?_, fun {u} hu => ?_, fun hu => hW.injOn (hV _ hu.1).2⟩, hs,
          fun u hu => (hV u hu.1).1, fun u hu => hmm hm (hV u hu.1).2, .inr hmy⟩
    · exact ContinuousOn.isOpen_inter_preimage
        (fun u hu => (hc hm (hV u hu).2).continuousWithinAt) hVo hVo
    · obtain rfl | rfl := (hs k).1 hk
      · rwa [(hV u hu.1).1]
      · exact ⟨hu.2, by rw [mem_preimage, hmm hm (hV u hu.1).2]; exact hu.1⟩
    · exact (hW.surjOn (hV u hu.1).2).mono subset_rfl
        (inter_subset_inter_left _ fun z hz => (hV z hz.1).2)
  · push Not at h1
    have h2 : ∀ᶠ q : Cover I X × Cover I X in 𝓝 y ×ˢ 𝓝 y, ∀ m ∈ s, m ≠ e → move m q.1 ≠ q.2 :=
      (eventually_all_finset s).2 fun m hm => eventually_imp_distrib_left.2 fun hme =>
        (((hc hm hy).tendsto.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (h1 m hm hme))
    obtain ⟨t, ht, ht'⟩ := eventually_prod_self_iff'.1 h2
    refine ⟨V ∩ interior t, {e}, e, e, ⟨hyV, mem_interior_iff_mem_nhds.2 ht⟩,
      fun u hu => (hWO (hV u hu.1).2).1, ⟨hVo.inter isOpen_interior, ?_, ?_, ?_, ?_⟩, by simp,
        fun u hu => (hV u hu.1).1, fun u hu => hmm he (hV u hu.1).2, .inl rfl⟩
    · rintro k hk u hu
      exact hW.subset_source (Finset.mem_singleton.1 hk ▸ he) (hV u hu.1).2
    · rintro k hk u hu
      rwa [Finset.mem_singleton.1 hk, (hV u hu.1).1]
    · rintro u hu z hz
      obtain ⟨m, hm, hmz⟩ := hW.surjOn (hV u hu.1).2 ⟨(hV z hz.1.1).2, hz.2⟩
      obtain rfl : m = e := by_contra fun h =>
        ht' u (interior_subset hu.2) z (interior_subset hz.1.2) m hm h hmz
      exact ⟨m, by simp, hmz⟩
    · simp

end FurtherProofs.Orbifold
