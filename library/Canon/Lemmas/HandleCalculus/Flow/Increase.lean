/-
Orbits leave a compact set on which a function increases along them.
-/
import Canon.Lemmas.HandleCalculus.Flow.Domain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# A function that increases along a flow

If a continuous function on a compact set increases at a positive rate along a flow, no half
orbit stays in the set.  So two nested domains crossed outwards by a flow, with such a function
between them, are carried onto one another along the orbits.

## Main results

* `HandleCalculus.exists_nonneg_notMem_of_increase`: every orbit leaves forwards.
* `HandleCalculus.IsOutwardDomain.exists_partialDiffeomorph_of_increase`.
-/

open Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- No forward orbit stays in a compact set on which a continuous function has positive
derivative along the flow. -/
theorem exists_nonneg_notMem_of_increase {φ : ℝ → M → M} {K : Set M} {F : M → ℝ}
    (hc : Continuous fun p : ℝ × M => φ p.1 p.2)
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (hK : IsCompact K) (hF : ContinuousOn F K)
    (hrate : ∀ x ∈ K, ∃ d > 0,
      HasDerivWithinAt (fun t => F (φ t x)) d {t | φ t x ∈ K} 0)
    (x : M) : ∃ t ≥ 0, φ t x ∉ K := by
  by_contra! hall
  have hpath : ∀ z, Continuous fun t : ℝ => φ t z := fun z =>
    hc.comp (continuous_id.prodMk continuous_const)
  -- along an orbit staying in the set the function increases strictly
  have hmono : ∀ z, (∀ t ≥ (0 : ℝ), φ t z ∈ K) →
      StrictMonoOn (fun t => F (φ t z)) (Ici 0) := fun z hz => by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (hF.comp (hpath z).continuousOn fun t ht => hz t ht) fun t ht => ?_
    rw [interior_Ici, mem_Ioi] at ht
    obtain ⟨d, hd, hder⟩ := hrate (φ t z) (hz t ht.le)
    have hnhds : {u | φ u (φ t z) ∈ K} ∈ 𝓝 (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (neg_neg_of_pos ht)] with u (hu : -t < u)
      rw [← hadd]
      exact hz (u + t) (by linarith)
    have h := hder.hasDerivAt hnhds
    rw [← sub_self t] at h
    have h' : HasDerivAt (fun u => F (φ u z)) d t := by
      refine (h.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp [← hadd]
    rwa [h'.deriv]
  have hmem : ∀ n : ℕ, φ n x ∈ K := fun n => hall n (Nat.cast_nonneg n)
  obtain ⟨y, hy, hcl⟩ := hK.exists_mapClusterPt
    (show Filter.map (fun n : ℕ => φ n x) atTop ≤ 𝓟 K from
      tendsto_principal.2 (Eventually.of_forall hmem))
  -- the orbit of a cluster point stays in the set
  have hclmap : ∀ s : ℝ, 0 ≤ s → MapClusterPt (φ s y) atTop fun n : ℕ => φ (s + n) x := by
    intro s _
    have h := hcl.continuousAt_comp (f := φ s)
      (hc.comp (continuous_const.prodMk continuous_id)).continuousAt
    simpa only [Function.comp_def, ← hadd] using h
  have horbit : ∀ s ≥ (0 : ℝ), φ s y ∈ K := fun s hs =>
    hK.isClosed.mem_of_mapClusterPt (hclmap s hs)
      (Eventually.of_forall fun n : ℕ => hall (s + n) (add_nonneg hs n.cast_nonneg))
  -- the values at the cluster point and one unit later are both the limit of the increasing values
  set g : ℕ → ℝ := fun n => F (φ n x) with hg
  have hgmono : Monotone g := fun a b hab =>
    (hmono x hall).monotoneOn (mem_Ici.2 a.cast_nonneg) (mem_Ici.2 b.cast_nonneg)
      (Nat.cast_le.2 hab)
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hF).bddAbove
  have hlim : Tendsto g atTop (𝓝 (⨆ n, g n)) := tendsto_atTop_ciSup hgmono
    ⟨B, by rintro - ⟨n, rfl⟩; exact hB (mem_image_of_mem F (hmem n))⟩
  have hval : ∀ (m : ℕ), F (φ m y) = ⨆ n, g n := fun m => by
    have hG : Tendsto (fun n : ℕ => F (φ ((m : ℝ) + n) x)) atTop (𝓝 (⨆ n, g n)) := by
      refine (hlim.comp (tendsto_add_atTop_nat m)).congr fun n => ?_
      simp [hg, add_comm]
    have hcw : MapClusterPt (F (φ m y)) atTop fun n : ℕ => F (φ ((m : ℝ) + n) x) := by
      refine MapClusterPt.tendsto_comp' (f := F) ?_ (hclmap m m.cast_nonneg)
      refine ((hF _ (horbit m m.cast_nonneg)).tendsto).mono_left (le_inf inf_le_left ?_)
      exact inf_le_right.trans (tendsto_principal.2 (Eventually.of_forall fun n : ℕ =>
        hall ((m : ℝ) + n) (add_nonneg m.cast_nonneg n.cast_nonneg)))
    exact eq_of_nhds_neBot (ClusterPt.mono hcw hG).neBot
  have h1 := (hval 1).trans (hval 0).symm
  have h2 : F (φ ((0 : ℕ) : ℝ) y) < F (φ ((1 : ℕ) : ℝ) y) :=
    hmono y horbit (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by norm_num)) (by norm_num)
  exact h2.ne' h1

/-- No backward orbit stays in a compact set on which a continuous function has positive
derivative along the flow. -/
theorem exists_nonpos_notMem_of_increase {φ : ℝ → M → M} {K : Set M} {F : M → ℝ}
    (hc : Continuous fun p : ℝ × M => φ p.1 p.2) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (hK : IsCompact K) (hF : ContinuousOn F K)
    (hrate : ∀ x ∈ K, ∃ d > 0,
      HasDerivWithinAt (fun t => F (φ t x)) d {t | φ t x ∈ K} 0)
    (x : M) : ∃ t ≤ 0, φ t x ∉ K := by
  obtain ⟨t, ht, hx⟩ := exists_nonneg_notMem_of_increase (φ := fun t => φ (-t))
    (F := fun z => -F z) (hc.comp (continuous_fst.neg.prodMk continuous_snd))
    (fun s t z => by rw [← hadd, neg_add]) hK hF.neg
    (fun z hz => by
      obtain ⟨d, hd, h⟩ := hrate z hz
      refine ⟨d, hd, ?_⟩
      rw [← neg_zero (G := ℝ)] at h
      have := (h.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
        (s := {t | φ (-t) z ∈ K}) fun u hu => hu).neg
      exact (this.congr_deriv (by ring)).congr_of_mem (fun u _ => by simp [Function.comp_def])
        (by simpa [h0] using hz)) x
  exact ⟨-t, by linarith, hx⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [ChartedSpace H M] [FiniteDimensional ℝ F] [I.Boundaryless]
  [IsManifold I ∞ M]

/-- A domain inside another is carried onto it along a flow that crosses both outwards, if some
function increases at a positive rate along the flow between them. -/
theorem IsOutwardDomain.exists_partialDiffeomorph_of_increase {φ : ℝ → M → M} {D E : Set M}
    (hc : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => φ p.1 p.2) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (hD : IsOutwardDomain I φ D)
    (hE : IsOutwardDomain I φ E) (hsub : D ⊆ interior E) {h : M → ℝ}
    (hK : IsCompact (E \ interior D)) (hh : ContinuousOn h (E \ interior D))
    (hrate : ∀ x ∈ E \ interior D, ∃ d > 0,
      HasDerivWithinAt (fun t => h (φ t x)) d {t | φ t x ∈ E \ interior D} 0) :
    ∃ G : PartialDiffeomorph I I M M ∞, D ⊆ G.source ∧ G '' D = E := by
  have hback : ∀ x ∈ E, ∃ t, φ t x ∈ interior D := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := exists_nonpos_notMem_of_increase hc.continuous h0 hadd hK hh hrate x
    refine ⟨t, not_not.1 fun hn => hxt ⟨?_, hn⟩⟩
    rcases ht.eq_or_lt with rfl | ht
    · rwa [h0]
    · exact interior_subset (hE.flow_mem_interior hc h0 hadd hx ht)
  have hexit : ∀ x ∈ frontier D, ∃ t, φ t x ∉ E := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := exists_nonneg_notMem_of_increase hc.continuous hadd hK hh hrate x
    refine ⟨t, fun htE => hxt ⟨htE, fun hn => hx.2 ?_⟩⟩
    rcases ht.eq_or_lt with rfl | ht
    · rwa [h0] at hn
    · simpa [h0] using hD.flow_mem_interior_of_lt hc h0 hadd (interior_subset hn) ht
  obtain ⟨G, hG, hGD, -⟩ := hD.exists_partialDiffeomorph hc h0 hadd hE hsub hback hexit
  exact ⟨G, hG, hGD⟩

end HandleCalculus
