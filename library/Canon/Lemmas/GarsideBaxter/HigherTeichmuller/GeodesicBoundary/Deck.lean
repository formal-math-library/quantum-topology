/-
The deck transformations of a compact hyperbolic surface with geodesic boundary.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Hyperbolic
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.GeodesicBoundary.Structure

/-!
# Deck transformations of surfaces with geodesic boundary

The holonomy of a compact hyperbolic surface with geodesic boundary embeds its fundamental group as
a discrete group of motions without fixed points.  Every sequence of points of the universal covering
has translates that accumulate.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsGeodesicUniformization.isFreeRep`
* `GarsideBaxter.HigherTeichmuller.IsGeodesicUniformization.exists_cluster`
-/

open Filter Function Set Topology Matrix TopManifold FundamentalGroup FurtherNotions Teichmuller
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace GarsideBaxter.HigherTeichmuller

open Anosov

variable {Γ : Type*} [Group Γ] {ρ : Γ →* PSL(2, ℝ)} {Δ : Subgroup SL(2, ℝ)} {γ δ : Γ}

namespace IsFreeRep

/-- The group has no elements of finite order. -/
theorem eq_one_of_isOfFinOrder (h : IsFreeRep ρ Δ) (hγ : IsOfFinOrder γ) : γ = 1 := by
  by_contra hne
  obtain ⟨M, -, hM⟩ := h.exists_mem γ
  obtain ⟨v, hv⟩ := h.exists_isEnd hne
  obtain ⟨u, hu, -, hMu⟩ := exists_orbit (h.smul_ne hne hM) .I
  obtain ⟨n, hn, hγn⟩ := isOfFinOrder_iff_pow_eq_one.1 hγ
  have hpow : ∀ k : ℕ, u k = M ^ k • u 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hMu, ih, pow_succ', mul_smul]
  have hfix : ∀ k : ℕ, u (n * k : ℕ) = u 0 := fun k => by
    have h1 : ((M ^ (n * k) : SL(2, ℝ)) : PSL(2, ℝ)) = ((1 : SL(2, ℝ)) : PSL(2, ℝ)) := by
      refine (congrArg (· ^ (n * k)) hM).trans ?_
      rw [← map_pow, pow_mul, hγn, one_pow, map_one]
      rfl
    rw [hpow]
    rcases sl2_mk_eq_mk_iff.1 h1 with h | h
    · rw [h, one_smul]
    · rw [h, neg_smul_eq, one_smul]
  have hlim := (hv.tendsto hM (h.smul_ne hne hM) hu hMu).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hn))
  have h1 := tendsto_nhds_unique (hlim.congr fun k => congrArg horoCayley (hfix k))
    tendsto_const_nhds
  exact (norm_horoCayley_lt_one (u 0)).ne (h1 ▸ norm_horoCentre (pair_ne_zero hv.1))

end IsFreeRep

/-- A discrete group has finitely many elements in a compact set. -/
theorem finite_inter_of_isCompact [DiscreteTopology Δ] {K : Set SL(2, ℝ)} (hK : IsCompact K) :
    ((Δ : Set SL(2, ℝ)) ∩ K).Finite :=
  (hK.inter_left Subgroup.isClosed_of_discrete).finite
    ((isDiscrete_iff_discreteTopology.2 ‹_›).mono inter_subset_left)

variable {ι S : Type*} [TopologicalSpace S] {P : ι → SL(2, ℝ)} {p : withoutHalfDiscs P → S}

namespace IsGeodesicUniformization

/-- The deck transformations have no fixed points if no element has finite order. -/
theorem isFreeRep (hp : IsGeodesicUniformization P Δ p) (hi : Injective ρ)
    (hr : ρ.range = Δ.map (QuotientGroup.mk' _)) (h : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) :
    IsFreeRep ρ Δ where
  injective := hi
  range_eq := hr
  discreteTopology := hp.discreteTopology
  eq_one_or_eq_neg_one {M z} hM hz := by
    have := hp.discreteTopology
    rcases sl2_trace_sq_lt_of_fix M z hz with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    obtain ⟨γ, hγ⟩ : (M : PSL(2, ℝ)) ∈ ρ.range := hr ▸ ⟨M, hM, rfl⟩
    obtain ⟨K, hK⟩ := exists_bound_pow_of_trace_sq_lt M (by rwa [Matrix.trace_fin_two])
    have hfin : IsOfFinOrder M := finite_powers.1
      ((finite_inter_of_isCompact (Δ := Δ) (isCompact_setOf_abs_le K)).subset (by
        rintro _ ⟨n, rfl⟩
        exact ⟨pow_mem hM n, hK n⟩))
    have h2 := h γ (hi.isOfFinOrder_iff.1 (hγ ▸ (QuotientGroup.mk' _).isOfFinOrder hfin))
    exact sl2_mk_eq_mk_iff.1 (hγ.symm.trans (by rw [h2, map_one]; rfl))

/-- **Compactness.**  Translates of every sequence of the region accumulate. -/
theorem exists_cluster [CompactSpace S] (hp : IsGeodesicUniformization P Δ p) {z : ℕ → ℍ}
    (hz : ∀ n, z n ∈ withoutHalfDiscs P) : ∃ w : withoutHalfDiscs P, ∀ ε > 0,
      ∃ᶠ n in atTop, ∃ M ∈ Δ, dist (M • z n) (w : ℍ) < ε := by
  obtain ⟨s, hs⟩ := exists_clusterPt_of_compactSpace (map (fun n => p ⟨z n, hz n⟩) atTop)
  obtain ⟨w, rfl⟩ := hp.surjective s
  refine ⟨w, fun ε hε => ?_⟩
  have h1 := hp.isCoveringMap.isLocalHomeomorph.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds w hε)
  refine (mapClusterPt_iff_frequently.1 hs _ h1).mono ?_
  rintro n ⟨u, hu, hun⟩
  obtain ⟨M, hM, hMu⟩ := (hp.apply_eq_iff _ _).1 hun.symm
  exact ⟨M, hM, hMu ▸ hu⟩

end IsGeodesicUniformization

end GarsideBaxter.HigherTeichmuller
