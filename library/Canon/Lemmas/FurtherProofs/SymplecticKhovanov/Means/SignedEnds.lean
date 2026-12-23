/-
Ends of an oriented one-manifold with lengths and signs.
-/
import Canon.Lemmas.FloerApplications.Signs.CurveDirection

/-!
# Signed ends

An end of a one-manifold is given by a system of neighbourhoods and a length that grows along it.
Finitely many disjoint ends that account for all sequences without limit are a system of half
lines.  If near each end its sign times some positive coordinate grows with the length, the half
lines run in the directions of the signs, and the signs add up to zero.

## Main definitions

* `SeidelSmith.IsSignedEnd`: an end with a length and a sign.

## Main results

* `SeidelSmith.exists_isEndSystem_of_isSignedEnd`: the half lines.
-/

open Set Filter Topology
open FloerAnalysis.GLUB (IsOrientingFamily IsDirectedAt IsEndSystem)

noncomputable section

namespace SeidelSmith

variable {M : Type*} [TopologicalSpace M] {C : Set (Set M × (M → ℝ))}

/-- The sets `N ε` are the neighbourhoods of an end of a one-manifold oriented by the coordinates
`C`: the function `L` is a length of the end, and the sign `σ` times some positive coordinate grows
with it. -/
structure IsSignedEnd (C : Set (Set M × (M → ℝ))) (N : ℝ → Set M) (L : M → ℝ) (σ : ℤ) :
    Prop where
  isOpen : ∀ ε, IsOpen (N ε)
  mono : ∀ {ε ε'}, 0 < ε → ε ≤ ε' → N ε ⊆ N ε'
  continuousOn : ∃ ε > 0, ContinuousOn L (N ε)
  injOn : ∃ ε > 0, InjOn L (N ε)
  large : ∀ T, ∃ ε > 0, ∀ u ∈ N ε, T < L u
  exists_mem : ∀ ε > 0, ∃ T, ∀ l > T, ∃ u ∈ N ε, L u = l
  no_limit : ∀ p, ∃ ε > 0, ∀ᶠ u in 𝓝 p, u ∉ N ε
  sign : σ = 1 ∨ σ = -1
  direction : ∃ ε > 0, ∀ u ∈ N ε, ∃ c ∈ C, u ∈ c.1 ∧
    ∀ᶠ v in 𝓝 u, L u < L v → (σ : ℝ) * c.2 u < σ * c.2 v

variable {ι : Type*} [Finite ι] {N : ι → ℝ → Set M} {L : ι → M → ℝ} {σ : ι → ℤ}

/-- **The half lines of signed ends.** -/
theorem exists_isEndSystem_of_isSignedEnd [SecondCountableTopology M]
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) (hC : IsOrientingFamily C)
    (h : ∀ i, IsSignedEnd C (N i) (L i) (σ i))
    (hd : ∀ i j, i ≠ j → ∃ ε > 0, Disjoint (N i ε) (N j ε))
    (hseq : ∀ x : ℕ → M, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop, x (k n) ∈ N i ε) :
    ∃ (e : ι → ℝ → M) (T₀ : ℝ), IsEndSystem e ∧
      (∀ i, ∀ t > 0, IsDirectedAt C (e i) (σ i) t ∧ L i (e i t) = T₀ + t) ∧
      ∀ i, ∀ ε > 0, ∀ᶠ t in atTop, e i t ∈ N i ε := by
  choose εc hεc hcont using fun i => (h i).continuousOn
  choose εi hεi hinj using fun i => (h i).injOn
  choose εo hεo hdir using fun i => (h i).direction
  choose εd hεd hdisj using hd
  obtain ⟨ε, hε, hle, hled⟩ : ∃ ε > 0, (∀ i, ε ≤ εc i ∧ ε ≤ εi i ∧ ε ≤ εo i) ∧
      ∀ i j hij, ε ≤ εd i j hij := by
    have hs : ∀ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ c := fun c hc =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hc)
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ (∀ i, ε ≤ εc i ∧ ε ≤ εi i ∧ ε ≤ εo i) ∧
        ∀ i j hij, ε ≤ εd i j hij :=
      eventually_mem_nhdsWithin.and ((eventually_all.2 fun i =>
        (hs _ (hεc i)).and ((hs _ (hεi i)).and (hs _ (hεo i)))).and
          (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij =>
            hs _ (hεd i j hij)))
    exact he.exists.imp fun ε hε => ⟨hε.1, hε.2⟩
  have hsub : ∀ i {ε'}, ε ≤ ε' → N i ε ⊆ N i ε' := fun i _ hle => (h i).mono hε hle
  have hinj' : ∀ i, InjOn (L i) (N i ε) := fun i => (hinj i).mono (hsub i (hle i).2.1)
  choose T hT using fun i => (h i).exists_mem ε hε
  obtain ⟨T₀, hT₀⟩ := Finite.bddAbove_range T
  replace hT₀ : ∀ i, T i ≤ T₀ := fun i => hT₀ (mem_range_self i)
  have hc : ∀ i, ContinuousOn (L i) (N i ε) := fun i => (hcont i).mono (hsub i (hle i).1)
  have hnear : ∀ i, ∀ ε' > 0, ∃ T', ∀ u ∈ N i ε, T' < L i u → u ∈ N i ε' := fun i ε' hε' => by
    obtain ⟨T', hT'⟩ := (h i).exists_mem (min ε' ε) (lt_min hε' hε)
    refine ⟨T', fun u hu hl => ?_⟩
    obtain ⟨v, hv, hvu⟩ := hT' _ hl
    rw [← hinj' i ((h i).mono (lt_min hε' hε) (min_le_right _ _) hv) hu hvu]
    exact (h i).mono (lt_min hε' hε) (min_le_left _ _) hv
  obtain ⟨e, he, heL, -⟩ := FloerAnalysis.GLUB.exists_isEndSystem_of_lengths hM
    (U := fun i => N i ε ∩ L i ⁻¹' Ioi T₀) (L := L) (T₀ := T₀)
    (fun i => (hc i).isOpen_inter_preimage ((h i).isOpen ε) isOpen_Ioi)
    (fun i j hij => (hdisj i j hij).mono (inter_subset_left.trans (hsub i (hled i j hij)))
      (inter_subset_left.trans (hsub j (hled i j hij))))
    (fun i => (hc i).mono inter_subset_left) (fun i => (hinj' i).mono inter_subset_left)
    (fun i => Subset.antisymm (image_subset_iff.2 fun u hu => hu.2) fun l hl => by
      obtain ⟨u, hu, rfl⟩ := hT i l ((hT₀ i).trans_lt hl)
      exact mem_image_of_mem _ ⟨hu, hl⟩)
    (fun i x p hx hL hp => by
      obtain ⟨δ, hδ, hev⟩ := (h i).no_limit p
      obtain ⟨T', hT'⟩ := hnear i δ hδ
      obtain ⟨n, hn₁, hn₂⟩ := ((hp.eventually hev).and (hL.eventually_gt_atTop T')).exists
      exact hn₁ (hT' _ (hx n).1 hn₂))
    fun x => (hseq x).imp_right fun ⟨i, k, hk, hki⟩ => by
      obtain ⟨δ, hδ, hlarge⟩ := (h i).large T₀
      obtain ⟨m, hm⟩ := eventually_atTop.1 ((hki ε hε).and (hki δ hδ))
      refine ⟨i, fun n => k (n + m), hk.comp fun a b hab => Nat.add_lt_add_right hab m,
        fun n => ⟨(hm (n + m) (Nat.le_add_left m n)).1,
          hlarge _ (hm (n + m) (Nat.le_add_left m n)).2⟩, tendsto_atTop.2 fun T' => ?_⟩
      obtain ⟨η, hη, hlarge'⟩ := (h i).large T'
      filter_upwards [(tendsto_add_atTop_nat m).eventually (hki η hη)] with n hn
      exact (hlarge' _ hn).le
  refine ⟨e, T₀, he, fun i t ht => ⟨?_, (heL i t ht).2⟩, fun i ε' hε' => ?_⟩
  · obtain ⟨c, hcC, htc, hlt⟩ := hdir i _ (hsub i (hle i).2.2 (heL i t ht).1.1)
    have hγ := (he.continuousOn i).continuousAt (Ioi_mem_nhds ht)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((hγ.eventually hlt).and (hγ.eventually ((hC.isOpen c hcC).eventually_mem htc)))
    have hin : ∀ s ∈ Icc t (t + δ / 2), dist s t < δ := fun s hs => by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    refine FarFloer.Signs.forall_isDirectedAt_of_increase hC (he.continuousOn i)
      (fun s hs t ht hst => (he.inj i i s t hs ht hst).2) (h i).sign hcC ht
      (show t < t + δ / 2 by linarith) (fun s hs => (hball (hin s hs)).2) ?_ ht
    refine (hball (hin _ (right_mem_Icc.2 (by linarith)))).1 ?_
    rw [(heL i t ht).2, (heL i _ (by linarith)).2]
    linarith
  · obtain ⟨T', hT'⟩ := hnear i ε' hε'
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (T' - T₀)] with t ht ht'
    exact hT' _ (heL i t ht).1.1 (by rw [(heL i t ht).2]; linarith)

end SeidelSmith
