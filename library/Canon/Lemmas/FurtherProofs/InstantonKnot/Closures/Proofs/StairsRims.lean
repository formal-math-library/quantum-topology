/-
The boundary circles of a spiral staircase.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RimHomeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.StairsType

/-!
# The rims of a staircase

The lowest floor of a spiral staircase is a surface with boundary circles, and these are the
boundary of the staircase.  So a staircase is homeomorphic to every surface of its type, circle to
circle.

## Main results

* `InstantonKnot.HasRims.stairs`: the rims of the staircase.
* `InstantonKnot.HasRims.exists_stairsHomeomorph`: the homeomorphism.
-/

open Set Topology Function Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {g h n k : ℕ} {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace T] {o : Manifold.Orientation (𝓡 2) S} {j : T → S}
  {e : Fin n → C(Circle, T)} {κ : Fin n → Circle × ℝ → S} {b : Circle × ℝ → S}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The projection of a staircase is locally injective. -/
theorem exists_injOn_stairs [CompactSpace S] [T2Space S] (hb : IsOpenEmbedding b) (hk : 0 < k)
    {p : S × Circle} (hp : p.2 ^ k = wind b p.1) :
    ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, q.2 ^ k = wind b q.1 → q'.2 ^ k = wind b q'.1 → q.1 = q'.1 →
      q = q' := by
  obtain ⟨G, _, _, -, hcov⟩ := exists_isQuotientCoveringMap_stairs_univ hb hk
  obtain ⟨U, hU, h1⟩ := hcov.disjoint ⟨p, mem_stairs_univ.2 hp⟩
  obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype .. |>.1 hU
  refine ⟨V, hV, fun q hq q' hq' h2 h3 h4 => ?_⟩
  obtain ⟨a, ha⟩ := (hcov.apply_eq_iff_mem_orbit (e₁ := ⟨q, mem_stairs_univ.2 h2⟩)
    (e₂ := ⟨q', mem_stairs_univ.2 h3⟩)).1 h4
  have h5 := h1 a ⟨_, ⟨_, hVU (show (⟨q', mem_stairs_univ.2 h3⟩ : stairs k b univ).1 ∈ V from hq'),
    ha⟩, hVU (show (⟨q, mem_stairs_univ.2 h2⟩ : stairs k b univ).1 ∈ V from hq)⟩
  subst h5
  exact (congrArg Subtype.val ((one_smul G _).symm.trans ha)).symm

/-- **The rims of a staircase** are those of its lowest floor. -/
theorem HasRims.stairs [CompactSpace S] [T2Space S] (h : HasRims o j e κ) (hj : IsEmbedding j)
    (hb : IsOpenEmbedding b) (hk : 0 < k) {e' : Fin n → C(Circle, stairs k b (range j))}
    (he' : ∀ i z, (e' i z).1 = (j (e i z), 1)) (hbe : ∀ i z, j (e i z) ∉ range b) :
    HasRims o (fun q : stairs k b (range j) => q.1.1) e' κ where
  continuous := by fun_prop
  exists_injOn q := by
    obtain ⟨U, hU, h1⟩ := exists_injOn_stairs hb hk q.2.1
    exact ⟨_, continuousAt_subtype_val.preimage_mem_nhds hU, fun x hx y hy hxy =>
      Subtype.ext (h1 _ hx _ hy x.2.1 y.2.1 hxy)⟩
  continuousOn := h.continuousOn
  injOn := h.injOn
  apply_zero i z := by rw [he', h.apply_zero]
  eventually_ne i z := by
    obtain ⟨U, hU, h1⟩ := exists_injOn_stairs hb hk (e' i z).2.1
    rw [he'] at hU
    have h2 : ∀ᶠ x in 𝓝 (j (e i z)), ∀ y, j y = x → ∀ p : Circle × ℝ, 0 < p.2 → κ i p ≠ x := by
      have h3 := h.eventually_ne i z
      rw [hj.nhds_eq_comap, eventually_comap] at h3
      filter_upwards [h3] with x hx y hy p hp
      exact hy ▸ hx y hy p hp
    have h3 : ∀ᶠ x in 𝓝 (j (e i z)), wind b x = 1 := by
      have h4 : IsClosed (b '' (univ ×ˢ Icc (-1) 1)) :=
        ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed
      filter_upwards [h4.isOpen_compl.mem_nhds fun h5 => hbe i z (image_subset_range _ _ h5)]
        with x hx
      by_cases h5 : x ∈ range b
      · obtain ⟨⟨w, t⟩, rfl⟩ := h5
        exact wind_apply_of_le hb.injective (not_lt.1 fun h5 =>
          hx ⟨_, ⟨trivial, abs_le.1 h5.le⟩, rfl⟩)
      · exact wind_of_notMem h5
    have h4 : Tendsto (fun q : InstantonKnot.stairs k b (range j) => q.1) (𝓝 (e' i z))
        (𝓝 (j (e i z), 1)) := he' i z ▸ continuousAt_subtype_val
    have h5 : Tendsto (fun q : InstantonKnot.stairs k b (range j) => q.1.1) (𝓝 (e' i z))
        (𝓝 (j (e i z))) := (continuous_fst.tendsto _).comp h4
    have h6 : ∀ᶠ x in 𝓝 (j (e i z)), (x, (1 : Circle)) ∈ U :=
      (Continuous.prodMk_left (1 : Circle)).continuousAt.preimage_mem_nhds hU
    filter_upwards [h4.eventually hU, h5.eventually h2, h5.eventually h3, h5.eventually h6]
      with q h7 h8 h9 h10 p hp
    have h11 : q.1 = (q.1.1, 1) := h1 _ h7 _ h10 q.2.1 (by rw [one_pow, h9]) rfl
    obtain ⟨y, hy⟩ := q.2.2.resolve_right fun h12 => h12 (congrArg Prod.snd h11)
    exact h8 y hy p hp
  hasLocalSign := h.hasLocalSign

/-- **A staircase is homeomorphic to every surface of its type**, circle to circle. -/
theorem HasRims.exists_stairsHomeomorph {g' : ℕ} {S' T' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [TopologicalSpace T']
    {o' : Manifold.Orientation (𝓡 2) S'} {j' : T' → S'} {e' : Fin n → C(Circle, T')}
    {κ' : Fin n → Circle × ℝ → S'} (hS : Surface.IsOfType S g 0 0) (hT : Surface.IsOfType T h n 0)
    (he : ∀ i, IsEmbedding (e i)) (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hbd : TopManifold.boundary 2 T = ⋃ i, range (e i)) (hj : IsEmbedding j)
    (hr : HasRims o j e κ) (hb : IsOpenEmbedding b)
    (hbj : range b ⊆ j '' (TopManifold.boundary 2 T)ᶜ)
    (hc : IsConnected (range fun z => b (z, 0))ᶜ) (hk : 0 < k)
    (hT' : Surface.IsOfType T' g' n 0) (hg : (g' : ℤ) = h + (k - 1) * (g - 1))
    (he' : ∀ i, IsEmbedding (e' i))
    (hd' : Pairwise fun i j => Disjoint (range (e' i)) (range (e' j)))
    (hbd' : TopManifold.boundary 2 T' = ⋃ i, range (e' i)) (hr' : HasRims o' j' e' κ') :
    ∃ τ : InstantonKnot.stairs k b (range j) ≃ₜ T',
      ∀ i z q, q.1 = (j (e i z), 1) → τ q = e' i z := by
  have : CompactSpace S := hS.compactSpace
  have : T2Space S := hS.t2Space
  obtain ⟨g'', hP, hg'', hPb⟩ := exists_isOfType_stairs hS hT he hd hbd hj hb hbj hc hk
  obtain rfl : g'' = g' := by exact_mod_cast hg''.trans hg.symm
  have hbe : ∀ i z, j (e i z) ∉ range b := fun i z hz => by
    obtain ⟨y, hy, hyz⟩ := hbj hz
    exact hy (hj.injective hyz ▸ hbd ▸ mem_iUnion_of_mem i (mem_range_self z))
  let E : Fin n → C(Circle, InstantonKnot.stairs k b (range j)) := fun i =>
    ⟨fun z => ⟨(j (e i z), 1), (one_pow k).trans (wind_of_notMem (hbe i z)).symm,
      .inl (mem_range_self _)⟩, by have := hj.continuous; fun_prop⟩
  have hE : ∀ i z, (E i z).1 = (j (e i z), 1) := fun _ _ => rfl
  have h1 : ∀ i, IsEmbedding (E i) := fun i =>
    (Continuous.isClosedEmbedding (E i).continuous fun z w hzw => (he i).injective
      (hj.injective (congrArg (fun q => q.1.1) hzw))).isEmbedding
  have h2 : Pairwise fun i l => Disjoint (range (E i)) (range (E l)) := fun i l hil => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (hd hil) (mem_range_self z)
      ⟨w, hj.injective (congrArg (fun q => q.1.1) hw)⟩
  have h3 : TopManifold.boundary 2 (InstantonKnot.stairs k b (range j)) = ⋃ i, range (E i) := by
    refine Subtype.val_injective.image_injective (hPb.trans ?_)
    simp only [hbd, image_iUnion, ← range_comp]
    rfl
  obtain ⟨τ, hτ⟩ := HasRims.exists_homeomorph hP hT' h1 h2 h3 he' hd' hbd'
    (hr.stairs hj hb hk hE hbe) hr'
  refine ⟨τ, fun i z q hq => ?_⟩
  rw [← hτ]
  exact congrArg τ (Subtype.ext hq)

end FurtherProofs.InstantonKnot
