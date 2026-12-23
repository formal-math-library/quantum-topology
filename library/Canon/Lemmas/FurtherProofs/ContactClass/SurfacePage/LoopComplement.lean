/-
Loops on a surface that cross disjoint circles once do not separate the complement of the circles.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SurfaceRibbon
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.JoinedLegs

/-!
# Loops with dual circles

Some loops at a point of a closed surface cross a closed set with connected complement at their
middles only, each on a circle of its own.  Then the set and the loops together have a connected
complement: the two sides of each half of a loop are joined along its circle.

## Main definitions

* `FurtherProofs.ContactClass.IsLoopCut g T m B`: the closed set `B` crosses the loops `g i` at
  their middles only.

## Main results

* `FurtherProofs.ContactClass.exists_chart_of_curve`: a chart in which a curve is a line.
* `FurtherProofs.ContactClass.IsLoopSystem.isPreconnected_compl`: the complement.
-/

open Set Filter Topology Function FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A chart of a surface in which a curve is a line. -/
theorem exists_chart_of_curve [IsManifold 𝓘(ℝ, ℂ) ∞ S] {γ : ℝ → S} {u : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ u (1 : ℝ) ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) S, (u, (0 : ℝ)) ∈ φ.source ∧
      ∀ᶠ s in 𝓝 u, φ (s, 0) = γ s := by
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ u (1 : ℝ) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ hγ'
  set c := chartAt ℂ (γ u)
  have hs : γ u ∈ c.source := mem_chart_source ℂ _
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c (γ u) := contMDiffAt_extChartAt
  have hβ : ContDiffAt ℝ ∞ (c ∘ γ) u := (hc.comp u (hγ u)).contDiffAt
  have hβ' : HasDerivAt (c ∘ γ) e u := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (γ u) (ContinuousLinearMap.id ℝ ℂ) := by
      have h2 := (hc.mdifferentiableAt (by simp)).hasMFDerivAt
      have h3 := mfderiv_extChartAt_self (I := 𝓘(ℝ, ℂ)) (x := γ u)
      exact h3 ▸ h2
    let L : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ u
    have h2 : HasFDerivAt (c ∘ γ) L u :=
      (h1.comp u ((hγ u).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    exact h2.hasDerivAt.congr_deriv he.symm
  let A : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm.trans
    ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 e he0)).restrictScalars ℝ)
  have hA : ∀ p, A p = (p.1 + p.2 * Complex.I) * e := fun p => by
    simp [A, Complex.equivRealProdCLM_symm_apply]
  let F : ℝ × ℝ → ℂ := fun p => (c ∘ γ) p.1 + p.2 * (Complex.I * e)
  have hF : ContDiffAt ℝ ∞ F (u, 0) := by
    refine ContDiffAt.add (ContDiffAt.comp (g := c ∘ γ) (u, (0 : ℝ)) hβ contDiffAt_fst) ?_
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).contDiffAt
  have hF' : HasFDerivAt F (A : ℝ × ℝ →L[ℝ] ℂ) (u, 0) := by
    have h1 := HasFDerivAt.comp (g := c ∘ γ) (f := (Prod.fst : ℝ × ℝ → ℝ)) (u, (0 : ℝ))
      hβ'.hasFDerivAt hasFDerivAt_fst
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp (u, (0 : ℝ)) hasFDerivAt_snd).mul_const
      (Complex.I * e)
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    simp [hA]
    ring
  have hF0 : ∀ s : ℝ, F (s, 0) = c (γ s) := fun s => by simp [F]
  refine ⟨(hF.toOpenPartialHomeomorph F hF' (by simp)).trans c.symm, ?_, ?_⟩
  · refine ⟨hF.mem_toOpenPartialHomeomorph_source hF' (by simp), ?_⟩
    show F (u, 0) ∈ c.target
    exact hF0 u ▸ c.map_source hs
  · filter_upwards [(hγ.continuous.continuousAt).eventually (c.open_source.mem_nhds hs)] with s h1
    show c.symm (F (s, 0)) = γ s
    rw [hF0, c.left_inv h1]

variable {κ : Type*} {g : κ → ℝ → S} {w : S} {χ : ℂ → S} {a : κ × Bool → ℂ} {T : κ → ℝ × ℝ → S}
  {m : κ → ℝ} {B : Set S}

/-- The closed set `B` crosses the loops `g i` at their middles only, where it is the line of slope
`m i` in the strip `T i`. -/
structure IsLoopCut (g : κ → ℝ → S) (T : κ → ℝ × ℝ → S) (m : κ → ℝ) (B : Set S) : Prop where
  isClosed : IsClosed B
  eq_half : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, g i u ∈ B → u = 1 / 2
  eventually_mem_iff : ∀ i, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)),
    T i p ∈ B ↔ p.2 = m i * (p.1 - 1 / 2)

namespace IsLoopSystem

variable (h : IsLoopSystem (E := ℂ) g w χ a T)
include h

/-- The middle of a loop in its strip. -/
theorem apply_half (i : κ) : g i (1 / 2) = T i (1 / 2, 0) := by
  obtain ⟨c, -, hc⟩ := h.exists_apply_half i
  simpa using hc.self_of_nhds

/-- A chart in which the middle line of a strip and a given line across are the axes. -/
theorem exists_chart_strip (i : κ) (m : ℝ) : ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) S,
    ((1 / 2 : ℝ), (0 : ℝ)) ∈ φ.source ∧
      ∀ p ∈ φ.source, φ p = T i (p.1, p.2 + m * (p.1 - 1 / 2)) := by
  obtain ⟨Φ, hΦ, he⟩ := h.isLocalDiffeomorphAt_strip i
  let σ : (ℝ × ℝ) ≃ₜ ℝ × ℝ :=
    { toFun := fun p => (p.1, p.2 + m * (p.1 - 1 / 2))
      invFun := fun p => (p.1, p.2 - m * (p.1 - 1 / 2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨σ.toOpenPartialHomeomorph.trans Φ.toOpenPartialHomeomorph, ⟨mem_univ _, ?_⟩,
    fun p hp => (he hp.2).symm⟩
  simpa [σ] using hΦ

/-- Near the middle of a loop the loops are the middle line of its strip. -/
theorem eventually_mem_strip_iff [Finite κ] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] [CompactSpace S]
    (i : κ) : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T i p ∈ (⋃ i, g i '' Icc 0 1) ↔ p.1 = 1 / 2 := by
  have : Nonempty κ := ⟨i⟩
  obtain ⟨V, ε, ρ, f, -, -, hρ, -, hf⟩ := h.exists_isSurfaceRibbon Complex.finrank_real_complex
    univ_mem one_pos
  filter_upwards [prod_mem_nhds (Icc_mem_nhds (show 1 / 2 - ρ < 1 / 2 from sub_lt_self _ hρ)
    (show 1 / 2 < 1 / 2 + ρ from lt_add_of_pos_right _ hρ)) (Icc_mem_nhds (neg_lt_zero.2 hρ) hρ)]
        with p hp
  obtain ⟨h1, h2⟩ := hf.apply_square i p hp
  rw [← hf.eq_zero_iff _ h1, h2, abs_eq_zero, sub_eq_zero]

/-- **The complement of loops with dual circles is connected.** -/
theorem isPreconnected_compl [RiemannSurface S] [CompactSpace S] [Finite κ]
    (hB : IsLoopCut g T m B) (hBc : IsPreconnected Bᶜ) (hBd : Dense Bᶜ)
    (hb : ∀ i, ∃ b : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b ∧
      (∀ k, g k (1 / 2) ∈ range b ↔ k = i) ∧ range b ⊆ B ∧ IsClosed (B \ range b)) :
    IsPreconnected (B ∪ ⋃ i, g i '' Icc 0 1)ᶜ := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · simpa using hBc
  set Γ := ⋃ i, g i '' Icc 0 1 with hΓdef
  have hgΓ : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, g i u ∈ Γ := fun i u hu => mem_iUnion.2 ⟨i, u, hu, rfl⟩
  have hΓ : IsClosed Γ := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image (h.contMDiff i).continuous).isClosed
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  -- the legs in charts
  have hchart : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, u ≠ 1 / 2 → ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) S,
      (u, (0 : ℝ)) ∈ φ.source ∧ (∀ᶠ s in 𝓝 u, φ (s, 0) = g i s) ∧
        ∀ᶠ p in 𝓝 (u, (0 : ℝ)), φ p ∈ B ∪ Γ ↔ p.2 = 0 := fun i u hu hu2 => by
    obtain ⟨φ, hφ, he⟩ := exists_chart_of_curve (h.contMDiff i) (h.mfderiv_ne_zero i u)
    refine ⟨φ, hφ, he, ?_⟩
    have hs : ∀ᶠ s in 𝓝 u, (s, (0 : ℝ)) ∈ φ.source :=
      (Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually (φ.open_source.mem_nhds hφ)
    have hu' : φ (u, 0) = g i u := he.self_of_nhds
    filter_upwards [(φ.continuousAt hφ).eventually (hB.isClosed.isOpen_compl.mem_nhds
      (hu'.symm ▸ fun hg => hu2 (hB.eq_half i u (Ioo_subset_Icc_self hu) hg))),
      (φ.continuousAt hφ).eventually (hu'.symm ▸ h.eventually_branch hu (he.and hs)),
      φ.open_source.mem_nhds hφ, continuousAt_fst.eventually (he.and (Ioo_mem_nhds hu.1 hu.2))]
      with p h1 h2 h3 h4
    rw [mem_union, or_iff_right h1]
    constructor
    · intro hp
      obtain ⟨s, hs, hps⟩ := h2 hp
      rw [φ.injOn h3 hs.2 (hps.trans hs.1.symm)]
    · intro hp
      rw [show p = (p.1, 0) from Prod.ext rfl hp, h4.1]
      exact hgΓ i _ (Ioo_subset_Icc_self h4.2)
  have hiff : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, u ≠ 1 / 2 → ∀ᶠ v in 𝓝 u,
      HasJoinedSides (B ∪ Γ) (g i v) ↔ HasJoinedSides (B ∪ Γ) (g i u) := fun i u hu hu2 => by
    obtain ⟨φ, hφ, he, hZ⟩ := hchart i u hu hu2
    filter_upwards [eventually_hasJoinedSides_iff hφ hZ, he] with v h1 h2
    rw [← h2, ← he.self_of_nhds, h1]
  -- beside the middle
  have hmid : ∀ i, ∀ᶠ u in 𝓝[≠] (1 / 2 : ℝ), HasJoinedSides (B ∪ Γ) (g i u) := fun i => by
    obtain ⟨φ, hφ, hφT⟩ := h.exists_chart_strip i (m i)
    obtain ⟨b, hbs, hbi, hbB, hbc⟩ := hb i
    have hx : φ (1 / 2, 0) = g i (1 / 2) := by
      rw [hφT _ hφ, h.apply_half]
      simp
    have hσ : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 + m i * (p.1 - 1 / 2)))
        (𝓝 (1 / 2, 0)) (𝓝 (1 / 2, 0)) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 + m i * (p.1 - 1 / 2))).tendsto' _ _
        (by simp)
    have hK : B ∪ Γ = range b ∪ (B \ range b ∪ Γ) := by
      rw [← union_assoc, union_sdiff_self, union_eq_self_of_subset_left hbB]
    have hxb : φ (1 / 2, 0) ∈ range b := hx ▸ (hbi i).2 rfl
    have key := eventually_hasJoinedSides_square hbs (hbc.union hΓ) hφ ?_ ?_
    · rw [← hK] at key
      obtain ⟨c, hc, hcT⟩ := h.exists_apply_half i
      have ht : Tendsto (fun u : ℝ => c * (u - 1 / 2)) (𝓝 (1 / 2)) (𝓝 0) :=
        (by fun_prop : Continuous fun u : ℝ => c * (u - 1 / 2)).tendsto' _ _ (by simp)
      have ht' : Tendsto (fun u : ℝ => c * (u - 1 / 2)) (𝓝[≠] (1 / 2)) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨ht.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun u hu => mul_ne_zero hc.ne' (sub_ne_zero.2 hu)⟩
      have hs : Tendsto (fun u : ℝ => u - 1 / 2) (𝓝 (1 / 2)) (𝓝 0) :=
        (by fun_prop : Continuous fun u : ℝ => u - 1 / 2).tendsto' _ _ (by simp)
      filter_upwards [ht'.eventually key, nhdsWithin_le_nhds (hs.eventually hcT),
        nhdsWithin_le_nhds (ht.eventually ((Continuous.prodMk_right
          (1 / 2 : ℝ)).continuousAt.eventually (φ.open_source.mem_nhds hφ)))] with u h1 h2 h3
      rw [add_sub_cancel] at h2
      rw [hφT _ h3] at h1
      simpa [h2] using h1
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inr (hx ▸ hgΓ i _ hhalf), hxb⟩)
      rintro z ⟨hz | hz, hzb⟩
      · exact absurd hzb hz.2
      · obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hz
        obtain rfl := hB.eq_half k u hu (hbB hzb)
        rw [mem_singleton_iff, hx, (hbi k).1 hzb]
    · have h1 : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), φ p ∉ B \ range b :=
        (φ.continuousAt hφ).eventually (hbc.isOpen_compl.mem_nhds fun h => h.2 hxb)
      filter_upwards [h1, φ.open_source.mem_nhds hφ, hσ.eventually (hB.eventually_mem_iff i),
        hσ.eventually (h.eventually_mem_strip_iff i)] with p h1 h2 h3 h4
      rw [← hφT p h2] at h3 h4
      refine ⟨⟨fun h5 => by simpa using h3.1 (hbB h5), fun h5 => by_contra fun h6 =>
        h1 ⟨h3.2 (by simp [h5]), h6⟩⟩, ?_⟩
      rw [mem_union, or_iff_right h1, h4]
  have hleg : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, u ≠ 1 / 2 → HasJoinedSides (B ∪ Γ) (g i u) := by
    have hpart : ∀ i, ∀ x y : ℝ, Ioo x y ⊆ Ioo 0 1 \ {1 / 2} → (∃ᶠ u in 𝓝[≠] (1 / 2 : ℝ),
        u ∈ Ioo x y) → ∀ u ∈ Ioo x y, HasJoinedSides (B ∪ Γ) (g i u) := fun i x y hxy hf u hu => by
      obtain ⟨v, hv, hvj⟩ := (hf.and_eventually (hmid i)).exists
      refine (isPreconnected_Ioo.induction₂' (fun u v => HasJoinedSides (B ∪ Γ) (g i u) ↔
        HasJoinedSides (B ∪ Γ) (g i v)) (fun u hu => ?_) (fun _ _ _ _ _ _ => Iff.trans) hu hv).2 hvj
      filter_upwards [nhdsWithin_le_nhds (hiff i u (hxy hu).1 (hxy hu).2)] with v hv
      exact ⟨hv.symm, hv⟩
    intro i u hu hu2
    rcases hu2.lt_or_gt with h1 | h1
    · refine hpart i 0 (1 / 2) (fun v hv => ⟨⟨hv.1, hv.2.trans_le (by norm_num)⟩, hv.2.ne⟩) ?_ u
        ⟨hu.1, h1⟩
      exact (Eventually.frequently (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono
        (nhdsWithin_mono _ fun _ h => ne_of_lt h)
    · refine hpart i (1 / 2) 1 (fun v hv => ⟨⟨lt_of_le_of_lt (by norm_num) hv.1, hv.2⟩, hv.1.ne'⟩)
        ?_ u ⟨h1, hu.2⟩
      exact (Eventually.frequently (Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1))).filter_mono
        (nhdsWithin_mono _ fun _ h => ne_of_gt h)
  have hw : w ∉ B := fun hw => by
    have := hB.eq_half i₀ 0 (by simp) (h.apply_zero i₀ ▸ hw)
    norm_num at this
  have hlegs : ∀ i, g i '' Icc 0 1 ⊆ closure (B ∪ Γ)ᶜ := fun i => by
    have h1 : ∀ u ∈ Ioo (0 : ℝ) 1 \ {1 / 2}, g i u ∈ closure (B ∪ Γ)ᶜ := fun u hu => by
      obtain ⟨φ, hφ, he, hZ⟩ := hchart i u hu.1 hu.2
      have h2 : Tendsto (fun t : ℝ => (u, t)) (𝓝[≠] 0) (𝓝 (u, 0)) :=
        (Continuous.prodMk_right u).continuousAt.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto (he.self_of_nhds ▸ (φ.continuousAt hφ).tendsto.comp h2) ?_
      filter_upwards [h2.eventually hZ, self_mem_nhdsWithin] with t h3 h4 h5
      exact h4 (h3.1 h5)
    have h2 : Icc (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1 \ {1 / 2}) := by
      rw [← closure_Ioo zero_ne_one]
      exact closure_minimal ((dense_compl_singleton (1 / 2 : ℝ)).open_subset_closure_inter
        isOpen_Ioo) isClosed_closure
    exact (image_mono h2).trans ((image_closure_subset_closure_image
      (h.contMDiff i).continuous).trans (closure_minimal (image_subset_iff.2 h1) isClosed_closure))
  refine isPreconnected_compl_of_joinedSides (W := B ∪ {w}) (union_subset_union_right _
    (singleton_subset_iff.2 (h.apply_zero i₀ ▸ hgΓ i₀ 0 (by simp)))) ?_ (fun z => ?_)
    fun p hp hpW => ?_
  · rw [compl_union, ← sdiff_eq]
    exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp) hB.isClosed.isOpen_compl hBc
      (fun x _ => BoundarylessManifold.isInteriorPoint) (finite_singleton w)
  · by_cases hz : z ∈ Γ
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact hlegs i hi
    · rw [compl_union, inter_comm]
      exact hΓ.isOpen_compl.inter_closure ⟨hz, hBd z⟩
  · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 (hp.resolve_left fun h => hpW (Or.inl h))
    refine hleg i u ⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩ ?_
    · rintro rfl
      exact hpW (Or.inr (h.apply_zero i))
    · rintro rfl
      exact hpW (Or.inr (h.apply_one i))
    · rintro rfl
      obtain ⟨b, -, hbi, hbB, -⟩ := hb i
      exact hpW (Or.inl (hbB ((hbi i).2 rfl)))

end IsLoopSystem

end FurtherProofs.ContactClass
