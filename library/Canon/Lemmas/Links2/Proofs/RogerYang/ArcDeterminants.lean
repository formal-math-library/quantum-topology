/-
Values of links that give every arc its lambda length.
-/
import Canon.Lemmas.Links2.Proofs.Penner.CuspVector
import Canon.Lemmas.Skein.RogerYang.Poisson.ArcDeterminants
import Canon.Published2.RogerYang.LambdaLength

/-!
# Values of links that give every arc its lambda length

A value of links has the determinants of arcs when the absolute value of a single arc is its lambda
length.  The determinants are asked for lifts of the arc over the real line, in any
reparametrisation, and the lambda length is read off a lift over the unit interval.

## Main statement

* `Published2.Links.RogerYang.hasArcDeterminants_iff`: the two conditions agree.
-/

open Filter Set Skein Skein.RogerYang Skein.RogerYang.Poisson Teichmuller Topology UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

namespace Published2.Links.RogerYang

/-- A continuous path that tends to `a` from above at the beginning takes, near the beginning, all
values near `a` and above. -/
private theorem nhdsGT_le_map {α β : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [Nonempty α] [LinearOrder β]
    [TopologicalSpace β] [OrderTopology β] {σ : α → β} (hσ : Continuous σ) {a : β}
    (h : Tendsto σ atBot (𝓝[>] a)) : 𝓝[>] a ≤ map σ atBot := by
  intro U hU
  obtain ⟨T, hT⟩ := mem_atBot_sets.1 hU
  obtain ⟨T', hTT', hT'⟩ := ((eventually_le_atBot T).and (h.eventually self_mem_nhdsWithin)).exists
  refine mem_of_superset (Ioo_mem_nhdsGT hT') fun s hs => ?_
  obtain ⟨t, htT, ht⟩ := ((eventually_le_atBot T).and (h.eventually (Ioo_mem_nhdsGT hs.1))).exists
  obtain ⟨u, hu, rfl⟩ := (isPreconnected_Iic.image σ hσ.continuousOn).ordConnected.out
    ⟨t, htT, rfl⟩ ⟨T', hTT', rfl⟩ ⟨ht.2.le, hs.2.le⟩
  exact hT u hu

/-- A continuous path that tends to `a` from below at the end takes, near the end, all values near
`a` and below. -/
private theorem nhdsLT_le_map {σ : ℝ → ℝ} (hσ : Continuous σ) {a : ℝ}
    (h : Tendsto σ atTop (𝓝[<] a)) : 𝓝[<] a ≤ map σ atTop :=
  nhdsGT_le_map (α := ℝᵒᵈ) (β := ℝᵒᵈ) hσ h

/-- The determinants of the vectors of two horocycles agree. -/
private theorem det_cuspVector (g g' : SL(2, ℝ)) (h h' : ℝ) :
    Matrix.det (Matrix.of ![Published2.Penner.cuspVector g h, Published2.Penner.cuspVector g' h']) =
      vecDet (Classical.cuspVec g h) (Classical.cuspVec g' h') := by
  simp [Published2.Links.Penner.cuspVector_eq, Matrix.det_fin_two, vecDet]

variable {Sbar : Type*} [TopologicalSpace Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}

/-- A path over the unit interval lifts through a covering if one of its reparametrisations over the
real line does. -/
private theorem exists_lift (hι : IsEmbedding ι) {p : ℍ → S} (hp : IsCoveringMap p) {k : ℝ → Sbar}
    (hk : ContinuousOn k (Ioo 0 1)) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ' : ∀ t, σ t ∈ Ioo (0 : ℝ) 1) (h0 : Tendsto σ atBot (𝓝[>] 0))
    (h1 : Tendsto σ atTop (𝓝[<] 1)) {l : ℝ → ℍ} (hl : Continuous l)
    (hlk : ∀ t, ι (p (l t)) = k (σ t)) :
    ∃ l' : ℝ → ℍ, ContinuousOn l' (Ioo 0 1) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, ι (p (l' s)) = k s) ∧
      ∀ t, l' (σ t) = l t := by
  have hsurj : ∀ s : Ioo (0 : ℝ) 1, ∃ t, σ t = s := fun s =>
    mem_range_of_exists_le_of_exists_ge hσ
      ((h0.eventually (Ioo_mem_nhdsGT s.2.1)).exists.imp fun _ h => h.2.le)
      ((h1.eventually (Ioo_mem_nhdsLT s.2.2)).exists.imp fun _ h => h.1.le)
  choose τ hτ using hsurj
  have hkτ : ∀ s : Ioo (0 : ℝ) 1, ι (p (l (τ s))) = k s := fun s => by rw [hlk, hτ]
  have : ContractibleSpace (Ioo (0 : ℝ) 1) := (convex_Ioo 0 1).contractibleSpace ⟨_, hσ' 0⟩
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
  let σ' : ℝ → Ioo (0 : ℝ) 1 := fun t => ⟨σ t, hσ' t⟩
  have hpσ : ∀ t, p (l (τ (σ' t))) = p (l t) := fun t => hι.injective (by rw [hkτ, hlk])
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun s : Ioo (0 : ℝ) 1 => p (l (τ s)), hι.continuous_iff.2
      ((continuousOn_iff_continuous_domRestrict.1 hk).congr fun s => (hkτ s).symm)⟩
    (σ' 0) (l 0) (hpσ 0).symm
  have hFσ := hp.eq_of_comp_eq (F.continuous.comp (hσ.subtype_mk hσ')) hl
    (funext fun t => (congrFun hF (σ' t)).trans (hpσ t)) 0 hF0
  have hF' := Function.extend_comp Subtype.val_injective F fun _ => l 0
  refine ⟨_, continuousOn_iff_continuous_domRestrict.2 (F.continuous.congr fun s =>
    (congrFun hF' s).symm), fun s hs => ?_, fun t => (congrFun hF' (σ' t)).trans (congrFun hFσ t)⟩
  exact (congrArg (ι ∘ p) (congrFun hF' ⟨s, hs⟩)).trans
    ((congrArg ι (congrFun hF ⟨s, hs⟩)).trans (hkτ ⟨s, hs⟩))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **The determinants of arcs.**  A value of links has the determinants of arcs at a point of
decorated Teichmüller space if and only if its absolute value at every single arc, crossings
allowed, is the lambda length of the arc. -/
theorem hasArcDeterminants_iff (hι : IsEmbedding ι) {x : DecoratedSpace ι}
    {W : Link (range ι)ᶜ → ℂ} : HasArcDeterminants x W ↔
      ∀ (L : Link (range ι)ᶜ) (β : ℝ × ℝ → Sbar × ℝ),
        IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β) →
        L.1 = bandSystemSet Fin.elim0 (fun _ : Fin 1 => β) →
        ∀ r, Published2.RogerYang.HasLambdaLength x (fun t => (β (t, 0)).1) r → ‖W L‖ = r := by
  refine ⟨fun h L β hβ hL r hr => ?_, fun h L β hβ hL p hp hx σ hσ hσ' h0 h1 l hl q q' g g' hg hg'
    hlg hlg' => ?_⟩
  · obtain ⟨p, hp, l, q, q', g, g', hx, hl, hk, hg, hg', hlg, hlg', rfl⟩ := hr
    have hσ : ∀ t : ℝ, Real.sigmoid t ∈ Ioo (0 : ℝ) 1 := fun t =>
      ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
    have h0 : Tendsto Real.sigmoid atBot (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨Real.tendsto_sigmoid_atBot, Eventually.of_forall fun t => (hσ t).1⟩
    have h1 : Tendsto Real.sigmoid atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.2
      ⟨Real.tendsto_sigmoid_atTop, Eventually.of_forall fun t => (hσ t).2⟩
    rw [det_cuspVector]
    exact h L β hβ hL p hp hx _ continuous_sigmoid hσ h0 h1
      ⟨_, hl.comp_continuous continuous_sigmoid hσ⟩ (fun t => hk _ (hσ t)) q q' g g' hg hg'
      (hlg.comp h0) (hlg'.comp h1)
  · rw [← det_cuspVector]
    have hc : IsCoveringMap p := by
      obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
      exact isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2
    have hk : ContinuousOn (fun t => (β (t, 0)).1) (Ioo 0 1) :=
      (continuous_fst.comp_continuousOn (hβ.2.2.1 0).continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn fun t ht =>
          ⟨Ioo_subset_Icc_self ht, by norm_num⟩
    obtain ⟨l', hl', hk', hll'⟩ := exists_lift hι hc hk hσ hσ' h0 h1 l.continuous hl
    refine h L β hβ hL _ ⟨p, hp, l', q, q', g, g', hx, hl', hk', hg, hg', ?_, ?_, rfl⟩
    · exact Tendsto.mono_left (tendsto_map'_iff.2 (hlg.congr fun t => by
        rw [Function.comp_apply, hll'])) (nhdsGT_le_map hσ h0)
    · exact Tendsto.mono_left (tendsto_map'_iff.2 (hlg'.congr fun t => by
        rw [Function.comp_apply, hll'])) (nhdsLT_le_map hσ h1)

end Published2.Links.RogerYang
