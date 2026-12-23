/-
Flat bands in a disc which join the same ends are isotopic.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.ArcFamily
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.CellChart
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Flat
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.ShadowIsotopy
import Canon.Lemmas.Skein.Relative.Push

/-!
# Flat bands in a disc

Two flat relative framed links without closed bands, whose rectangles run in a closed disc of a
surface and agree near their ends, are isotopic in every region which is the disc at level zero.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_discChart`: the inside of the disc is a smooth plane.
* `FurtherTheorems.GraphLikeBasis.exists_family_of_disc`: the family of shadows of one rectangle.
* `FurtherTheorems.GraphLikeBasis.eqvGen_of_disc`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {P : Set F}
  {a₀ a₁ f : ℝ × ℝ → F} {η δ : ℝ}

/-- A band which agrees near its ends with an immersed band, runs inside and has a cross field is a
member of a family of shadows. -/
theorem isShadowMember_of_eqOn (hη : 0 < η) (hη1 : η ≤ 1)
    (hi : ∀ p ∈ bandRect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) a₀ bandRect p))
    (hm : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, a₀ (s, r) ∈ interior P)
    (he : ∀ p ∈ bandRect, p.1 ≤ η ∨ 1 - η ≤ p.1 → f p = a₀ p)
    (hf : ∀ s ∈ Ioo (0 : ℝ) 1, f (s, 0) ∈ interior P)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f bandRect ((s, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) ≠ 0) :
    IsShadowMember P η a₀ f := by
  have hend : ∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 → p.1 < η ∨ 1 - η < p.1 := fun p hp =>
    hp.imp (fun h => by rwa [h]) fun h => by rw [h]; linarith
  refine ⟨hf, fun p hp hn => ?_, fun p hp h => ?_, fun p hp h => ?_, hd⟩
  · rw [he p hp (hn.imp (fun h => h.2.le) fun h => h.1.le)]
    exact hm p.1 (hn.elim (fun h => ⟨h.1, h.2.trans_le hη1⟩) fun h => ⟨by linarith [h.1], h.2⟩) p.2
      hp.2
  · exact he p hp ((hend p h).imp le_of_lt le_of_lt)
  · have h1 : f =ᶠ[𝓝[bandRect] p] a₀ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((((isOpen_Iio (a := η)).union (isOpen_Ioi (a := 1 - η))).preimage
          continuous_fst).mem_nhds (hend p h))] with q hq hq' using
        he q hq (hq'.imp le_of_lt le_of_lt)
    rw [h1.mfderivWithin_eq (he p hp ((hend p h).imp le_of_lt le_of_lt))]
    exact hi p hp

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] {ψ : OpenPartialHomeomorph F ℂ}
  {a : ℝ → ℝ × ℝ → F}

/-- **A family of shadows in a disc** joins two rectangles which agree near their ends. -/
theorem exists_family_of_disc (hψs : ψ.source = interior P) (hψt : ψ.target = univ)
    (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source) (hψ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ.symm univ)
    (hs : ∀ j ∈ ({0, 1} : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (a j) bandRect)
    (hi : ∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (a j) bandRect q))
    (hc : ∀ j ∈ ({0, 1} : Set ℝ), InjOn (fun s => a j (s, 0)) (Icc 0 1))
    (hm : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1,
      a j (s, r) ∈ interior P)
    (hb : ∀ s ∈ ({0, 1} : Set ℝ), a 0 (s, 0) ∉ interior P) (hδ : 0 < δ)
    (he : ∀ q ∈ bandRect, q.1 ≤ δ ∨ 1 - δ ≤ q.1 → a 1 q = a 0 q) :
    ∃ (α : ℝ → ℝ × ℝ → F) (η : ℝ), 0 < η ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x : ℝ × ℝ × ℝ => α x.1 x.2) (univ ×ˢ bandRect) ∧
      α 0 = a 0 ∧ α 1 = a 1 ∧ ∀ u, IsShadowMember P η (a 0) (α u) := by
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have m1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have h0T : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨d, hd, hdδ, hd4⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ d ≤ 1 / 4 :=
    ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  let t : Fin 2 → ℝ := ![0, 1]
  have ht : ∀ k, t k = 0 ∨ t k = 1 := fun k => by fin_cases k <;> simp [t]
  have ht0 : ∀ k : Fin 1, t k.castSucc = 0 := fun k => by simp [Subsingleton.elim k 0, t]
  have ht1 : ∀ k : Fin 1, t k.succ = 1 := fun k => by simp [Subsingleton.elim k 0, t]
  have hnear : ∀ k, ∀ q ∈ (Icc (t k - d) (t k + d) ∩ Icc (0 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1,
      q ∈ bandRect ∧ (q.1 ≤ δ ∨ 1 - δ ≤ q.1) := fun k q hq =>
    ⟨⟨hq.1.2, hq.2⟩, (ht k).imp (fun h => by linarith [hq.1.1.2]) fun h => by linarith [hq.1.1.1]⟩
  obtain ⟨η, κ, H, hη, hηd, hκ, hκ0, hH, hHl, hHr, hHβ, -, hHm, hHf⟩ :=
    exists_chain (N := 1) (t := t) (β := a) (ψ := fun _ => ψ) (p := fun k => a 0 (t k, 0))
      (G := fun _ x => a 0 x.2) one_pos (by simp [t]) rfl rfl hd (by simp [t]; linarith)
      (fun _ => hψt) (fun _ => hψ) (fun _ => hψ') hs (fun j hj s hs' => hi j hj _ ⟨hs', h0T⟩)
      (by simpa [t] using fun j hj => hc j hj)
      (by simpa [t, hψs] using fun j hj s hs => hm j hj s hs 0 h0T)
      (fun k => by
        rw [ht0, ht1, hψs]
        exact ⟨hb 0 m0, hb 1 m1, fun h => zero_ne_one (hc 0 m0 (by simp) (by simp) h)⟩)
      (fun k => (hs 0 m0).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => (hnear k _ hx.2).1)
      (fun k j hj q hq => by
        rcases hj with rfl | rfl
        · rfl
        · exact (he q (hnear k q hq).1 (hnear k q hq).2).symm)
      (fun _ _ _ => rfl)
      (fun k u _ s hs => by
        rw [ht0, zero_add] at hs
        exact hψs ▸ hm 0 m0 s ⟨hs.1, by linarith [hs.2]⟩ 0 h0T)
      (fun k u _ s hs => by
        rw [ht1] at hs
        exact hψs ▸ hm 0 m0 s ⟨by linarith [hs.1], hs.2⟩ 0 h0T)
      (fun k u _ => (hc 0 m0).mono inter_subset_right)
      (fun k u _ s hs' => by
        have hJ : UniqueDiffOn ℝ (Icc (t k - d) (t k + d) ∩ Icc (0 : ℝ) 1) := by
          rw [Icc_inter_Icc]
          refine uniqueDiffOn_Icc (max_lt (lt_min (by linarith) ?_) (lt_min ?_ zero_lt_one)) <;>
            rcases ht k with h | h <;> rw [h] <;> linarith
        rw [mfderivWithin_subset (prod_mono_left inter_subset_right)
          ((hJ.prod (uniqueDiffOn_Icc (by norm_num))) (s, 0) ⟨hs', h0T⟩).uniqueMDiffWithinAt
          ((hs 0 m0).mdifferentiableOn (by simp) _ ⟨hs'.2, h0T⟩)]
        exact hi 0 m0 _ ⟨hs'.2, h0T⟩)
  -- what agrees with the first rectangle near the ends is a member
  have key : ∀ f : ℝ × ℝ → F, (∀ q ∈ bandRect, q.1 ≤ η ∨ 1 - η ≤ q.1 → f q = a 0 q) →
      (∀ s ∈ Ioo (0 : ℝ) 1, f (s, 0) ∈ interior P) → (∀ s ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f bandRect ((s, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) ≠ 0) →
      IsShadowMember P η (a 0) f := fun f =>
    isShadowMember_of_eqOn hη (by linarith) (hi 0 m0) (hm 0 m0)
  -- the rectangles squeezed away from their ends
  have hsq : ∀ j ∈ ({0, 1} : Set ℝ), ∀ r : ℝ,
      IsShadowMember P η (a 0) fun q => a j (squeezeMap (fun s => r * κ s) q) := by
    intro j hj r
    refine key _ (fun q hq hq' => ?_) (fun s hs => ?_) fun s hs' h => ?_
    · rw [squeezeMap_of_eq_zero (by rw [hκ0 _ hq', mul_zero])]
      rcases hj with rfl | rfl
      · rfl
      · exact he q hq (hq'.imp (fun h => by linarith) fun h => by linarith)
    · rw [squeezeMap_zero_right]
      exact hm j hj s hs 0 h0T
    · have h1 := mfderivWithin_comp_squeezeMap (f := a j) (contDiff_const (c := r).mul hκ)
        (hI s hs') ((hs j hj).mdifferentiableOn (by simp) _ ⟨hs', h0T⟩)
      unfold bandRect at h
      rw [h1] at h
      exact absurd (congrArg Prod.snd (hi j hj _ ⟨hs', h0T⟩ (h.trans (map_zero _).symm) :))
        one_ne_zero
  have hsm : ∀ j ∈ ({0, 1} : Set ℝ), ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞
        (fun x : ℝ × ℝ × ℝ => a j (squeezeMap (fun s => g x.1 * κ s) x.2)) (Icc 0 1 ×ˢ bandRect) :=
    fun j hj g hg => (hs j hj).comp (contDiff_snd.fst.prodMk (contDiff_squeeze.comp
      (((hg.comp contDiff_fst).mul (hκ.comp contDiff_snd.fst)).prodMk
        contDiff_snd.snd))).contMDiff.contMDiffOn fun x hx => squeezeMap_mem _ hx.2
  obtain ⟨α, hα, hα0, hα1, hαu⟩ := exists_concat (hsm 0 m0 (fun r => r) contDiff_id) hH
    (hsm 1 m1 (fun r => 1 - r) (contDiff_const.sub contDiff_id))
    (fun q hq => by rw [hHβ 0 m0 q hq]; simp [squeezeMap])
    (fun q hq => by rw [hHβ 1 m1 q hq]; simp [squeezeMap])
  refine ⟨α, η, hη, hα, by simp [hα0, squeezeMap], by simp [hα1, squeezeMap], fun u => ?_⟩
  obtain ⟨r, hr, h | h | h⟩ := hαu u <;> rw [h]
  · exact hsq 0 m0 r
  · refine key _ (fun q hq hq' => hq'.elim (fun h => hHl r hr q hq h) fun h => hHr r hr q hq h)
      (fun s hs => hψs ▸ hHm r hr 0 s ?_) (hHf r hr)
    rwa [ht0, ht1]
  · exact hsq 1 m1 (1 - r)

/-- **Another region.**  Whether bands form a relative framed link depends on the region only at the
points of the bands. -/
theorem isRelLinkParam_of_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {N N' : Set W} {k n m : ℕ}
    {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (hN : bandSet b ∪ arcSet a ⊆ N')
    (hi : ∀ x ∈ bandSet b ∪ arcSet a, x ∈ interior N ↔ x ∈ interior N') :
    IsRelLinkParam I N' ξ b a := by
  have key : ∀ x ∈ bandSet b ∪ arcSet a,
      x ∈ N \ regionBoundary I N ↔ x ∈ N' \ regionBoundary I N' := fun x hx => by
    rw [mem_diff_regionBoundary_iff, mem_diff_regionBoundary_iff, hi x hx]
  exact h.comp_left contMDiff_id (injOn_id _) (fun x _ => by
    rw [mfderiv_id]
    exact Function.injective_id) (fun x hx hb => (key x hx).1 ⟨h.subset hx, hb⟩)
    (fun x hx hb => ⟨hN hx, by_contra fun h' => ((key x hx).2 ⟨hN hx, h'⟩).2 hb⟩)
    fun _ _ _ _ _ => rfl

/-- **The inside of a closed disc in a surface** is a smooth plane. -/
theorem exists_discChart (e : P ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    ∃ ψ : OpenPartialHomeomorph F ℂ, ψ.source = interior P ∧ ψ.target = univ ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ.symm univ := by
  classical
  let φ : ℂ → F := fun z => if h : z ∈ Metric.closedBall (0 : ℂ) 1 then e.symm ⟨z, h⟩ else
    e.symm ⟨0, by simp⟩
  have hφe : ∀ z (h : z ∈ Metric.closedBall (0 : ℂ) 1), φ z = e.symm ⟨z, h⟩ := fun z h => dif_pos h
  have hφ : ContinuousOn φ (Metric.closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp e.symm.continuous).congr
      fun z => (hφe z z.2).symm)
  have hi : InjOn φ (Metric.closedBall 0 1) := fun z hz w hw h => by
    rw [hφe z hz, hφe w hw] at h
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext h))
  have himg : φ '' Metric.closedBall 0 1 = P := by
    refine Subset.antisymm ?_ fun x hx => ⟨e ⟨x, hx⟩, (e _).2, by simp [hφe _ (e ⟨x, hx⟩).2]⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hφe z hz ▸ (e.symm _).2
  obtain ⟨ψ, hψ, h⟩ := exists_cellChart hφ hi
  refine ⟨ψ, hψ.trans (Subset.antisymm (interior_maximal ?_ (isOpen_image_ball hφ hi))
    (subset_image_ball_of_isOpen hφ hi isOpen_interior (himg ▸ interior_subset))), h⟩
  rw [← himg]
  exact image_mono Metric.ball_subset_closedBall

variable {N : Set (F × ℝ)} {k m : ℕ} {ξ : Fin k → ℝ → F × ℝ} {b : Fin 0 → ℝ × ℝ → F}
  {A A' : Fin m → ℝ × ℝ → F}

/-- **Flat bands in a disc which join the same ends are isotopic.** -/
theorem eqvGen_of_disc (e : P ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (hP : ∀ x, (x, (0 : ℝ)) ∈ N → x ∈ P) (hN : ∀ x, (x, (0 : ℝ)) ∈ interior N ↔ x ∈ interior P)
    (h : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) fun j q => (A j q, 0))
    (h' : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i q => (b i q, 0)) fun j q => (A' j q, 0))
    (hδ : 0 < δ) (he : ∀ j, ∀ q ∈ bandRect, q.1 ≤ δ ∨ 1 - δ ≤ q.1 → A' j q = A j q) :
    Relation.EqvGen (Directed.RelBandIsotopic ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ)
      (bandSet (fun i q => (b i q, (0 : ℝ))) ∪ arcSet fun j q => (A j q, (0 : ℝ)))
      (bandSet (fun i q => (b i q, (0 : ℝ))) ∪ arcSet fun j q => (A' j q, (0 : ℝ))) := by
  obtain ⟨ψ, hψs, hψt, hψ, hψ'⟩ := exists_discChart e
  have hα : ∀ j, ∃ (α : ℝ → ℝ × ℝ → F) (η : ℝ), 0 < η ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x : ℝ × ℝ × ℝ => α x.1 x.2) (univ ×ˢ bandRect) ∧
      α 0 = A j ∧ α 1 = A' j ∧ ∀ u, IsShadowMember P η (A j) (α u) := by
    intro j
    let a : ℝ → ℝ × ℝ → F := fun r => if r = 0 then A j else A' j
    have ha0 : a 0 = A j := if_pos rfl
    have ha1 : a 1 = A' j := if_neg one_ne_zero
    obtain ⟨s₀, i₀, c₀, m₀⟩ := flat_arc_facts h j
    obtain ⟨s₁, i₁, c₁, m₁⟩ := flat_arc_facts h' j
    have hr : ∀ {Q : (ℝ × ℝ → F) → Prop}, Q (A j) → Q (A' j) → ∀ r ∈ ({0, 1} : Set ℝ), Q (a r) := by
      rintro Q h h' r (rfl | rfl)
      exacts [ha0.symm ▸ h, ha1.symm ▸ h']
    rw [← ha0, ← ha1]
    refine exists_family_of_disc hψs hψt hψ hψ'
      (hr (Q := fun f => ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f bandRect) s₀ s₁)
      (hr (Q := fun f => ∀ q ∈ bandRect,
          Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f bandRect q)) i₀ i₁)
      (hr (Q := fun f => InjOn (fun s => f (s, 0)) (Icc 0 1)) c₀ c₁)
      (hr (Q := fun f => ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, f (s, r) ∈ interior P)
        (fun s hs r hr => (hN _).1 (m₀ s hs r hr)) fun s hs r hr => (hN _).1 (m₁ s hs r hr))
      (fun s hs => ?_) hδ (by rw [ha0, ha1]; exact he j)
    rw [ha0, ← hN]
    obtain ⟨h1, h2⟩ := h.2.2.2.2.2.2.1 j (s, 0)
      ⟨by rcases hs with rfl | rfl <;> simp, by norm_num, by norm_num⟩
    exact fun h3 => (mem_diff_regionBoundary_iff.2 ⟨h3, BoundarylessManifold.isInteriorPoint⟩).2
      (h2.2 (by simpa using hs))
  choose α η hη hαs hα0 hα1 hαm using hα
  obtain ⟨η', hη', hη'le⟩ : ∃ η' > 0, ∀ j, η' ≤ η j := NormalBand.exists_pos_forall_le η hη
  have hS : IsShadowFamily P (fun _ => b) fun u j => α j u :=
    ⟨fun i => i.elim0, hαs, fun _ i => i.elim0, fun _ _ i => i.elim0, fun _ _ i => i.elim0,
      fun _ _ i => i.elim0, fun _ _ i => i.elim0, fun u _ j => (hαm j u).mem,
      ⟨η', hη', fun u _ j p hp hn => (hαm j u).near p hp (hn.imp
        (fun h => ⟨h.1, h.2.trans_le (hη'le j)⟩) fun h => ⟨by linarith [h.1, hη'le j], h.2⟩)⟩,
      fun u _ j p hp he => ((hαm j u).still p hp he).trans ((hαm j 0).still p hp he).symm,
      fun u _ j => (hαm j u).immersed, fun u _ j => (hαm j u).field⟩
  have hlev : ∀ {x : F × ℝ}, x ∈ bandSet (fun i q => (b i q, (0 : ℝ))) ∪
      arcSet (fun j q => (A j q, (0 : ℝ))) → x.2 = 0 := by
    rintro x (⟨i, -⟩ | ⟨j, s, t, -, -, -, rfl⟩)
    exacts [i.elim0, rfl]
  have key := eqvGen_of_shadowFamily (ξ := ξ) (N := N) hS (by
    simp only [hα0]
    refine isRelLinkParam_of_interior h (fun x hx => ?_) fun x hx => ?_
    · have h1 := h.subset hx
      rw [show x = (x.1, (0 : ℝ)) from Prod.ext rfl (hlev hx)] at h1 ⊢
      exact ⟨hP _ h1, by norm_num, by norm_num⟩
    · rw [show x = (x.1, (0 : ℝ)) from Prod.ext rfl (hlev hx), hN, interior_prod_eq, interior_Icc]
      simp) (fun x hx => (hN x).2 hx) (by simpa only [hα0] using h) (by simpa only [hα1] using h')
  simpa only [hα0, hα1] using key

end FurtherTheorems.GraphLikeBasis
