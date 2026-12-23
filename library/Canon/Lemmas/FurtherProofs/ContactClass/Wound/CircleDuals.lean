/-
Circles that are crossed once do not separate.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.JoinedSides

/-!
# Circles that are crossed once

On a surface with disjoint circles `α` one of them, `α i₀`, is near itself the zero of a function
`g` and is crossed once by another circle.  Each other one is crossed once by an arc with ends on
`α i₀` on which `g` is negative.  Then the circles `α` do not separate the surface.

## Main results

* `FurtherProofs.ContactClass.exists_negative_side`: one side of a circle.
* `FurtherProofs.ContactClass.isPreconnected_compl_of_crossed`
-/

open Set Filter Function Topology FloerAnalysis
open Isotopy (IsBand)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {n : ℕ} {α : Fin n → Circle → S}

/-- **Bands about disjoint circles**, off a closed set that misses them. -/
theorem exists_isBand_of_circles {ι : Type*} [Finite ι] {α : ι → Circle → S}
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hdis : Pairwise fun i j => Disjoint (range (α i)) (range (α j))) {K : Set S}
    (hK : IsClosed K) (hαK : ∀ i, Disjoint (range (α i)) K) :
    ∃ G : ι → ℝ × ℝ → S, (∀ i, IsBand (G i)) ∧ (∀ i s, G i (s, 0) = α i (Circle.exp s)) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ K) ∧
      ∀ i j (p : ℝ × ℝ), |p.2| < 1 → (G i p ∈ range (α j) ↔ i = j ∧ p.2 = 0) := by
  have hr : ∀ i, range (fun x => α i (Circle.exp x)) = range (α i) := fun i =>
    Circle.exp_surjective.range_comp (α i)
  have hfam := fun i => Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => α i)
    (fun _ => hα i) fun i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := Isotopy.exists_isBand (γ := fun i x => α i (Circle.exp x))
    (fun i => (hα i).contMDiff.comp contMDiff_circleExp)
    (fun i x => by simp only [Circle.periodic_exp x])
    (fun i x => by
      rw [RegionIndex.curveVelocity_comp_exp ((hfam i).contMDiff 0)]
      exact (hfam i).velocity_ne_zero 0 _)
    (fun i x y h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hα i).isEmbedding.injective h)
      exact ⟨m, by linarith⟩)
    (fun i j hij => by simpa only [hr] using hdis hij) hK fun i => by simpa only [hr] using hαK i
  refine ⟨G, hG, hG0, hGK, fun i j p hp => ⟨fun ⟨u, hu⟩ => ?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [← hG0] at hu
    obtain rfl := hGd _ _ _ p (by simp) hp hu
    exact ⟨rfl, ((hG _).injective _ p (by simp) hp hu).1.symm⟩
  · rintro ⟨rfl, h0⟩
    exact ⟨Circle.exp p.1, by rw [← hG0, ← h0]⟩

/-- **One side of a circle.**  Let a function vanish near a circle on the circle only and take both
signs there.  Then the points near the circle where it is negative lie in a connected open set off
the circle and off a given closed set that misses the circle. -/
theorem exists_negative_side {a : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a) {g : S → ℝ} (hg : Continuous g)
    (hg0 : ∀ᶠ z in 𝓝ˢ (range a), g z = 0 ↔ z ∈ range a) (hneg : ∃ᶠ z in 𝓝ˢ (range a), g z < 0)
    (hpos : ∃ᶠ z in 𝓝ˢ (range a), 0 < g z) {K : Set S} (hK : IsClosed K)
    (haK : Disjoint (range a) K) :
    ∃ V, IsOpen V ∧ IsPreconnected V ∧ Disjoint V (range a ∪ K) ∧
      ∀ᶠ z in 𝓝ˢ (range a), g z < 0 → z ∈ V := by
  obtain ⟨U, hU, haU, hU0⟩ := eventually_nhdsSet_iff_exists.1 hg0
  obtain ⟨N, hN, hN0, hNK, hNa⟩ := exists_isBand_of_circles (α := fun _ : Unit => a) (fun _ => ha)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (hK.union hU.isClosed_compl) fun _ =>
      disjoint_union_right.2 ⟨haK, disjoint_left.2 fun z hz h => h (haU hz)⟩
  -- the function has one sign on each side of the band
  have hside : ∀ b c : ℝ, Ioo b c ⊆ Ioo (-1) 1 → 0 ∉ Ioo b c →
      IsOpen (N () '' (univ ×ˢ Ioo b c)) ∧ IsPreconnected (N () '' (univ ×ˢ Ioo b c)) ∧
        Disjoint (N () '' (univ ×ˢ Ioo b c)) (range a ∪ K) ∧
        ((∀ z ∈ N () '' (univ ×ˢ Ioo b c), g z < 0) ∨
          ∀ z ∈ N () '' (univ ×ˢ Ioo b c), 0 < g z) := fun b c hbc hbc0 => by
    have hp : IsPreconnected (N () '' (univ ×ˢ Ioo b c)) := (isPreconnected_univ.prod
      isPreconnected_Ioo).image _ (hN ()).contMDiff.continuous.continuousOn
    have hz : ∀ z ∈ N () '' (univ ×ˢ Ioo b c), z ∉ range a ∧ z ∉ K ∪ Uᶜ := by
      rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨fun h => hbc0 (((hNa () () (x, t) (abs_lt.2 (hbc ht))).1 h).2 ▸ ht),
        hNK () (x, t) (abs_lt.2 (hbc ht))⟩
    refine ⟨(hN ()).isOpen_image (isOpen_univ.prod isOpen_Ioo) fun p hp => abs_lt.2 (hbc hp.2), hp,
      disjoint_left.2 fun z h h' => h'.elim (hz z h).1 fun h' => (hz z h).2 (.inl h'), ?_⟩
    by_contra! h
    obtain ⟨⟨z₁, hz₁, h₁⟩, z₂, hz₂, h₂⟩ := h
    obtain ⟨z, hze, h0⟩ := hp.intermediate_value hz₂ hz₁ hg.continuousOn ⟨h₂, h₁⟩
    exact (hz z hze).1 ((hU0 z (by_contra fun h => (hz z hze).2 (.inr h))).1 h0)
  have hstrip : ∀ᶠ z in 𝓝ˢ (range a), g z ≠ 0 →
      z ∈ N () '' (univ ×ˢ Ioo (-1) 0) ∨ z ∈ N () '' (univ ×ˢ Ioo 0 1) := by
    refine eventually_nhdsSet_iff_exists.2 ⟨N () '' (univ ×ˢ Ioo (-1) 1),
      (hN ()).isOpen_image (isOpen_univ.prod isOpen_Ioo) fun p hp => abs_lt.2 hp.2, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      exact ⟨(x, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, hN0 () x⟩
    · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ hne
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact Or.inl ⟨(x, t), ⟨mem_univ _, ht.1, h⟩, rfl⟩
      · have hm : N () (x, 0) ∈ range a := ⟨_, (hN0 () x).symm⟩
        exact absurd ((hU0 _ (haU hm)).2 hm) hne
      · exact Or.inr ⟨(x, t), ⟨mem_univ _, h, ht.2⟩, rfl⟩
  obtain ⟨x, hx, hxs⟩ := (hneg.and_eventually hstrip).exists
  obtain ⟨y, hy, hys⟩ := (hpos.and_eventually hstrip).exists
  obtain ⟨hO₁, hV₁, hd₁, h₁⟩ := hside (-1) 0 (Ioo_subset_Ioo_right zero_le_one) (by simp)
  obtain ⟨hO₂, hV₂, hd₂, h₂⟩ := hside 0 1 (Ioo_subset_Ioo_left (by norm_num)) (by simp)
  specialize hxs hx.ne
  specialize hys hy.ne'
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd hy (hys.elim (fun h => (h₁ _ h).not_gt) fun h => (h₂ _ h).not_gt)
  · exact ⟨_, hO₁, hV₁, hd₁, hstrip.mono fun z hz hlt =>
      (hz hlt.ne).resolve_right fun h => (h₂ z h).not_gt hlt⟩
  · exact ⟨_, hO₂, hV₂, hd₂, hstrip.mono fun z hz hlt =>
      (hz hlt.ne).resolve_left fun h => (h₁ z h).not_gt hlt⟩
  · exact absurd hx (hxs.elim (fun h => (h₁ _ h).not_gt) fun h => (h₂ _ h).not_gt)

/-- **Circles that are crossed once do not separate.** -/
theorem isPreconnected_compl_of_crossed [ConnectedSpace S]
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hdis : Pairwise fun i j => Disjoint (range (α i)) (range (α j))) {i₀ : Fin n} {g : S → ℝ}
    (hg : Continuous g) (hg0 : ∀ᶠ z in 𝓝ˢ (range (α i₀)), g z = 0 ↔ z ∈ range (α i₀))
    {G : Fin n → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i)) {s l r : Fin n → ℝ}
    (h0 : ∀ x t : ℝ, |t| < 1 → (G i₀ (x, t) ∈ range (α i₀) ↔ ∃ k : ℤ, x = s i₀ + k * (2 * π)))
    (hneg : ∃ᶠ x in 𝓝 (s i₀), g (G i₀ (x, 0)) < 0) (hpos : ∃ᶠ x in 𝓝 (s i₀), 0 < g (G i₀ (x, 0)))
    (hs : ∀ i, i ≠ i₀ → s i ∈ Ioo (l i) (r i)) (hl : ∀ i, i ≠ i₀ → G i (l i, 0) ∈ range (α i₀))
    (hr : ∀ i, i ≠ i₀ → G i (r i, 0) ∈ range (α i₀))
    (hlt : ∀ i, i ≠ i₀ → ∀ x ∈ Ioo (l i) (r i), g (G i (x, 0)) < 0)
    (hmem : ∀ i, i ≠ i₀ → ∀ x ∈ Ioo (l i) (r i), ∀ t : ℝ, |t| < 1 → ∀ j,
      (G i (x, t) ∈ range (α j) ↔ j = i ∧ x = s i)) :
    IsPreconnected (⋃ i, range (α i))ᶜ := by
  set Z := ⋃ i, range (α i) with hZ
  have hc : ∀ i, Continuous (α i) := fun i => (hα i).contMDiff.continuous
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles hα hdis
  have hd : Dense Zᶜ := by
    have h := F.dense_compl_union
    rwa [show F.union = Z from iUnion_congr hF] at h
  have hsub : ∀ i, range (α i) ⊆ Z := fun i => subset_iUnion (fun i => range (α i)) i
  have hlp : ∀ i, IsPreconnected (range (α i)) := fun i => isPreconnected_range (hc i)
  -- bands about the circles
  obtain ⟨N, hN, hN0, -, hNα⟩ := exists_isBand_of_circles hα hdis isClosed_empty
    fun i => disjoint_empty _
  have hNev : ∀ x : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 (x, 0), |z.2| < 1 := fun x =>
    (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const (by simp)
  have hspread : ∀ (W : Set S) (i : Fin n), range (α i) ⊆ W → W ⊆ Z → ∀ p₁ ∈ range (α i),
      HasJoinedSides W p₁ → ∀ p ∈ range (α i), HasJoinedSides W p :=
        fun W i hiW hWZ p₁ hp₁ h p hp =>
    HasJoinedSides.of_isPreconnected (hlp i) (fun p ⟨u, hu⟩ => by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      refine ⟨N i, hN i, x, (hN0 i x).trans hu, (hNev x).mono fun z hz => ⟨fun hm => ?_,
        fun h0 => hiW ((hNα i i z hz).2 ⟨rfl, h0⟩)⟩⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hWZ hm)
      exact ((hNα i j z hz).1 hj).2) hp₁ h hp
  -- the first circle
  have hW : IsPreconnected (range (α i₀))ᶜ := by
    refine isPreconnected_compl_of_joinedSides (W := ∅) (empty_subset _)
      (by simpa using isPreconnected_univ) (hd.mono (compl_subset_compl.2 (hsub i₀)))
      fun p hp _ => hspread _ i₀ subset_rfl (hsub i₀) _ ((h0 (s i₀) (1 / 2) (by
        rw [abs_of_pos] <;> norm_num)).2 ⟨0, by simp⟩) ?_ p hp
    exact hasJoinedSides_radius (hG i₀) le_rfl (fun x t ht _ => h0 x t ht)
      (by rw [abs_of_pos] <;> norm_num) (by norm_num)
  -- its negative side
  obtain ⟨V, hVZ, hV, hVev⟩ : ∃ V ⊆ Zᶜ, IsPreconnected V ∧
      ∀ᶠ z in 𝓝ˢ (range (α i₀)), g z < 0 → z ∈ V := by
    have hGs : Tendsto (fun x => G i₀ (x, 0)) (𝓝 (s i₀)) (𝓝ˢ (range (α i₀))) :=
      (((hG i₀).contMDiff.continuous.comp (Continuous.prodMk_left 0)).tendsto (s i₀)).mono_right
        (nhds_le_nhdsSet ((h0 (s i₀) 0 (by simp)).2 ⟨0, by simp⟩))
    obtain ⟨V, -, hV, hVd, hVev⟩ := exists_negative_side (hα i₀) hg hg0 (hGs.frequently hneg)
      (hGs.frequently hpos) (K := ⋃ i : {i // i ≠ i₀}, range (α i))
      (isClosed_iUnion_of_finite fun i => (isCompact_range (hc i)).isClosed)
      (disjoint_iUnion_right.2 fun i => hdis i.2.symm)
    refine ⟨V, fun z hz hzZ => disjoint_left.1 hVd hz ?_, hV, hVev⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzZ
    by_cases h : i = i₀
    exacts [.inl (h ▸ hi), .inr (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩)]
  refine isPreconnected_compl_of_joinedSides (hsub i₀) hW hd fun p hp hp₀ => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  have hne : i ≠ i₀ := fun e => hp₀ (e ▸ hi)
  obtain ⟨hsl, hsr⟩ := hs i hne
  refine hspread _ i (hsub i) subset_rfl _ ((hmem i hne (s i) ⟨hsl, hsr⟩ 0 (by simp) i).2
    ⟨rfl, rfl⟩) ?_ p hi
  have hGc := (hG i).contMDiff.continuous
  have hnot : ∀ x ∈ Ioo (l i) (r i), x ≠ s i → ∀ t : ℝ, |t| < 1 → G i (x, t) ∉ Z :=
    fun x hx hxs t ht h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hxs ((hmem i hne x hx t ht j).1 hj).2
  have hsec : ∀ a b : ℝ, IsPreconnected (G i '' (Ioo a b ×ˢ Ioo (-1) 1)) := fun a b =>
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hGc.continuousOn
  have hend : ∀ {x}, G i (x, 0) ∈ range (α i₀) → ∀ᶠ y in 𝓝 x, g (G i (y, 0)) < 0 → G i (y, 0) ∈ V :=
    fun {x} hx => (((hGc.comp (Continuous.prodMk_left 0)).tendsto x).mono_right
      (nhds_le_nhdsSet hx)).eventually hVev
  obtain ⟨x, hxV, hx⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hend (hl i hne))).and
    (Ioo_mem_nhdsGT hsl)).exists
  obtain ⟨y, hyV, hy⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hend (hr i hne))).and
    (Ioo_mem_nhdsLT hsr)).exists
  have h0' : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  refine ⟨G i '' (Ioo (l i) (s i) ×ˢ Ioo (-1) 1) ∪ (V ∪ G i '' (Ioo (s i) (r i) ×ˢ Ioo (-1) 1)),
    ?_, (hsec _ _).union' ⟨_, mem_image_of_mem _ (mk_mem_prod hx h0'),
      Or.inl (hxV (hlt i hne x ⟨hx.1, hx.2.trans hsr⟩))⟩ (hV.union' ⟨_, hyV (hlt i hne y
        ⟨hsl.trans hy.1, hy.2⟩), mem_image_of_mem _ (mk_mem_prod hy h0')⟩ (hsec _ _)),
    G i '' (Ioo (l i) (r i) ×ˢ Ioo (-1) 1), ((hG i).isOpen_image (isOpen_Ioo.prod isOpen_Ioo)
      fun p hp => abs_lt.2 hp.2).mem_nhds (mem_image_of_mem _ ⟨⟨hsl, hsr⟩, h0'⟩), ?_⟩
  · rintro _ (⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ | h | ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩)
    · exact hnot x ⟨hx.1, hx.2.trans hsr⟩ hx.2.ne t (abs_lt.2 ht)
    · exact hVZ h
    · exact hnot x ⟨hsl.trans hx.1, hx.2⟩ hx.1.ne' t (abs_lt.2 ht)
  · rintro _ ⟨⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, hz⟩
    rcases lt_trichotomy x (s i) with h | rfl | h
    · exact Or.inl (mem_image_of_mem _ ⟨⟨hx.1, h⟩, ht⟩)
    · exact absurd (hsub i ((hmem i hne _ hx t (abs_lt.2 ht) i).2 ⟨rfl, rfl⟩)) hz
    · exact Or.inr (Or.inr (mem_image_of_mem _ ⟨⟨h, hx.2⟩, ht⟩))

end FurtherProofs.ContactClass

end
