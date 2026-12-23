/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.Links3.Kuperberg.CodeCrossings
import Canon.Lemmas.Links3.Proofs.Kuperberg.CrossingCode
import Canon.Lemmas.Links3.Proofs.Kuperberg.NormalCollar
import Canon.Lemmas.Links3.Proofs.Kuperberg.NormalCrossing
import Canon.Lemmas.Manifold3.CrossingSign
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.ReadOff
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode.ListPairwiseLt
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting

/-!
# Codes of Heegaard diagrams on a surface and in a manifold

The proofs read Kuperberg's lists and signs off a Heegaard diagram on an oriented surface, with
smooth circles and crossing charts.  The official crossing code belongs to continuous circles in an
oriented 3-manifold, and its signs are seen in the manifold.  When the diagram is a diagram of the
manifold, the two kinds of code are the same.

## Main results

* `Published3.Links.DiagramCode.isKuperbergCode_iff`: the codes of a diagram are the official codes
  of its circles in the manifold.
-/

open Set Filter Function Module Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Published3.Links.DiagramCode

open Canon Floer.Heegaard Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {Hd : PointedHeegaardDiagram} {T : ClosedOrientedManifold 3}
  {ι : Hd.surface → T.carrier} {U V : Set T.carrier}

/-- Disjoint simple closed curves are one embedding. -/
theorem isEmbedding_uncurry {M : Type*} [TopologicalSpace M] [T2Space M] {m : ℕ}
    {α : Fin m → Circle → M} (hα : ∀ i, IsEmbedding (α i))
    (hd : Pairwise fun i i' => Disjoint (range (α i)) (range (α i'))) :
    IsEmbedding (uncurry α) := by
  refine (Continuous.isClosedEmbedding (continuous_prod_of_discrete_left.2 fun i =>
    (hα i).continuous) ?_).isEmbedding
  rintro ⟨i, z⟩ ⟨j, w⟩ (h : α i z = α j w)
  obtain rfl : i = j := by_contra fun hij =>
    disjoint_left.1 (hd hij) (mem_range_self z) (h ▸ mem_range_self w)
  exact congrArg _ ((hα i).injective h)

/-- With one base point, the complement of the circles of one family is connected. -/
theorem isConnected_compl_of_unique {S : Type*} [TopologicalSpace S] {A : Set S} {k : ℕ}
    (hk : k = 1) {w : Fin k → S} (hw : ∀ i, w i ∈ Aᶜ)
    (h : ∀ z ∈ Aᶜ, ∃! i, w i ∈ connectedComponentIn Aᶜ z) : IsConnected Aᶜ := by
  subst hk
  refine ⟨⟨w 0, hw 0⟩, isPreconnected_of_forall (w 0) fun z hz => ?_⟩
  obtain ⟨i, hi, -⟩ := h z hz
  rw [Subsingleton.elim i 0] at hi
  exact ⟨_, connectedComponentIn_subset _ _, hi, mem_connectedComponentIn hz,
    isPreconnected_connectedComponentIn⟩

/-- The embedded circles of a diagram with one base point, in any parametrisation, form a minimal
Heegaard diagram. -/
theorem isHeegaardDiagram (h : Hd.IsOrientedEmbedding T ι U V) (hk : Hd.numBasepoints = 1)
    {α β : Fin (Hd.genus + Hd.numBasepoints - 1) → Circle → T.carrier}
    (hα : ∀ i, IsEmbedding (α i)) (hβ : ∀ i, IsEmbedding (β i))
    (hαr : ∀ i, range (α i) = ι '' Hd.curves.alpha i)
    (hβr : ∀ i, range (β i) = ι '' Hd.curves.beta i) :
    IsEmbedding (uncurry α) ∧ IsEmbedding (uncurry β) ∧ range (uncurry α) ⊆ U ∩ V ∧
      range (uncurry β) ⊆ U ∩ V ∧ ∃ s t, IsHeegaardDiagram Hd.genus U V (α ∘ s) (β ∘ t) := by
  obtain ⟨hι, hs, hr, hlow, hhigh, -⟩ := h
  have hιi := hι.isEmbedding.injective
  have hαs : ∀ i, range (α i) ⊆ U ∩ V := fun i => by
    rw [hαr, ← hr]
    exact image_subset_range _ _
  have hβs : ∀ i, range (β i) ⊆ U ∩ V := fun i => by
    rw [hβr, ← hr]
    exact image_subset_range _ _
  have hαd : Pairwise fun i i' => Disjoint (range (α i)) (range (α i')) := fun i i' hi => by
    simp only [hαr]
    exact (disjoint_image_iff hιi).2 (Hd.alpha_disjoint hi)
  have hβd : Pairwise fun i i' => Disjoint (range (β i)) (range (β i')) := fun i i' hi => by
    simp only [hβr]
    exact (disjoint_image_iff hιi).2 (Hd.beta_disjoint hi)
  have hg : Hd.genus = Hd.genus + Hd.numBasepoints - 1 := by omega
  have hc : ∀ {c : Fin (Hd.genus + Hd.numBasepoints - 1) → Set Hd.surface}
      {γ : Fin (Hd.genus + Hd.numBasepoints - 1) → Circle → T.carrier},
      (∀ i, range (γ i) = ι '' c i) → IsConnected (⋃ i, c i)ᶜ →
      IsConnected ((U ∩ V) \ ⋃ i, range (γ (Fin.cast hg i))) := fun {c γ} hγ hc => by
    have h1 : ⋃ i, range (γ (Fin.cast hg i)) = ι '' ⋃ i, c i := by
      refine ((finCongr hg).surjective.iUnion_comp fun i => range (γ i)).trans ?_
      rw [image_iUnion]
      exact iUnion_congr hγ
    rw [h1, ← hr, ← image_univ, ← image_sdiff hιi, ← compl_eq_univ_sdiff]
    exact hc.image ι hι.isEmbedding.continuous.continuousOn
  refine ⟨isEmbedding_uncurry hα hαd, isEmbedding_uncurry hβ hβd, ?_, ?_, Fin.cast hg, Fin.cast hg,
    { isHeegaardSplitting := Bridge.isHeegaardSplitting_ofOther hs
      lower_isEmbedding := fun i => hα _
      upper_isEmbedding := fun i => hβ _
      lower_subset := fun i => hαs _
      upper_subset := fun i => hβs _
      lower_disjoint := fun i i' h => hαd ((finCongr hg).injective.ne h)
      upper_disjoint := fun i i' h => hβd ((finCongr hg).injective.ne h)
      lower_bounds := fun i => ?_
      upper_bounds := fun i => ?_
      lower_connected := hc hαr (isConnected_compl_of_unique hk
        (fun i h => Hd.base_mem_complement i (.inl h)) Hd.existsUnique_base_alpha)
      upper_connected := hc hβr (isConnected_compl_of_unique hk
        (fun i h => Hd.base_mem_complement i (.inr h)) Hd.existsUnique_base_beta) }⟩
  · rintro _ ⟨⟨i, z⟩, rfl⟩
    exact hαs i (mem_range_self z)
  · rintro _ ⟨⟨i, z⟩, rfl⟩
    exact hβs i (mem_range_self z)
  · obtain ⟨D, hD, hDU, hDF, hDb⟩ :=
      exists_disc_of_boundsDiscSystem hlow _ (hα _) (hαr (Fin.cast hg i))
    exact ⟨D, hD, hDU, fun z => Iff.trans
      ⟨fun h => ⟨hDU (mem_range_self z), h⟩, fun h => h.2⟩ (hDF z), hDb⟩
  · obtain ⟨D, hD, hDU, hDF, hDb⟩ :=
      exists_disc_of_boundsDiscSystem hhigh _ (hβ _) (hβr (Fin.cast hg i))
    exact ⟨D, hD, hDU, fun z => Iff.trans
      ⟨fun h => ⟨h, hDU (mem_range_self z)⟩, fun h => h.1⟩ (hDF z), hDb⟩

/-- Every parametrisation of an embedded smooth circle is a smooth one after an increasing change of
the angle that keeps the base point. -/
theorem exists_smooth_parametrisation {S M : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] (oS : ManifoldOrientation (𝓡 2) S)
    [TopologicalSpace M] [T2Space M] {ι : S → M} (hι : IsEmbedding ι) {f : Circle → S}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f) {α : Circle → M} (hα : IsEmbedding α)
    (hr : range α = ι '' range f) :
    ∃ a : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a ∧ range a = range f ∧
      ∃ F : ℝ ≃o ℝ, F 0 = 0 ∧ F (2 * π) = 2 * π ∧
        ∀ θ, α (Circle.exp θ) = ι (a (Circle.exp (F θ))) := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have hexp : ∀ {γ : Circle → M} (_ : Injective γ) (s t : ℝ),
      γ (Circle.exp s) = γ (Circle.exp t) → ∃ k : ℤ, s - t = k * (2 * π) := fun hγ s t h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hγ h)
    exact ⟨k, by rw [hk]; ring⟩
  have hfι : IsEmbedding (ι ∘ f) := hι.comp hf.isEmbedding
  obtain ⟨ε, θ, hθ, hαθ⟩ := Circle.exists_orderIso_flip_of_range_eq
    (a := fun t => α (Circle.exp t)) (b := fun t => ι (f (Circle.exp t)))
    (hα.continuous.comp Circle.exp.continuous) (hfι.continuous.comp Circle.exp.continuous)
    (fun t => by simp) (fun t => by simp) (hexp hα.injective) (hexp hfι.injective) (by
      have h1 : range (fun t => α (Circle.exp t)) = range α := Circle.exp_surjective.range_comp α
      have h2 : range (fun t => ι (f (Circle.exp t))) = range (ι ∘ f) :=
        Circle.exp_surjective.range_comp (ι ∘ f)
      rw [h1, h2, hr, range_comp])
  set u : ℝ → ℝ := fun t => Knot.Link.flip ε (t + θ 0 / (2 * π)) with hu
  have huc : SimpleClosedCurve.IsParameterChange u := by
    cases ε
    · exact ⟨contDiff_id.add contDiff_const, fun t => by simp [hu, Knot.Link.flip], 1, .inl rfl,
        fun t => by simp only [hu, Knot.Link.flip_false]; push_cast; ring⟩
    · exact ⟨(contDiff_id.add contDiff_const).neg, fun t => by simp [hu, Knot.Link.flip], -1,
        .inr rfl, fun t => by simp only [hu, Knot.Link.flip_true]; push_cast; ring⟩
  obtain ⟨a, ha, hau⟩ :=
    ((SimpleClosedCurve.ofCircle f hf).reparam u huc).exists_isSmoothEmbedding_circle oS
  refine ⟨a, ha, ?_, θ.trans (OrderIso.addRight (-θ 0)), by simp, ?_, fun t => ?_⟩
  · rw [← SimpleClosedCurve.range_ofCircle hf, ← SimpleClosedCurve.range_reparam _ huc]
    have h1 : range (fun t : ℝ => a (Circle.exp (2 * π * t))) = range a :=
      (Circle.exp_surjective.comp (mul_left_surjective₀ hπ)).range_comp a
    rw [← h1]
    exact congrArg range (funext hau)
  · have h1 := hθ 0
    rw [zero_add] at h1
    simp [h1]
  · have h1 := hau ((θ t - θ 0) / (2 * π))
    rw [mul_div_cancel₀ _ hπ] at h1
    refine (hαθ t).trans (congrArg ι ?_)
    refine Eq.trans ?_ h1.symm
    show f _ = f (Circle.exp (2 * π * u ((θ t - θ 0) / (2 * π))))
    congr 2
    simp only [hu, ← add_div, sub_add_cancel]
    cases ε <;> simp only [Knot.Link.flip_true, Knot.Link.flip_false] <;> field_simp

/-- A change of the angle along a circle, seen near a point. -/
theorem eventually_exists_angle {S M : Type*} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] {ι : S → M} {G : S × ℝ → M} {a : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a) {α : Circle → M} {F : ℝ ≃o ℝ}
    (hF : ∀ θ, α (Circle.exp θ) = ι (a (Circle.exp (F θ)))) {s : ℝ}
    (hG : ∀ᶠ q in 𝓝 (a (Circle.exp (F s))), G (q, 0) = ι q) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∃ θ : ℝ, |θ| < π ∧ 0 ≤ u * θ ∧
      G (SimpleClosedCurve.ofCircle a ha (F s / (2 * π) + u), 0) =
        α (Circle.exp s * Circle.exp θ) := by
  have hπ : 2 * π ≠ 0 := by positivity
  have hx : ∀ u : ℝ, 2 * π * (F s / (2 * π) + u) = F s + 2 * π * u := fun u => by field_simp
  have h1 : Tendsto (fun u : ℝ => F.symm (F s + 2 * π * u) - s) (𝓝 0) (𝓝 0) :=
    ((F.symm.continuous.comp (by fun_prop)).sub continuous_const).tendsto' 0 0 (by simp)
  have h2 : Tendsto (fun u : ℝ => a (Circle.exp (F s + 2 * π * u))) (𝓝 0)
      (𝓝 (a (Circle.exp (F s)))) :=
    (ha.isEmbedding.continuous.comp (Circle.exp.continuous.comp (by fun_prop))).tendsto' 0 _
      (by simp)
  filter_upwards [h1.eventually (Metric.ball_mem_nhds 0 Real.pi_pos), h2.eventually hG]
    with u hu hGu
  refine ⟨F.symm (F s + 2 * π * u) - s, by simpa using hu, ?_, ?_⟩
  · rcases le_total 0 u with h0 | h0
    · refine mul_nonneg h0 (sub_nonneg.2 ?_)
      rw [OrderIso.le_symm_apply]
      have : 0 ≤ 2 * π * u := by positivity
      linarith
    · refine mul_nonneg_of_nonpos_of_nonpos h0 (sub_nonpos.2 ?_)
      rw [OrderIso.symm_apply_le]
      have : 2 * π * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      linarith
  · rw [← Circle.exp_add, add_sub_cancel, hF, F.apply_symm_apply,
      SimpleClosedCurve.ofCircle_apply, hx, hGu]

/-- The circles of an embedded Heegaard diagram cross in the manifold with the signs of the frames
of their velocities, in any parametrisations with the same directions. -/
theorem isHeegaardCrossing_of_parametrisation (h : Hd.IsOrientedEmbedding T ι U V)
    {a b : Circle → Hd.surface} (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b)
    (hab : (SimpleClosedCurve.ofCircle a ha).IsTransverse (SimpleClosedCurve.ofCircle b hb))
    {α β : Circle → T.carrier} (hα : IsEmbedding α) (hβ : IsEmbedding β) {F F' : ℝ ≃o ℝ}
    (hF : ∀ θ, α (Circle.exp θ) = ι (a (Circle.exp (F θ))))
    (hF' : ∀ θ, β (Circle.exp θ) = ι (b (Circle.exp (F' θ)))) {s t : ℝ}
    (hst : a (Circle.exp (F s)) = b (Circle.exp (F' t))) {ε : ℤˣ}
    (hε : ε = 1 ↔ IsPositiveFrame
      (Hd.orientation.orient (SimpleClosedCurve.ofCircle a ha (F s / (2 * π))))
      (![(SimpleClosedCurve.ofCircle a ha).velocity (F s / (2 * π)),
        (SimpleClosedCurve.ofCircle b hb).velocity (F' t / (2 * π))] ∘
        Fin.cast finrank_euclideanSpace_fin)) :
    IsHeegaardCrossing (Manifold.Orientation.ofOther T.orientation) U V α β (Circle.exp s)
      (Circle.exp t) ε := by
  obtain ⟨G, hG, hGo, hG0, hGs⟩ := exists_localCollar h (a (Circle.exp (F s)))
  have hx : SimpleClosedCurve.ofCircle a ha (F s / (2 * π)) = a (Circle.exp (F s)) := by
    rw [SimpleClosedCurve.ofCircle_apply, circleExp_two_pi_mul_div]
  have hy : SimpleClosedCurve.ofCircle b hb (F' t / (2 * π)) = b (Circle.exp (F' t)) := by
    rw [SimpleClosedCurve.ofCircle_apply, circleExp_two_pi_mul_div]
  have hr : ∀ {γ : Circle → T.carrier} {c : Circle → Hd.surface} {F : ℝ → ℝ},
      (∀ θ, γ (Circle.exp θ) = ι (c (Circle.exp (F θ)))) → range γ ⊆ U ∩ V := by
    rintro γ c F hF _ ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [hF, ← h.2.2.1]
    exact mem_range_self _
  rw [← hx] at hG hGo hGs
  refine isHeegaardCrossing_of_localCollar (Bridge.isHeegaardSplitting_ofOther h.2.1) hab
    (hx.trans (hst.trans hy.symm)) hG hGo (hGs.mono fun _ h => h.1) (hGs.mono fun _ h => h.2) hε
    hα hβ (hr hF) (hr hF') (eventually_exists_angle ha hF hG0)
    (eventually_exists_angle hb hF' (hst ▸ hG0)) ?_ ?_
  · rw [hx, hG0.self_of_nhds, hF]
  · rw [hy, ← hst, hG0.self_of_nhds, hF', hst]

variable {n : ℕ} {upper lower : Fin (Hd.genus + Hd.numBasepoints - 1) → List (Fin n)}
  {isPositive : Fin n → Bool}

/-- The lists read off an oriented diagram are the official code of its embedded circles. -/
theorem exists_isCodeOf (h : Hd.IsOrientedEmbedding T ι U V) (hk : Hd.numBasepoints = 1)
    (hC : IsKuperbergCode Hd upper lower isPositive) :
    ∃ C : CrossingCode (Hd.genus + Hd.numBasepoints - 1) (Hd.genus + Hd.numBasepoints - 1) (Fin n),
      C.upper = upper ∧ C.lower = lower ∧ (∀ x, isPositive x ↔ C.sign x = 1) ∧
      ∃ α β : Fin (Hd.genus + Hd.numBasepoints - 1) → Circle → T.carrier,
        (∀ i, range (α i) = ι '' Hd.curves.alpha i) ∧
        (∀ i, range (β i) = ι '' Hd.curves.beta i) ∧
        C.IsCodeOf (Manifold.Orientation.ofOther T.orientation) Hd.genus U V α β := by
  obtain ⟨point, b, a, tu, tl, hR⟩ := hC
  have hcode := hR.isCrossingCode
  have hs : (⟨upper, lower, isPositive⟩ : Canon.CrossingCode _ _ n).IsSimple := hcode.isSimple
  have hC1 : ∀ x, isPositive x ↔ (CrossingCodes.ofSimple _ hs).sign x = 1 := fun x => by
    show _ ↔ (bif isPositive x then (1 : ℤˣ) else -1) = 1
    cases isPositive x <;> decide
  refine ⟨CrossingCodes.ofSimple _ hs, rfl, rfl, hC1, ?_⟩
  obtain ⟨hb, ha, hang, hmu, hml, hpu, hpl, hu, hl, -⟩ := id hR
  -- base points off the crossings
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, (∀ x, tu x + δ < 2 * π ∧ tl x + δ < 2 * π) ∧ 0 < δ := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, tu x + δ < 2 * π ∧ tl x + δ < 2 * π := by
      refine eventually_all.2 fun x => nhdsWithin_le_nhds ?_
      have h2 : ∀ r < 2 * π, ∀ᶠ δ in 𝓝 (0 : ℝ), r + δ < 2 * π := fun r hr =>
        ((continuous_const.add continuous_id).tendsto' 0 r (by simp)).eventually_lt_const hr
      exact (h2 _ (hang x).1.2).and (h2 _ (hang x).2.2)
    exact (h1.and self_mem_nhdsWithin).exists
  let F : ℝ ≃o ℝ := OrderIso.addRight (-δ)
  have hF : ∀ (c : Circle → Hd.surface) (θ : ℝ),
      ι (c (Circle.exp (-δ) * Circle.exp θ)) = ι (c (Circle.exp (F θ))) := fun c θ => by
    rw [← Circle.exp_add, add_comm]
    rfl
  have hFδ : ∀ r, F (r + δ) = r := fun r => add_neg_cancel_right r δ
  have hιi := h.1.isEmbedding.injective
  have hemb : ∀ {c : Circle → Hd.surface} (_ : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c),
      IsEmbedding fun z => ι (c (Circle.exp (-δ) * z)) := fun hc =>
    (h.1.isEmbedding.comp hc.isEmbedding).comp (Homeomorph.mulLeft _).isEmbedding
  have hrange : ∀ c : Circle → Hd.surface,
      range (fun z => ι (c (Circle.exp (-δ) * z))) = ι '' range c := fun c => by
    rw [← range_comp]
    exact (Homeomorph.mulLeft (Circle.exp (-δ))).surjective.range_comp (ι ∘ c)
  have hαr : ∀ i, range (fun z => ι (a i (Circle.exp (-δ) * z))) = ι '' Hd.curves.alpha i :=
    fun i => (hrange _).trans (congrArg _ (ha i).2)
  have hβr : ∀ i, range (fun z => ι (b i (Circle.exp (-δ) * z))) = ι '' Hd.curves.beta i :=
    fun i => (hrange _).trans (congrArg _ (hb i).2)
  refine ⟨fun i z => ι (a i (Circle.exp (-δ) * z)), fun i z => ι (b i (Circle.exp (-δ) * z)),
    hαr, hβr, CrossingCode.isCodeOf_of_crossings
      (isHeegaardDiagram h hk (fun i => hemb (ha i).1) (fun i => hemb (hb i).1) hαr hβr)
      ⟨fun x => tl x + δ, fun x => tu x + δ, fun x => ⟨⟨?_, (hδ x).2⟩, ⟨?_, (hδ x).1⟩⟩, fun i => ?_,
        fun i => ?_, fun i j x hi hj => ?_, fun i j u v huv => ?_⟩⟩
  · exact add_pos_of_nonneg_of_pos (hang x).2.1 hδ0
  · exact add_pos_of_nonneg_of_pos (hang x).1.1 hδ0
  · exact (hpl i).imp fun h => add_lt_add_left h δ
  · exact (hpu i).imp fun h => add_lt_add_left h δ
  · refine isHeegaardCrossing_of_parametrisation h (ha i).1 (hb j).1
      (isTransverse_of_crossingChart Hd.isTransverse _ _
        (by rw [SimpleClosedCurve.range_ofCircle, (ha i).2]; exact subset_iUnion _ i)
        (by rw [SimpleClosedCurve.range_ofCircle, (hb j).2]; exact subset_iUnion _ j))
      (hemb (ha i).1) (hemb (hb j).1) (hF _) (hF _) ?_ ?_
    · rw [hFδ, hFδ, hl i x hi, hu j x hj]
    · rw [hFδ, hFδ, ← hC1]
      exact hcode.isPositive_iff j i x hj hi
  · have h1 : a i (Circle.exp (-δ) * u) = b j (Circle.exp (-δ) * v) := hιi huv
    have hza : a i (Circle.exp (-δ) * u) ∈ Hd.curves.alpha i := (ha i).2 ▸ mem_range_self _
    have hzb : a i (Circle.exp (-δ) * u) ∈ Hd.curves.beta j := by
      rw [h1, ← (hb j).2]
      exact mem_range_self _
    obtain ⟨x, hx⟩ := point.surjective ⟨_, mem_iUnion.2 ⟨i, hza⟩, mem_iUnion.2 ⟨j, hzb⟩⟩
    have hx' : (point x : Hd.surface) = a i (Circle.exp (-δ) * u) := congrArg Subtype.val hx
    have hi : x ∈ lower i := (hml i x).2 (hx' ▸ hza)
    refine ⟨x, hi, (hmu j x).2 (hx' ▸ hzb), ?_⟩
    have h2 := (ha i).1.isEmbedding.injective ((hl i x hi).trans hx')
    rw [Circle.exp_add, h2, mul_comm, ← mul_assoc, ← Circle.exp_add]
    simp

/-- An official code of the embedded circles of an oriented diagram, in any parametrisations, is
read off the diagram. -/
theorem isKuperbergCode_of_isCodeOf (h : Hd.IsOrientedEmbedding T ι U V)
    {C : CrossingCode (Hd.genus + Hd.numBasepoints - 1) (Hd.genus + Hd.numBasepoints - 1) (Fin n)}
    (hs : ∀ x, isPositive x ↔ C.sign x = 1)
    {α β : Fin (Hd.genus + Hd.numBasepoints - 1) → Circle → T.carrier}
    (hαr : ∀ i, range (α i) = ι '' Hd.curves.alpha i)
    (hβr : ∀ i, range (β i) = ι '' Hd.curves.beta i)
    (hC : C.IsCodeOf (Manifold.Orientation.ofOther T.orientation) Hd.genus U V α β) :
    IsKuperbergCode Hd C.upper C.lower isPositive := by
  obtain ⟨⟨hαe, hβe, -, -, -⟩, s, t, hst, hl, hu, hx, hall⟩ := hC
  have hα : ∀ i, IsEmbedding (α i) := fun i => hαe.comp (isEmbedding_prodMkRight i)
  have hβ : ∀ i, IsEmbedding (β i) := fun i => hβe.comp (isEmbedding_prodMkRight i)
  choose f hf hfr using Hd.alpha_circle
  choose f' hf' hfr' using Hd.beta_circle
  choose a ha har F hF0 hFπ hF using fun i => exists_smooth_parametrisation Hd.orientation
    h.1.isEmbedding (hf i) (hα i) (by rw [hαr, hfr])
  choose b hb hbr F' hF0' hFπ' hF' using fun i => exists_smooth_parametrisation Hd.orientation
    h.1.isEmbedding (hf' i) (hβ i) (by rw [hβr, hfr'])
  have hI := CrossingCodes.existsUnique_of_nodup_flatten C.nodup_lower C.exists_lower
  have hJ := CrossingCodes.existsUnique_of_nodup_flatten C.nodup_upper C.exists_upper
  choose I hI hIu using hI
  choose J hJ hJu using hJ
  have hιi := h.1.isEmbedding.injective
  have hπ : 0 < 2 * π := by positivity
  have hmem : ∀ {G : ℝ ≃o ℝ} (_ : G 0 = 0) (_ : G (2 * π) = 2 * π) {r : ℝ} (_ : r ∈ Ioo 0 (2 * π)),
      G r / (2 * π) ∈ Ioo (0 : ℝ) 1 := fun {G} h0 h1 {r} hr =>
    ⟨div_pos (h0 ▸ G.strictMono hr.1) hπ, (div_lt_one hπ).2 ((G.strictMono hr.2).trans_eq h1)⟩
  -- a crossing is a common point
  have hpt : ∀ x, a (I x) (Circle.exp (F (I x) (s x))) = b (J x) (Circle.exp (F' (J x) (t x))) :=
    fun x => hιi (by
      obtain ⟨-, -, -, -, -, ψ, -, -, -, h1, h2, -⟩ := hx (I x) (J x) x (hI x) (hJ x)
      rw [← hF, ← hF', ← h1, ← h2])
  refine Kuperberg.IsCrossingCode.isKuperbergCode ha hb (fun j => (har j).trans (hfr j))
    (fun i => (hbr i).trans (hfr' i)) (tA := fun x => F (I x) (s x) / (2 * π))
    (tB := fun x => F' (J x) (t x) / (2 * π))
    { mem_Ico := fun x => ⟨Ioo_subset_Ico_self (hmem (hF0 _) (hFπ _) (hst x).1),
        Ioo_subset_Ico_self (hmem (hF0' _) (hFπ' _) (hst x).2)⟩
      existsUnique_upper := fun x => ⟨J x, hJ x, hJu x⟩
      existsUnique_lower := fun x => ⟨I x, hI x, hIu x⟩
      pairwise_upper := fun i => ?_
      pairwise_lower := fun i => ?_
      eq_point := fun i j x hi hj => ?_
      existsUnique_crossing := fun i j r hr q hq hrq => ?_
      isPositive_iff := fun i j x hi hj => ?_ }
  · refine (hu i).imp_of_mem fun {x y} hx hy hxy => ?_
    rw [← hJu x i hx, ← hJu y i hy]
    exact div_lt_div_of_pos_right ((F' i).strictMono hxy) hπ
  · refine (hl i).imp_of_mem fun {x y} hx hy hxy => ?_
    rw [← hIu x i hx, ← hIu y i hy]
    exact div_lt_div_of_pos_right ((F i).strictMono hxy) hπ
  · obtain rfl := hJu x i hi
    obtain rfl := hIu x j hj
    simp only [SimpleClosedCurve.ofCircle_apply, circleExp_two_pi_mul_div]
    exact (hpt x).symm
  · simp only [SimpleClosedCurve.ofCircle_apply] at hrq
    have h1 : α j (Circle.exp ((F j).symm (2 * π * q))) =
        β i (Circle.exp ((F' i).symm (2 * π * r))) := by
      rw [hF, hF', (F j).apply_symm_apply, (F' i).apply_symm_apply, hrq]
    obtain ⟨x, hxj, hxi, hsx⟩ := hall j i _ _ h1
    obtain rfl := hJu x i hxi
    obtain rfl := hIu x j hxj
    have h2 : a (I x) (Circle.exp (F (I x) (s x))) = a (I x) (Circle.exp (2 * π * q)) := hιi (by
      rw [← hF, hsx, hF, (F (I x)).apply_symm_apply])
    have hq' : F (I x) (s x) / (2 * π) = q := by
      refine eq_of_circleExp_two_pi (Ioo_subset_Ico_self (hmem (hF0 _) (hFπ _) (hst x).1)) hq ?_
      rw [circleExp_two_pi_mul_div, (ha (I x)).isEmbedding.injective h2]
    have hr' : F' (J x) (t x) / (2 * π) = r := by
      refine eq_of_circleExp_two_pi (Ioo_subset_Ico_self (hmem (hF0' _) (hFπ' _) (hst x).2)) hr ?_
      rw [circleExp_two_pi_mul_div]
      exact (hb (J x)).isEmbedding.injective ((hpt x).symm.trans (h2.trans hrq.symm))
    refine ⟨x, ⟨hxi, hxj, hr', hq'⟩, fun y hy => ?_⟩
    obtain ⟨-, hyj, -, hyq⟩ := hy
    have h3 : s y = s x := (F (I x)).injective (by
      rw [← hIu y (I x) hyj] at hyq
      exact (div_left_inj' hπ.ne').1 (hyq.trans hq'.symm))
    have : Std.Symm fun x y : Fin n => s x = s y → x = y := ⟨fun x y h e => (h e.symm).symm⟩
    exact List.Pairwise.forall_of_forall (R := fun x y => s x = s y → x = y)
      (fun _ _ _ => rfl) ((hl (I x)).imp fun h e => (h.ne e).elim) hyj hxj h3
  · obtain rfl := hJu x i hi
    obtain rfl := hIu x j hj
    set P := IsPositiveFrame (Hd.orientation.orient
      (SimpleClosedCurve.ofCircle (a (I x)) (ha _) (F (I x) (s x) / (2 * π))))
      (![(SimpleClosedCurve.ofCircle (a (I x)) (ha _)).velocity (F (I x) (s x) / (2 * π)),
        (SimpleClosedCurve.ofCircle (b (J x)) (hb _)).velocity (F' (J x) (t x) / (2 * π))] ∘
        Fin.cast finrank_euclideanSpace_fin)
    obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ε = 1 ↔ P := by
      by_cases hP : P
      exacts [⟨1, by simp [hP]⟩, ⟨-1, by simp [hP]⟩]
    have h1 := isHeegaardCrossing_of_parametrisation h (ha (I x)) (hb (J x))
      (isTransverse_of_crossingChart Hd.isTransverse _ _
        (by rw [SimpleClosedCurve.range_ofCircle, har, hfr]; exact subset_iUnion _ (I x))
        (by rw [SimpleClosedCurve.range_ofCircle, hbr, hfr']; exact subset_iUnion _ (J x)))
      (hα _) (hβ _) (hF _) (hF' _) (hpt x) hε
    rw [hs, IsHeegaardCrossing.sign_eq (hx _ _ x hj hi) h1, hε]

/-- The lists and signs read off an oriented Heegaard diagram with one base point are the official
crossing codes of its circles in the manifold. -/
theorem isKuperbergCode_iff (h : Hd.IsOrientedEmbedding T ι U V) (hk : Hd.numBasepoints = 1) :
    IsKuperbergCode Hd upper lower isPositive ↔
      ∃ C : CrossingCode (Hd.genus + Hd.numBasepoints - 1) (Hd.genus + Hd.numBasepoints - 1)
          (Fin n),
        C.upper = upper ∧ C.lower = lower ∧ (∀ x, isPositive x ↔ C.sign x = 1) ∧
        ∃ α β : Fin (Hd.genus + Hd.numBasepoints - 1) → Circle → T.carrier,
          (∀ i, range (α i) = ι '' Hd.curves.alpha i) ∧
          (∀ i, range (β i) = ι '' Hd.curves.beta i) ∧
          C.IsCodeOf (Manifold.Orientation.ofOther T.orientation) Hd.genus U V α β := by
  refine ⟨exists_isCodeOf h hk, ?_⟩
  rintro ⟨C, rfl, rfl, hs, α, β, hα, hβ, hC⟩
  exact isKuperbergCode_of_isCodeOf h hs hα hβ hC

end Published3.Links.DiagramCode
