/-
The Gauss linking integral of a band sum of two closed curves.
-/
import Canon.Lemmas.Knot.LinkingPotential
import Canon.Lemmas.Knot.SphereLinkingChart
import Canon.Lemmas.Kirby.BandSumArcs

/-!
# Linking with a band sum

Let `K` be a band sum of two disjoint simple closed curves `K₁` and `K₂` of Euclidean 3-space
along an embedded square, running along both of them in their directions, and let `C` be a closed
curve that misses `K₁`, `K₂` and the square.  Then the Gauss linking integral of `C` and `K` is
the sum of those of `C` and `K₁` and of `C` and `K₂` (`Kirby.linkingIntegral_bandSum`): in the
complement of `C` the band sum is homologous to the sum of the two curves.

For links this says that linking numbers add under band sums, in `ℝ³`
(`Kirby.linkingNumber_bandSum`) and in the 3-sphere (`Kirby.sphereLinkingNumber_bandSum`); the case
of the sphere is reduced to `ℝ³` by a stereographic projection from a point that the curves and the
band miss.

The hypotheses are stated for the parametrizations and their images only, without the definitions
of bands and band sums, so that the result can be used to test them.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Kirby

/-- **The Gauss linking integral is additive under band sums.** Let `K`, `K₁`, `K₂` be closed
continuously differentiable curves of period `2π` in Euclidean 3-space that are injective modulo
`2π`, with `K₁` and `K₂` disjoint, and let `b` be continuous and injective on the unit square `Q`,
with the edge `{0} × [0, 1]` on `K₁` and the edge `{1} × [0, 1]` on `K₂`.  Suppose that `K` lies in
the union of `K₁`, `K₂` and `b Q`, that it contains `K₁` and `K₂` except for the images of
`{0} × (0, 1)` and `{1} × (0, 1)`, and that it runs along `K₁` and `K₂` in their directions:
whenever `K ∘ μ = K₁ ∘ ν` on `[0, 1]` with `ν` strictly increasing, `μ 0 ≤ μ 1`, and likewise for
`K₂`.  Then for every closed continuously differentiable curve `C` of period `2π` that misses
`K₁`, `K₂` and `b Q`, the Gauss linking integral of `C` and `K` is the sum of those of `C` and
`K₁` and of `C` and `K₂`. -/
theorem linkingIntegral_bandSum {C K K₁ K₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ 1 C)
    (hCp : Function.Periodic C (2 * Real.pi)) (hK : ContDiff ℝ 1 K)
    (hKp : Function.Periodic K (2 * Real.pi))
    (hKi : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hK₁ : ContDiff ℝ 1 K₁)
    (hK₁p : Function.Periodic K₁ (2 * Real.pi))
    (hK₁i : ∀ s t, K₁ s = K₁ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hK₂ : ContDiff ℝ 1 K₂)
    (hK₂p : Function.Periodic K₂ (2 * Real.pi))
    (hK₂i : ∀ s t, K₂ s = K₂ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hb : ContinuousOn b (Icc 0 1)) (hbi : InjOn b (Icc 0 1))
    (hb₁ : ∀ t ∈ Icc (0 : ℝ) 1, b (0, t) ∈ range K₁)
    (hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, b (1, t) ∈ range K₂) (hdisj : Disjoint (range K₁) (range K₂))
    (hsub : range K ⊆ range K₁ ∪ b '' Icc 0 1 ∪ range K₂)
    (h₁ : range K₁ \ b '' {q | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} ⊆ range K)
    (h₂ : range K₂ \ b '' {q | q.1 = 1 ∧ q.2 ∈ Ioo 0 1} ⊆ range K)
    (hd₁ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₁ (ν t)) → μ 0 ≤ μ 1)
    (hd₂ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K₂ (ν t)) → μ 0 ≤ μ 1)
    (hCK₁ : ∀ u t, C u ≠ K₁ t) (hCK₂ : ∀ u t, C u ≠ K₂ t) (hCb : ∀ u, C u ∉ b '' Icc 0 1) :
    Knot.linkingIntegral C K = Knot.linkingIntegral C K₁ + Knot.linkingIntegral C K₂ := by
  obtain ⟨θ₁, θ₂, θ₃, θ₄, s₁, s₂, r₁, r₂, μ₁, ν₁, μ₂, ν₂, ⟨-, h23, -, h41⟩, ⟨-, hs⟩, ⟨-, hr⟩,
      ⟨hμ₁, hν₁, hμν₁, hμ₁0, hμ₁1, hν₁0, hν₁1⟩, ⟨hμ₂, hν₂, hμν₂, hμ₂0, hμ₂1, hν₂0, hν₂1⟩, hB23,
      hB41, hBs, hBr⟩ :=
    exists_arcs_of_bandSum hK.continuous hKp hKi hK₁.continuous hK₁p hK₁i hK₂.continuous hK₂p
      hK₂i hb hbi hb₁ hb₂ hdisj hsub h₁ h₂ hd₁ hd₂
  have hCK : ∀ u t, C u ≠ K t := fun u t h => by
    rcases hsub (mem_range_self t) with (⟨s, hs⟩ | hx) | ⟨s, hs⟩
    · exact hCK₁ u s (h.trans hs.symm)
    · exact hCb u (h ▸ hx)
    · exact hCK₂ u s (h.trans hs.symm)
  exact Knot.linkingIntegral_add_of_arcs hC hCp hK hKp hK₁ hK₁p hK₂ hK₂p isCompact_Icc
    (convex_Icc _ _) ⟨0, left_mem_Icc.2 zero_le_one⟩ hb hbi hCK hCK₁ hCK₂ hCb hμ₁ hν₁ hμν₁ hμ₁0
    hμ₁1 hν₁0 hν₁1 hμ₂ hν₂ hμν₂ hμ₂0 hμ₂1 hν₂0 hν₂1 h23.le hB23 h41.le hB41 hs.le hBs hr.le hBr

/-- **Linking numbers add under band sums, in `ℝ³`.** Let `L`, `L₁`, `L₂` be links of `ℝ³` with
two components and the same second component `C`, and let the first component of `L` be a band
sum of the first components `K₁` of `L₁` and `K₂` of `L₂`: these are disjoint, `b` is continuous
and injective on the unit square `Q`, with the edge `{0} × [0, 1]` on `K₁` and the edge
`{1} × [0, 1]` on `K₂`, the first component `K` of `L` lies in the union of `K₁`, `K₂` and `b Q`,
contains `K₁` and `K₂` except for the images of `{0} × (0, 1)` and `{1} × (0, 1)`, and runs along
`K₁` and `K₂` in their directions.  If `C` misses `b Q`, then the linking number of `L` is the sum
of the linking numbers of `L₁` and `L₂`. -/
theorem linkingNumber_bandSum {L L₁ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hC₁ : L₁ 1 = L 1) (hC₂ : L₂ 1 = L 1)
    (hb : ContinuousOn b (Icc 0 1)) (hbi : InjOn b (Icc 0 1))
    (hb₁ : ∀ t ∈ Icc (0 : ℝ) 1, b (0, t) ∈ range (L₁ 0))
    (hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, b (1, t) ∈ range (L₂ 0))
    (hdisj : Disjoint (range (L₁ 0)) (range (L₂ 0)))
    (hsub : range (L 0) ⊆ range (L₁ 0) ∪ b '' Icc 0 1 ∪ range (L₂ 0))
    (h₁ : range (L₁ 0) \ b '' {q | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} ⊆ range (L 0))
    (h₂ : range (L₂ 0) \ b '' {q | q.1 = 1 ∧ q.2 ∈ Ioo 0 1} ⊆ range (L 0))
    (hd₁ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, L 0 (μ t) = L₁ 0 (ν t)) → μ 0 ≤ μ 1)
    (hd₂ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, L 0 (μ t) = L₂ 0 (ν t)) → μ 0 ≤ μ 1)
    (hCb : ∀ u, L 1 u ∉ b '' Icc 0 1) :
    L.linkingNumber 0 1 = L₁.linkingNumber 0 1 + L₂.linkingNumber 0 1 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have key := linkingIntegral_bandSum (C := L 1) (K := L 0) (K₁ := L₁ 0) (K₂ := L₂ 0) (b := b)
    ((L.contDiff 1).of_le (by simp)) (L.periodic 1) ((L.contDiff 0).of_le (by simp))
    (L.periodic 0) (fun s t h => (L.injective h).2) ((L₁.contDiff 0).of_le (by simp))
    (L₁.periodic 0) (fun s t h => (L₁.injective h).2) ((L₂.contDiff 0).of_le (by simp))
    (L₂.periodic 0) (fun s t h => (L₂.injective h).2) hb hbi hb₁ hb₂ hdisj hsub h₁ h₂ hd₁ hd₂
    (fun u t hut => hne (L₁.injective (by rw [hC₁]; exact hut)).1)
    (fun u t hut => hne (L₂.injective (by rw [hC₂]; exact hut)).1) hCb
  have e := L.linkingNumber_cast hne
  have e₁ := L₁.linkingNumber_cast hne
  have e₂ := L₂.linkingNumber_cast hne
  rw [hC₁] at e₁
  rw [hC₂] at e₂
  rw [L.linkingNumber_symm 0 1, L₁.linkingNumber_symm 0 1, L₂.linkingNumber_symm 0 1]
  have : (L.linkingNumber 1 0 : ℝ) = (L₁.linkingNumber 1 0 : ℝ) + (L₂.linkingNumber 1 0 : ℝ) := by
    rw [e, e₁, e₂, key, add_div]
  exact_mod_cast this

/-- **Linking numbers add under band sums, in the 3-sphere.** Let `L`, `L₁`, `L₂` be links of the
3-sphere with two components and the same second component `C`, and let the first component of
`L` be a band sum of the first components `K₁` of `L₁` and `K₂` of `L₂`: these are disjoint, `b`
is a continuously differentiable map of the plane that is injective on the unit square `Q`, with
the edge `{0} × [0, 1]` on `K₁` and the edge `{1} × [0, 1]` on `K₂`, the first component `K` of `L`
lies in the union of `K₁`, `K₂` and `b Q`, contains `K₁` and `K₂` except for the images of
`{0} × (0, 1)` and `{1} × (0, 1)`, and runs along `K₁` and `K₂` in their directions.  If `C`
misses `b Q`, then the linking number of `L` is the sum of the linking numbers of `L₁` and
`L₂`. -/
theorem sphereLinkingNumber_bandSum
    {L L₁ L₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hC₁ : L₁ 1 = L 1) (hC₂ : L₂ 1 = L 1)
    (hb : ContDiff ℝ 1 fun q => (b q : EuclideanSpace ℝ (Fin 4))) (hbi : InjOn b (Icc 0 1))
    (hb₁ : ∀ t ∈ Icc (0 : ℝ) 1, b (0, t) ∈ range (L₁ 0))
    (hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, b (1, t) ∈ range (L₂ 0))
    (hdisj : Disjoint (range (L₁ 0)) (range (L₂ 0)))
    (hsub : range (L 0) ⊆ range (L₁ 0) ∪ b '' Icc 0 1 ∪ range (L₂ 0))
    (h₁ : range (L₁ 0) \ b '' {q | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} ⊆ range (L 0))
    (h₂ : range (L₂ 0) \ b '' {q | q.1 = 1 ∧ q.2 ∈ Ioo 0 1} ⊆ range (L 0))
    (hd₁ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, L 0 (μ t) = L₁ 0 (ν t)) → μ 0 ≤ μ 1)
    (hd₂ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, L 0 (μ t) = L₂ 0 (ν t)) → μ 0 ≤ μ 1)
    (hCb : ∀ u, L 1 u ∉ b '' Icc 0 1) :
    L.sphereLinkingNumber 0 1 = L₁.sphereLinkingNumber 0 1 + L₂.sphereLinkingNumber 0 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- a point of the sphere off the three links and the band
  let G : Option (Fin 3 × Fin 2) → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun o q =>
    o.elim (b q : EuclideanSpace ℝ (Fin 4))
      fun ai => ((![L, L₁, L₂] ai.1) ai.2 q.1 : EuclideanSpace ℝ (Fin 4))
  have hG : ∀ o, ContDiff ℝ 1 (G o) := by
    rintro (_ | ⟨a, i⟩)
    · exact hb
    · exact (((![L, L₁, L₂] a).contDiff_coe_sphere i).of_le (by simp)).comp contDiff_fst
  obtain ⟨p, φ, -, hpG, hφc, hφi, hφL⟩ := Knot.Link.exists_stereographic_chart hG
  have hbp : ∀ q, (b q : EuclideanSpace ℝ (Fin 4)) ≠ p := fun q h => hpG none ⟨q, h⟩
  have hLp : ∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) ≠ p := fun i t h =>
    hpG (some (0, i)) ⟨(t, 0), h⟩
  have hL₁p : ∀ i t, (L₁ i t : EuclideanSpace ℝ (Fin 4)) ≠ p := fun i t h =>
    hpG (some (1, i)) ⟨(t, 0), h⟩
  have hL₂p : ∀ i t, (L₂ i t : EuclideanSpace ℝ (Fin 4)) ≠ p := fun i t h =>
    hpG (some (2, i)) ⟨(t, 0), h⟩
  obtain ⟨k, hk, hlk⟩ := hφL 2 L hLp
  obtain ⟨k₁, hk₁, hlk₁⟩ := hφL 2 L₁ hL₁p
  obtain ⟨k₂, hk₂, hlk₂⟩ := hφL 2 L₂ hL₂p
  rw [hlk, hlk₁, hlk₂]
  have hbc : Continuous b := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    exact hb.continuous
  refine linkingNumber_bandSum (b := fun q => φ (b q)) (funext fun t => by rw [hk₁, hk, hC₁])
    (funext fun t => by rw [hk₂, hk, hC₂])
    (hφc.comp hbc.continuousOn fun q _ => hbp q)
    (fun q hq q' hq' h => hbi hq hq' (hφi (hbp q) (hbp q') h)) (fun t ht => ?_) (fun t ht => ?_)
    ?_ ?_ ?_ ?_ (fun μ ν hμ hν hνm h => hd₁ μ ν hμ hν hνm fun t ht => ?_)
    (fun μ ν hμ hν hνm h => hd₂ μ ν hμ hν hνm fun t ht => ?_) ?_
  · obtain ⟨s, hs⟩ := hb₁ t ht
    exact ⟨s, by rw [hk₁, hs]⟩
  · obtain ⟨s, hs⟩ := hb₂ t ht
    exact ⟨s, by rw [hk₂, hs]⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨r, hr⟩
    rw [hk₁, hk₂] at hr
    exact Set.disjoint_left.1 hdisj ⟨s, rfl⟩ ⟨r, hφi (hL₂p 0 r) (hL₁p 0 s) hr⟩
  · rintro _ ⟨θ, rfl⟩
    rw [hk]
    rcases hsub ⟨θ, rfl⟩ with (⟨s, hs⟩ | ⟨q, hq, hqe⟩) | ⟨r, hr⟩
    · exact Or.inl (Or.inl ⟨s, by rw [hk₁, hs]⟩)
    · exact Or.inl (Or.inr ⟨q, hq, by rw [← hqe]⟩)
    · exact Or.inr ⟨r, by rw [hk₂, hr]⟩
  · rintro _ ⟨⟨s, rfl⟩, hns⟩
    obtain ⟨θ, hθ⟩ := h₁ ⟨⟨s, rfl⟩, fun ⟨q, hq, hqe⟩ => hns ⟨q, hq, by rw [hk₁, ← hqe]⟩⟩
    exact ⟨θ, by rw [hk, hk₁, hθ]⟩
  · rintro _ ⟨⟨s, rfl⟩, hns⟩
    obtain ⟨θ, hθ⟩ := h₂ ⟨⟨s, rfl⟩, fun ⟨q, hq, hqe⟩ => hns ⟨q, hq, by rw [hk₂, ← hqe]⟩⟩
    exact ⟨θ, by rw [hk, hk₂, hθ]⟩
  · exact hφi (hLp 0 _) (hL₁p 0 _) (by rw [← hk, ← hk₁]; exact h t ht)
  · exact hφi (hLp 0 _) (hL₂p 0 _) (by rw [← hk, ← hk₂]; exact h t ht)
  · rintro u ⟨q, hq, hqe⟩
    rw [hk] at hqe
    exact hCb u ⟨q, hq, hφi (hbp q) (hLp 1 u) hqe⟩

end Kirby
