/-
The signs of the three kinds of ends of a space of rectangles add up to zero.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Ends
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets

/-!
# The signed ends of a space of rectangles

An oriented space of rectangles of all heights ends at finitely many configurations: rectangles
with a disc at one of the four vertices, pairs of triangles at large heights and, after a turn,
pairs at small heights.  When each forms a signed end and they account for all sequences without
limit, their signs add up to zero (Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, §8.4.3, with signs).

## Main results

* `FloerTheory.SignedRectangles.sum_sign_rectangle_ends_eq_zero`: the signs add up to zero.
-/

open Set Filter Topology FloerAnalysis

noncomputable section

namespace FloerTheory.SignedRectangles

open GLUB (stripPointIn)

/-- Ends that stay on different sides of a height have disjoint neighbourhoods. -/
theorem exists_disjoint_of_bounds {A : Type*} [TopologicalSpace A] {N N' : ℝ → Set A}
    (hN : IsGluedEnd N) (hN' : IsGluedEnd N') {ℓ : A → ℝ} (T : ℝ)
    (h : ∃ ε > 0, ∀ a ∈ N ε, ℓ a ≤ T) (h' : ∃ ε > 0, ∀ a ∈ N' ε, T < ℓ a) :
    ∃ ε > 0, Disjoint (N ε) (N' ε) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h
  obtain ⟨ε₂, hε₂, h₂⟩ := h'
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, disjoint_left.2 fun a ha ha' => ?_⟩
  exact (h₁ a (hN.mono (lt_min hε₁ hε₂) (min_le_left _ _) ha)).not_gt
    (h₂ a (hN'.mono (lt_min hε₁ hε₂) (min_le_right _ _) ha'))

variable {A X : Type*} [MetricSpace X] {ev : A → C(Metric.closedBall (0 : ℂ) 1, X)} {ℓ : A → ℝ}

/-- **The signs of the ends of rectangles add up to zero.**  Let the space be a curve oriented by
coordinates with finitely many configurations of the three kinds, no two alike, that form signed
ends and account for all sequences without limit.  Then their signs add up to zero. -/
theorem sum_sign_rectangle_ends_eq_zero [TopologicalSpace A] [T2Space A]
    [SecondCountableTopology A] (hA : ∀ a : A, ∃ Φ : OpenPartialHomeomorph A ℝ, a ∈ Φ.source)
    (hpos : ∀ a, 0 < ℓ a) {C : Set (Set A × (A → ℝ))} (hC : GLUB.IsOrientingFamily C)
    {ι κ κ' : Type*} [Finite ι] [Finite κ] [Finite κ'] {m : ι → Fin 4}
    {h₀ : ι → ℝ} (hh₀ : ∀ i, 0 < h₀ i) {U D : ι → C(Metric.closedBall (0 : ℂ) 1, X)}
    {V₁ V₂ : κ → C(Metric.closedBall (0 : ℂ) 1, X)}
    {W₁ W₂ : κ' → C(Metric.closedBall (0 : ℂ) 1, X)}
    (hnode : ∀ i, D i (vertexPoint 2) = U i (rectangleVertex (h₀ i) (m i)))
    (hfirst : ∀ i j, m i = m j →
      U i (rectangleVertex (h₀ i) (m i + 1)) = U j (rectangleVertex (h₀ j) (m j + 1)))
    (hlast : ∀ i j, m i = m j → D i (vertexPoint 0) = D j (vertexPoint 0))
    (hU : ∀ i, ∃ s t, U i (rectangleReading (m i) (h₀ i) s t) ≠
      U i (rectangleVertex (h₀ i) (m i + 1)))
    (hD : ∀ i, ∃ z z', D i z ≠ D i z')
    (hinj : ∀ i j, m i = m j → h₀ i = h₀ j → U i = U j →
      (∃ r : ℝ, ∀ s t, D i (stripPointIn s t) = D j (stripPointIn s (t - r))) → i = j)
    (hV : Function.Injective fun q => (V₁ q, V₂ q))
    (hW : Function.Injective fun q => (W₁ q, W₂ q))
    {σ : ι → ℤ} {τ : κ → ℤ} {τ' : κ' → ℤ}
    (hvertex : ∀ i, IsSignedEnd C (vertexEndSet ev ℓ (m i) (h₀ i) (U i) (D i)) (σ i))
    (hupper : ∀ q, IsSignedEnd C (neckEndSet ev ℓ (V₁ q) (V₂ q)) (τ q))
    (hlower : ∀ q, IsSignedEnd C (lowerNeckEndSet ev ℓ (W₁ q) (W₂ q)) (τ' q))
    (hbreak : ∀ w : ℕ → A, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (w ∘ k) atTop (𝓝 p)) ∨
      (∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ ε > 0, ∀ᶠ n in atTop, w (k n) ∈ vertexEndSet ev ℓ (m i) (h₀ i) (U i) (D i) ε) ∨
      (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ ε > 0, ∀ᶠ n in atTop, w (k n) ∈ neckEndSet ev ℓ (V₁ q) (V₂ q) ε) ∨
      ∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ ε > 0, ∀ᶠ n in atTop, w (k n) ∈ lowerNeckEndSet ev ℓ (W₁ q) (W₂ q) ε) :
    ∑ᶠ i, σ i + ∑ᶠ q, τ q + ∑ᶠ q, τ' q = 0 := by
  classical
  let N : (ι ⊕ κ) ⊕ κ' → ℝ → Set A := Sum.elim
    (Sum.elim (fun i => vertexEndSet ev ℓ (m i) (h₀ i) (U i) (D i))
      fun q => neckEndSet ev ℓ (V₁ q) (V₂ q))
    fun q => lowerNeckEndSet ev ℓ (W₁ q) (W₂ q)
  let ς : (ι ⊕ κ) ⊕ κ' → ℤ := Sum.elim (Sum.elim σ τ) τ'
  have hN : ∀ c, IsSignedEnd C (N c) (ς c) := fun c => by
    rcases c with (i | q) | q
    exacts [hvertex i, hupper q, hlower q]
  have hswap : ∀ {S T : ℝ → Set A}, (∃ ε > 0, Disjoint (S ε) (T ε)) →
      ∃ ε > 0, Disjoint (T ε) (S ε) := fun ⟨ε, hε, hd⟩ => ⟨ε, hε, hd.symm⟩
  -- the three kinds live at different heights
  have hvu : ∀ i q, ∃ ε > 0, Disjoint (N (.inl (.inl i)) ε) (N (.inl (.inr q)) ε) := fun i q =>
    exists_disjoint_of_bounds (ℓ := ℓ) (hN _).isGluedEnd (hN _).isGluedEnd (h₀ i + 1)
      ⟨1, one_pos, fun a ha => by linarith [(abs_lt.1 ha.1).2]⟩
      (exists_forall_lt_of_mem_neckEndSet _)
  have hlv : ∀ q i, ∃ ε > 0, Disjoint (N (.inr q) ε) (N (.inl (.inl i)) ε) := fun q i =>
    exists_disjoint_of_bounds (ℓ := ℓ) (hN _).isGluedEnd (hN _).isGluedEnd (h₀ i / 2)
      ((exists_forall_lt_of_mem_lowerNeckEndSet hpos (half_pos (hh₀ i))).imp
        fun ε h => ⟨h.1, fun a ha => (h.2 a ha).le⟩)
      ⟨h₀ i / 2, half_pos (hh₀ i), fun a ha => by linarith [(abs_lt.1 ha.1).1]⟩
  have hlu : ∀ q q', ∃ ε > 0, Disjoint (N (.inr q) ε) (N (.inl (.inr q')) ε) := fun q q' =>
    exists_disjoint_of_bounds (ℓ := ℓ) (hN _).isGluedEnd (hN _).isGluedEnd 1
      ((exists_forall_lt_of_mem_lowerNeckEndSet hpos one_pos).imp
        fun ε h => ⟨h.1, fun a ha => (h.2 a ha).le⟩)
      (exists_forall_lt_of_mem_neckEndSet _)
  have hsum := sum_sign_eq_zero_of_ends hA hC hN (fun c c' hne => ?_) fun w => ?_
  · have := Fintype.ofFinite ι
    have := Fintype.ofFinite κ
    have := Fintype.ofFinite κ'
    simpa only [ς, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      using hsum
  · rcases c with (i | q) | q <;> rcases c' with (i' | q') | q'
    · refine exists_disjoint_vertexEndSet (hh₀ i) (hnode i) (hnode i') ?_ ?_ (hU i) (hU i')
        (hD i) (hD i') fun h => hne (congrArg (Sum.inl ∘ Sum.inl)
          (hinj i i' h.1 h.2.1 h.2.2.1 h.2.2.2))
      · exact (em (m i = m i')).imp (hfirst i i') id
      · exact (em (m i = m i')).imp (hlast i i') id
    · exact hvu i q'
    · exact hswap (hlv q' i)
    · exact hswap (hvu i' q)
    · exact exists_disjoint_neckEndSet (not_and_or.1 fun h =>
        hne (congrArg (Sum.inl ∘ Sum.inr) (hV (Prod.ext h.1 h.2))))
    · exact hswap (hlu q' q)
    · exact hlv q i'
    · exact hlu q q'
    · exact exists_disjoint_neckEndSet (not_and_or.1 fun h =>
        hne (congrArg Sum.inr (hW (Prod.ext h.1 h.2))))
  · rcases hbreak w with h | ⟨i, h⟩ | ⟨q, h⟩ | ⟨q, h⟩
    exacts [Or.inl h, Or.inr ⟨.inl (.inl i), h⟩, Or.inr ⟨.inl (.inr q), h⟩, Or.inr ⟨.inr q, h⟩]

end FloerTheory.SignedRectangles

end
