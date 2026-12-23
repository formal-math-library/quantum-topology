/-
Limits of solutions of the Cauchy-Riemann equation on any open part of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripCongr
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration

/-!
# Limits of solutions on an open part of the strip

Solutions on open sets that exhaust an open part of the strip, with locally bounded derivatives of
all orders, for converging structures, have a subsequence that converges there with all derivatives.

## Main results

* `FloerAnalysis.isStripSolution_of_forall_mem_strip`: being a solution is a local property.
* `FloerAnalysis.IsStripTarget.exists_subseq_isStripSolution_of_isOpen`: the subsequence.
-/

open Filter Set Metric
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W}

omit [FiniteDimensional ℝ E] in
/-- A map that solves the equation near each point of the closed strip in an open set solves it
there. -/
theorem isStripSolution_of_forall_mem_strip
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {v : ℝ × ℝ → X}
    (h : ∀ p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ D', p ∈ D' ∧ IsStripSolution T₀ T₁ J D' v) :
    IsStripSolution T₀ T₁ J D v where
  isOpen := hD
  contMDiffOn p hp := by
    obtain ⟨D', hpD, hs⟩ := h p hp
    exact (hs.contMDiffOn p ⟨hpD, hp.2⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (hs.isOpen.mem_nhds hpD))
        (mem_of_superset self_mem_nhdsWithin fun q hq => hq.2))
  equation p hp := by
    obtain ⟨D', hpD, hs⟩ := h p ⟨hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2⟩
    exact hs.equation p ⟨hpD, hp.2⟩
  edge_zero t ht := by
    obtain ⟨D', hpD, hs⟩ := h _ ⟨ht, by simp⟩
    exact hs.edge_zero t hpD
  edge_one t ht := by
    obtain ⟨D', hpD, hs⟩ := h _ ⟨ht, by simp⟩
    exact hs.edge_one t hpD

/-- Solutions with locally bounded derivatives of all orders, for converging structures, have a
subsequence converging with all derivatives, locally uniformly on an open part of the strip, to a
solution of the limit structure. -/
theorem IsStripTarget.exists_subseq_isStripSolution_of_isOpen (T : IsStripTarget (E := E) T₀ T₁ e)
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (J p.1) (z, p.2)) (atTop ×ˢ 𝓝 y)
        (𝓝 (chartCoeff (chartAt E x) J' (z, y))))
    {v : ℕ → ℝ × ℝ → X} {Dn : ℕ → Set (ℝ × ℝ)}
    (hsol : ∀ n, IsStripSolution T₀ T₁ (J n) (Dn n) (v n)) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hbd : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ r > 0, (∀ᶠ n in atTop, ball z r ⊆ Dn n) ∧
      ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ ball z r,
        ‖iteratedFDerivWithin ℝ k (fun p => e (v n p)) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C) :
    ∃ (ψ : ℕ → ℕ) (w : ℝ × ℝ → X), StrictMono ψ ∧ IsStripSolution T₀ T₁ J' D w ∧
      TendstoLocallyUniformlyOn (fun n p => e (v (ψ n) p)) (fun p => e (w p)) atTop
        (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDerivWithin ℝ k (fun p => e (v (ψ n) p)) (Icc (0 : ℝ) 1 ×ˢ univ))
        (iteratedFDerivWithin ℝ k (fun p => e (w p)) (Icc (0 : ℝ) 1 ×ˢ univ)) atTop
        (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  rcases (D ∩ S).eq_empty_or_nonempty with hDS | hne
  · refine ⟨id, v 0, strictMono_id, isStripSolution_of_forall_mem_strip hD (by simp [← hS, hDS]),
      ?_, fun k => ?_⟩ <;> exact hDS ▸ fun U _ p hp => hp.elim
  have hball : ∀ z ∈ D ∩ S, ∃ r > 0, ball z r ⊆ D := fun z hz => Metric.isOpen_iff.1 hD z hz.1
  choose! r hr hrD using hball
  obtain ⟨c, hcsub, hcc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := D ∩ S)
    (f := fun z => ball z (r z)) fun z hz => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (hr z hz))
  obtain ⟨ζ, rfl⟩ := hcc.exists_eq_range (by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hcov hz)
    exact ⟨p, hp⟩)
  have hζ : ∀ i, ζ i ∈ D ∩ S := fun i => hcsub (mem_range_self i)
  set B : ℕ → Set (ℝ × ℝ) := fun i => ball (ζ i) (r (ζ i)) with hB
  have hBD : ∀ i, B i ⊆ D := fun i => hrD _ (hζ i)
  obtain ⟨ψ, hψ, hlim⟩ : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∃ w : ℝ × ℝ → X,
      IsStripSolution T₀ T₁ J' (B i) w ∧
      TendstoLocallyUniformlyOn (fun n p => e (v (ψ n) p)) (fun p => e (w p)) atTop (B i ∩ S) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDerivWithin ℝ k (fun p => e (v (ψ n) p)) S)
        (iteratedFDerivWithin ℝ k (fun p => e (w p)) S) atTop (B i ∩ S) := by
    refine exists_subseq_forall (fun i χ hχ => ?_) fun i χ χ' τ hQ hτ hev => ?_
    · obtain ⟨σ, w, hσ, hw, h1, h2⟩ := T.exists_subseq_isStripSolution (J := fun n => J (χ n))
        (fun x z hz y hy => (hJ x z hz y hy).comp ((hχ.tendsto_atTop.comp tendsto_fst).prodMk
          tendsto_snd)) (fun n => hsol (χ n)) (D := B i) isOpen_ball (convex_ball _ _)
        fun z hz => by
          obtain ⟨s, hs, h1, h2⟩ := hbd z ⟨hBD i hz.1, hz.2⟩
          exact ⟨s, hs, hχ.tendsto_atTop.eventually h1, fun k => (h2 k).imp fun C hC =>
            hχ.tendsto_atTop.eventually hC⟩
      exact ⟨σ, hσ, w, hw, h1, h2⟩
    · obtain ⟨w, hw, h1, h2⟩ := hQ
      have key : ∀ {F : Type _} [UniformSpace F] (f : ℕ → ℝ × ℝ → F) (g : ℝ × ℝ → F),
          TendstoLocallyUniformlyOn (fun n => f (χ n)) g atTop (B i ∩ S) →
          TendstoLocallyUniformlyOn (fun n => f (χ' n)) g atTop (B i ∩ S) := by
        intro F _ f g h U hU p hp
        obtain ⟨t, ht, hn⟩ := h U hU p hp
        exact ⟨t, ht, ((hτ.eventually hn).and hev).mono fun n hn => by
          beta_reduce; rw [hn.2]; exact hn.1⟩
      exact ⟨w, hw, key (fun n p => e (v n p)) _ h1, fun k =>
        key (fun n => iteratedFDerivWithin ℝ k (fun p => e (v n p)) S) _ (h2 k)⟩
  choose w hw hval hder using hlim
  -- the limits agree where they meet
  have hcov' : D ∩ S ⊆ ⋃ i, B i := fun p hp => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.1 (hcov hp)
    exact mem_iUnion.2 ⟨i, hi⟩
  let g : ℝ × ℝ → X := fun p => if h : ∃ i, p ∈ B i then w (Nat.find h) p else v 0 p
  have hg : ∀ i, EqOn g (w i) (B i ∩ S) := fun i p hp => by
    have h : ∃ i, p ∈ B i := ⟨i, hp.1⟩
    simp only [g, dif_pos h]
    exact T.isClosedEmbedding.injective (tendsto_nhds_unique
      ((hval _).tendsto_at ⟨Nat.find_spec h, hp.2⟩) ((hval i).tendsto_at hp))
  have hglue : ∀ {F : Type _} [UniformSpace F] {f : ℕ → ℝ × ℝ → F} {a : ℝ × ℝ → F},
      (∀ i, TendstoLocallyUniformlyOn f a atTop (B i ∩ S)) →
      TendstoLocallyUniformlyOn f a atTop (D ∩ S) := fun h U hU p hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov' hp)
    obtain ⟨t, ht, hn⟩ := h i U hU p ⟨hi, hp.2⟩
    refine ⟨t, ?_, hn⟩
    rw [inter_comm, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hi))]
      at ht
    exact nhdsWithin_mono _ inter_subset_right ht
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc_prod_univ
  refine ⟨ψ, g, hψ, isStripSolution_of_forall_mem_strip hD fun p hp => ?_, hglue fun i => ?_,
    fun k => hglue fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov' hp)
    exact ⟨B i, hi, (hw i).congr_strip (hg i)⟩
  · exact (hval i).congr_right fun p hp => congrArg e (hg i hp).symm
  · refine (hder i k).congr_right fun p hp => ?_
    have h1 (f : ℝ × ℝ → W) :
        iteratedFDerivWithin ℝ k f S p = iteratedFDerivWithin ℝ k f (S ∩ B i) p :=
      (iteratedFDerivWithin_inter_open isOpen_ball hp.1).symm
    have h2 : EqOn (fun q => e (w i q)) (fun q => e (g q)) (S ∩ B i) := fun q hq =>
      congrArg e (hg i ⟨hq.2, hq.1⟩).symm
    rw [h1, h1, iteratedFDerivWithin_congr h2 ⟨hp.2, hp.1⟩ k]

end FloerAnalysis
