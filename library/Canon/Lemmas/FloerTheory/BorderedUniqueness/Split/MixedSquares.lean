/-
The times at which solutions meet shrinking sets lie in small squares.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.WindowsOnDomains

/-!
# Squares about the times of meeting

Let solutions on the strip with bounded Dirichlet integral and fixed ends take values in a closed
set `C₀`, and let sets `U n` shrink to a closed set `Q` that holds no common point of the two
boundary sets and that each solution on the strip with values in `C₀` meets at finitely many times
only.  Along a subsequence the windows of the solutions converge and between the windows they are
near common points of the boundary sets.  So the times at which the `n`th meets `U n` lie in
boundedly many squares whose sides tend to zero.

## Main result

* `FloerTheory.BorderedUniqueness.exists_squares_of_shrinking`: the squares.
-/

open Filter Set Metric FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

namespace FloerTheory.BorderedUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T₀ T₁ : Set X} {e : X → W} [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W]

/-- **Squares about the times of meeting.**  Along a subsequence the times at which the solutions
meet the shrinking sets are within `δ n → 0` of boundedly many points. -/
theorem exists_squares_of_shrinking (T : IsStripTarget (E := E) T₀ T₁ e) {κ : Type*}
    {F : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hfam : IsStructureFamily T₀ T₁ F)
    (hshift : ∀ i (a : ℝ), ∃ i', (fun z => F i (z + (0, a))) = F i')
    (hsub : ∀ r : ℕ → κ, ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F (r (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (F i) (z, y))))
    {r : ℕ → κ} {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (F (r n)) univ (v n))
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {x y : X} (hx : x ∈ T₀ ∩ T₁) (hy : y ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e x) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e y) < ε)
    {C₀ Q : Set X} (hC₀ : IsClosed C₀)
    (hvC₀ : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v n z ∈ C₀)
    (hQ : IsClosed Q) (hQT : Disjoint Q (T₀ ∩ T₁))
    (hfinite : ∀ (i : κ) (g : ℝ × ℝ → X) (a b : X), IsStripSolution T₀ T₁ (F i) univ g →
      dirichletIntegral (e ∘ g) univ ≤ ENNReal.ofReal A → a ∈ T₀ ∩ T₁ → b ∈ T₀ ∩ T₁ →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (g z)) (e a) < ε) →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (g z)) (e b) < ε) →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g z ∈ C₀) →
      {z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | g z ∈ Q}.Finite)
    {U : ℕ → Set X} (hU : ∀ V : Set X, IsOpen V → Q ⊆ V → ∀ᶠ n in atTop, U n ⊆ V) :
    ∃ (ψ : ℕ → ℕ) (M : ℕ) (Z : ℕ → Fin M → ℝ × ℝ) (δ : ℕ → ℝ),
      StrictMono ψ ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v (ψ n) z ∈ U (ψ n) →
        ∃ i, dist z (Z n i) ≤ δ n := by
  classical
  have he := T.isClosedEmbedding
  have hsep : ∀ S : Set W, IsCompact S → Disjoint S (e '' Q) →
      ∃ c > 0, ∀ a ∈ S, ∀ q ∈ Q, c ≤ dist a (e q) := fun S hS hd => by
    obtain ⟨c, hc, hdis⟩ := hd.exists_thickenings hS (he.isClosedMap _ hQ)
    refine ⟨c, hc, fun a ha q hq => not_lt.1 fun h => ?_⟩
    exact disjoint_left.1 hdis (self_subset_thickening hc S ha)
      (mem_thickening_iff.2 ⟨e q, mem_image_of_mem e hq, h⟩)
  -- a radius about the common points that avoids `Q`
  obtain ⟨ρ, hρ, hρQ⟩ : ∃ ρ > 0, ∀ q ∈ Q, ∀ a ∈ T₀ ∩ T₁, 2 * ρ ≤ dist (e a) (e q) := by
    obtain ⟨c, hc, h⟩ := hsep _ (T.finite_inter.image e).isCompact
      (disjoint_image_of_injective he.injective hQT.symm)
    exact ⟨c / 2, half_pos hc, fun q hq a ha => by
      linarith [h _ (mem_image_of_mem e ha) q hq]⟩
  obtain ⟨ψ₀, m, c, B, w, p, R, hψ₀, hgap, hwin, hp, hp0, hpl, hends, hgaps⟩ :=
    T.exists_window_chain_on_domains hfam hshift hsub (ι := Fin 0) (Z := fun _ => Fin.elim0)
      (δ := fun _ => 0) tendsto_const_nhds (D := fun _ => univ) (fun _ => subset_univ _) hv
      (A := A) (fun n => le_trans (MeasureTheory.lintegral_mono_set sdiff_subset) (hA n))
      hx hy hbot htop hρ
  -- the times of meeting of the limits
  have hwC₀ : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w j z ∈ C₀ := fun j z hz => by
    have hoff : ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), y ∉ B j → w j y ∈ C₀ := fun y hy hyB =>
      hC₀.mem_of_tendsto ((he.isEmbedding.isInducing.tendsto_nhds_iff).2
          ((hwin j).2.2.1.tendsto.tendsto_at ⟨hy, hyB⟩))
        (Eventually.of_forall fun n => hvC₀ _ _ ⟨hy.1, mem_univ _⟩)
    -- the finitely many punctures are limits of other times
    set a : ℕ → ℝ × ℝ := fun k => (z.1, z.2 + ((k : ℝ) + 1)⁻¹)
    have ha : Tendsto a atTop (𝓝[Icc (0 : ℝ) 1 ×ˢ univ] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ⟨hz.1, mem_univ _⟩⟩
      have h0 : Tendsto (fun k : ℕ => z.2 + ((k : ℝ) + 1)⁻¹) atTop (𝓝 z.2) := by
        simpa using (tendsto_const_nhds (x := z.2)).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
      simpa [a] using tendsto_const_nhds.prodMk_nhds h0
    have hinj : Function.Injective a := fun k l h => by simpa [a] using h
    refine hC₀.mem_of_tendsto ((((hwin j).1.choose_spec.contMDiffOn.continuousOn.mono
      fun y hy => ⟨mem_univ y, hy⟩) z hz).tendsto.comp ha) ?_
    filter_upwards [Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite.eventually
      (hwin j).2.2.1.finite.eventually_cofinite_notMem] with k hk
    exact hoff _ ⟨hz.1, mem_univ _⟩ hk
  set P : Fin m → Set (ℝ × ℝ) := fun j =>
    B j ∪ {z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | w j z ∈ Q}
  have hP : ∀ j, (P j).Finite := fun j => (hwin j).2.2.1.finite.union
    (hfinite _ (w j) _ _ (hwin j).1.choose_spec (hwin j).2.1 (hp _) (hp _) (hends j).1 (hends j).2
      (hwC₀ j))
  have hI : Finite (Σ j, P j) := by
    have := fun j => (hP j).to_subtype
    infer_instance
  obtain ⟨M, ⟨f⟩⟩ := Finite.exists_equiv_fin (Σ j, P j)
  set Z : ℕ → Fin M → ℝ × ℝ := fun n i =>
    ((f.symm i).2.1.1, (f.symm i).2.1.2 + c n (f.symm i).1)
  have hclose : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      v (ψ₀ n) z ∈ U (ψ₀ n) → ∃ i, dist z (Z n i) ≤ ε := by
    intro ε hε
    set K : Fin m → Set (ℝ × ℝ) := fun j =>
      (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) \ ⋃ a ∈ P j, ball a ε
    have hKc : ∀ j, IsCompact (K j) := fun j => (isCompact_Icc.prod isCompact_Icc).diff
      (isOpen_biUnion fun _ _ => isOpen_ball)
    have hKP : ∀ j, ∀ z ∈ K j, z ∉ P j := fun j z hz hzP =>
      hz.2 (mem_biUnion hzP (mem_ball_self hε))
    have hKS : ∀ j, K j ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ B j := fun j z hz =>
      ⟨⟨hz.1.1, mem_univ _⟩, fun h => hKP j z hz (Or.inl h)⟩
    have hη : ∀ j, ∃ η > (0 : ℝ), ∀ z ∈ K j, ∀ q ∈ Q, η ≤ dist (e (w j z)) (e q) := fun j => by
      have hc : ContinuousOn (w j) (K j) := (hwin j).1.choose_spec.contMDiffOn.continuousOn.mono
        fun z hz => ⟨mem_univ z, (hKS j hz).1⟩
      obtain ⟨η, hη, h⟩ := hsep _
        ((hKc j).image_of_continuousOn (he.continuous.comp_continuousOn hc))
        (disjoint_left.2 fun a ⟨z, hz, hza⟩ ⟨q, hq, hqa⟩ =>
          hKP j z hz (Or.inr ⟨(hKS j hz).1, by rwa [he.injective (hza.trans hqa.symm)]⟩))
      exact ⟨η, hη, fun z hz q hq => h _ ⟨z, hz, rfl⟩ q hq⟩
    choose η hη0 hηQ using hη
    set η₀ : ℝ := Finset.univ.inf' ⟨none, Finset.mem_univ _⟩
      fun o : Option (Fin m) => o.elim ρ fun j => η j / 2
    have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).2 fun o _ => by
      cases o
      exacts [hρ, half_pos (hη0 _)]
    set V : Set X := e ⁻¹' thickening η₀ (e '' Q)
    have hVQ : Q ⊆ V := fun q hq => self_subset_thickening hη₀ _ (mem_image_of_mem e hq)
    have hunif : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ K j,
        dist (e (w j z)) (e (v (ψ₀ n) (z.1, z.2 + c n j))) < η j / 2 :=
      eventually_all.2 fun j => Metric.tendstoUniformlyOn_iff.1
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hKc j)).1
          ((hwin j).2.2.1.tendsto.mono (hKS j))) _ (half_pos (hη0 j))
    have hmono : ∀ᶠ n in atTop, ∀ i j : Fin m, i ≤ j → c n i ≤ c n j :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i < j
        · filter_upwards [(hgap i j hij).eventually_ge_atTop 0] with n hn _
          linarith
        · exact Eventually.of_forall fun n h => (eq_of_le_of_not_lt h hij) ▸ le_rfl
    filter_upwards [hunif, hmono, hgaps,
      hψ₀.tendsto_atTop.eventually (hU V (isOpen_thickening.preimage he.continuous) hVQ)] with
      n hn hc hg hUV
    intro z hz hzU
    obtain ⟨_, ⟨q, hq, rfl⟩, hqz⟩ := mem_thickening_iff.1 (hUV hzU)
    by_cases hwindow : ∃ j, |z.2 - c n j| ≤ R
    · obtain ⟨j, hj⟩ := hwindow
      by_contra! hfar
      have hzK : (z.1, z.2 - c n j) ∈ K j := by
        refine ⟨⟨hz.1, abs_le.1 hj⟩, fun h => ?_⟩
        obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h
        have hZ : Z n (f ⟨j, a, ha⟩) = (a.1, a.2 + c n j) :=
          congrArg (fun o : Σ j, P j => (o.2.1.1, o.2.1.2 + c n o.1)) (f.symm_apply_apply _)
        have := hfar (f ⟨j, a, ha⟩)
        rw [hZ] at this
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hza
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq,
          show z.2 - (a.2 + c n j) = z.2 - c n j - a.2 by ring] at this
        linarith
      have h1 := hn j _ hzK
      simp only [sub_add_cancel, Prod.mk.eta] at h1
      have h2 := hηQ j _ hzK q hq
      have h3 : η₀ ≤ η j / 2 := Finset.inf'_le _ (Finset.mem_univ (some j))
      linarith [dist_triangle (e (w j (z.1, z.2 - c n j))) (e (v (ψ₀ n) z)) (e q)]
    · simp only [not_exists, not_le] at hwindow
      have hgapz : ∃ j : Fin (m + 1), (∀ i : Fin m, i.castSucc < j → c n i + R ≤ z.2) ∧
          ∀ i : Fin m, j ≤ i.castSucc → z.2 ≤ c n i - R := by
        have hside : ∀ i : Fin m, ¬ z.2 ≤ c n i - R → c n i + R ≤ z.2 := fun i h => by
          rcases lt_abs.1 (hwindow i) with h' | h' <;> linarith
        by_cases hex : ∃ i : Fin m, z.2 ≤ c n i - R
        · have hne : (Finset.univ.filter fun i : Fin m => z.2 ≤ c n i - R).Nonempty :=
            hex.imp fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
          obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ id hne
          refine ⟨i₀.castSucc, fun i hi => hside i fun h => ?_, fun i hi => ?_⟩
          · exact absurd (hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩))
              (not_le.2 (Fin.castSucc_lt_castSucc_iff.1 hi))
          · linarith [hc i₀ i (Fin.castSucc_le_castSucc_iff.1 hi), (Finset.mem_filter.1 hi₀).2]
        · exact ⟨Fin.last m, fun i _ => hside i fun h => hex ⟨i, h⟩,
            fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))⟩
      obtain ⟨j, hj1, hj2⟩ := hgapz
      have h1 := (hg j z.2 hj1 hj2 z.1 hz.1).2
      have h2 := hρQ q hq _ (hp j)
      have h3 : η₀ ≤ ρ := Finset.inf'_le _ (Finset.mem_univ none)
      simp only [Prod.mk.eta] at h1
      linarith [dist_triangle (e (p j)) (e (v (ψ₀ n) z)) (e q),
        dist_comm (e (p j)) (e (v (ψ₀ n) z))]
  obtain ⟨σ, hσ, hσP⟩ := extraction_forall_of_eventually fun k : ℕ =>
    hclose ((k : ℝ) + 1)⁻¹ (by positivity)
  exact ⟨ψ₀ ∘ σ, M, fun n => Z (σ n), fun n => ((n : ℝ) + 1)⁻¹, hψ₀.comp hσ,
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop),
    hσP⟩

end FloerTheory.BorderedUniqueness
