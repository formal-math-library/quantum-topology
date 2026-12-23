/-
Solutions whose limits stay in an open set do so off small squares.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.WindowsOnDomains

/-!
# Solutions with confined limits

Let solutions be given on the strip without boundedly many squares whose sides tend to zero, with
bounded Dirichlet integral there and ends at two common points of the boundary sets, and let every
solution on the whole strip with ends at such points stay in an open set, which may move across the
strip.  Then along a subsequence the given solutions stay in that set off boundedly many squares
whose sides tend to zero.

## Main result

* `FurtherProofs.FloerNaturality.exists_squares_of_confined`: the squares.
-/

open Filter Set Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

namespace FurtherProofs.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T₀ T₁ : Set X} {e : X → W} [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W]

/-- **Solutions with confined limits.**  The solutions `v n` live on open sets containing the
strip without the open squares about `Z n i` of half side `δ n → 0`, with Dirichlet integral at
most `A` outside the closed squares and ends at `x` and `y`; for a solution on the whole strip with
ends at common points of `T₀` and `T₁` these are in the relation `R`, and at every time its place is
in the open set `O`.  Then `R` leads from `x` to `y` in steps, and along a subsequence there are
squares with sides tending to zero outside which no given square lies and `v n` is in `O`. -/
theorem exists_squares_of_confined (T : IsStripTarget (E := E) T₀ T₁ e)
    {κ : Type*} {F : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hfam : IsStructureFamily T₀ T₁ F)
    (hshift : ∀ i (a : ℝ), ∃ i', (fun z => F i (z + (0, a))) = F i')
    (hsub : ∀ r : ℕ → κ, ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F (r (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (F i) (z, y))))
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {r : ℕ → κ} {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}
    (hD : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ D n)
    (hv : ∀ n, IsStripSolution T₀ T₁ (F (r n)) (D n) (v n)) {A : ℝ}
    (hA : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z n i) (δ n),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) z‖ ^ 2) ≤ ENNReal.ofReal A)
    {x y : X} (hx : x ∈ T₀ ∩ T₁) (hy : y ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e x) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e y) < ε)
    {O : Set (ℝ × X)} (hO : IsOpen O) {S : X → X → Prop}
    (hrigid : ∀ (i : κ) (g : ℝ × ℝ → X) (a b : X), IsStripSolution T₀ T₁ (F i) univ g →
      dirichletIntegral (e ∘ g) univ ≤ ENNReal.ofReal A → a ∈ T₀ ∩ T₁ → b ∈ T₀ ∩ T₁ →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (g z)) (e a) < ε) →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (g z)) (e b) < ε) →
      S a b ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (z.1, g z) ∈ O) :
    Relation.ReflTransGen S x y ∧ ∃ (ψ : ℕ → ℕ) (M : ℕ) (Z' : ℕ → Fin M → ℝ × ℝ) (δ' : ℕ → ℝ),
      StrictMono ψ ∧ Tendsto δ' atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ' n < dist z (Z' n i)) →
        (∀ i, δ (ψ n) < dist z (Z (ψ n) i)) ∧ (z.1, v (ψ n) z) ∈ O := by
  classical
  have he := T.isClosedEmbedding
  have he' := Topology.IsClosedEmbedding.id.prodMap (X := ℝ) he
  -- constant solutions
  have hTO : ∀ a ∈ T₀ ∩ T₁, ∀ s ∈ Icc (0 : ℝ) 1, (s, a) ∈ O := fun a ha s hs => by
    refine (hrigid (r 0) (fun _ => a) a a ⟨isOpen_univ, contMDiffOn_const, fun z _ => ?_,
      fun _ _ => ha.1, fun _ _ => ha.2⟩ ?_ ha ha (fun ε hε => ⟨0, fun z _ => by simpa using hε⟩)
      fun ε hε => ⟨0, fun z _ => by simpa using hε⟩).2 (s, 0) ⟨hs, mem_univ _⟩
    · rw [mfderiv_const]
      exact (zero_add _).trans (map_zero _)
    · simp [dirichletIntegral, Function.comp_def]
  have hsep : ∀ S : Set (ℝ × W), IsCompact S → S ⊆ Prod.map id e '' O →
      ∃ c > 0, ∀ a ∈ S, ∀ q : X, (a.1, q) ∉ O → c ≤ dist a.2 (e q) := fun S hS hd => by
    obtain ⟨c, hc, hdis⟩ := (show Disjoint S (Prod.map id e '' Oᶜ) from
      disjoint_left.2 fun a ha ⟨q, hq, hqa⟩ =>
        let ⟨b, hb, hba⟩ := hd ha
        hq (by rwa [he'.injective (hqa.trans hba.symm)])).exists_thickenings hS
          (he'.isClosedMap _ hO.isClosed_compl)
    refine ⟨c, hc, fun a ha q hq => not_lt.1 fun h => ?_⟩
    exact disjoint_left.1 hdis (self_subset_thickening hc S ha)
      (mem_thickening_iff.2 ⟨(a.1, e q), ⟨_, hq, rfl⟩, by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hc h⟩)
  obtain ⟨ρ, hρ, hρO⟩ := hsep (Icc 0 1 ×ˢ (e '' (T₀ ∩ T₁)))
    (isCompact_Icc.prod (T.finite_inter.image e).isCompact) (by
      rintro ⟨s, _⟩ ⟨hs, a, ha, rfl⟩
      exact ⟨(s, a), hTO a ha s hs, rfl⟩)
  obtain ⟨ψ₀, m, c, B, w, p, R, hψ₀, hgap, hwin, hp, hp0, hpl, hends, hgaps⟩ :=
    T.exists_window_chain_on_domains hfam hshift hsub hδ hD hv hA hx hy hbot htop hρ
  have hwO := fun j => hrigid _ (w j) _ _ (hwin j).1.choose_spec (hwin j).2.1 (hp _) (hp _)
    (hends j).1 (hends j).2
  refine ⟨?_, ?_⟩
  · rw [← hp0, ← hpl]
    have key : ∀ j, Relation.ReflTransGen S (p 0) (p j) := fun j => by
      induction j using Fin.induction with
      | zero => exact .refl
      | succ j hj => exact hj.tail (hwO j).1
    exact key _
  have hI : Finite (Σ j, B j) := by
    have := fun j => (hwin j).2.2.1.finite.to_subtype
    infer_instance
  obtain ⟨M, ⟨f⟩⟩ := Finite.exists_equiv_fin (Σ j, B j)
  set Z' : ℕ → Fin M → ℝ × ℝ := fun n i =>
    ((f.symm i).2.1.1, (f.symm i).2.1.2 + c n (f.symm i).1)
  have hclose : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ i, ε < dist z (Z' n i)) →
        (∀ i, δ (ψ₀ n) < dist z (Z (ψ₀ n) i)) ∧ (z.1, v (ψ₀ n) z) ∈ O := by
    intro ε hε
    set K : Fin m → Set (ℝ × ℝ) := fun j =>
      (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) \ ⋃ a ∈ B j, ball a ε
    have hKc : ∀ j, IsCompact (K j) := fun j => (isCompact_Icc.prod isCompact_Icc).diff
      (isOpen_biUnion fun _ _ => isOpen_ball)
    have hKS : ∀ j, K j ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ B j := fun j z hz =>
      ⟨⟨hz.1.1, mem_univ _⟩, fun h => hz.2 (mem_biUnion h (mem_ball_self hε))⟩
    have hη : ∀ j, ∃ η > (0 : ℝ), ∀ z ∈ K j, ∀ q, (z.1, q) ∉ O → η ≤ dist (e (w j z)) (e q) :=
        fun j => by
      have hc : ContinuousOn (w j) (K j) := (hwin j).1.choose_spec.contMDiffOn.continuousOn.mono
        fun z hz => ⟨mem_univ z, (hKS j hz).1⟩
      obtain ⟨η, hη, h⟩ := hsep _
        ((hKc j).image_of_continuousOn (f := fun z => (z.1, e (w j z)))
          (continuous_fst.continuousOn.prodMk (he.continuous.comp_continuousOn hc)))
        (image_subset_iff.2 fun z hz => ⟨_, (hwO j).2 z (hKS j hz).1, rfl⟩)
      exact ⟨η, hη, fun z hz q hq => h _ ⟨z, hz, rfl⟩ q hq⟩
    choose η hη0 hηO using hη
    have hunif : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ K j,
        dist (e (w j z)) (e (v (ψ₀ n) (z.1, z.2 + c n j))) < η j :=
      eventually_all.2 fun j => Metric.tendstoUniformlyOn_iff.1
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hKc j)).1
          ((hwin j).2.2.1.tendsto.mono (hKS j))) _ (hη0 j)
    have hoff : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ K j, ∀ i,
        δ (ψ₀ n) < dist (z.1, z.2 + c n j) (Z (ψ₀ n) i) := by
      refine eventually_all.2 fun j => ?_
      refine (hKc j).induction_on (p := fun S => ∀ᶠ n in atTop, ∀ z ∈ S, ∀ i,
        δ (ψ₀ n) < dist (z.1, z.2 + c n j) (Z (ψ₀ n) i)) (by simp)
        (fun S S' h hS' => hS'.mono fun n hn z hz => hn z (h hz))
        (fun S S' hS hS' => (hS.and hS').mono fun n hn z hz => hz.elim (hn.1 z) (hn.2 z))
        fun z hz => ?_
      obtain ⟨q, hq, hev⟩ := (hwin j).2.2.2 z (hKS j hz)
      refine ⟨closedBall z q, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hq),
        hev.mono fun n hn y hy i => not_le.1 fun hle => disjoint_left.1 (hn i) hy
          (mem_closedBall.2 ?_)⟩
      have hd : dist y ((Z (ψ₀ n) i).1, (Z (ψ₀ n) i).2 - c n j) =
          dist (y.1, y.2 + c n j) (Z (ψ₀ n) i) := by
        simp only [Prod.dist_eq, Real.dist_eq]
        ring_nf
      exact hd.trans_le hle
    have hmono : ∀ᶠ n in atTop, ∀ i j : Fin m, i ≤ j → c n i ≤ c n j :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i < j
        · filter_upwards [(hgap i j hij).eventually_ge_atTop 0] with n hn _
          linarith
        · exact Eventually.of_forall fun n h => (eq_of_le_of_not_lt h hij) ▸ le_rfl
    filter_upwards [hunif, hoff, hmono, hgaps] with n hn hno hc hg
    intro z hz hfar
    by_cases hwindow : ∃ j, |z.2 - c n j| ≤ R
    · obtain ⟨j, hj⟩ := hwindow
      have hzK : (z.1, z.2 - c n j) ∈ K j := by
        refine ⟨⟨hz.1, abs_le.1 hj⟩, fun h => ?_⟩
        obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h
        have hZ : Z' n (f ⟨j, a, ha⟩) = (a.1, a.2 + c n j) :=
          congrArg (fun o : Σ j, B j => (o.2.1.1, o.2.1.2 + c n o.1)) (f.symm_apply_apply _)
        have := hfar (f ⟨j, a, ha⟩)
        rw [hZ] at this
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hza
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq,
          show z.2 - (a.2 + c n j) = z.2 - c n j - a.2 by ring] at this
        linarith
      have h1 := hn j _ hzK
      have h2 := hno j _ hzK
      simp only [sub_add_cancel, Prod.mk.eta] at h1 h2
      exact ⟨h2, not_not.1 fun hq => (hηO j _ hzK _ hq).not_gt h1⟩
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
      have h1 := hg j z.2 hj1 hj2 z.1 hz.1
      simp only [Prod.mk.eta] at h1
      exact ⟨h1.1, not_not.1 fun hq => (hρO (z.1, _) ⟨hz.1, mem_image_of_mem e (hp j)⟩ _ hq).not_gt
        (dist_comm (e (v (ψ₀ n) z)) (e (p j)) ▸ h1.2)⟩
  obtain ⟨σ, hσ, hσP⟩ := extraction_forall_of_eventually fun k : ℕ =>
    hclose ((k : ℝ) + 1)⁻¹ (by positivity)
  exact ⟨ψ₀ ∘ σ, M, fun n => Z' (σ n), fun n => ((n : ℝ) + 1)⁻¹, hψ₀.comp hσ,
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop),
    hσP⟩


end FurtherProofs.FloerNaturality
