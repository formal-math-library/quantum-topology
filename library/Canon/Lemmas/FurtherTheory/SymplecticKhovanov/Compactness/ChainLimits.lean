/-
Compactness of strips of bounded energy in a compact set, up to breaking.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Compactness

/-!
# Compactness up to breaking in a compact set

The compactness theorem for strips of bounded energy and bounded derivatives holds in a manifold
that is not compact, for strips with values in one compact set: the limit chains have their values
there too.

## Main results

* `SeidelSmith.exists_ends_of_mem`: bounded strips in a compact set have uniform ends.
* `SeidelSmith.exists_subseq_isChainLimit_of_mem`: **compactness up to breaking**.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {T₀ T₁ K : Set X} {e : X → W}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {A : ℝ} {C : ℕ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A bounded strip in a compact set has uniform ends at common points of the two boundary
sets. -/
theorem exists_ends_of_mem (T : IsStripTarget (E := E) T₀ T₁ e) (hK : IsCompact K)
    {v : ℝ × ℝ → X} (h : IsBoundedStrip T₀ T₁ e J A C v)
    (hv : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ K) :
    ∃ x ∈ T₀ ∩ T₁, ∃ y ∈ T₀ ∩ T₁,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v z)) (e x) < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v z)) (e y) < ε := by
  have hsub : e '' (T₀ ∩ K) ∩ e '' (T₁ ∩ K) ⊆ e '' (T₀ ∩ T₁) := by
    rw [← T.image_inter]
    exact inter_subset_inter (image_mono inter_subset_left) (image_mono inter_subset_left)
  obtain ⟨q, hq, q', hq', h1, h2⟩ := exists_ends_of_dirichletIntegral_ne_top
    ((hK.inter_left T.isClosed_zero).image T.isClosedEmbedding.continuous)
    ((hK.inter_left T.isClosed_one).image T.isClosedEmbedding.continuous)
    ((T.finite_inter.image e).subset hsub)
    ((h.contDiffOn T.contMDiff).of_le (WithTop.coe_le_coe.2 le_top)) (h.deriv_le 2)
    (fun t => mem_image_of_mem _ ⟨h.solution.edge_zero t (mem_univ _), hv _ (by simp)⟩)
    (fun t => mem_image_of_mem _ ⟨h.solution.edge_one t (mem_univ _), hv _ (by simp)⟩)
    (h.dirichlet_le.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨x, hx, rfl⟩ := hsub hq
  obtain ⟨y, hy, rfl⟩ := hsub hq'
  exact ⟨x, hx, y, hy, h1, h2⟩

/-- The common points have a radius below which they are separated and within which bounded strips
in a compact set are constant. -/
theorem exists_trap_radius_of_mem (T : IsStripTarget (E := E) T₀ T₁ e) (hK : IsCompact K)
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x), J s x (J s x a) = -a)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) z => J z.1) x) :
    ∃ ρ > 0, (∀ q ∈ e '' (T₀ ∩ T₁), ∀ q' ∈ e '' (T₀ ∩ T₁), dist q q' ≤ 2 * ρ → q = q') ∧
      ∀ A C v, IsBoundedStrip T₀ T₁ e J A C v →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ K) → ∀ x ∈ T₀ ∩ T₁,
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist (e (v z)) (e x) ≤ ρ) →
          ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z = x := by
  classical
  choose! r hr hrigid using fun x hx => (hcorner x hx).exists_rigid_radius T
    (fun _ z hz => hsq z.1 hz.1)
  obtain ⟨r₀, hr₀, hmin⟩ : ∃ r₀ > 0, ∀ x ∈ T₀ ∩ T₁, r₀ ≤ r x := by
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ T₀ ∩ T₁, t ≤ r x :=
      T.finite_inter.eventually_all.2 fun x hx =>
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (hr x hx))).mono
          fun _ => le_of_lt
    obtain ⟨t, ht, ht'⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨t, ht', ht⟩
  obtain ⟨ρ, hρ, hρr, hsep⟩ := exists_separation (T.finite_inter.image e) hr₀
  refine ⟨ρ, hρ, hsep, fun A C v hv hvK x hx hball => ?_⟩
  obtain ⟨a, ha, b, hb, hbot, htop⟩ := exists_ends_of_mem T hK hv hvK
  -- both ends are the centre
  have hend : ∀ a ∈ T₀ ∩ T₁, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      dist (e (v z)) (e a) < ρ → e a = e x := fun a ha z hz hza =>
    hsep _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hx)
      (by linarith [dist_triangle_left (e a) (e x) (e (v z)), hball z hz])
  have hax : e a = e x := by
    obtain ⟨R, hR⟩ := hbot ρ hρ
    exact hend a ha ((0 : ℝ), -R) ⟨by simp, mem_univ _⟩ (hR _ ⟨by simp, mem_Iic.2 le_rfl⟩)
  have hbx : e b = e x := by
    obtain ⟨R, hR⟩ := htop ρ hρ
    exact hend b hb ((0 : ℝ), R) ⟨by simp, mem_univ _⟩ (hR _ ⟨by simp, mem_Ici.2 le_rfl⟩)
  refine hrigid x hx () v hv.solution ⟨C 1, fun z hz => hv.norm_fderivWithin_le hz⟩
    (fun z hz => (hball z hz).trans (hρr.trans (hmin x hx))) fun ε hε => ?_
  obtain ⟨R, hR⟩ := hbot ε hε
  obtain ⟨R', hR'⟩ := htop ε hε
  refine ⟨max R R', fun z hz hzR => ?_⟩
  rcases le_total 0 z.2 with h0 | h0
  · rw [abs_of_nonneg h0] at hzR
    exact hbx ▸ hR' z ⟨hz.1, (le_max_right R R').trans hzR⟩
  · rw [abs_of_nonpos h0] at hzR
    exact hax ▸ hR z ⟨hz.1, show z.2 ≤ -R by linarith [le_max_left R R']⟩

omit [NormedSpace ℝ W] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [ChartedSpace E X] in
/-- A limit of strips with values in a compact set has its values there. -/
theorem mem_of_tendsto_strip (he : Topology.IsClosedEmbedding e) (hK : IsCompact K)
    {f : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X}
    (hf : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), f n z ∈ K)
    (hlim : ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R,
      dist (e (f n z)) (e (w z)) < ε) :
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w z ∈ K := by
  intro z hz
  have h : Tendsto (fun n => e (f n z)) atTop (𝓝 (e (w z))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => (hlim |z.2| ε hε).mono fun n hn => hn z ⟨hz.1, ?_⟩
    exact ⟨neg_abs_le _, le_abs_self _⟩
  obtain ⟨x, hx, hxw⟩ := (hK.image he.continuous).isClosed.mem_of_tendsto h
    (Eventually.of_forall fun n => mem_image_of_mem e (hf n z hz))
  exact he.injective hxw ▸ hx

variable [FiniteDimensional ℝ W]

/-- The energy quantum of bounded strips in a compact set. -/
theorem exists_quantum_of_mem (T : IsStripTarget (E := E) T₀ T₁ e) (hK : IsCompact K)
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x), J s x (J s x a) = -a)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) z => J z.1) x)
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => J z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => J z.1) (z, y))))
    (A : ℝ) (C : ℕ → ℝ) :
    ∃ ħ > 0, ∀ v, IsBoundedStrip T₀ T₁ e J A C v →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ K) → ∀ x ∈ T₀ ∩ T₁,
      (∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ≠ x) →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v z)) (e x) < ε) →
        ENNReal.ofReal ħ < dirichletIntegral (e ∘ v) univ := by
  obtain ⟨ρ, hρ, hsep, htrap⟩ := exists_trap_radius_of_mem T hK hsq hcorner
  obtain ⟨ħ, hħ, hq⟩ := exists_dirichletIntegral_quantum (A := A)
    (N := (e ∘ ·) '' {v | IsBoundedStrip T₀ T₁ e J A C v ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ K}) (Q := e '' (T₀ ∩ T₁)) hρ hsep
    (by
      rintro _ ⟨v, hv, rfl⟩
      exact (hv.1.contDiffOn T.contMDiff).of_le (WithTop.coe_le_coe.2 le_top))
    (fun w τ hw _ => by
      choose v hv hvw using hw
      obtain ⟨ψ, w', hψ, hw', hconv, hder⟩ :=
        IsBoundedStrip.exists_subseq T (J := fun _ => J) hJ (fun n => (hv n).1) τ
      obtain rfl : w = fun n => e ∘ v n := funext fun n => (hvw n).symm
      exact ⟨ψ, e ∘ w', mem_image_of_mem _ ⟨hw', mem_of_tendsto_strip T.isClosedEmbedding hK
        (f := fun n z => v (ψ n) (z.1, z.2 + τ (ψ n)))
        (fun n z hz => (hv _).2 _ ⟨hz.1, mem_univ _⟩) hconv⟩, hψ, hconv, hder⟩)
    (by
      rintro _ ⟨v, hv, rfl⟩ _
      obtain ⟨x, hx, y, hy, h1, h2⟩ := exists_ends_of_mem T hK hv.1 hv.2
      exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, h1, h2⟩)
    (by
      rintro _ ⟨v, hv, rfl⟩ _ _ ⟨x, hx, rfl⟩ hball z hz
      exact congrArg e (htrap A C v hv.1 hv.2 x hx hball z hz))
  refine ⟨ħ, hħ, fun v hv hvK x hx ⟨z, hz, hne⟩ hbot => ?_⟩
  exact hq _ (mem_image_of_mem _ ⟨hv, hvK⟩) hv.dirichlet_le _ (mem_image_of_mem _ hx)
    ⟨z, hz, fun he => hne (T.isClosedEmbedding.injective he)⟩ hbot

/-- **Compactness up to breaking.**  Bounded strips in a compact set for structures converging to
`J'`, with ends at common points, have a subsequence that converges to a chain of non-constant
strips for `J'` through common points, from the negative to the positive end of the subsequence. -/
theorem exists_subseq_isChainLimit_of_mem (T : IsStripTarget (E := E) T₀ T₁ e) (hK : IsCompact K)
    {J : ℕ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => J p.1 z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => J' z.1) (z, y))))
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x), J' s x (J' s x a) = -a)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) z => J' z.1) x)
    (hA0 : 0 ≤ A) {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsBoundedStrip T₀ T₁ e (J n) A C (v n))
    (hvK : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v n z ∈ K)
    {x y : ℕ → X} (hx : ∀ n, x n ∈ T₀ ∩ T₁) (hy : ∀ n, y n ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (v n z)) (e (x n)) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e (v n z)) (e (y n)) < ε) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (p : Fin (m + 1) → X) (w : Fin m → ℝ × ℝ → X) (c : ℕ → Fin m → ℝ),
      StrictMono ψ ∧ IsChainLimit (fun n => e ∘ v (ψ n)) m (e ∘ p) (fun i => e ∘ w i) c ∧
      (∀ j, p j ∈ T₀ ∩ T₁) ∧ ∀ i, IsStripSolution T₀ T₁ (fun z => J' z.1) univ (w i) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc := by
  obtain ⟨ρ, hρ, hsep, htrap⟩ := exists_trap_radius_of_mem T hK hsq hcorner
  obtain ⟨ħ, hħ, hquant⟩ := exists_quantum_of_mem T hK hsq hcorner
    (fun x z hz y hy => tendsto_chartCoeff_const (J := fun n z => J n z.1) (hJ x z hz) hy) A C
  obtain ⟨ψ, m, p, w, c, hψ, hchain, -, hpQ, -, -, hw⟩ := exists_isChainLimit
    (f := fun n => e ∘ v n) (N := (e ∘ ·) '' {v | IsBoundedStrip T₀ T₁ e J' A C v ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ K}) (Q := e '' (T₀ ∩ T₁)) (x := e ∘ x)
    (y := e ∘ y) hA0 hħ hρ (T.finite_inter.image e) hsep
    (fun n => ((hv n).contDiffOn T.contMDiff).continuousOn) (fun n => (hv n).dirichlet_le)
    (fun n => mem_image_of_mem _ (hx n)) (fun n => mem_image_of_mem _ (hy n)) hbot htop
    (by
      rintro _ ⟨v, hv, rfl⟩
      exact (hv.1.contDiffOn T.contMDiff).continuousOn)
    (fun φ τ hφ => by
      obtain ⟨χ, u, hχ, hu, hconv, hder⟩ := IsBoundedStrip.exists_subseq T
        (J := fun n => J (φ n))
        (fun x z hz y hy => (hJ x z hz y hy).comp
          ((hφ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd))
        (fun n => hv (φ n)) τ
      exact ⟨χ, e ∘ u, mem_image_of_mem _ ⟨hu, mem_of_tendsto_strip T.isClosedEmbedding hK
        (f := fun n z => v (φ (χ n)) (z.1, z.2 + τ (χ n)))
        (fun n z hz => hvK _ _ ⟨hz.1, mem_univ _⟩) hconv⟩, hχ, hconv, hder⟩)
    (by
      rintro _ ⟨v, hv, rfl⟩ _
      obtain ⟨x, hx, y, hy, h1, h2⟩ := exists_ends_of_mem T hK hv.1 hv.2
      exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, h1, h2⟩)
    (by
      rintro _ ⟨v, hv, rfl⟩ _ _ ⟨x, hx, rfl⟩ hball z hz
      exact congrArg e (htrap A C v hv.1 hv.2 x hx hball z hz))
    (by
      rintro _ ⟨v, hv, rfl⟩ _ _ ⟨x, hx, rfl⟩ ⟨z, hz, hne⟩ hbot
      exact hquant v hv.1 hv.2 x hx ⟨z, hz, fun he => hne (congrArg e he)⟩ hbot)
  choose p' hp' hpe using hpQ
  choose w' hw' hwe using fun i => (hw i).1
  obtain rfl : p = e ∘ p' := funext fun j => (hpe j).symm
  obtain rfl : w = fun i => e ∘ w' i := funext fun i => (hwe i).symm
  refine ⟨ψ, m, p', w', c, hψ, hchain, hp', fun i => ⟨(hw' i).1.solution, ?_⟩⟩
  obtain ⟨z, hz, hne⟩ := (hw i).2.2
  exact ⟨z, hz, fun he => hne (congrArg e he)⟩

end SeidelSmith
