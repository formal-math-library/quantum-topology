/-
Limits of translates of solutions in bands where the translated structures have limits.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChartLimit

/-!
# Translates in bands with asymptotic structures

Let solutions on bands `L n ≤ t ≤ U n` of the strip solve the equations of structures whose
translates deep in the bands subconverge to members of a family.  Then the translates of the
solutions by times whose distances to the two ends of the bands tend to infinity have a subsequence
that converges, off finitely many points of concentration, to a solution for one of these members.
For structures that equal a path in the bands this is
`FloerAnalysis.IsStripTarget.exists_subseq_translate_limit`.

## Main definitions

* `FurtherProofs.FloerNaturality.deepTimes`: the times deep in a sequence of bands.
* `FurtherProofs.FloerNaturality.IsTranslateLimit`: the limit of translated structures.
* `FurtherProofs.FloerNaturality.HasTranslateLimits`: subconvergence to members of a family.
* `FurtherProofs.FloerNaturality.TendstoPath`: structures that tend to a path.

## Main results

* `FurtherProofs.FloerNaturality.TendstoPath.hasTranslateLimits`: a path as the only limit.
* `FurtherProofs.FloerNaturality.exists_subseq_translate_limit`: the translates.
-/

open Filter Set Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The times deep in the bands `L n ≤ t ≤ U n`, for large `n`. -/
def deepTimes (L U : ℕ → ℝ) : Filter (ℕ × ℝ) :=
  comap Prod.fst atTop ⊓
    (comap (fun p => p.2 - L p.1) atTop ⊓ comap (fun p => U p.1 - p.2) atTop)

/-- A family of times is deep in the bands if its distances to their ends tend to infinity. -/
theorem tendsto_deepTimes_iff {L U : ℕ → ℝ} {α : Type*} {l : Filter α} {f : α → ℕ × ℝ} :
    Tendsto f l (deepTimes L U) ↔ Tendsto (fun a => (f a).1) l atTop ∧
      Tendsto (fun a => (f a).2 - L (f a).1) l atTop ∧
        Tendsto (fun a => U (f a).1 - (f a).2) l atTop := by
  simp only [deepTimes, tendsto_inf, tendsto_comap_iff, Function.comp_def]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The structures `J n`, translated by the times `τ n`, tend to `G`, in the charts and at every
point of the strip. -/
def IsTranslateLimit
    (J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (τ : ℕ → ℝ)
    (G : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
    Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (J p.1) ((z.1, z.2 + τ p.1), p.2))
      (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) G (z, y)))

/-- A limit of translates is that of every subsequence. -/
theorem IsTranslateLimit.of_eventually_eq {τ : ℕ → ℝ}
    {G : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : IsTranslateLimit J τ G) {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop)
    {J' : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {τ' : ℕ → ℝ}
    (hev : ∀ᶠ n in atTop, J' n = J (ν n) ∧ τ' n = τ (ν n)) : IsTranslateLimit J' τ' G :=
  fun x z hz y hy => ((h x z hz y hy).comp ((hν.comp tendsto_fst).prodMk tendsto_snd)).congr'
    ((tendsto_fst.eventually hev).mono fun p hp => by
      simp only [Function.comp_apply, hp.1, hp.2])

/-- Along the filter `l` of pairs `(n, t)` the structures `J n`, translated by `t`, subconverge to
members of the family `G`. -/
def HasTranslateLimits (l : Filter (ℕ × ℝ))
    (J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) {ι : Type*}
    (G : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ (χ : ℕ → ℕ) (τ : ℕ → ℝ), Tendsto (fun n => (χ n, τ n)) atTop l →
    ∃ (ψ : ℕ → ℕ) (i : ι), StrictMono ψ ∧
      IsTranslateLimit (fun n => J (χ (ψ n))) (fun n => τ (ψ n)) (G i)

/-- Translates have limits along finer filters. -/
theorem HasTranslateLimits.mono {ι : Type*}
    {G : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {l l' : Filter (ℕ × ℝ)} (h : HasTranslateLimits l J G) (hl : l' ≤ l) :
    HasTranslateLimits l' J G := fun χ τ hτ => h χ τ (hτ.mono_right hl)

/-- The structures `J n` at the time `t` tend to the path `P` as `n` and `σ t` tend to infinity, in
the charts and at every point of the interval. -/
def TendstoPath (σ : ℝ)
    (J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ (x : X), ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ (chartAt E x).target,
    Tendsto (fun p : (ℕ × ℝ) × E => chartCoeff (chartAt E x) (J p.1.1) ((s, p.1.2), p.2))
      ((atTop ×ˢ comap (σ * ·) atTop) ×ˢ 𝓝 y)
      (𝓝 (chartCoeff (chartAt E x) (fun z => P z.1) ((s, 0), y)))

/-- **A path as the only limit.**  The translates of structures that tend to a path tend to the
path. -/
theorem TendstoPath.hasTranslateLimits {σ : ℝ}
    {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : TendstoPath σ J P) :
    HasTranslateLimits (atTop ×ˢ comap (σ * ·) atTop) J fun (_ : Unit) z => P z.1 := by
  refine fun χ τ hτ => ⟨id, (), strictMono_id, fun x z hz y hy => ?_⟩
  have hτ' : Tendsto (fun n => (χ n, z.2 + τ n)) atTop (atTop ×ˢ comap (σ * ·) atTop) := by
    obtain ⟨hχ, hσ⟩ := tendsto_prod_iff'.1 hτ
    refine hχ.prodMk (tendsto_comap_iff.2 ?_)
    exact (tendsto_atTop_add_const_left _ (σ * z.2) (tendsto_comap_iff.1 hσ)).congr
      fun n => (mul_add _ _ _).symm
  have h' := (h x z.1 hz.1 y hy).comp ((hτ'.comp tendsto_fst).prodMk tendsto_snd)
  have e : chartCoeff (chartAt E x) (fun z => P z.1) ((z.1, 0), y) =
      chartCoeff (chartAt E x) (fun z => P z.1) (z, y) := by
    simp only [chartCoeff]
    rfl
  rw [e] at h'
  exact h'

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [CompactSpace X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {G : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Translates in bands.**  Let solutions in bands `L n ≤ t ≤ U n` of the strip, of structures
whose translates deep in the bands subconverge to members of `G`, have bounded Dirichlet integral.
Their translates by times deep in the bands have a subsequence with a punctured limit that solves
the equation of a member of `G` on the whole strip, the limit of the structures. -/
theorem exists_subseq_translate_limit (T : IsStripTarget (E := E) T₀ T₁ e)
    (hG : IsStructureFamily T₀ T₁ G) {D : ℕ → Set (ℝ × ℝ)} {L U : ℕ → ℝ}
    (hwin : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 ∈ Icc (L n) (U n) →
      closedBall z 1 ⊆ D n)
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripSolution T₀ T₁ (J n) (D n) (v n))
    (hJ : HasTranslateLimits (deepTimes L U) J G)
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) {q : ℝ} (hq : 0 < q)
    (hbd : ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ n z, closedBall z r ⊆ D n →
      squareIntegral (e ∘ v n) z r < ENNReal.ofReal q →
        ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
          ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)
    {χ : ℕ → ℕ} {τ : ℕ → ℝ} (hτ : Tendsto (fun n => (χ n, τ n)) atTop (deepTimes L U)) :
    ∃ (ψ : ℕ → ℕ) (i : ι) (B : Set (ℝ × ℝ)) (w : ℝ × ℝ → X), StrictMono ψ ∧
      IsTranslateLimit (fun n => J (χ (ψ n))) (fun n => τ (ψ n)) (G i) ∧
      IsStripSolution T₀ T₁ (G i) univ w ∧
      dirichletIntegral (e ∘ w) univ ≤ ENNReal.ofReal A ∧
      IsPuncturedLimit (fun k z => e (v (χ (ψ k)) (z.1, z.2 + τ (ψ k)))) q B (e ∘ w) := by
  obtain ⟨θ, i, hθ, hlim⟩ := hJ χ τ hτ
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨-, hτL, hτU⟩ := tendsto_deepTimes_iff.1 (hτ.comp hθ.tendsto_atTop)
  have hadd : ∀ (z : ℝ × ℝ) (a : ℝ), z + ((0 : ℝ), a) = (z.1, z.2 + a) := fun z a =>
    Prod.ext (by simp) (by simp)
  set u : ℕ → ℝ × ℝ → X := fun n z => v (χ (θ n)) (z.1, z.2 + τ (θ n)) with hu
  set D' : ℕ → Set (ℝ × ℝ) := fun n => (fun z => z + ((0 : ℝ), τ (θ n))) ⁻¹' D (χ (θ n)) with hD'
  have hsol : ∀ n, IsStripSolution T₀ T₁ (fun z => J (χ (θ n)) (z + (0, τ (θ n)))) (D' n) (u n) :=
    fun n => by
      have h := (hv (χ (θ n))).translate_preimage (τ (θ n))
      simp only [hadd] at h ⊢
      simpa only [hD', hadd] using h
  have hAu : ∀ n, dirichletIntegral (e ∘ u n) univ ≤ ENNReal.ofReal A := fun n =>
    (dirichletIntegral_shift (e ∘ v (χ (θ n))) (τ (θ n)) univ).trans_le
      ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (hA _))
  obtain ⟨ψ, B, w, hψ, hBf, hBS, hw, hval, hder, hconc, hwA⟩ := T.exists_subseq_punctured_on
    (J := fun n z => J (χ (θ n)) (z + (0, τ (θ n)))) (J' := G i)
    (fun x z hz y hy => (hlim x z hz y hy).congr fun p => by
      simp only [hadd]
      rfl)
    hsol isOpen_univ (by rw [univ_inter]; exact Infinite.prod_right infinite_univ ⟨0, by simp⟩)
    (fun z hz => ⟨1, one_pos, by
      filter_upwards [hτL.eventually_ge_atTop (-z.2), hτU.eventually_ge_atTop z.2]
        with n hn hn' y hy
      simp only [Function.comp_apply] at hn hn'
      refine hwin (χ (θ n)) (z + (0, τ (θ n))) ⟨by simpa using hz.2.1, mem_univ _⟩ ?_ ?_
      · constructor <;> simp only [Prod.snd_add] <;> linarith
      · simpa [mem_closedBall, dist_add_right] using hy⟩) hq hAu
    fun k r hr => (hbd k r hr).imp fun C hC n z hz hzq p hp => by
      have h := hC (χ (θ n)) (z + (0, τ (θ n))) (fun y hy => by
        have := hz (show y - (0, τ (θ n)) ∈ closedBall z r by
          rw [mem_closedBall] at hy ⊢
          rwa [← dist_add_right _ _ ((0 : ℝ), τ (θ n)), sub_add_cancel])
        simpa [hD'] using this)
        (by
          rw [hadd, ← squareIntegral_shift]
          exact hzq) (p + (0, τ (θ n))) ⟨⟨by simpa using hp.1.1, mem_univ _⟩, by
          rw [mem_closedBall, dist_add_right]
          exact hp.2⟩
      rw [hadd, ← iteratedFDerivWithin_translate_strip] at h
      exact h
  rw [inter_univ] at hwA
  rw [univ_inter] at hval hder
  rw [← compl_eq_univ_sdiff] at hw
  obtain ⟨w', hw', hww⟩ := exists_solution_eqOn_compl
    (fun D z u hD hz hu hE => hu.exists_isStripSolution_update (i := i) T hG hD hz isCompact_univ
      (fun _ _ => mem_univ _) one_pos hE) hBf hBS hw
    (hwA.trans_lt ENNReal.ofReal_lt_top).ne
  have hl : IsPuncturedLimit (fun n => e ∘ u (ψ n)) q B (e ∘ w') :=
    IsPuncturedLimit.congr_off ⟨hBf, hBS, hval, hder, hconc⟩ fun z hz => congrArg e (hww hz.2)
  exact ⟨θ ∘ ψ, i, B, w', hθ.comp hψ, hlim.of_eventually_eq hψ.tendsto_atTop
      (Eventually.of_forall fun _ => ⟨rfl, rfl⟩), hw',
    (hl.dirichletIntegral_le_liminf MeasurableSet.univ).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => hAu (ψ n))), hl⟩

end FurtherProofs.FloerNaturality
