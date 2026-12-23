/-
Breaking at a vertex of tamed solutions that solve the equation of a path outside small squares.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.Limit
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSubsequence

/-!
# Breaking at an end with shrinking squares

On an end of the strip let tamed solutions solve, outside boundedly many squares of sides tending
to zero, the equation of a path with tamed corners.  As they move little on small squares they
satisfy the input of breaking at a vertex: translates far out converge to strips of the path with
bounds on all derivatives, and a limit that is not constant takes a quantum of the energy.

## Main results

* `FloerTheory.BorderedUniqueness.exists_input_offSquares`: the input of breaking.
* `FloerTheory.BorderedUniqueness.exists_end_of_tamedSolution`: the end of one solution.
-/

open Set Metric Filter MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W} {K : Set X}
  {Tame : (∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) → Prop}
  (hsmall : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (D : Set (ℝ × ℝ))
    (F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (v : ℝ × ℝ → X),
    IsTamedSolution T₀ T₁ K Tame D F v →
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ D →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≤ ENNReal.ofReal η)

include hsmall in
omit [FiniteDimensional ℝ W] in
/-- **The end of one solution.**  A tamed solution of finite energy on a piece that contains an
end converges there to a common point of the two boundary sets. -/
theorem exists_end_of_tamedSolution (T : IsStripTarget (E := E) T₀ T₁ e) {D : Set (ℝ × ℝ)}
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsLocalStructureFamily T₀ T₁ D fun _ : Unit => J) {g : ℝ × ℝ → X}
    (hg : IsTamedSolution T₀ T₁ K Tame D J g) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {R : ℝ}
    (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ D)
    (hfin : dirichletIntegral (e ∘ g) (halfLine σ R) ≠ ⊤) :
    ∃ q ∈ T₀ ∩ T₁, ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
      dist (e (g z)) (e q) < ε := by
  choose! C hC using fun (r : ℝ) (hr : 0 < r) (k : ℕ) =>
    exists_deriv_bound_away T hJ (v := fun _ : Unit => g) (fun _ => hg.solution)
      (fun η hη δ hδ => by
        obtain ⟨ρ, hρ, h⟩ := hsmall η hη δ hδ
        exact ⟨ρ, hρ, fun _ => h D J g hg⟩) hr k
  exact exists_end_of_solution T hg.solution.isOpen hg.solution
    (fun r hr k z hz hzD => hC r hr k () z hz hzD) hσ hwin hfin

variable
  (hequi : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (D : Set (ℝ × ℝ))
    (F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (v : ℝ × ℝ → X),
    IsTamedSolution T₀ T₁ K Tame D F v →
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ ⊆ D →
    ∀ z' ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist z' z ≤ ρ → dist (v z') (v z) < ε)

include hsmall hequi in
/-- **Breaking with squares.**  Tamed solutions with bounded energy that on an end solve the
equation of a path outside squares of sides tending to zero satisfy the hypotheses of breaking at
the vertex. -/
theorem exists_input_offSquares (T : IsStripTarget (E := E) T₀ T₁ e) (hK : IsClosed K)
    {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hPfam : IsLocalStructureFamily T₀ T₁ univ fun (_ : Unit) (z : ℝ × ℝ) => P z.1)
    (hPc : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P z.1) (z, y))))
    (hsq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      P z.1 x (P z.1 x v) = -v)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) (z : ℝ × ℝ) => P z.1) x)
    (hPtame : ∀ s ∈ Ioo (0 : ℝ) 1, Tame (P s))
    {D : Set (ℝ × ℝ)} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {b₀ : ℝ}
    (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), b₀ ≤ σ * z.2 → closedBall z 1 ⊆ D)
    {F : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsTamedSolution T₀ T₁ K Tame D (F n) (v n))
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hone : ∀ n, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), b₀ ≤ σ * z.2 →
      (∀ i, δ n < dist z (Z n i)) → F n z (v n z) = P z.1 (v n z))
    {γ : ℕ → ℝ → C(Icc (0 : ℝ) 1, X)} (hγ : ∀ n t s, γ n t s = v n ((s : ℝ), σ * t))
    (hγc : ∀ n, ContinuousOn (γ n) (Ici b₀)) :
    ∃ (C : ℕ → ℝ) (ε κ : ℝ), CornerBreaking.Input (IsEndLine T₀ T₁ e P A C σ)
      (ContinuousMap.const _ '' (T₀ ∩ T₁)) ε κ γ (fun _ => b₀)
      fun n => endEnergy σ (e ∘ v n) := by
  classical
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  -- one bound for all strips of the path
  choose C hC using fun k : ℕ =>
    exists_deriv_bound_away T
      (hPfam.comp fun _ : {w : ℝ × ℝ → X //
        IsTamedSolution T₀ T₁ K Tame univ (fun z => P z.1) w} => ())
      (v := fun w => w.1) (fun w => w.2.solution) (fun η hη δ hδ => by
        obtain ⟨ρ, hρ, h⟩ := hsmall η hη δ hδ
        exact ⟨ρ, hρ, fun w => h univ _ w.1 w.2⟩) one_pos k
  -- translates far out, at the level of the maps
  have hwindow : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), Tendsto (fun n => τ n - b₀) atTop atTop →
      ∀ z : ℝ × ℝ, ∀ᶠ n in atTop, ∀ y ∈ closedBall z 1 ∩ S,
        b₀ ≤ σ * (y.2 + σ * τ n) ∧ y + (0, σ * τ n) ∈ D := fun φ τ hτ z => by
    filter_upwards [hτ.eventually_ge_atTop (|z.2| + 1)] with n hn y hy
    have h2 := hy.1
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le,
      abs_le] at h2
    have h := le_abs_self z.2
    have h' := neg_abs_le z.2
    have hb : b₀ ≤ σ * (y.2 + σ * τ n) := by
      rw [mul_add, ← mul_assoc, hσσ]
      rcases hσ with rfl | rfl <;> linarith [h2.2.1, h2.2.2]
    exact ⟨hb, hwin _ ⟨by simpa using hy.2.1, mem_univ _⟩ (by simpa using hb)
      (mem_closedBall_self zero_le_one)⟩
  have hlimit : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ τ : ℕ → ℝ,
      Tendsto (fun n => τ n - b₀) atTop atTop →
      ∀ g : ℝ × ℝ → X, ContinuousOn g S →
      (∀ z ∈ S, Tendsto (fun n => v (φ n) (z.1, z.2 + σ * τ n)) atTop (𝓝 (g z))) →
      IsStripSolution T₀ T₁ (fun z => P z.1) univ g ∧
        ∀ B : Set ℝ, MeasurableSet B → ∀ a : ℝ≥0∞, (∀ᶠ n in atTop, dirichletIntegral
            (e ∘ v (φ n)) ((· + σ * τ n) '' B) ≤ a) → dirichletIntegral (e ∘ g) B ≤ a := by
    intro φ hφ τ hτ g hgc hg
    have hfun : ∀ n, (fun z : ℝ × ℝ => v (φ n) (z + (0, σ * τ n))) =
        fun z : ℝ × ℝ => v (φ n) (z.1, z.2 + σ * τ n) :=
      fun n => funext fun z => congrArg (v (φ n)) (Prod.ext (by simp) rfl)
    have hsh : ∀ (n : ℕ) (B : Set ℝ),
        dirichletIntegral (e ∘ fun z : ℝ × ℝ => v (φ n) (z.1, z.2 + σ * τ n)) B =
          dirichletIntegral (e ∘ v (φ n)) ((· + σ * τ n) '' B) :=
      fun n B => dirichletIntegral_shift (e ∘ v (φ n)) (σ * τ n) B
    have hev : ∀ z ∈ univ ∩ S, ∃ r > 0, ∀ᶠ n in atTop,
        closedBall z r ⊆ (fun z : ℝ × ℝ => z + (0, σ * τ n)) ⁻¹' D ∧
        ∀ y ∈ closedBall z r ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
          (∀ i, δ (φ n) < dist y (Z (φ n) i - (0, σ * τ n))) →
          F (φ n) (y + (0, σ * τ n)) (v (φ n) (y.1, y.2 + σ * τ n)) =
            P y.1 (v (φ n) (y.1, y.2 + σ * τ n)) := fun z hz => by
      refine ⟨1 / 2, by norm_num, (hwindow φ τ hτ z).mono fun n hn => ⟨fun y hy => ?_,
        fun y hy hZ => ?_⟩⟩
      · set y' : ℝ × ℝ := (max 0 (min 1 y.1), y.2) with hy'
        have hy'z : y' ∈ closedBall z 1 := by
          have h2 := mem_closedBall.1 hy
          rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le] at h2
          rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le]
          refine ⟨⟨?_, ?_⟩, h2.2.trans (by norm_num)⟩ <;>
            rcases max_cases 0 (min 1 y.1) with h | h <;>
              rcases min_cases 1 y.1 with h' | h' <;>
                linarith [h2.1.1, h2.1.2, hz.2.1.1, hz.2.1.2]
        have hb := (hn y' ⟨hy'z, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
          mem_univ _⟩).1
        refine hwin (y'.1, y.2 + σ * τ n) ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
          mem_univ _⟩ hb ?_
        have h2 := mem_closedBall.1 hy
        rw [Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at h2
        rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
        refine ⟨⟨?_, ?_⟩, by simp⟩ <;> simp only [hy', Prod.fst_add, add_zero] <;>
          rcases max_cases 0 (min 1 y.1) with h | h <;>
            rcases min_cases 1 y.1 with h' | h' <;>
              linarith [h2.1.1, h2.1.2, hz.2.1.1, hz.2.1.2]
      · have h1 := (hn y ⟨closedBall_subset_closedBall (by norm_num) hy.1,
          Ioo_subset_Icc_self hy.2.1, mem_univ _⟩).1
        have h := hone (φ n) (y + (0, σ * τ n)) ⟨by simpa using hy.2.1, mem_univ _⟩
          (by simpa using h1) fun i => by
            have := hZ i
            rwa [← dist_add_right y (Z (φ n) i - (0, σ * τ n)) ((0 : ℝ), σ * τ n),
              sub_add_cancel] at this
        rw [congrArg (v (φ n)) (show y + ((0 : ℝ), σ * τ n) = (y.1, y.2 + σ * τ n) from
          Prod.ext (add_zero _) rfl)] at h
        simpa using h
    obtain ⟨hsol, hF⟩ := isStripSolution_limit_offSquares hsmall T isOpen_univ hPfam
      (fun x z hz _ y hy => hPc x z hz y hy)
      (v := fun n z => v (φ n) (z.1, z.2 + σ * τ n)) (A := A)
      (fun n => hfun n ▸ (hv (φ n)).translate (σ * τ n))
      (fun n => (hsh n univ).trans_le ((lintegral_mono_set
        (prod_mono subset_rfl (subset_univ _))).trans (hA _)))
      (Z := fun n i => Z (φ n) i - (0, σ * τ n)) (hδ.comp hφ) hev (by rwa [univ_inter])
      fun z hz => hg z hz.2
    exact ⟨hsol, fun B hB a ha => hF _ (fun y hy => ⟨mem_univ _, hy.1, mem_univ _⟩)
      (measurableSet_Ioo.prod hB) a (ha.mono fun n hn => (hsh n B).trans_le hn)⟩
  obtain ⟨ε, κ, hε, hκ, hbot, htop, heqc, hsep, hquantum⟩ :=
    exists_endLine_constants T hPc hsq hcorner C A hσ
  refine ⟨C, ε, κ, hε, hκ, hγc, fun n t _ => ENNReal.toReal_nonneg,
    fun n t _ t' _ h => ?_, fun φ hφ τ hτ => ?_, hbot, htop, heqc, hsep,
    fun φ hφ τ v' hv' hne hτ hlim => ?_⟩
  · exact ENNReal.toReal_mono
      ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans_lt
        ((hA n).trans_lt ENNReal.ofReal_lt_top)).ne
      (lintegral_mono_set (prod_mono subset_rfl fun x hx => h.trans hx))
  · -- translates subconverge
    let f : ℕ → S → X := fun n z => v (φ n) (z.1.1, σ * max b₀ (τ n + σ * z.1.2))
    have heqf : Equicontinuous f := fun z₀ => by
      rw [Metric.equicontinuousAt_iff_right]
      intro η hη
      obtain ⟨ρ, hρ, h⟩ := hequi η hη 1 one_pos
      filter_upwards [closedBall_mem_nhds z₀ hρ] with z hz n
      rw [dist_comm]
      refine h D _ _ (hv (φ n)) (z₀.1.1, σ * max b₀ (τ n + σ * z₀.1.2)) ⟨z₀.2.1, mem_univ _⟩
        (hwin _ ⟨z₀.2.1, mem_univ _⟩ ?_) (z.1.1, σ * max b₀ (τ n + σ * z.1.2))
        ⟨z.2.1, mem_univ _⟩ (le_trans ?_ (mem_closedBall.1 hz))
      · rw [← mul_assoc, hσσ, one_mul]
        exact le_max_left _ _
      · rw [Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq (σ * _), ← mul_sub,
          abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
        refine max_le_max le_rfl ?_
        rw [max_comm b₀, max_comm b₀]
        refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
        rw [show τ n + σ * z.1.2 - (τ n + σ * z₀.1.2) = σ * (z.1.2 - z₀.1.2) by ring, abs_mul,
          show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul, Real.dist_eq]
    obtain ⟨ψ, g₀, hψ, hg₀, hlim⟩ := exists_subseq_tendstoLocallyUniformly heqf
    set g : ℝ × ℝ → X := fun z =>
      if hz : z ∈ S then g₀ ⟨z, hz⟩ else g₀ ⟨((0 : ℝ), (0 : ℝ)), by simp [hS]⟩
    have hgres : ∀ z : S, g z.1 = g₀ z := fun z => dif_pos z.2
    have hgc : ContinuousOn g S := continuousOn_iff_continuous_domRestrict.2
      (hg₀.congr fun z => (hgres z).symm)
    have hτψ : Tendsto (fun n => τ (ψ n) - b₀) atTop atTop := hτ.comp hψ.tendsto_atTop
    have hpt : ∀ z ∈ S, Tendsto (fun n => v (φ (ψ n)) (z.1, z.2 + σ * τ (ψ n))) atTop
        (𝓝 (g z)) := fun z hz => by
      have h := hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (⟨z, hz⟩ : S))
      rw [← hgres ⟨z, hz⟩] at h
      refine h.congr' ?_
      filter_upwards [hτψ.eventually_ge_atTop |z.2|] with n hn
      have hle : b₀ ≤ τ (ψ n) + σ * z.2 := by
        rcases hσ with rfl | rfl <;> linarith [le_abs_self z.2, neg_abs_le z.2]
      change v (φ (ψ n)) (z.1, σ * max b₀ (τ (ψ n) + σ * z.2)) = _
      rw [max_eq_right hle, mul_add, ← mul_assoc, hσσ, one_mul, add_comm (σ * τ (ψ n))]
    obtain ⟨hsol, hFatou⟩ := hlimit _ (hφ.comp hψ).tendsto_atTop _ hτψ g hgc hpt
    have htamed : IsTamedSolution T₀ T₁ K Tame univ (fun z => P z.1) g := by
      refine ⟨hsol, ?_, ⟨(0, 0), mem_univ _, Or.inl rfl⟩, fun z hz => ?_,
        fun z hz => hPtame _ hz.2.1⟩
      · rw [univ_inter]
        exact isPreconnected_Ioo.prod isPreconnected_univ
      · refine hK.mem_of_tendsto (hpt z hz.2) ?_
        filter_upwards [hwindow (φ ∘ ψ) _ hτψ z] with n hn
        have h := hn z ⟨mem_closedBall_self zero_le_one, hz.2⟩
        have h' := h.2
        rw [show z + ((0 : ℝ), σ * τ (ψ n)) = (z.1, z.2 + σ * τ (ψ n)) from
          Prod.ext (add_zero _) rfl] at h'
        exact (hv _).mem _ ⟨h', hz.2.1, mem_univ _⟩
    let line : ℝ → C(Icc (0 : ℝ) 1, X) := fun t =>
      ⟨fun s => g ((s : ℝ), σ * t), hgc.comp_continuous (by fun_prop) fun s => ⟨s.2, mem_univ _⟩⟩
    refine ⟨ψ, hψ, line, ⟨g, ⟨hsol, ?_, fun k z hz => ?_⟩, fun t s => rfl⟩, fun L η hη => ?_⟩
    · exact hFatou univ MeasurableSet.univ _ (Eventually.of_forall fun n =>
        (lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (hA _))
    · exact hC k ⟨g, htamed⟩ z hz (subset_univ _)
    · set Q : Set S := Subtype.val ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (-L) L)
      have hQ : IsCompact Q := (isClosed_Icc.prod isClosed_univ).isClosedEmbedding_subtypeVal
        |>.isCompact_preimage (isCompact_Icc.prod isCompact_Icc)
      have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQ).1
        hlim.tendstoLocallyUniformlyOn
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu η hη,
        hτψ.eventually_ge_atTop |L|] with n hn hnL t ht
      refine (ContinuousMap.dist_le hη.le).2 fun s => ?_
      have hmem : ((s : ℝ), σ * t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-L) L := ⟨s.2, by
        rcases hσ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]⟩
      have h := hn ⟨_, ⟨s.2, mem_univ _⟩⟩ hmem
      rw [← hgres, dist_comm] at h
      refine le_of_lt (lt_of_eq_of_lt ?_ h)
      change dist (γ (φ (ψ n)) (τ (ψ n) + t) s) (g ((s : ℝ), σ * t)) = _
      rw [hγ]
      change _ = dist (v (φ (ψ n)) ((s : ℝ), σ * max b₀ (τ (ψ n) + σ * (σ * t)))) _
      rw [← mul_assoc σ σ t, hσσ, one_mul, max_eq_right (by linarith [le_abs_self L, ht.1])]
  · -- a quantum is lost
    obtain ⟨w, hw, hline⟩ := hv'
    have hq := hquantum v' w hw hline hne
    rw [dirichletIntegral_univ_eq_iSup] at hq
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 hq
    set L : ℝ := k + 1
    have hk' : ENNReal.ofReal κ < dirichletIntegral (e ∘ w) (Ioo (-L) L) :=
      hk.trans_le (lintegral_mono_set (prod_mono subset_rfl
        fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    refine ⟨L, ?_⟩
    by_contra hcon
    obtain ⟨χ, hχ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    have hwc : ContinuousOn w S := by
      have := hw.solution.contMDiffOn.continuousOn
      rwa [univ_inter] at this
    obtain ⟨-, hFatou⟩ := hlimit _ (hφ.comp hχ).tendsto_atTop (τ ∘ χ) (hτ.comp hχ.tendsto_atTop)
      w hwc fun z hz => by
      have h := ((continuous_eval_const (⟨z.1, hz.1⟩ : Icc (0 : ℝ) 1)).tendsto _).comp
        ((hlim.tendsto (σ * z.2)).comp hχ.tendsto_atTop)
      rw [hline, ← mul_assoc, hσσ, one_mul] at h
      refine h.congr fun n => ?_
      simp only [Function.comp_apply, hγ, mul_add, ← mul_assoc, hσσ, one_mul,
        add_comm (σ * τ (χ n))]
    refine hk'.not_ge (hFatou _ measurableSet_Ioo _ (Eventually.of_forall fun n => le_of_lt ?_))
    rw [image_add_const_Ioo]
    by_contra hge
    refine hbad n (le_endEnergy_sub ((hA _).trans_lt ENNReal.ofReal_lt_top).ne hσ
      (by positivity) ?_)
    rw [sub_eq_add_neg, add_comm _ (-L), add_comm _ L]
    exact not_lt.1 hge

end FloerTheory.BorderedUniqueness

end
