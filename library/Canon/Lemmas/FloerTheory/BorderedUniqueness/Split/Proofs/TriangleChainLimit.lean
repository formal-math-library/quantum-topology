/-
Compactness of triangles for a family scaled inside small squares of the ends.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleBreaking
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Oscillation.SmallOscillation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.ChartLimit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.TriangleCharts

/-!
# Breaking of scaled triangles

Let triangles of classes free of the basepoints solve the equations of a family scaled towards the
complex structure, the scaling differing from the identity only inside boundedly many squares of
the ends whose sides tend to zero.  A subsequence converges off the vertices to a triangle of the
family itself, and its classes are eventually those of the limit with discs of the paths at the
vertices spliced in.

## Main results

* `FloerTheory.BorderedUniqueness.exists_subseq_breaking_offSquares`: the compactness.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter MeasureTheory HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.CornerBreaking (Chain)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include Δ in
/-- A path of the data gives a family for compactness on the whole strip. -/
theorem isLocalStructureFamily_path {a b : Fin N} (hab : a ≠ b)
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P) :
    IsLocalStructureFamily (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) univ
      fun (_ : Unit) (z : ℝ × ℝ) => P z.1 :=
  fun _ _ => ⟨_, (Δ.pairData a b hab).isStructureFamily (J := fun _ : Unit => P) continuous_const
    (fun _ => hP), fun _ _ _ _ => rfl⟩

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hadm : D.IsAdmissible)
  (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ k))
  (hF₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P₀ 0) (P₀ 1) (P₀ 2) T F₀)

include hij hjl hil hadm hP₀ hF₀ in
/-- **Breaking of scaled triangles.**  A subsequence converges to a triangle of the family, and
its classes are eventually obtained from that of the limit by splicing in discs of the paths. -/
theorem exists_subseq_breaking_offSquares {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {ψ : ℕ → D.TriClass x y v} (hfree : ∀ n, IsWFreeTriangle D.w (ψ n))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hcls : ∀ n, ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 (u n), Quot.mk _ ⟨u n, h⟩ = ψ n)
    (hfin : ∀ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q) n,
      energy G (ball 0 1) (diskExtension (u n)) ≠ ⊤)
    {c : ℕ → ℂ → ℝ} (hscaled : ∀ n, IsScaledTriangle F₀ (c n) (u n))
    {ι : Type*} [Finite ι] {Z₁ Z₂ : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hone : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, c n z ≠ 1 →
      (∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z = discChart 1 (q.1 + q.2 * Complex.I) ∧
          ε₀ ≤ dist q 0 ∧ ∃ a, dist q (Z₁ n a) ≤ δ n) ∨
        ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          z = discChart (-Complex.I) (q.1 + q.2 * Complex.I) ∧
            q.2 ≤ -ε₀ ∧ ∃ a, dist q (Z₂ n a) ≤ δ n) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v') (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      StrictMono φ ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c₀ ∧
      ∀ R : ∀ (g : D.Generator i j) (g' : D.Generator j l) (g'' : D.Generator i l),
          D.TriClass g g' g'' → Prop,
        R x' y' v' c₀ →
        (∀ g g' h h' (d : D.DiscClass g g') e,
          (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve j)) g.1 g'.1 d, ∃ z, w z ≠ g'.1) →
          R g' h h' e → R g h h' (spliceFirst d e)) →
        (∀ g h h' g'' (d : D.DiscClass h h') e,
          (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
            (torus (range ∘ D.curve l)) h.1 h'.1 d, ∃ z, w z ≠ h'.1) →
          R g h' g'' e → R g h g'' (spliceSecond d e)) →
        (∀ g g' h h' (d : D.DiscClass h' h) e,
          (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 2) (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve l)) h'.1 h.1 d, ∃ z, w z ≠ h'.1) →
          R g g' h' e → R g g' h (spliceThird e d)) →
        ∃ e : D.TriClass x y v, R x y v e ∧ ∀ᶠ n in atTop, ψ (φ n) = e := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  choose hW hψ using hcls
  obtain ⟨O, hO, hwO, hav⟩ := exists_avoid_of_isScaledTriangle Δ hF₀
  have hav' : ∀ n z, ∀ q ∈ SymmetricProductSpace.points (u n z), q ∉ O := fun n =>
    hav (c n) (u n) (hscaled n) x y v (hW n) ((hψ n).symm ▸ hfree n)
  obtain ⟨Ct, hCt, htame⟩ := exists_scaledFamily_taming Δ hF₀
  obtain ⟨Nw, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  -- one energy bound
  obtain ⟨Mb, hMb⟩ := Δ.exists_multiplicity_bound_triangle hadm hij hjl hil x y v
  obtain ⟨Ke, hKe⟩ := exists_energy_le_of_isScaledTriangle Δ hF₀ G
  obtain ⟨Cd, hCd⟩ := exists_forall_dirichletIntegral_cornerForm_le G (he i j hij).contMDiff
  set A : ℝ := ((Cd * (Ke * Mb) : ℝ≥0) : ℝ)
  have hen : ∀ (r : Circle) n,
      dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) univ ≤ ENNReal.ofReal A :=
    fun r n => by
      refine (hCd r (u n) (hscaled n).contMDiffOn_ball).trans ?_
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
      exact mul_le_mul_right (hKe (c n) (u n) (hscaled n) x y v (hW n) (hfin G n) Mb
        (hMb _ ((hψ n).symm ▸ hfree n) fun z hz m hm =>
          ((hscaled n).multiplicity_nonneg Δ hF₀ (hW n) (Δ.marked_finite_and_off.2 z hz) hm).1)) _
  -- tamed solutions
  set K : Set (SymmetricProductSpace D.Surface D.d) :=
    {q | ∀ a ∈ SymmetricProductSpace.points q, a ∉ O}
  have hK : IsClosed K := isClosed_setOf_points_notMem hO
  have hsm : ∀ {a b : Fin N}, a ≠ b → _ := fun {a b} hab =>
    exists_small_energy_isTamedSolution Δ hab hO hwO (he a b hab).contMDiff hCt
  have hmove : ∀ {a b : Fin N}, a ≠ b → ∀ ε > (0 : ℝ), ∀ δ' > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (U : Set (ℝ × ℝ))
        (F : ℝ × ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
        (g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d),
      IsTamedSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) K
        (IsTamedStructure Δ Ct) U F g →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ' ⊆ U →
        ∀ z' ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist z' z ≤ ρ → dist (g z') (g z) < ε :=
    fun {a b} hab ε hε δ' hδ' => by
      obtain ⟨ρ, hρ, h⟩ := exists_dist_embedding_lt Δ hab hO hwO (he a b hab) hCt hδ' hε
      exact ⟨ρ, hρ, fun U F g hg => h U F g hg.solution hg.isPreconnected hg.exists_edge
        (fun w hw => hg.mem w hw) fun w hw => hg.tame w hw⟩
  have hsol := fun n => (hscaled n).isTamedSolution Δ hF₀ htame (hW n) (hav' n)
  -- the bad points
  set Bad : ℕ → Set ℂ := fun n => {z | z ∈ ball (0 : ℂ) 1 ∧ c n z ≠ 1}
  have hbad : ∀ n, ∀ z ∈ Bad n, _ := fun n z hz => hone n z hz.1 hz.2
  have hgood : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, z ∉ Bad n →
      Scaling.scaledPath (fun _ _ => c n z) (fun _ => F₀ z) 0 = F₀ z := fun n z hz hzB => by
    rw [show c n z = 1 from not_not.1 fun h => hzB ⟨hz, h⟩]
    exact scaledFamily_one Δ hF₀ (ball_subset_puncturedTriangle hz)
  obtain ⟨bt, hbt⟩ := exists_time_avoids hbad hε₀
  set b : ℝ := max (max bt (|T| + 1)) 2
  have hb₁ : bt ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have hbT : |T| + 1 ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hb₂ : 2 ≤ b := le_max_right _ _
  have hTlt : T < b := by linarith [le_abs_self T]
  -- the three charts
  have hS : ∀ {z : ℝ × ℝ}, z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → ∀ {r : ℂ}, ‖r‖ = 1 →
      discChart r (z.1 + z.2 * Complex.I) ∈ ball (0 : ℂ) 1 := fun hz _ hr =>
    mem_ball_zero_iff.2 (norm_discChart_lt hr (by rw [re_coord]; exact hz.1))
  have hnorm : ∀ {r : ℂ}, ‖r‖ = 1 → ∀ {z : ℝ × ℝ}, z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      discChart r (z.1 + z.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun hr z hz =>
    mem_closedBall_zero_iff.2 (norm_discChart_le hr (by rw [re_coord]; exact hz.1))
  have havup : ∀ p ∈ (upperDomain ∪ lowerDomain) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      discChart 1 (p.1 + p.2 * Complex.I) ∈ puncturedTriangle := fun p hp => by
    refine ⟨hnorm norm_one hp.2, ?_⟩
    rw [discChart, one_mul]
    refine stripMap_notMem_vertices (re_coord_mem hp.2) fun h => ?_
    have h1 : p.1 = 0 := by simpa using congrArg Complex.re h
    have h2 : p.2 = 0 := by simpa using congrArg Complex.im h
    rcases hp.1 with (h' | h') | (h' | h') <;> linarith
  have havc : ∀ p ∈ cornerDomain ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      discChart (-Complex.I) (p.1 + p.2 * Complex.I) ∈ puncturedTriangle := fun p hp =>
    ⟨hnorm (by simp) hp.2,
      discChart_notMem_vertices (re_coord_mem hp.2) (by rw [im_coord]; exact hp.1)⟩
  have hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (b ≤ -1 * z.2 → closedBall z 1 ⊆ lowerDomain ∧ closedBall z 1 ⊆ cornerDomain) ∧
        (b ≤ 1 * z.2 → closedBall z 1 ⊆ upperDomain) := fun z _ => by
    have hball : ∀ w ∈ closedBall z 1, |w.2 - z.2| ≤ 1 := fun w hw => by
      rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hw
      exact hw.2
    exact ⟨fun h => ⟨fun w hw => Or.inr (by linarith [(abs_le.1 (hball w hw)).2]),
      fun w hw => show w.2 < 0 by linarith [(abs_le.1 (hball w hw)).2]⟩,
      fun h w hw => Or.inr (by linarith [(abs_le.1 (hball w hw)).1])⟩
  -- the paths
  obtain ⟨hsq₁, hc₁, hk₁⟩ := Δ.path_facts (hP₀ 0) hij
  obtain ⟨hsq₂, hc₂, hk₂⟩ := Δ.path_facts (hP₀ 1) hjl
  obtain ⟨hsq₃, hc₃, hk₃⟩ := Δ.path_facts (hP₀ 2) hil
  have hends : ∀ {z : ℝ × ℝ}, z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      (b ≤ -1 * z.2 → F₀ (discChart 1 (z.1 + z.2 * Complex.I)) = P₀ 0 z.1 ∧
        F₀ (discChart (-Complex.I) (z.1 + z.2 * Complex.I)) = P₀ 1 z.1) ∧
      (b ≤ 1 * z.2 → F₀ (discChart 1 (z.1 + z.2 * Complex.I)) = P₀ 2 z.1) := fun hz => by
    obtain ⟨e₁, e₂, e₃⟩ := Δ.eq_path_of_mem_ends hF₀ hz
    exact ⟨fun h => ⟨e₁ (by linarith) (by linarith), e₂ (by linarith) (by linarith)⟩,
      fun h => e₃ (by linarith) (by linarith)⟩
  have hPtame : ∀ s ∈ Ioo (0 : ℝ) 1, IsTamedStructure Δ Ct (P₀ 0 s) ∧
      IsTamedStructure Δ Ct (P₀ 1 s) ∧ IsTamedStructure Δ Ct (P₀ 2 s) := fun s hs => by
    have hl : ((s, -b) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      ⟨Ioo_subset_Icc_self hs, mem_univ _⟩
    have hu' : ((s, b) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      ⟨Ioo_subset_Icc_self hs, mem_univ _⟩
    have hball : ∀ (t : ℝ) {r : ℂ}, ‖r‖ = 1 →
        IsTamedStructure Δ Ct (F₀ (discChart r ((s : ℂ) + t * Complex.I))) := fun t _ hr =>
      isTamedStructure_family Δ hF₀ htame
        (ball_subset_puncturedTriangle (hS (z := (s, t)) ⟨hs, mem_univ _⟩ hr))
    obtain ⟨h₀, h₁⟩ := (hends hl).1 (by simp)
    have h₂ := (hends hu').2 (by simp)
    exact ⟨h₀ ▸ hball (-b) norm_one, h₁ ▸ hball (-b) (by simp), h₂ ▸ hball b norm_one⟩
  -- the inputs of breaking
  have hI := fun {a b' : Fin N} (hab : a ≠ b') {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)}
      (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P) =>
    exists_input_offSquares (hsm hab) (hmove hab) (he a b' hab) hK
      (isLocalStructureFamily_path Δ hab hP) (Δ.path_facts hP hab).2.1
      (Δ.path_facts hP hab).1 (Δ.path_facts hP hab).2.2
  obtain ⟨C₁, ε₁, κ₁, hI₁⟩ := hI hij (hP₀ 0) (fun s hs => (hPtame s hs).1) (σ := -1)
    (Or.inr rfl) (b₀ := b) (fun z hz h => ((hwin z hz).1 h).1) (fun n => (hsol n).2.1)
    (A := A) (fun n => by simpa using hen 1 n) (Z := Z₁) hδ
    (fun n z hz h hout => by
      have hzb := hS hz (r := 1) norm_one
      refine congrFun ((hgood n _ hzb fun hB => ?_).trans
        ((hends ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩).1 h).1) _
      obtain ⟨a, ha⟩ := (hbt n z hz).1 (by linarith [neg_le_abs z.2]) hB
      exact (hout a).not_ge ha)
    (γ := fun n => endSlice 1 (-1) (u n))
    (fun n t s => by rw [endSlice_apply, Circle.coe_one])
    fun n => (continuous_endSlice 1 (-1) (u n)).continuousOn
  obtain ⟨C₂, ε₂, κ₂, hI₂⟩ := hI hjl (hP₀ 1) (fun s hs => (hPtame s hs).2.1) (σ := -1)
    (Or.inr rfl) (b₀ := b) (fun z hz h => ((hwin z hz).1 h).2) (fun n => (hsol n).2.2)
    (A := A) (fun n => hen circleNegI n) (Z := Z₂) hδ
    (fun n z hz h hout => by
      have hzb := hS hz (r := -Complex.I) (by simp)
      refine congrFun ((hgood n _ hzb fun hB => ?_).trans
        ((hends ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩).1 h).2) _
      obtain ⟨a, ha⟩ := (hbt n z hz).2 (by linarith) hB
      exact (hout a).not_ge ha)
    (γ := fun n => endSlice circleNegI (-1) (u n))
    (fun n t s => endSlice_apply _ _ _ t s)
    fun n => (continuous_endSlice circleNegI (-1) (u n)).continuousOn
  obtain ⟨C₃, ε₃, κ₃, hI₃⟩ := hI hil (hP₀ 2) (fun s hs => (hPtame s hs).2.2) (σ := 1)
    (Or.inl rfl) (b₀ := b) (fun z hz h => (hwin z hz).2 h) (fun n => (hsol n).1)
    (A := A) (fun n => by simpa using hen 1 n) (Z := Z₁) hδ
    (fun n z hz h hout => by
      have hzb := hS hz (r := 1) norm_one
      refine congrFun ((hgood n _ hzb fun hB => ?_).trans
        ((hends ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩).2 h)) _
      obtain ⟨a, ha⟩ := (hbt n z hz).1 (by linarith [le_abs_self z.2]) hB
      exact (hout a).not_ge ha)
    (γ := fun n => endSlice 1 1 (u n))
    (fun n t s => by rw [endSlice_apply, Circle.coe_one])
    fun n => (continuous_endSlice 1 1 (u n)).continuousOn
  set T₁' := torus (range ∘ D.curve i)
  set T₂' := torus (range ∘ D.curve j)
  set T₃' := torus (range ∘ D.curve l)
  set Gv : Set (SymmetricProductSpace D.Surface D.d) := T₂' ∩ T₁' ∪ T₃' ∩ T₂' ∪ T₃' ∩ T₁'
  obtain ⟨ε, hε, hεle, hsep⟩ := exists_separation
    (G := ContinuousMap.const (Icc (0 : ℝ) 1) '' Gv)
    ((((he i j hij).finite_inter.union (he j l hjl).finite_inter).union
      (he i l hil).finite_inter).image _)
    (lt_min hI₁.pos_radius (lt_min hI₂.pos_radius hI₃.pos_radius))
  have hsep' : ∀ g ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' Gv,
      ∀ g' ∈ ContinuousMap.const (Icc (0 : ℝ) 1) '' Gv, dist g g' ≤ ε → g = g' :=
    fun g hg g' hg' h => hsep g hg g' hg' (h.trans (by linarith))
  set κ := min κ₁ (min κ₂ κ₃)
  have hκ : 0 < κ := lt_min hI₁.pos_quantum (lt_min hI₂.pos_quantum hI₃.pos_quantum)
  have hI₁' := (hI₁.enlarge (G' := ContinuousMap.const (Icc (0 : ℝ) 1) '' Gv)
    (image_mono fun q hq => Or.inl (Or.inl hq)) hε
    (hεle.trans (min_le_left _ _)) hsep').mono hε le_rfl hκ (min_le_left _ _)
  have hI₂' := (hI₂.enlarge (G' := ContinuousMap.const (Icc (0 : ℝ) 1) '' Gv)
    (image_mono fun q hq => Or.inl (Or.inr hq)) hε
    (hεle.trans ((min_le_right _ _).trans (min_le_left _ _))) hsep').mono hε le_rfl hκ
      ((min_le_right _ _).trans (min_le_left _ _))
  have hI₃' := (hI₃.enlarge (G' := ContinuousMap.const (Icc (0 : ℝ) 1) '' Gv)
    (image_mono fun q hq => Or.inr hq) hε
    (hεle.trans ((min_le_right _ _).trans (min_le_right _ _))) hsep').mono hε le_rfl hκ
      ((min_le_right _ _).trans (min_le_right _ _))
  have hE : ∀ (σ : ℝ) (r : Circle) n,
      endEnergy σ (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) b ≤ A := fun σ r n =>
    ENNReal.toReal_le_of_le_ofReal (NNReal.coe_nonneg _)
      ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (hen r n))
  -- continuous limits solve the equation of the family
  have hlimit : ∀ (φ : ℕ → ℕ) (f : ℂ → SymmetricProductSpace D.Surface D.d), StrictMono φ →
      ContinuousOn f puncturedTriangle →
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ puncturedTriangle →
        Tendsto (fun n => u (φ n) z) atTop (𝓝 (f z))) →
      (IsStripSolution T₂' T₁' (fun p => F₀ (discChart 1 (p.1 + p.2 * Complex.I))) lowerDomain
          (cornerForm 1 f) ∧ ∃ q ∈ T₂' ∩ T₁', ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
            dist (e (cornerForm 1 f z)) (e q) < ε) ∧
      (∃ q ∈ T₃' ∩ T₂', ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
            dist (e (cornerForm (circleNegI : ℂ) f z)) (e q) < ε) ∧
      (IsStripSolution T₃' T₁' (fun p => F₀ (discChart 1 (p.1 + p.2 * Complex.I))) upperDomain
          (cornerForm 1 f) ∧ ∃ q ∈ T₃' ∩ T₁', ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine 1 R,
            dist (e (cornerForm 1 f z)) (e q) < ε) := by
    intro φ f hφ hfc hlim
    obtain ⟨θ, B, hθ, hB, hB'⟩ := exists_subseq_avoids_disc (Bad := fun n => Bad (φ n))
      (fun n => hbad (φ n)) (hδ.comp hφ.tendsto_atTop) hε₀
    have heq : ∀ z ∈ puncturedTriangle, z ∉ B → ∃ U ∈ 𝓝 z, ∀ᶠ n in atTop,
        ∀ y ∈ ball (0 : ℂ) 1 ∩ U,
          Scaling.scaledPath (fun _ _ => c (φ (θ n)) y) (fun _ => F₀ y) 0 = F₀ y :=
      fun z hz hzB => by
        obtain ⟨U, hU, hev⟩ := hB' z hz.1 hz.2 hzB
        exact ⟨U, hU, hev.mono fun n hn y hy =>
          hgood _ y hy.1 fun h => disjoint_left.1 hn h hy.2⟩
    have hlim' : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ puncturedTriangle →
        Tendsto (fun n => u (φ (θ n)) z) atTop (𝓝 (f z)) := fun z hz =>
      (hlim z hz).comp hθ.tendsto_atTop
    have hTame : ∀ z ∈ ball (0 : ℂ) 1, IsTamedStructure Δ Ct (F₀ z) := fun z hz =>
      isTamedStructure_family Δ hF₀ htame (ball_subset_puncturedTriangle hz)
    have hcst : Continuous fun _ : Unit => F₀ := continuous_const
    have hfamc := fun (a b' : Fin N) =>
      Δ.isLocalStructureFamily_corner hcst (fun _ => hF₀) a b'
    have h₁ := exists_limit_chart (hsm hij) (he i j hij) hK 1
      (fun p hp => by simpa using havup p ⟨Or.inr hp.1, hp.2⟩) (J' := F₀)
      (by simpa using Δ.isLocalStructureFamily_lower hcst (fun _ => hF₀) j i)
      (fun q z hz hzD w hw => Δ.tendsto_chartCoeff_triangles (fun _ => hF₀) hF₀
        tendsto_const_nhds q (g := fun p => discChart _ (p.1 + p.2 * Complex.I))
        (by simpa using havup z ⟨Or.inr hzD, hz⟩) hw)
      hTame (fun n => by simpa using (hsol (φ (θ n))).2.1) (fun n => hen 1 _) hB heq hfc hlim'
      (Or.inr rfl) fun z hz h => ((hwin z hz).1 h).1
    have h₂ := exists_limit_chart (hsm hjl) (he j l hjl) hK circleNegI havc (J' := F₀)
      (hfamc l j)
      (fun q z hz hzD w hw => Δ.tendsto_chartCoeff_triangles (fun _ => hF₀) hF₀
        tendsto_const_nhds q (g := fun p => discChart _ (p.1 + p.2 * Complex.I))
        (havc z ⟨hzD, hz⟩) hw)
      hTame (fun n => (hsol (φ (θ n))).2.2) (fun n => hen circleNegI _) hB heq hfc hlim'
      (Or.inr rfl) fun z hz h => ((hwin z hz).1 h).2
    have h₃ := exists_limit_chart (hsm hil) (he i l hil) hK 1
      (fun p hp => by simpa using havup p ⟨Or.inl hp.1, hp.2⟩) (J' := F₀)
      (by simpa using Δ.isLocalStructureFamily_upper hcst (fun _ => hF₀) l i)
      (fun q z hz hzD w hw => Δ.tendsto_chartCoeff_triangles (fun _ => hF₀) hF₀
        tendsto_const_nhds q (g := fun p => discChart _ (p.1 + p.2 * Complex.I))
        (by simpa using havup z ⟨Or.inl hzD, hz⟩) hw)
      hTame (fun n => by simpa using (hsol (φ (θ n))).1) (fun n => hen 1 _) hB heq hfc hlim'
      (Or.inl rfl) fun z hz h => (hwin z hz).2 h
    simp only [Circle.coe_one] at h₁ h₃
    exact ⟨h₁, h₂.2, h₃⟩
  -- equicontinuity and the values at the vertices
  have heqc : Equicontinuous fun n (z : {z : closedBall (0 : ℂ) 1 //
      (z : ℂ) ∉ ({-Complex.I, -1, Complex.I} : Set ℂ)}) => u n z.1 := by
    refine equicontinuous_of_charts fun U hU ε hε δ' hδ' => ?_
    rcases hU with rfl | rfl
    · obtain ⟨ρ, hρ, h⟩ := hmove hil ε hε δ' hδ'
      exact ⟨ρ, hρ, fun n => h _ _ _ (hsol n).1⟩
    · obtain ⟨ρ, hρ, h⟩ := hmove hij ε hε δ' hδ'
      exact ⟨ρ, hρ, fun n => h _ _ _ (hsol n).2.1⟩
  have hval : ∀ (n : ℕ) (z : closedBall (0 : ℂ) 1),
      (z : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) → u n z = u 0 z := by
    intro n z hz
    rcases hz with h | h | h
    · rw [(hW n).1 z h, (hW 0).1 z h]
    · rw [(hW n).2.1 z h, (hW 0).2.1 z h]
    · rw [(hW n).2.2.1 z h, (hW 0).2.2.1 z h]
  have hdown : ∀ ε > 0, ∃ δ' > 0, ∀ q q' : SymmetricProductSpace D.Surface D.d,
      dist (e q) (e q') < δ' → dist q q' < ε := fun ε hε => ⟨ε, hε, fun _ _ h => h⟩
  have hv₁ : (endVertex 1 (-1) (Or.inr rfl) : ℂ) = -Complex.I := by simp [endVertex]
  have hv₂ : (endVertex circleNegI (-1) (Or.inr rfl) : ℂ) = -1 := by
    simp [endVertex, circleNegI, Complex.I_mul_I]
  have hv₃ : (endVertex 1 1 (Or.inl rfl) : ℂ) = Complex.I := by simp [endVertex]
  have hext : ∀ (φ : ℕ → ℕ) (g : closedBall (0 : ℂ) 1 → SymmetricProductSpace D.Surface D.d),
      StrictMono φ →
      ContinuousOn g {z | (z : ℂ) ∉ ({-Complex.I, -1, Complex.I} : Set ℂ)} →
      TendstoLocallyUniformlyOn (fun n => ⇑(u (φ n))) g atTop
        {z | (z : ℂ) ∉ ({-Complex.I, -1, Complex.I} : Set ℂ)} →
      ∀ q : closedBall (0 : ℂ) 1, (q : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) →
        ∃ q' ∈ Gv, Tendsto g (𝓝[≠] q) (𝓝 q') := by
    intro φ g hφ hgc hloc q hq
    set f : ℂ → SymmetricProductSpace D.Surface D.d := fun z =>
      if hz : z ∈ closedBall (0 : ℂ) 1 then g ⟨z, hz⟩ else g ⟨0, by simp⟩
    have hf : ∀ z : closedBall (0 : ℂ) 1, f (z : ℂ) = g z := fun z => dif_pos z.2
    have hfc : ContinuousOn f puncturedTriangle := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hι : Continuous fun z : puncturedTriangle =>
          (⟨z.1, z.2.1⟩ : closedBall (0 : ℂ) 1) := by fun_prop
      exact (hgc.comp_continuous hι fun z => z.2.2).congr fun z => (hf ⟨z.1, z.2.1⟩).symm
    obtain ⟨⟨-, q₁, hq₁, hl₁⟩, ⟨q₂, hq₂, hl₂⟩, -, q₃, hq₃, hl₃⟩ :=
      hlimit φ f hφ hfc fun z hz => hf z ▸ hloc.tendsto_at hz.2
    rcases hq with h | h | h
    · refine ⟨q₁, Or.inl (Or.inl hq₁), ?_⟩
      rw [show q = endVertex 1 (-1) (Or.inr rfl) from Subtype.ext (h.trans hv₁.symm)]
      exact tendsto_vertex_of_end 1 _ hf hdown (by simpa using hl₁)
    · refine ⟨q₂, Or.inl (Or.inr hq₂), ?_⟩
      rw [show q = endVertex circleNegI (-1) (Or.inr rfl) from Subtype.ext (h.trans hv₂.symm)]
      exact tendsto_vertex_of_end circleNegI _ hf hdown hl₂
    · refine ⟨q₃, Or.inr hq₃, ?_⟩
      rw [show q = endVertex 1 1 (Or.inl rfl) from Subtype.ext (h.trans hv₃.symm)]
      exact tendsto_vertex_of_end 1 _ hf hdown (by simpa using hl₃)
  obtain ⟨φ, U, hφ, hloc, hchain⟩ := exists_subseq_triangle_chains hval heqc hext
    (two_pos.trans_le hb₂) (C := A) (ε := ε) (κ := κ)
    (Line := fun r σ => if (r : ℂ) = 1 then
        (if σ = 1 then IsEndLine T₃' T₁' e (P₀ 2) A C₃ 1
          else IsEndLine T₂' T₁' e (P₀ 0) A C₁ (-1))
      else IsEndLine T₃' T₂' e (P₀ 1) A C₂ (-1))
    (E := fun r σ n => endEnergy σ (e ∘ cornerForm (r : ℂ) (diskExtension (u n))))
    fun r σ hσ hr => by
      rcases hr with h | ⟨h, rfl⟩
      · obtain rfl : r = 1 := Circle.ext (h.trans Circle.coe_one.symm)
        rcases hσ with rfl | rfl
        · simp only [Circle.coe_one, if_pos]
          exact ⟨hI₃', fun n => by simpa using hE 1 1 n⟩
        · simp only [Circle.coe_one, if_pos, if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
          exact ⟨hI₁', fun n => by simpa using hE (-1) 1 n⟩
      · obtain rfl : r = circleNegI := Circle.ext h
        simp only [if_neg coe_circleNegI_ne_one]
        exact ⟨hI₂', fun n => hE (-1) circleNegI n⟩
  -- the limit triangle
  have hlimU : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ puncturedTriangle →
      Tendsto (fun n => u (φ n) z) atTop (𝓝 (diskExtension U (z : ℂ))) := fun z hz => by
    rw [diskExtension, dif_pos z.2]
    exact (hloc {z} isCompact_singleton (disjoint_singleton_left.2 hz.2)).tendsto_at rfl
  obtain ⟨⟨hsol₁, x', hx', hendx⟩, ⟨y', hy', hendy⟩, hsol₃, v', hv', hendv⟩ :=
    hlimit φ (diskExtension U) hφ (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (U.continuous.comp (f := fun z : puncturedTriangle => ⟨z.1, z.2.1⟩)
        (by fun_prop)).congr fun z => by
          simp [diskExtension, z.2.1, -mem_closedBall]) hlimU
  have hec : Continuous e := (he i j hij).isClosedEmbedding.continuous
  have hinj : Function.Injective e := (he i j hij).isClosedEmbedding.injective
  have hx : U (endVertex 1 (-1) (Or.inr rfl)) = x' :=
    eq_of_end 1 _ U hec hinj (by simpa using hendx)
  have hy : U (endVertex circleNegI (-1) (Or.inr rfl)) = y' :=
    eq_of_end circleNegI _ U hec hinj hendy
  have hv : U (endVertex 1 1 (Or.inl rfl)) = v' := eq_of_end 1 _ U hec hinj (by simpa using hendv)
  have hUv : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ) = -Complex.I → U z = x') ∧
      ((z : ℂ) = -1 → U z = y') ∧ ((z : ℂ) = Complex.I → U z = v') := fun z =>
    ⟨fun h => hx ▸ congrArg U (Subtype.ext (h.trans hv₁.symm)),
      fun h => hy ▸ congrArg U (Subtype.ext (h.trans hv₂.symm)),
      fun h => hv ▸ congrArg U (Subtype.ext (h.trans hv₃.symm))⟩
  have hedge : ∀ (R : Set (SymmetricProductSpace D.Surface D.d)), IsClosed R →
      ∀ z : closedBall (0 : ℂ) 1, (∀ n, u n z ∈ R) → ((z : ℂ) = -Complex.I → x' ∈ R) →
      ((z : ℂ) = -1 → y' ∈ R) → ((z : ℂ) = Complex.I → v' ∈ R) → U z ∈ R := by
    intro R hR z hun h1 h2 h3
    by_cases hz : (z : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ)
    · rcases hz with h | h | h
      · rw [(hUv z).1 h]; exact h1 h
      · rw [(hUv z).2.1 h]; exact h2 h
      · rw [(hUv z).2.2 h]; exact h3 h
    · have h := hlimU z ⟨z.2, hz⟩
      rw [diskExtension, dif_pos z.2] at h
      exact hR.mem_of_tendsto h (Eventually.of_forall fun n => hun _)
  have hWU : IsWhitneyTriangle T₁' T₂' T₃' x' y' v' U := by
    refine ⟨fun z => (hUv z).1, fun z => (hUv z).2.1, fun z => (hUv z).2.2,
      fun z hn hre => hedge _ (he i j hij).isClosed_one z (fun n => (hW n).2.2.2.1 z hn hre)
        (fun _ => hx'.2) (fun h => ?_) fun _ => hv'.2,
      fun z hn hre him => hedge _ (he i j hij).isClosed_zero z
        (fun n => (hW n).2.2.2.2.1 z hn hre him)
        (fun _ => hx'.1) (fun _ => hy'.2) fun h => ?_,
      fun z hn hre him => hedge _ (he i l hil).isClosed_zero z
        (fun n => (hW n).2.2.2.2.2 z hn hre him)
        (fun h => ?_) (fun _ => hy'.1) fun _ => hv'.1⟩
    · rw [h] at hre; simp at hre; linarith
    · rw [h] at him; simp at him; linarith
    · rw [h] at him; simp at him; linarith
  obtain ⟨-, hch₁⟩ := hchain 1 (-1) (Or.inr rfl) (Or.inl Circle.coe_one)
  obtain ⟨-, hch₂⟩ := hchain circleNegI (-1) (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨-, hch₃⟩ := hchain 1 1 (Or.inl rfl) (Or.inl Circle.coe_one)
  rw [hx, (hW 0).1 _ hv₁] at hch₁
  rw [hy, (hW 0).2.1 _ hv₂] at hch₂
  rw [hv, (hW 0).2.2.1 _ hv₃] at hch₃
  simp only [Circle.coe_one, if_pos, if_neg (by norm_num : (-1 : ℝ) ≠ 1)] at hch₁
  simp only [if_neg coe_circleNegI_ne_one] at hch₂
  simp only [Circle.coe_one, if_pos] at hch₃
  have hsm' := contMDiffOn_of_cornerForm hsol₃ hsol₁
  refine ⟨φ, ⟨x', hx'.2, hx'.1⟩, ⟨y', hy'.2, hy'.1⟩, ⟨v', hv'.2, hv'.1⟩, Quot.mk _ ⟨U, hWU⟩, U,
    hφ, ⟨hWU, rfl, hsm'.mono fun z hz => mem_puncturedTriangle_of_mem_ball hz,
      fun z hz => mfderiv_I_eq_of_cornerForm (fun w hw => (hF₀.2.1 w
        (mem_puncturedTriangle_of_mem_ball hw)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hsol₃ hz⟩,
    fun R hR hR₁ hR₂ hR₃ => ?_⟩
  obtain ⟨Nc, hNo, hNd, hN⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  have hlines : ∀ {a b' : Fin N} (hab' : a ≠ b') {P : ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q} {C : ℕ → ℝ} {σ : ℝ}
      {γ : ℝ → C(Icc (0 : ℝ) 1, SymmetricProductSpace D.Surface D.d)},
      IsEndLine (torus (range ∘ D.curve b')) (torus (range ∘ D.curve a)) e P A C σ γ →
      ∃ Dd p p', IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b')) p p' Dd ∧
        endSlice 1 σ Dd = γ := fun hab' _ _ _ _ h => h.exists_disc (he _ _ hab')
  obtain ⟨-, e', he', hev, -⟩ := exists_class_of_chains hN hNo hNd (fun n => hW (φ n)) hWU
    (fun K hK hd => hloc K hK hd) (two_pos.trans_le hb₂) hch₁ hch₂ hch₃
    (fun _ h => hlines hij h) (fun _ h => hlines hjl h) (fun _ h => hlines hil h)
    (fun _ p q m e => ∀ hp hq hm, R ⟨p, hp⟩ ⟨q, hq⟩ ⟨m, hm⟩ e)
    (fun _ _ _ => hR)
    (fun _ p p' q m Dd hD e hline hne hc' hp hq hm =>
      hR₁ ⟨p, hp⟩ ⟨p', (D.mem_of_isWhitneyDisk hD).2⟩ ⟨q, hq⟩ ⟨m, hm⟩ _ e
        ⟨Dd, hline.mem_moduliSpace (Or.inr rfl) (hP₀ 0).1 hD, hne⟩
        (hc' (D.mem_of_isWhitneyDisk hD).2 hq hm))
    (fun _ p q q' m Dd hD e hline hne hc' hp hq hm =>
      hR₂ ⟨p, hp⟩ ⟨q, hq⟩ ⟨q', (D.mem_of_isWhitneyDisk hD).2⟩ ⟨m, hm⟩ _ e
        ⟨Dd, hline.mem_moduliSpace (Or.inr rfl) (hP₀ 1).1 hD, hne⟩
        (hc' hp (D.mem_of_isWhitneyDisk hD).2 hm))
    (fun _ p q m m' Dd hD e hline hne hc' hp hq hm =>
      hR₃ ⟨p, hp⟩ ⟨q, hq⟩ ⟨m, hm⟩ ⟨m', (D.mem_of_isWhitneyDisk hD).1⟩ _ e
        ⟨Dd, hline.mem_moduliSpace (Or.inl rfl) (hP₀ 2).1 hD, hne⟩
        (hc' hp hq (D.mem_of_isWhitneyDisk hD).1))
  exact ⟨e', he' x.2 y.2 v.2, hev.mono fun n hn => (hψ (φ n)).symm.trans hn⟩

end FloerTheory.BorderedUniqueness

end
