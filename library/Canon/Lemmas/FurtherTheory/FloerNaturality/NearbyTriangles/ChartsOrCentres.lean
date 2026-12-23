/-
The charts of a sequence of triangles are bounded unless their energy concentrates.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Concentration
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.TorusFamilies

/-!
# Bounded charts or centres of concentration

Let families over the triangle with totally real tori converge to a nearly symmetric one, and let
maps of the disc solve their equations with bounded Dirichlet integral.  Either the three charts of
the maps satisfy the hypotheses of compactness, or a fixed amount of the integral lies in shrinking
squares about points at a distance from the punctures.

## Main results

* `FurtherTheory.FloerNaturality.isBoundedChart_of_small`: one chart.
* `FurtherTheory.FloerNaturality.exists_concentration_of_isTorusFamily`: the centres.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N}
  {P₁ P₂ P₃ : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {P₁' P₂' P₃' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {R : ℝ} {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : ∀ n, IsTorusFamily D (P₁ n) (P₂ n) (P₃ n) R (K n))
  (hfam : IsTorusFamily D P₁' P₂' P₃' R J) (hKJ : Tendsto K atTop (𝓝 J))

include hK hfam hKJ

/-- The values of converging families along a segment of the triangle converge as paths. -/
theorem tendsto_path_of_isTorusFamily {r : ℂ} (hr : ‖r‖ = 1) {t : ℝ}
    (hav : ∀ s ∈ Icc (0 : ℝ) 1, discChart r ((s : ℂ) + t * I) ∉ triangleVertices)
    {Pn : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hPn : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, K n (discChart r ((s : ℂ) + t * I)) = Pn n s)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, J (discChart r ((s : ℂ) + t * I)) = P s)
    (p : SymmetricProductSpace D.Surface D.d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a b : ℝ)
    {y : Fin D.d → ℂ} (hy : y ∈ (chartAt (Fin D.d → ℂ) p).target) :
    Tendsto (fun q : ℕ × (Fin D.d → ℂ) =>
        chartCoeff (chartAt (Fin D.d → ℂ) p) (fun z => Pn q.1 z.1) ((s, a), q.2))
      (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) p) (fun z => P z.1) ((s, b), y))) := by
  have hmem : discChart r ((s : ℂ) + t * I) ∈ puncturedTriangle :=
    ⟨mem_closedBall_zero_iff.2 (norm_discChart_le hr (re_coord_mem (p := (s, t)) ⟨hs, mem_univ _⟩)),
      hav s hs⟩
  have h := tendsto_chartCoeff_of_contDiffOn (fun n => (hK n).contDiffOn) hfam.contDiffOn hKJ p
    (g := fun w : ℝ × ℝ => discChart r ((w.1 : ℂ) + t * I)) (z := (s, a)) hmem hy
  simp only [chartCoeff] at h ⊢
  rw [← hP _ hs]
  exact h.congr fun q => by rw [hPn _ _ hs]

variable (Δ : MultiAnalyticData D) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {A : ℝ}

/-- **A chart without energy in small squares** satisfies the hypotheses of compactness. -/
theorem isBoundedChart_of_small {a b : Fin N} (hne : a ≠ b)
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      e) {c : Circle} {r : ℂ} (hr : (c : ℂ) = r)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hav : ∀ p ∈ O ∩ Icc (0 : ℝ) 1 ×ˢ univ, discChart r (p.1 + p.2 * I) ∉ triangleVertices)
    {T : ℝ} (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T ≤ σ * z.2 → closedBall z 1 ⊆ O)
    (hsol : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      (fun p => K n (discChart r (p.1 + p.2 * I))) O
      (cornerForm r (diskExtension (u n))))
    (hloc : IsLocalStructureFamily (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) O
      fun n p => K n (discChart r (p.1 + p.2 * I)))
    (hsmall : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ n,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ O →
        squareIntegral (e ∘ cornerForm r (diskExtension (u n))) z s ≤ ENNReal.ofReal η)
    (hA : ∀ n, dirichletIntegral (e ∘ cornerForm r (diskExtension (u n))) univ ≤
      ENNReal.ofReal A)
    {Pn : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hPn : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T ≤ σ * z.2 →
      K n (discChart r (z.1 + z.2 * I)) = Pn n z.1)
    (hPJ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T ≤ σ * z.2 →
      J (discChart r (z.1 + z.2 * I)) = P z.1)
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P) :
    IsBoundedChart (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) e c σ O T A K J P u := by
  subst hr
  obtain ⟨hsq, hc, hk⟩ := Δ.path_facts hP hne
  have hT : T ≤ σ * (σ * T) := by rcases hσ with rfl | rfl <;> simp
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, ((s, σ * T) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun s hs => ⟨hs, mem_univ _⟩
  exact ⟨he, hσ, hO, hav, hwin, hsol, hloc, hsmall, hA,
    fun p z hz hzD y hy => tendsto_chartCoeff_of_contDiffOn (fun n => (hK n).contDiffOn)
      hfam.contDiffOn hKJ p (g := fun w : ℝ × ℝ => discChart (c : ℂ) (w.1 + w.2 * I))
      ⟨mem_closedBall_zero_iff.2 (norm_discChart_le (Circle.norm_coe c) (re_coord_mem hz)),
        hav z ⟨hzD, hz⟩⟩ hy,
    ⟨Pn, hPn, fun p z hz y hy => tendsto_path_of_isTorusFamily hK hfam hKJ (Circle.norm_coe c)
      (t := σ * T) (fun s hs => hav (s, σ * T)
        ⟨hwin _ (hline s hs) hT (mem_closedBall_self zero_le_one), hline s hs⟩)
      (fun n s hs => hPn n (s, σ * T) (hline s hs) hT) (fun s hs => hPJ (s, σ * T) (hline s hs) hT)
      p hz.1 z.2 z.2 hy⟩, hsq, hc, hk⟩

/-- **Centres of concentration.**  If the three charts of maps that solve the equations of the
families do not satisfy the hypotheses of compactness, then along a subsequence a fixed amount of
their Dirichlet integral lies in shrinking squares about points at a distance from the punctures. -/
theorem exists_concentration_of_isTorusFamily {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₁')
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₂')
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₃')
    (hsol : ∀ n, IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        (fun p => K n (discChart 1 (p.1 + p.2 * I))) upperDomain
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun p => K n (discChart 1 (p.1 + p.2 * I))) lowerDomain
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
        (fun p => K n (discChart (-I) (p.1 + p.2 * I))) cornerDomain
        (cornerForm (-I) (diskExtension (u n))))
    (hA₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hA₂ : ∀ n,
      dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hnot : ¬ ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' K J P₁' u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' K J P₂' u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' K J P₃' u) :
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ (φ : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (ρ : ℕ → ℝ), StrictMono φ ∧
      Tendsto ρ atTop (𝓝 0) ∧ (∀ k, z k ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      ((∀ k, δ ≤ dist (z k) 0 ∧ ENNReal.ofReal η <
          squareIntegral (e ∘ cornerForm 1 (diskExtension (u (φ k)))) (z k) (ρ k)) ∨
        ∀ k, (z k).2 ≤ -δ ∧ ENNReal.ofReal η <
          squareIntegral (e ∘ cornerForm (-I) (diskExtension (u (φ k)))) (z k) (ρ k)) := by
  have hcpt := isCompact_iff_compactSpace.1 hKJ.isCompact_insert_range
  let m : ℕ → ↥(insert J (range K)) := fun n => ⟨K n, mem_insert_of_mem _ (mem_range_self n)⟩
  have hpaths : ∀ o : ↥(insert J (range K)), ∃ Q₁ Q₂ Q₃, IsTorusFamily D Q₁ Q₂ Q₃ R o.1 := by
    rintro ⟨F, rfl | ⟨n, rfl⟩⟩
    exacts [⟨_, _, _, hfam⟩, ⟨_, _, _, hK n⟩]
  choose Q₁ Q₂ Q₃ hQ using hpaths
  -- the families in the three charts
  have hstrip : ∀ {O : Set (ℝ × ℝ)}, (0, 0) ∉ O → ∀ a b, IsLocalStructureFamily
      (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) O
      fun n (p : ℝ × ℝ) => K n (discChart 1 (p.1 + p.2 * I)) := fun {O} h0 a b δ hδ => by
    obtain ⟨F, hF, heq⟩ := exists_structureFamily_strip continuous_subtype_val hQ hδ
    exact ⟨fun n => F (m n), (hF b a).comp m, fun n z hz hzO => heq (m n) z hz (not_le.1 fun h =>
      h0 (hzO (mem_closedBall.2 ((dist_comm ((0 : ℝ), (0 : ℝ)) z).trans_le h))))⟩
  have hcorner : IsLocalStructureFamily (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
      cornerDomain fun n (p : ℝ × ℝ) => K n (discChart (-I) (p.1 + p.2 * I)) := fun δ hδ => by
    obtain ⟨F, hF, heq⟩ := exists_structureFamily_corner continuous_subtype_val hQ hδ
    have hfar : ∀ {z : ℝ × ℝ}, closedBall z δ ⊆ cornerDomain → ∀ a : ℝ, δ < dist z (a, 0) :=
      fun {z} hzO a => not_le.1 fun h => lt_irrefl (0 : ℝ)
        (hzO (mem_closedBall.2 ((dist_comm (a, (0 : ℝ)) z).trans_le h)))
    exact ⟨fun n => F (m n), (hF l j).comp m, fun n z hz hzO => heq (m n) z hz (hfar hzO 0)
      (hfar hzO 1) (le_of_lt (show z.2 < 0 from hzO (mem_closedBall_self hδ.le)))⟩
  -- the windows and the vertices
  set T : ℝ := |R| + 2
  have hT : R < T ∧ 2 ≤ T := ⟨by linarith [le_abs_self R], by linarith [abs_nonneg R]⟩
  have hball : ∀ {z w : ℝ × ℝ}, w ∈ closedBall z 1 → |w.2 - z.2| ≤ 1 := fun hw =>
    (le_max_right _ _).trans (mem_closedBall.1 hw)
  have hav : ∀ {O : Set (ℝ × ℝ)}, (0, 0) ∉ O → ∀ p ∈ O ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      discChart 1 (p.1 + p.2 * I) ∉ triangleVertices := fun {O} h0 p hp => by
    rw [discChart, one_mul]
    exact stripMap_notMem_vertices (re_coord_mem hp.2) fun h => h0 ((Prod.ext
      (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h) :
        p = (0, 0)) ▸ hp.1)
  have h0l : ((0 : ℝ), (0 : ℝ)) ∉ lowerDomain := by simp [lowerDomain]
  have h0u : ((0 : ℝ), (0 : ℝ)) ∉ upperDomain := by simp [upperDomain]
  by_contra hno
  push Not at hno
  refine hnot ⟨T, A, ?_, ?_, ?_⟩
  · refine isBoundedChart_of_small hK hfam hKJ Δ hij (he i j hij) Circle.coe_one (Or.inr rfl)
      isOpen_lowerDomain (hav h0l)
      (fun z _ h w hw => Or.inr (show w.2 < 0 by linarith [(abs_le.1 (hball hw)).2]))
      (fun n => (hsol n).2.1) (hstrip h0l i j) ?_ hA₁
      (fun n z hz h => ((hK n).eq_path hz).1 (by linarith) (by linarith))
      (fun z hz h => (hfam.eq_path hz).1 (by linarith) (by linarith)) hab
    by_contra h
    obtain ⟨η, hη, δ, hδ, φ, z, ρ, hφ, hρ, hz⟩ := exists_concentration_of_not_small hA₁ h
    obtain ⟨⟨k, hk⟩, -⟩ := hno η hη δ hδ φ z ρ hφ hρ (fun k => (hz k).1)
    refine absurd (hk (not_lt.1 fun hlt => h0l ((hz k).2.1 ?_))) (not_le.2 (hz k).2.2)
    exact mem_closedBall.2 (by rw [dist_comm]; exact hlt.le)
  · refine isBoundedChart_of_small hK hfam hKJ Δ hjl (he j l hjl) (r := -I) rfl (Or.inr rfl)
      isOpen_cornerDomain
      (fun p hp => discChart_notMem_vertices (re_coord_mem hp.2) (by rw [im_coord]; exact hp.1))
      (fun z _ h w hw => show w.2 < 0 by linarith [(abs_le.1 (hball hw)).2])
      (fun n => (hsol n).2.2) hcorner ?_ hA₂
      (fun n z hz h => ((hK n).eq_path hz).2.1 (by linarith) (by linarith))
      (fun z hz h => (hfam.eq_path hz).2.1 (by linarith) (by linarith)) hbc
    by_contra h
    obtain ⟨η, hη, δ, hδ, φ, z, ρ, hφ, hρ, hz⟩ := exists_concentration_of_not_small hA₂ h
    obtain ⟨-, k, hk⟩ := hno η hη δ hδ φ z ρ hφ hρ (fun k => (hz k).1)
    refine absurd (hk ?_) (not_le.2 (hz k).2.2)
    have h0 : (z k).2 + δ < 0 := (hz k).2.1 (show ((z k).1, (z k).2 + δ) ∈ closedBall (z k) δ by
      simp [mem_closedBall, Prod.dist_eq, abs_of_pos hδ, hδ.le])
    linarith
  · refine isBoundedChart_of_small hK hfam hKJ Δ hil (he i l hil) Circle.coe_one (Or.inl rfl)
      isOpen_upperDomain (hav h0u)
      (fun z _ h w hw => Or.inr (show 0 < w.2 by linarith [(abs_le.1 (hball hw)).1]))
      (fun n => (hsol n).1) (hstrip h0u i l) ?_ hA₁
      (fun n z hz h => ((hK n).eq_path hz).2.2 (by linarith) (by linarith))
      (fun z hz h => (hfam.eq_path hz).2.2 (by linarith) (by linarith)) hac
    by_contra h
    obtain ⟨η, hη, δ, hδ, φ, z, ρ, hφ, hρ, hz⟩ := exists_concentration_of_not_small hA₁ h
    obtain ⟨⟨k, hk⟩, -⟩ := hno η hη δ hδ φ z ρ hφ hρ (fun k => (hz k).1)
    refine absurd (hk (not_lt.1 fun hlt => h0u ((hz k).2.1 ?_))) (not_le.2 (hz k).2.2)
    exact mem_closedBall.2 (by rw [dist_comm]; exact hlt.le)

end FurtherTheory.FloerNaturality
