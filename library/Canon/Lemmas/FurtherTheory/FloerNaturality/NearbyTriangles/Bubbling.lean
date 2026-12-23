/-
The limit of triangles of converging families without bounded charts.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.VertexWindows

/-!
# Bubbling for converging families

Let families over the triangle with totally real tori converge to a nearly symmetric one, and let
maps `u n` of the disc solve their equations with bounded Dirichlet integral.  If the charts of
these maps do not satisfy the hypotheses of compactness, then maps `f n` near them have a
subsequence that converges off points of concentration to a triangle of the limit family and, in
windows at the three vertices, to discs, some of which join the corners; at one of these limits
there is a point of concentration.

## Main results

* `FurtherTheory.FloerNaturality.exists_bubbling_of_isTorusFamily`: the limit.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  {u f : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- The meeting at points of concentration, for a subsequence. -/
theorem MeetsAtConcentration.comp_subseq (h : MeetsAtConcentration Δ e u f) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    MeetsAtConcentration Δ e (fun n => u (φ n)) fun n => f (φ n) :=
  fun r hr a b hab χ t F O hχ => h r hr a b hab (fun n => φ (χ n)) t F O (hφ.comp hχ)

variable
  {P₁ P₂ P₃ : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {P₁' P₂' P₃' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {R : ℝ} {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

variable [FiniteDimensional ℝ W] in
/-- **Bubbling.**  Let maps `u n` of the disc with the corners `x`, `y`, `v` and bounded Dirichlet
integral solve the equations of converging families, without bounded charts, and let the maps `f n`
with these corners be near them and meet the regions of basepoints where the integral concentrates.
Then a subsequence of the maps `f n` has a limit triangle, windows with chains of discs at the three
vertices and a point of concentration. -/
theorem exists_bubbling_of_isTorusFamily (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₁')
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₂')
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P₃')
    (hK : ∀ n, IsTorusFamily D (P₁ n) (P₂ n) (P₃ n) R (K n))
    (hfam : IsTorusFamily D P₁' P₂' P₃' R J) (hKJ : Tendsto K atTop (𝓝 J))
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (hsol : ∀ n, IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        (fun p => K n (discChart 1 (p.1 + p.2 * I))) upperDomain
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun p => K n (discChart 1 (p.1 + p.2 * I))) lowerDomain
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
        (fun p => K n (discChart (-I) (p.1 + p.2 * I))) cornerDomain
        (cornerForm (-I) (diskExtension (u n)))) {A : ℝ}
    (hA₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hA₂ : ∀ n,
      dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (e (f n z)) (e (u n z)) < ε)
    (hmeet : MeetsAtConcentration Δ e u f)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (hx : ∀ n, ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = -I → u n V = x.1 ∧ f n V = x.1)
    (hy : ∀ n, ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = -1 → u n V = y.1 ∧ f n V = y.1)
    (hv : ∀ n, ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = I → u n V = v.1 ∧ f n V = v.1)
    {κ : Type*} [Finite κ] (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    (hnot : ¬ ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' K J P₁' u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' K J P₂' u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' K J P₃' u) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v')
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (B₀ : Set (ℝ × ℝ))
      (L₁ : Δ.EndBreaking (range D.w) h e P₁' 1 (-1) (fun k => f (φ k)) x x')
      (L₂ : Δ.EndBreaking (range D.w) h e P₂' (-I) (-1) (fun k => f (φ k)) y y')
      (L₃ : Δ.EndBreaking (range D.w) h e P₃' 1 1 (fun k => f (φ k)) v' v),
      StrictMono φ ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀ ∧
      Δ.IsBubbledCore (range D.w) e (fun k => f (φ k)) U B₀ ∧
      (B₀.Nonempty ∨ (∃ a, (L₁.points a).Nonempty) ∨ (∃ a, (L₂.points a).Nonempty) ∨
        ∃ a, (L₃.points a).Nonempty) := by
  classical
  obtain ⟨η, hη, δ, hδ, σ₀, zc, ρ, hσ₀, hρ, hzS, hcase⟩ :=
    exists_concentration_of_isTorusFamily hK hfam hKJ Δ hij hjl hil he hab hbc hac hsol hA₁ hA₂ hnot
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨τ, hτ, htime⟩ := exists_subseq_tendsto_trichotomy fun k => (zc k).2
  obtain ⟨s, hs, θ, hθ, hspace⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    fun k => (hzS (τ k)).1
  set ν : ℕ → ℕ := fun k => σ₀ (τ (θ k)) with hν
  have hνm : StrictMono ν := hσ₀.comp (hτ.comp hθ)
  set z : ℕ → ℝ × ℝ := fun k => zc (τ (θ k)) with hz
  have hρ' : Tendsto (fun k => ρ (τ (θ k))) atTop (𝓝 0) := hρ.comp (hτ.comp hθ).tendsto_atTop
  have hKν : ∀ n, _ := fun n => hK (ν n)
  have hlimK := hKJ.comp hνm.tendsto_atTop
  have hfν : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (e (f (ν n) z)) (e (u (ν n) z)) < ε := fun ε hε =>
    hνm.tendsto_atTop.eventually (hf ε hε)
  have hmν := hmeet.comp_subseq hνm
  -- the core
  obtain ⟨ε, hε, hεδ, hε1, hεc⟩ := exists_regions_of_core (δ / 2) (half_pos hδ)
  have hball₀ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∃ r > (0 : ℝ), ∀ᶠ _n : ℕ in atTop, closedBall z r ⊆ univ :=
    fun _ _ => ⟨1, one_pos, Eventually.of_forall fun _ => subset_univ _⟩
  obtain ⟨φ, x', y', v', c₀, U, q, B₁, B₂, B₃, hφ, hU, hP₁, hP₂, hP₃, hcore⟩ :=
    exists_bubbled_core_of_isTorusFamily Δ hij hjl hil hKν hfam hlimK he (E₁ := fun _ => univ)
      (E₂ := fun _ => univ) (fun n => by simpa only [inter_univ] using hsol (ν n))
      (fun z hz _ => hball₀ z hz) (fun z hz _ => hball₀ z hz) (fun n => hA₁ _) (fun n => hA₂ _)
      hfν hmν (half_pos hδ) hε hε1 hεc
  set Ψ : ℝ × ℝ → ℝ × ℝ := turnCoord (-I) with hΨ
  set B₀ : Set (ℝ × ℝ) := B₁ ∪ B₃ ∪ Ψ '' B₂ with hB₀
  have hne0 : ∀ {p : ℝ × ℝ}, ε < dist p 0 → p ≠ 0 := fun h h0 => by
    rw [h0, dist_self] at h
    linarith
  -- how far out the ends begin
  obtain ⟨M₁, hM₁⟩ := exists_forall_abs_snd_lt (hP₁.finite.union (hP₂.finite.union hP₃.finite))
  set T : ℝ := |R| + |M₁| + δ + ε + 1
  have hT : R < T ∧ 1 < T ∧ M₁ < T ∧ δ / 2 < T ∧ ε < T := by
    have := le_abs_self R
    have := abs_nonneg R
    have := le_abs_self M₁
    have := abs_nonneg M₁
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hfar : ∀ {p : ℝ × ℝ}, ε < |p.2| → ε < dist p 0 := fun h =>
    lt_of_lt_of_le h (le_trans (by simp) (le_max_right _ _))
  have hW := hU.choose
  -- the families as structures on the strip
  have hcpt := isCompact_iff_compactSpace.1 hKJ.isCompact_insert_range
  let m : ℕ → ↥(insert J (range K)) := fun n => ⟨K n, mem_insert_of_mem _ (mem_range_self n)⟩
  have hpaths : ∀ o : ↥(insert J (range K)), ∃ Q₁ Q₂ Q₃, IsTorusFamily D Q₁ Q₂ Q₃ R o.1 := by
    rintro ⟨F, rfl | ⟨n, rfl⟩⟩
    exacts [⟨_, _, _, hfam⟩, ⟨_, _, _, hK n⟩]
  choose Q₁ Q₂ Q₃ hQ using hpaths
  obtain ⟨F₁, hF₁, hF₁eq⟩ := exists_structureFamily_strip continuous_subtype_val hQ one_pos
  obtain ⟨F₂, hF₂, hF₂eq⟩ := exists_structureFamily_corner continuous_subtype_val hQ one_pos
  have hdist : ∀ {p : ℝ × ℝ} (a : ℝ), 1 < |p.2| → 1 < dist p (a, 0) := fun {p} a h =>
    lt_of_lt_of_le h (le_trans (by simp) (le_max_right _ _))
  have hav : ∀ p ∈ S, p ≠ 0 → discChart 1 (p.1 + p.2 * I) ∉ triangleVertices := fun p hp h0 => by
    rw [discChart, one_mul]
    exact stripMap_notMem_vertices (re_coord_mem hp) fun h => h0
      (Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h))
  have hlow : ∀ {p : ℝ × ℝ}, T < -1 * p.2 → 1 < |p.2| ∧ p.2 < -R ∧ p.2 < 0 := fun {p} h =>
    ⟨by rw [abs_of_neg (by linarith)]; linarith, by linarith, by linarith⟩
  have hhigh : ∀ {p : ℝ × ℝ}, T < 1 * p.2 → 1 < |p.2| ∧ R < p.2 ∧ 0 < p.2 := fun {p} h =>
    ⟨by rw [abs_of_pos (by linarith)]; linarith, by linarith, by linarith⟩
  -- the three vertices, one after another
  obtain ⟨φ₁, L₁, hφ₁, hne₁⟩ := exists_endBreaking_of_isTorusFamily Δ hKν hfam hlimK hij
    (he i j hij) h norm_one (Or.inr rfl) (T := T) (O := lowerDomain)
    (fun p hp => Or.inr (hlow hp).2.2)
    (fun p hp h => hav p hp fun h0 => by simpa [h0] using (hlow h).2.2)
    (fun n => (hsol (ν n)).2.1) ((hF₁ j i).comp fun n => m (ν n))
    (fun n p hp h => hF₁eq _ p hp (hdist 0 (hlow h).1)) (Pn := fun n => P₁ (ν n))
    (fun n p hp h => ((hKν n).eq_path hp).1 (hlow h).2.1 (hlow h).2.2)
    (fun p hp h => (hfam.eq_path hp).1 (hlow h).2.1 (hlow h).2.2) hab (fun n => hA₁ _) hfν hmν hφ
    hP₁ (T' := T)
    (fun p hp => by
      have hp' := hp.1.out
      exact ⟨⟨⟨Or.inr (hlow hp').2.2, hfar (by
        rw [abs_of_neg (hlow hp').2.2]
        linarith)⟩, hp.2⟩, fun hB => by
        have := hM₁ p (Or.inl hB)
        rw [abs_of_neg (hlow hp').2.2] at this
        linarith⟩)
    (x := x) (x' := x') (x₀ := x) (x₁ := x')
    (fun n a ha => hx _ a (by rw [ha]; push_cast; ring))
    (fun a ha => hW.1 a (by rw [ha]; push_cast; ring)) (Or.inr ⟨rfl, rfl, rfl⟩) z hρ' hη
  have hφ' : StrictMono fun k => φ (φ₁ k) := hφ.comp hφ₁
  obtain ⟨φ₂, L₂, hφ₂, hne₂⟩ := exists_endBreaking_of_isTorusFamily Δ hKν hfam hlimK hjl
    (he j l hjl) h (r := -I) (by simp) (Or.inr rfl) (T := T) (O := cornerDomain)
    (fun p hp => (hlow hp).2.2)
    (fun p hp h =>
      discChart_notMem_vertices (re_coord_mem hp) (by rw [im_coord]; exact (hlow h).2.2))
    (fun n => (hsol (ν n)).2.2) ((hF₂ l j).comp fun n => m (ν n))
    (fun n p hp h => hF₂eq _ p hp (hdist 0 (hlow h).1) (hdist 1 (hlow h).1) (hlow h).2.2.le)
    (Pn := fun n => P₂ (ν n))
    (fun n p hp h => ((hKν n).eq_path hp).2.1 (hlow h).2.1 (hlow h).2.2)
    (fun p hp h => (hfam.eq_path hp).2.1 (hlow h).2.1 (hlow h).2.2) hbc (fun n => hA₂ _) hfν hmν
    hφ' (hP₂.comp_subseq hφ₁ le_rfl) (T' := T)
    (fun p hp => by
      have hp' := hp.1.out
      exact ⟨⟨show p.2 < -(δ / 2) by linarith, hp.2⟩, fun hB => by
        have := hM₁ p (Or.inr (Or.inl hB))
        rw [abs_of_neg (hlow hp').2.2] at this
        linarith⟩)
    (x := y) (x' := y') (x₀ := y) (x₁ := y')
    (fun n a ha => hy _ a (by
      rw [ha]
      push_cast
      linear_combination I_mul_I))
    (fun a ha => hW.2.1 a (by
      rw [ha]
      push_cast
      linear_combination I_mul_I)) (Or.inr ⟨rfl, rfl, rfl⟩) z hρ' hη
  have hφ'' : StrictMono fun k => φ (φ₁ (φ₂ k)) := hφ'.comp hφ₂
  obtain ⟨φ₃, L₃, hφ₃, hne₃⟩ := exists_endBreaking_of_isTorusFamily Δ hKν hfam hlimK hil
    (he i l hil) h norm_one (Or.inl rfl) (T := T) (O := upperDomain)
    (fun p hp => Or.inr (hhigh hp).2.2)
    (fun p hp h => hav p hp fun h0 => by simpa [h0] using (hhigh h).2.2)
    (fun n => (hsol (ν n)).1) ((hF₁ l i).comp fun n => m (ν n))
    (fun n p hp h => hF₁eq _ p hp (hdist 0 (hhigh h).1)) (Pn := fun n => P₃ (ν n))
    (fun n p hp h => ((hKν n).eq_path hp).2.2 (hhigh h).2.1 (hhigh h).2.2)
    (fun p hp h => (hfam.eq_path hp).2.2 (hhigh h).2.1 (hhigh h).2.2) hac (fun n => hA₁ _) hfν hmν
    hφ'' (hP₃.comp_subseq (hφ₁.comp hφ₂) le_rfl) (T' := T)
    (fun p hp => by
      have hp' := hp.1.out
      exact ⟨⟨⟨Or.inr (hhigh hp').2.2, hfar (by
        rw [abs_of_pos (hhigh hp').2.2]
        linarith)⟩, hp.2⟩, fun hB => by
        have := hM₁ p (Or.inr (Or.inr hB))
        rw [abs_of_pos (hhigh hp').2.2] at this
        linarith⟩)
    (x := v) (x' := v') (x₀ := v') (x₁ := v)
    (fun n a ha => hv _ a (by rw [ha]; push_cast; ring))
    (fun a ha => hW.2.2.1 a (by rw [ha]; push_cast; ring)) (Or.inl ⟨rfl, rfl, rfl⟩) z hρ' hη
  set Φ : ℕ → ℕ := fun k => φ (φ₁ (φ₂ (φ₃ k))) with hΦ
  refine ⟨fun k => ν (Φ k), x', y', v', c₀, U, B₀, (L₁.compSubseq hφ₂).compSubseq hφ₃,
    L₂.compSubseq hφ₃, L₃, hνm.comp (hφ''.comp hφ₃), hU,
    hcore.comp_subseq (hφ₁.comp (hφ₂.comp hφ₃)), ?_⟩
  -- where the energy stays
  have hlimz : ∀ {a : ℝ}, Tendsto (fun k => (zc (τ k)).2) atTop (𝓝 a) →
      Tendsto (fun k => z (φ k)) atTop (𝓝 (s, a)) := fun h =>
    (hspace.prodMk_nhds (h.comp hθ.tendsto_atTop)).comp hφ.tendsto_atTop
  rcases hcase with hcase | hcase
  · rcases htime with h | h | ⟨a, h⟩
    · refine Or.inr (Or.inr (Or.inr (hne₃ ⟨?_, fun n => ⟨hzS _, (hcase _).2⟩⟩)))
      simpa [one_mul, Function.comp_def, hz] using h.comp (hθ.comp hφ'').tendsto_atTop
    · refine Or.inr (Or.inl (hne₁ ⟨?_, fun n => ⟨hzS _, (hcase _).2⟩⟩))
      simpa [neg_one_mul, Function.comp_def, hz] using
        tendsto_neg_atBot_atTop.comp (h.comp (hθ.comp hφ).tendsto_atTop)
    · left
      have hlim := hlimz h
      have hd : ε < dist (s, a) 0 := lt_of_lt_of_le (lt_of_le_of_lt hεδ (half_lt_self hδ))
        (ge_of_tendsto (hlim.dist tendsto_const_nhds) (Eventually.of_forall fun k => (hcase _).1))
      have hbig : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal η <
          squareIntegral (e ∘ cornerForm 1 (diskExtension (u (ν (φ n))))) (s, a) r :=
        fun r hr => eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφ.tendsto_atTop) hlim
          (fun k => (hcase _).2) hr
      rcases mem_upperDomain_or_lowerDomain (p := (s, a)) ⟨hs, mem_univ _⟩ (hne0 hd) with hu₀ | hl₀
      · exact ⟨_, Or.inl (Or.inr (hP₃.mem_of_eventually ⟨⟨hu₀, hd⟩, hs, mem_univ _⟩ hη hbig))⟩
      · exact ⟨_, Or.inl (Or.inl (hP₁.mem_of_eventually ⟨⟨hl₀, hd⟩, hs, mem_univ _⟩ hη hbig))⟩
  · rcases htime with h | h | ⟨a, h⟩
    · exfalso
      obtain ⟨k, hk⟩ := (h.eventually_gt_atTop 0).exists
      linarith [(hcase (τ k)).1, show 0 < (zc (τ k)).2 from hk]
    · refine Or.inr (Or.inr (Or.inl (hne₂ ⟨?_, fun n => ⟨hzS _, (hcase _).2⟩⟩)))
      simpa [neg_one_mul, Function.comp_def, hz] using
        tendsto_neg_atBot_atTop.comp (h.comp (hθ.comp hφ').tendsto_atTop)
    · left
      have hlim := hlimz h
      have ha : a < -(δ / 2) := by
        have : a ≤ -δ := le_of_tendsto h (Eventually.of_forall fun k => (hcase _).1)
        linarith
      exact ⟨_, Or.inr ⟨_, hP₂.mem_of_eventually (z := (s, a)) ⟨ha, hs, mem_univ _⟩ hη
        (fun r hr => eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφ.tendsto_atTop) hlim
          (fun k => (hcase _).2) hr), rfl⟩⟩

end FurtherTheory.FloerNaturality
