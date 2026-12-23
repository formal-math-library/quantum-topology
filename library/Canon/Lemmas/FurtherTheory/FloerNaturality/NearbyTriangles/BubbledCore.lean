/-
The triangle that is the limit of triangles of converging families, with points of concentration.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Bubbling
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.CoreLimit

/-!
# The bubbled core

Let families over the triangle with totally real tori converge, and let maps `u n` of the disc solve
their equations with bounded Dirichlet integral.  Let `f n` be maps uniformly near them: where the
complex structure of the surface varies with `n`, these are the maps `u n` followed by a comparison
map.  If the maps `f n` meet the region of a basepoint where the Dirichlet integral of the maps
`u n` concentrates, then a subsequence of them has a bubbled core.

## Main definitions

* `FurtherTheory.FloerNaturality.MeetsAtConcentration`: the meeting of regions of basepoints.

## Main results

* `FurtherTheory.FloerNaturality.exists_bubbled_core_of_isTorusFamily`: the core.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FamilySpace (Family)
open MultiAnalyticData (IsBubbledCore MeetsNear)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- Where the Dirichlet integral of the maps `u n` concentrates, in a translate of a chart of the
strip in which they solve equations for two of the tori, the maps `f n` meet along a subsequence
every nonempty open set in the region of one basepoint. -/
def MeetsAtConcentration {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : SymmetricProductSpace D.Surface D.d → W)
    (u f : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ r : ℂ, ‖r‖ = 1 → ∀ a b : Fin N, a ≠ b → ∀ (χ : ℕ → ℕ) (t : ℕ → ℝ)
    (F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (O : ℕ → Set (ℝ × ℝ)), StrictMono χ →
    (∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) (F n) (O n)
      (Bubble.shiftTime (cornerForm r (diskExtension (u (χ n)))) (t n))) →
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ δ > 0, (∀ᶠ n in atTop, closedBall z δ ⊆ O n) →
    ∀ q > 0, (∀ s > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤ squareIntegral
      (e ∘ Bubble.shiftTime (cornerForm r (diskExtension (u (χ n)))) (t n)) z s) →
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ m, Δ.MeetsNear (D.w m)
      (fun n => Bubble.shiftTime (cornerForm r (diskExtension (f (χ (θ n))))) (t (θ n))) z

variable
  {P₁ P₂ P₃ : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {P₁' P₂' P₃' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {R : ℝ} {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hK : ∀ n, IsTorusFamily D (P₁ n) (P₂ n) (P₃ n) R (K n))
  (hfam : IsTorusFamily D P₁' P₂' P₃' R J) (hKJ : Tendsto K atTop (𝓝 J))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

/-- In a chart of the strip, maps near those of a convergent sequence converge to its limit. -/
theorem tendstoLocallyUniformlyOn_cornerForm_of_near {X E : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] {e : X → E} {u f : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (e (f n z)) (e (u n z)) < ε) {r : ℂ} (hr : ‖r‖ = 1)
    {g : ℝ × ℝ → E} {A : Set (ℝ × ℝ)} (hA : A ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
    (h : TendstoLocallyUniformlyOn (fun n z => e (cornerForm r (diskExtension (u n)) z)) g atTop
      A) :
    TendstoLocallyUniformlyOn (fun n z => e (cornerForm r (diskExtension (f n)) z)) g atTop A := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε z hz
  obtain ⟨t, ht, hev⟩ := h (ε / 2) (half_pos hε) z hz
  refine ⟨t ∩ A, inter_mem ht self_mem_nhdsWithin, ?_⟩
  filter_upwards [hev, hf (ε / 2) (half_pos hε)] with n hn hn' y hy
  have hy' : discChart r (y.1 + y.2 * I) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_discChart_le hr (re_coord_mem (hA hy.2)))
  have h' := hn' ⟨_, hy'⟩
  have hval : ∀ v : C(closedBall (0 : ℂ) 1, X),
      cornerForm r (diskExtension v) y = v ⟨_, hy'⟩ := fun v => dif_pos hy'
  rw [hval]
  have h'' := hn y hy.1
  rw [hval] at h''
  linarith [dist_triangle_right (g y) (e (f n ⟨_, hy'⟩)) (e (u n ⟨_, hy'⟩))]

include hij hjl hil hK hfam hKJ he in
/-- **The bubbled core.**  Maps of the disc of bounded Dirichlet integral that solve the equations
of converging families on parts exhausting the regions have a subsequence that converges in the
three regions to a triangle of the limit family, and the maps near them meet the regions of
basepoints at the points of concentration. -/
theorem exists_bubbled_core_of_isTorusFamily
    {u f : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {E₁ E₂ : ℕ → Set (ℝ × ℝ)}
    (hsol : ∀ n, IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        (fun p => K n (discChart 1 (p.1 + p.2 * I))) (upperDomain ∩ E₁ n)
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun p => K n (discChart 1 (p.1 + p.2 * I))) (lowerDomain ∩ E₁ n)
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
        (fun p => K n (discChart (-I) (p.1 + p.2 * I))) (cornerDomain ∩ E₂ n)
        (cornerForm (-I) (diskExtension (u n))))
    (hexh₁ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ≠ 0 → ∃ r > 0, ∀ᶠ n in atTop,
      closedBall z r ⊆ E₁ n)
    {c : ℝ} (hexh₂ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 < -c → ∃ r > 0, ∀ᶠ n in atTop,
      closedBall z r ⊆ E₂ n)
    {A : ℝ}
    (hA₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hA₂ : ∀ n,
      dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (e (f n z)) (e (u n z)) < ε)
    (hmeet : MeetsAtConcentration Δ e u f)
    {ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1)
    (hεc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ≠ 0 → dist p 0 ≤ ε →
      (turnCoord I p).2 < -c) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v')
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (q : ℝ)
      (B₁ B₂ B₃ : Set (ℝ × ℝ)), StrictMono φ ∧
      U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀ ∧
      IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension (u (φ n))))
        (lowerDomain ∩ {p | ε < dist p 0}) q B₁ (e ∘ cornerForm 1 (diskExtension U)) ∧
      IsPartLimit (fun n => e ∘ cornerForm (-I) (diskExtension (u (φ n))))
        {p | p.2 < -c} q B₂ (e ∘ cornerForm (-I) (diskExtension U)) ∧
      IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension (u (φ n))))
        (upperDomain ∩ {p | ε < dist p 0}) q B₃ (e ∘ cornerForm 1 (diskExtension U)) ∧
      Δ.IsBubbledCore (range D.w) e (fun k => f (φ k)) U
        (B₁ ∪ B₃ ∪ turnCoord (-I) '' B₂) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨φ, x', y', v', c₀, U, q, B₁, B₂, B₃, hq, hφ, hU, hP₁, hP₂, hP₃⟩ :=
    exists_subseq_core_limit_of_isTorusFamily hij hjl hil hK hfam hKJ he hsol hexh₁ hexh₂ hA₁ hA₂ hc
      hε hε1 hεc
  set Ψ : ℝ × ℝ → ℝ × ℝ := turnCoord (-I) with hΨ
  have hD₂c : ∀ p ∈ {p : ℝ × ℝ | p.2 < -c}, p ∈ cornerDomain := fun p (hp : p.2 < -c) =>
    show p.2 < 0 from hp.trans_le (neg_nonpos.2 hc.le)
  set B₀ : Set (ℝ × ℝ) := B₁ ∪ B₃ ∪ Ψ '' B₂ with hB₀
  have hcf : ∀ (f : ℂ → SymmetricProductSpace D.Surface D.d) {p : ℝ × ℝ},
      p ∈ cornerDomain ∩ S → cornerForm (-I) f p = cornerForm 1 f (Ψ p) := fun f p hp =>
    congrArg f (turnCoord_neg_I_spec hp).2.2.1.symm
  have hne0 : ∀ {p : ℝ × ℝ}, ε < dist p 0 → p ≠ 0 := fun h h0 => by
    rw [h0, dist_self] at h
    exact hε.not_ge h.le
  -- concentration in the core meets the region of some basepoint
  have hnear : ∀ {r : ℂ}, r = 1 ∨ r = -I → ∀ {a b : Fin N}, a ≠ b → ∀ {O : Set (ℝ × ℝ)}
      {E : ℕ → Set (ℝ × ℝ)} {O' B},
      (∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
        (fun p => K n (discChart r (p.1 + p.2 * I))) (O ∩ E n)
        (cornerForm r (diskExtension (u n)))) →
      IsOpen O → O' ⊆ O → (∀ z ∈ O' ∩ S, ∃ s > 0, ∀ᶠ n in atTop, closedBall z s ⊆ E n) →
      ∀ {g}, IsPartLimit (fun n => e ∘ cornerForm r (diskExtension (u (φ n)))) O' q B g →
      ∀ p ∈ B, ∀ χ : ℕ → ℕ, StrictMono χ → ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ m,
        Δ.MeetsNear (D.w m) (fun k => cornerForm r (diskExtension (f (φ (χ (θ k)))))) p := by
    intro r hr a b hne O E O' B hs hO hsub hexh g hlim p hpB χ hχ
    obtain ⟨δ₀, hδ₀, hball₀⟩ :=
      nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hsub (hlim.subset hpB).1))
    obtain ⟨δ₁, hδ₁, hball₁⟩ := hexh p (hlim.subset hpB)
    have h0 : ∀ v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d), ∀ k,
        Bubble.shiftTime (cornerForm r (diskExtension (v k))) 0 =
          cornerForm r (diskExtension (v k)) :=
      fun v k => funext fun w => by simp [Bubble.shiftTime]
    obtain ⟨θ, hθ, m, hm⟩ := hmeet r (by rcases hr with rfl | rfl <;> simp) a b hne
      (fun k => φ (χ k)) (fun _ => 0) (fun k p => K (φ (χ k)) (discChart r (p.1 + p.2 * I)))
      (fun k => O ∩ E (φ (χ k))) (hφ.comp hχ)
      (fun k => by rw [h0 fun k => u (φ (χ k))]; exact hs (φ (χ k))) p (hlim.subset hpB).2 _
      (lt_min hδ₀ hδ₁) (by
        filter_upwards [(hφ.comp hχ).tendsto_atTop.eventually hball₁] with k hk
        exact subset_inter ((closedBall_subset_closedBall (min_le_left _ _)).trans hball₀)
          ((closedBall_subset_closedBall (min_le_right _ _)).trans hk)) q hq
      fun s hs' => by
        simp only [h0 fun k => u (φ (χ k))]
        exact hχ.tendsto_atTop.eventually (hlim.concentrates p hpB s hs')
    exact ⟨θ, hθ, m, by simpa only [h0 fun k => f (φ (χ (θ k)))] using hm⟩
  have hlab : ∀ _i : Unit, ∀ p ∈ B₀, ∀ χ : ℕ → ℕ, StrictMono χ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∃ w₀ ∈ range D.w,
        Δ.MeetsNear w₀ (fun k => cornerForm 1 (diskExtension (f (φ (χ (θ k)))))) p := by
    intro _ p hp χ hχ
    rcases hp with (hp | hp) | ⟨w, hw, rfl⟩
    · exact (hnear (Or.inl rfl) hij (fun n => (hsol n).2.1) isOpen_lowerDomain inter_subset_left
          (fun z hz => hexh₁ z hz.2 (hne0 hz.1.2)) hP₁ p hp χ hχ).imp
        fun θ h => ⟨h.1, h.2.elim fun m hm => ⟨_, mem_range_self m, hm⟩⟩
    · exact (hnear (Or.inl rfl) hil (fun n => (hsol n).1) isOpen_upperDomain inter_subset_left
          (fun z hz => hexh₁ z hz.2 (hne0 hz.1.2)) hP₃ p hp χ hχ).imp
        fun θ h => ⟨h.1, h.2.elim fun m hm => ⟨_, mem_range_self m, hm⟩⟩
    · obtain ⟨θ', hθ', m, hm⟩ := hnear (Or.inr rfl) hjl (fun n => (hsol n).2.2)
        isOpen_cornerDomain hD₂c (fun z hz => hexh₂ z hz.2 hz.1) hP₂ w hw χ hχ
      refine ⟨θ', hθ', _, mem_range_self m, fun P hPo hPne d hd => ?_⟩
      have hwc : w ∈ cornerDomain ∩ S := ⟨hD₂c w (hP₂.subset hw).1, (hP₂.subset hw).2⟩
      have hc : ContinuousOn Ψ (cornerDomain ∩ S) :=
        continuousWithinAt_turnCoord (by simp) inter_subset_right
          fun p hp => (turnCoord_neg_I_spec hp).2.2.2.1
      obtain ⟨d', hd', hsub'⟩ := mem_nhdsWithin_iff.1
        ((hc w hwc).preimage_mem_nhdsWithin (closedBall_mem_nhds (Ψ w) hd))
      obtain ⟨d'', hd'', hsub''⟩ := nhds_basis_closedBall.mem_iff.1
        (inter_mem (ball_mem_nhds w hd') (isOpen_cornerDomain.mem_nhds hwc.1))
      filter_upwards [hm P hPo hPne d'' hd''] with k ⟨a, ha, pt, hpt, hmem⟩
      have hac : a ∈ cornerDomain ∩ S := ⟨(hsub'' ha.1).2, ha.2⟩
      refine ⟨Ψ a, ⟨hsub' ⟨(hsub'' ha.1).1, hac⟩, (turnCoord_neg_I_spec hac).1⟩, pt, hpt, ?_⟩
      rwa [hcf _ hac] at hmem
  obtain ⟨χ, hχ, hmeets'⟩ := Δ.exists_subseq_forall_meetsNear
    (fun _ : Unit => (hP₁.finite.union hP₃.finite).union (hP₂.finite.image Ψ))
    (h := fun _ k => cornerForm 1 (diskExtension (f (φ k)))) hlab
  refine ⟨fun k => φ (χ k), x', y', v', c₀, U, q, B₁, B₂, B₃, hφ.comp hχ, hU,
    hP₁.comp_subseq hχ le_rfl, hP₂.comp_subseq hχ le_rfl, hP₃.comp_subseq hχ le_rfl,
    ?_, ?_, ?_, hmeets' ()⟩
  · exact (hP₁.finite.union hP₃.finite).union (hP₂.finite.image Ψ)
  · rintro p ((hp | hp) | ⟨w, hw, rfl⟩)
    · exact ⟨(hP₁.subset hp).2, hne0 (hP₁.subset hp).1.2⟩
    · exact ⟨(hP₃.subset hp).2, hne0 (hP₃.subset hp).1.2⟩
    · have hwc : w ∈ cornerDomain ∩ S := ⟨hD₂c w (hP₂.subset hw).1, (hP₂.subset hw).2⟩
      exact ⟨(turnCoord_neg_I_spec hwc).1, (turnCoord_neg_I_spec hwc).2.1⟩
  · -- convergence in the chart of the strip
    refine tendstoLocallyUniformlyOn_cornerForm_of_near (u := fun k => u (φ (χ k)))
      (fun ε hε => (hφ.comp hχ).tendsto_atTop.eventually (hf ε hε)) norm_one sdiff_subset ?_
    intro V hV p hp
    obtain ⟨hpS, hpn⟩ := hp
    have hp0 : p ≠ 0 := fun h => hpn (Or.inr h)
    have hdom : ∀ {O : Set (ℝ × ℝ)} {B : Set (ℝ × ℝ)}, IsOpen O → B.Finite →
        TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm 1 (diskExtension (u (φ n))))
          (e ∘ cornerForm 1 (diskExtension U)) atTop ((O ∩ S) \ B) → p ∈ O → p ∉ B →
        ∃ t ∈ 𝓝[S \ (B₀ ∪ {0})] p, ∀ᶠ k in atTop, ∀ y ∈ t,
          (e (cornerForm 1 (diskExtension U) y),
            e (cornerForm 1 (diskExtension (u (φ (χ k)))) y)) ∈ V := by
      intro O B hO hB hlim hpO hpB
      obtain ⟨t, ht, hev⟩ := hlim V hV p ⟨⟨hpO, hpS⟩, hpB⟩
      refine ⟨t, nhdsWithin_le_of_mem ?_ ht, hχ.tendsto_atTop.eventually hev⟩
      filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hpO),
        nhdsWithin_le_nhds (hB.isClosed.isOpen_compl.mem_nhds hpB), self_mem_nhdsWithin]
        with a ha ha' ha'' using ⟨⟨ha, ha''.1⟩, ha'⟩
    by_cases hd : ε < dist p 0
    · have hOo : IsOpen {p : ℝ × ℝ | ε < dist p 0} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      rcases mem_upperDomain_or_lowerDomain hpS hp0 with hu₀ | hl₀
      · exact hdom (isOpen_upperDomain.inter hOo) hP₃.finite hP₃.tendsto ⟨hu₀, hd⟩
          fun h => hpn (Or.inl (Or.inl (Or.inr h)))
      · exact hdom (isOpen_lowerDomain.inter hOo) hP₁.finite hP₁.tendsto ⟨hl₀, hd⟩
          fun h => hpn (Or.inl (Or.inl (Or.inl h)))
    · set M : Set (ℝ × ℝ) := S \ {0, (1, 0)}
      have hM : ∀ a ∈ M, a ≠ 0 ∧ a ≠ (1, 0) := fun a ha =>
        ⟨fun h => ha.2 (Or.inl h), fun h => ha.2 (Or.inr h)⟩
      have hΦc : ContinuousOn (turnCoord I) M := continuousWithinAt_turnCoord (by simp) sdiff_subset
        fun a ha => (turnCoord_I_spec ha.1 (hM a ha).1 (hM a ha).2).2.2.1
      have hp1 : p ≠ (1, 0) := fun h => by
        rw [h, Prod.dist_eq] at hd
        norm_num at hd
        exact hε1.not_ge hd
      have hlt := hεc p hpS hp0 (not_lt.1 hd)
      obtain ⟨hqS, hqeq, -, hΨΦ⟩ := turnCoord_I_spec hpS hp0 hp1
      have hqB : turnCoord I p ∉ B₂ := fun h => hpn (Or.inl (Or.inr ⟨_, h, hΨΦ⟩))
      obtain ⟨t, ht, hev⟩ := hP₂.tendsto V hV _ ⟨⟨hlt, hqS⟩, hqB⟩
      refine ⟨turnCoord I ⁻¹' t ∩ M, ?_, (hχ.tendsto_atTop.eventually hev).mono fun k hk a ha => ?_⟩
      · have hpM : p ∈ M := ⟨hpS, fun h => h.elim hp0 hp1⟩
        have hsub : S \ (B₀ ∪ {0}) ∩ {a | a ≠ (1, 0)} ⊆ M := fun a ha =>
          ⟨ha.1.1, fun h => h.elim (fun h => ha.1.2 (Or.inr h)) ha.2⟩
        have hmem : M ∈ 𝓝[S \ (B₀ ∪ {0})] p := mem_of_superset
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp1))) hsub
        refine inter_mem (nhdsWithin_le_of_mem hmem ?_) hmem
        refine (tendsto_nhdsWithin_iff.2 ⟨(hΦc p hpM).tendsto, ?_⟩) ht
        filter_upwards [self_mem_nhdsWithin, (hΦc p hpM).tendsto.eventually
          ((isOpen_lt continuous_snd continuous_const).mem_nhds hlt),
          (hΦc p hpM).tendsto.eventually (hP₂.finite.isClosed.isOpen_compl.mem_nhds hqB)]
          with a ha hac haB
        exact ⟨⟨hac, (turnCoord_I_spec ha.1 (hM a ha).1 (hM a ha).2).1⟩, haB⟩
      · have heq : ∀ f : ℂ → SymmetricProductSpace D.Surface D.d,
            cornerForm (-I) f (turnCoord I a) = cornerForm 1 f a := fun f => congrArg f
          (turnCoord_I_spec ha.2.1 (hM a ha.2).1 (hM a ha.2).2).2.1
        simpa [Function.comp_apply, heq] using hk _ ha.1

end FurtherTheory.FloerNaturality
