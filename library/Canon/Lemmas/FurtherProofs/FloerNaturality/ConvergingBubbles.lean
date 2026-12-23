/-
The limit of triangles of converging families without bounded charts.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Bubbling
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConvergingCore

/-!
# Bubbling of triangles of converging families

Let families over the triangle with fixed paths at the vertices converge.  Triangles of these
families, of bounded energy and without bounded charts, have a subsequence that converges off
points of concentration to a triangle of the limit family and, in windows at the three vertices,
to discs, some of which join the corners; at one of these limits there is a point of
concentration, and near each the triangles meet every small open set in the region of one
basepoint.  For one family this is `FloerAnalysis.MultiAnalyticData.exists_bubbling`.

## Main results

* `FurtherProofs.FloerNaturality.exists_taming_cornerForm_of_tendsto`: one taming constant.
* `FurtherProofs.FloerNaturality.exists_bubbled_core_of_tendsto`: the limit triangle.
* `FurtherProofs.FloerNaturality.exists_concentration_of_tendsto`: the centres.
* `FurtherProofs.FloerNaturality.exists_bubbling_of_tendsto`: the limit.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open FamilySpace (Family)
open MultiAnalyticData (EndBreaking IsBubbledCore MeetsNear)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hK : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (K n))
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  (hKJ : Tendsto K atTop (𝓝 J))

include hij hjl hil hab hbc hac hK hfam hKJ in
/-- **One constant for all families.**  In every turned and translated chart the triangles of
converging families are tamed with one constant and meet the diagonal at isolated points of the
open strip. -/
theorem exists_taming_cornerForm_of_tendsto :
    ∃ C > 0, ∀ (n : ℕ) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
      {ψ : D.TriClass x y v} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ → ∀ {r : ℂ}, ‖r‖ = 1 → ∀ τ : ℝ,
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension u)) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension u)) τ w)).Nodup := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  have hcpt := isCompact_iff_compactSpace.1 hKJ.isCompact_insert_range
  have hP : ∀ o : ↥(insert J (range K)), IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T o.1 := by
    rintro ⟨F, rfl | ⟨n, rfl⟩⟩
    exacts [hfam, hK n]
  obtain ⟨C, hC, hCb⟩ := exists_taming_triangleFamily hg hV hdiag continuous_subtype_val hP
  refine ⟨C, hC, fun n {x y v ψ u} hu {r} hr τ z hz => ⟨?_, ?_⟩⟩
  · have hsol := (Δ.isStripSolution_interior (hK n) hu hr).translate_preimage τ
    have hfun : (fun p : ℝ × ℝ => cornerForm r (diskExtension u) (p + (0, τ))) =
        Bubble.shiftTime (cornerForm r (diskExtension u)) τ := funext fun p =>
      congrArg (cornerForm r (diskExtension u)) (Prod.ext (by simp) rfl)
    rw [hfun] at hsol
    have hmem := mem_puncturedTriangle_of_mem_ball
      (z := discChart r (((z + (0, τ)).1 : ℂ) + (z + (0, τ)).2 * I))
      (mem_ball_zero_iff.2 (norm_discChart_lt hr (by simpa using hz.1)))
    have hpt := ((hK n).2.1 _ hmem).1.2
    exact isTamedAt_of_equation (fun p hp a b hb =>
        (hCb ⟨K n, mem_insert_of_mem _ (mem_range_self n)⟩ _ hmem p hp a b hb).2)
      (eq_apply_of_add_apply_eq_zero _ (hpt.1.1 0 (left_mem_Icc.2 zero_le_one) _)
        (hsol.equation z ⟨⟨by simpa using hz.1, mem_univ _⟩, hz⟩))
  · obtain ⟨_, _, h⟩ := Δ.exists_taming_cornerForm hij hjl hil hab hbc hac (hK n)
    exact (h hu hr τ z hz).2

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

include hij hjl hil hK hfam hKJ he in
/-- **The bubbled core.**  Maps of the disc of bounded Dirichlet integral that are tamed and solve
the equations of converging families on parts exhausting the regions have a subsequence that
converges in the three regions to a triangle of the limit family and meets the regions of
basepoints at the points of concentration. -/
theorem exists_bubbled_core_of_tendsto
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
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
    {C : ℝ} (hC : 0 < C)
    (hgood : ∀ n, ∀ r : ℂ, (r = 1 ∨ r = -I) → ∀ τ : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ w)).Nodup)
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
      Δ.IsBubbledCore (range D.w) e (fun k => u (φ k)) U
        (B₁ ∪ B₃ ∪ turnCoord (-I) '' B₂) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨φ, x', y', v', c₀, U, q, B₁, B₂, B₃, hq, hφ, hU, hP₁, hP₂, hP₃⟩ :=
    exists_subseq_core_limit_of_tendsto Δ hij hjl hil hK hfam hKJ he hsol hexh₁ hexh₂ hA₁ hA₂ hc hε hε1 hεc
  set Ψ : ℝ × ℝ → ℝ × ℝ := turnCoord (-I) with hΨ
  have hD₂c : ∀ p ∈ {p : ℝ × ℝ | p.2 < -c}, p ∈ cornerDomain := fun p (hp : p.2 < -c) =>
    show p.2 < 0 by linarith
  set B₀ : Set (ℝ × ℝ) := B₁ ∪ B₃ ∪ Ψ '' B₂ with hB₀
  have hcf : ∀ (f : ℂ → SymmetricProductSpace D.Surface D.d) {p : ℝ × ℝ},
      p ∈ cornerDomain ∩ S → cornerForm (-I) f p = cornerForm 1 f (Ψ p) := fun f p hp =>
    congrArg f (turnCoord_neg_I_spec hp).2.2.1.symm
  have hne0 : ∀ {p : ℝ × ℝ}, ε < dist p 0 → p ≠ 0 := fun h h0 => by
    rw [h0, dist_self] at h
    linarith
  -- concentration in the core meets the region of some basepoint
  have hnear : ∀ {r : ℂ}, r = 1 ∨ r = -I → ∀ {a b : Fin N}, a ≠ b → ∀ {O : Set (ℝ × ℝ)}
      {E : ℕ → Set (ℝ × ℝ)} {O' B},
      (∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
        (fun p => K n (discChart r (p.1 + p.2 * I))) (O ∩ E n)
        (cornerForm r (diskExtension (u n)))) →
      IsOpen O → O' ⊆ O → (∀ z ∈ O' ∩ S, ∃ s > 0, ∀ᶠ n in atTop, closedBall z s ⊆ E n) →
      ∀ {g}, IsPartLimit (fun n => e ∘ cornerForm r (diskExtension (u (φ n)))) O' q B g →
      ∀ p ∈ B, ∀ χ : ℕ → ℕ, StrictMono χ → ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ m,
        Δ.MeetsNear (D.w m) (fun k => cornerForm r (diskExtension (u (φ (χ (θ k)))))) p := by
    intro r hr a b hne O E O' B hs hO hsub hexh g hlim p hpB χ hχ
    obtain ⟨δ₀, hδ₀, hball₀⟩ :=
      nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hsub (hlim.subset hpB).1))
    obtain ⟨δ₁, hδ₁, hball₁⟩ := hexh p (hlim.subset hpB)
    refine Δ.exists_subseq_meetsNear_of_concentration hne (he i j hij).contMDiff
      (O := fun k => O ∩ E (φ (χ k))) (fun k => hs (φ (χ k))) hC (fun k w hw => ?_)
      (hlim.subset hpB).2 (lt_min hδ₀ hδ₁) ?_ hq
      fun s hs' => hχ.tendsto_atTop.eventually (hlim.concentrates p hpB s hs')
    · have h := hgood (φ (χ k)) r hr 0 w hw
      have h0 : Bubble.shiftTime (cornerForm r (diskExtension (u (φ (χ k))))) 0 =
          cornerForm r (diskExtension (u (φ (χ k)))) := funext fun w => by simp [Bubble.shiftTime]
      rwa [h0] at h
    · filter_upwards [(hφ.comp hχ).tendsto_atTop.eventually hball₁] with k hk
      exact subset_inter ((closedBall_subset_closedBall (min_le_left _ _)).trans hball₀)
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hk)
  have hlab : ∀ _i : Unit, ∀ p ∈ B₀, ∀ χ : ℕ → ℕ, StrictMono χ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∃ w₀ ∈ range D.w,
        Δ.MeetsNear w₀ (fun k => cornerForm 1 (diskExtension (u (φ (χ (θ k)))))) p := by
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
    (h := fun _ k => cornerForm 1 (diskExtension (u (φ k)))) hlab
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
        linarith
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

variable
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {ψ : ℕ → D.TriClass x y v}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) (ψ n))

include hij hjl hil hab hbc hac hK hfam hKJ he hu in
/-- **Centres.**  Triangles of converging families, of energy at most `A` and without bounded
charts, have a subsequence with a fixed amount of energy in shrinking squares about points at a
distance from the punctures. -/
theorem exists_concentration_of_tendsto {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hnot : ¬ ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' K J Jab u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' K J Jbc u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' K J Jac u) :
    ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ (φ : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (ρ : ℕ → ℝ), StrictMono φ ∧
      Tendsto ρ atTop (𝓝 0) ∧ (∀ k, z k ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      ((∀ k, δ ≤ dist (z k) 0 ∧ ENNReal.ofReal η <
          squareIntegral (e ∘ cornerForm 1 (diskExtension (u (φ k)))) (z k) (ρ k)) ∨
        ∀ k, (z k).2 ≤ -δ ∧ ENNReal.ofReal η <
          squareIntegral (e ∘ cornerForm (-I) (diskExtension (u (φ k)))) (z k) (ρ k)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨C, hC⟩ := exists_forall_dirichletIntegral_cornerForm_le G (he i j hij).contMDiff
  have hen : ∀ (r : Circle) n,
      dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) univ ≤
        ENNReal.ofReal ((C * A : ℝ≥0) : ℝ) := fun r n => by
    obtain ⟨-, -, hsm, -⟩ := hu n
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    exact (hC r (u n) hsm).trans (by gcongr; exact hA n)
  by_contra hno
  push Not at hno
  refine hnot (Δ.exists_isBoundedChart_of_small hij hjl hil hK hfam hKJ G (fun _ => hab) (fun _ => hbc) (fun _ => hac) hab hbc hac hu he hA
    ?_ ?_ ?_) <;> by_contra h
  · obtain ⟨η, hη, δ, hδ, φ, z, ρ, hφ, hρ, hz⟩ := exists_concentration_of_not_small (hen 1) h
    obtain ⟨⟨k, hk⟩, -⟩ := hno η hη δ hδ φ z ρ hφ hρ (fun k => (hz k).1)
    refine absurd (hk ?_) (not_le.2 (by simpa using (hz k).2.2))
    by_contra hlt
    have h0 := (hz k).2.1 (mem_closedBall.2 (by rw [dist_comm]; exact (not_le.1 hlt).le) :
      (0 : ℝ × ℝ) ∈ closedBall (z k) δ)
    rcases h0 with h0 | h0 <;> exact lt_irrefl _ h0
  · obtain ⟨η, hη, δ, hδ, φ, z, ρ, hφ, hρ, hz⟩ :=
      exists_concentration_of_not_small (hen circleNegI) h
    obtain ⟨-, k, hk⟩ := hno η hη δ hδ φ z ρ hφ hρ (fun k => (hz k).1)
    refine absurd (hk ?_) (not_le.2 (hz k).2.2)
    have h0 := (hz k).2.1 (show ((z k).1, (z k).2 + δ) ∈ closedBall (z k) δ by
      simp [mem_closedBall, Prod.dist_eq, abs_of_pos hδ, hδ.le])
    have : (z k).2 + δ < 0 := h0
    linarith
  · obtain ⟨η, hη, δ, hδ, φ, z, ρ, hφ, hρ, hz⟩ := exists_concentration_of_not_small (hen 1) h
    obtain ⟨⟨k, hk⟩, -⟩ := hno η hη δ hδ φ z ρ hφ hρ (fun k => (hz k).1)
    refine absurd (hk ?_) (not_le.2 (by simpa using (hz k).2.2))
    by_contra hlt
    have h0 := (hz k).2.1 (mem_closedBall.2 (by rw [dist_comm]; exact (not_le.1 hlt).le) :
      (0 : ℝ × ℝ) ∈ closedBall (z k) δ)
    rcases h0 with h0 | h0 <;> exact lt_irrefl _ h0

include hij hjl hil hab hbc hac hK hfam hKJ he hu in
/-- **Bubbling.**  Triangles of converging families, of energy at most `A` and without bounded
charts, have a subsequence with a limit triangle, windows with chains of discs at the three
vertices and a point of concentration. -/
theorem exists_bubbling_of_tendsto {κ : Type*} [Finite κ]
    (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)) {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hnot : ¬ ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' K J Jab u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' K J Jbc u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' K J Jac u) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v')
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (B₀ : Set (ℝ × ℝ))
      (L₁ : Δ.EndBreaking (range D.w) h e Jab 1 (-1) (fun k => u (φ k)) x x')
      (L₂ : Δ.EndBreaking (range D.w) h e Jbc (-I) (-1) (fun k => u (φ k)) y y')
      (L₃ : Δ.EndBreaking (range D.w) h e Jac 1 1 (fun k => u (φ k)) v' v),
      StrictMono φ ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀ ∧
      Δ.IsBubbledCore (range D.w) e (fun k => u (φ k)) U B₀ ∧
      (B₀.Nonempty ∨ (∃ a, (L₁.points a).Nonempty) ∨ (∃ a, (L₂.points a).Nonempty) ∨
        ∃ a, (L₃.points a).Nonempty) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨η, hη, δ, hδ, σ₀, zc, ρ, hσ₀, hρ, hzS, hcase⟩ :=
    exists_concentration_of_tendsto Δ hij hjl hil hab hbc hac hK hfam hKJ he G hu hA hnot
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨τ, hτ, htime⟩ := exists_subseq_tendsto_trichotomy fun k => (zc k).2
  obtain ⟨s, hs, θ, hθ, hspace⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    fun k => (hzS (τ k)).1
  set ν : ℕ → ℕ := fun k => σ₀ (τ (θ k)) with hν
  set u' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun k => u (ν k)
  set z : ℕ → ℝ × ℝ := fun k => zc (τ (θ k)) with hz
  set ρ' : ℕ → ℝ := fun k => ρ (τ (θ k))
  have hρ' : Tendsto ρ' atTop (𝓝 0) := hρ.comp (hτ.comp hθ).tendsto_atTop
  have hu' : ∀ n, u' n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K (ν n)) (ψ (ν n)) := fun n => hu _
  have hνm : StrictMono ν := hσ₀.comp (hτ.comp hθ)
  obtain ⟨C, hC⟩ := exists_forall_dirichletIntegral_cornerForm_le G (he i j hij).contMDiff
  set A' : ℝ := ((C * A : ℝ≥0) : ℝ)
  have hen : ∀ (r : Circle) n,
      dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u' n))) univ ≤
        ENNReal.ofReal A' := fun r n => by
    obtain ⟨-, -, hsm, -⟩ := hu' n
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    exact (hC r (u' n) hsm).trans (by gcongr; exact hA _)
  have hA₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u' n))) univ ≤
      ENNReal.ofReal A' := fun n => by simpa using hen 1 n
  have hA₂ : ∀ n, dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (u' n))) univ ≤
      ENNReal.ofReal A' := fun n => hen circleNegI n
  -- the core
  obtain ⟨ε, hε, hεδ, hε1, hεc⟩ := exists_regions_of_core (δ / 2) (half_pos hδ)
  have hsol : ∀ n, _ := fun n => Δ.isStripSolution_triangle (hK _) (hu' n)
    (Δ.triangle_regularity hij hjl hil hab hbc hac (hK _) (hu' n)).1
  have hball₀ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∃ r > (0 : ℝ), ∀ᶠ _n : ℕ in atTop, closedBall z r ⊆ univ :=
    fun _ _ => ⟨1, one_pos, Eventually.of_forall fun _ => subset_univ _⟩
  obtain ⟨Ct, hCt, hgood⟩ :=
    exists_taming_cornerForm_of_tendsto Δ hij hjl hil hab hbc hac hK hfam hKJ
  obtain ⟨φ, x', y', v', c₀, U, q, B₁, B₂, B₃, hφ, hU, hP₁, hP₂, hP₃, hcore⟩ :=
    exists_bubbled_core_of_tendsto Δ hij hjl hil (fun n => hK (ν n)) hfam
      (hKJ.comp hνm.tendsto_atTop) he (E₁ := fun _ => univ) (E₂ := fun _ => univ)
      (fun n => by simpa only [inter_univ] using hsol n) (fun z hz _ => hball₀ z hz)
      (fun z hz _ => hball₀ z hz)
      hA₁ hA₂ hCt (fun n r hr => hgood _ (hu' n) (by rcases hr with rfl | rfl <;> simp))
      (half_pos hδ) hε hε1 hεc
  set Ψ : ℝ × ℝ → ℝ × ℝ := turnCoord (-I) with hΨ
  set B₀ : Set (ℝ × ℝ) := B₁ ∪ B₃ ∪ Ψ '' B₂ with hB₀
  have hne0 : ∀ {p : ℝ × ℝ}, ε < dist p 0 → p ≠ 0 := fun h h0 => by
    rw [h0, dist_self] at h
    linarith
  -- how far out the ends begin
  obtain ⟨M₁, hM₁⟩ := exists_forall_abs_snd_lt (hP₁.finite.union (hP₂.finite.union hP₃.finite))
  set R : ℝ := |T| + |M₁| + δ + ε + 3
  have hTR : T < R ∧ 1 < R ∧ M₁ < R ∧ δ / 2 < R ∧ ε < R := by
    have := le_abs_self T
    have := abs_nonneg T
    have := le_abs_self M₁
    have := abs_nonneg M₁
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hball : ∀ {a b : ℝ × ℝ}, b ∈ closedBall a 1 → |b.2 - a.2| ≤ 1 := fun hb =>
    (le_max_right _ _).trans (mem_closedBall.1 hb)
  have hfar : ∀ {p : ℝ × ℝ}, ε < |p.2| → ε < dist p 0 := fun h =>
    lt_of_lt_of_le h (le_trans (by simp) (le_max_right _ _))
  have hW := hU.choose
  -- the three vertices, one after another
  obtain ⟨φ₁, L₁, hφ₁, hne₁⟩ := Δ.exists_endBreaking hij hab (he i j hij) h norm_one (Or.inr rfl)
    (R := R) (O := lowerDomain)
    (fun w _ h p hp => Or.inr (show p.2 < 0 by linarith [(abs_le.1 (hball hp)).2, hTR.2.1]))
    (fun n => (hsol n).2.1)
    (fun _ w hw h =>
      (Δ.eq_path_of_mem_ends (hK _) hw).1 (by linarith [hTR.1]) (by linarith [hTR.2.1]))
    hCt (fun n => hgood _ (hu' n) norm_one) hA₁ hφ hP₁
    (fun p hp => ⟨⟨⟨Or.inr (show p.2 < 0 by linarith [hp.1.out, hTR.2.1]),
      hfar (by
        rw [abs_of_neg (by linarith [hp.1.out, hTR.2.1])]
        linarith [hp.1.out, hTR.2.2.2.2])⟩,
      hp.2⟩, fun hB => by
        have := hM₁ p (Or.inl hB)
        rw [abs_of_neg (by linarith [hp.1.out, hTR.2.1])] at this
        linarith [hp.1.out, hTR.2.2.1]⟩)
    (x := x) (x' := x') (x₀ := x) (x₁ := x')
    (fun n a ha => (hu' n).choose.1 a (by rw [ha]; push_cast; ring))
    (fun a ha => hW.1 a (by rw [ha]; push_cast; ring))
    (Or.inr ⟨rfl, rfl, rfl⟩) z hρ' hη
  have hφ' : StrictMono fun k => φ (φ₁ k) := hφ.comp hφ₁
  obtain ⟨φ₂, L₂, hφ₂, hne₂⟩ := Δ.exists_endBreaking hjl hbc (he j l hjl) h
    (show ‖(-I : ℂ)‖ = 1 by simp) (Or.inr rfl) (R := R) (O := cornerDomain)
    (fun w _ h p hp => show p.2 < 0 by linarith [(abs_le.1 (hball hp)).2, hTR.2.1])
    (fun n => (hsol n).2.2)
    (fun _ w hw h => (Δ.eq_path_of_mem_ends (hK _) hw).2.1 (by linarith [hTR.1])
      (by linarith [hTR.2.1]))
    hCt (fun n => hgood _ (hu' n) (by simp)) hA₂ hφ' (hP₂.comp_subseq hφ₁ le_rfl)
    (fun p hp => ⟨⟨show p.2 < -(δ / 2) by linarith [hp.1.out, hTR.2.2.2.1], hp.2⟩, fun hB => by
        have := hM₁ p (Or.inr (Or.inl hB))
        rw [abs_of_neg (by linarith [hp.1.out, hTR.2.1])] at this
        linarith [hp.1.out, hTR.2.2.1]⟩)
    (x := y) (x' := y') (x₀ := y) (x₁ := y')
    (fun n a ha => (hu' n).choose.2.1 a (by
      rw [ha]
      push_cast
      linear_combination I_mul_I))
    (fun a ha => hW.2.1 a (by
      rw [ha]
      push_cast
      linear_combination I_mul_I))
    (Or.inr ⟨rfl, rfl, rfl⟩) z hρ' hη
  have hφ'' : StrictMono fun k => φ (φ₁ (φ₂ k)) := hφ'.comp hφ₂
  obtain ⟨φ₃, L₃, hφ₃, hne₃⟩ := Δ.exists_endBreaking hil hac (he i l hil) h norm_one (Or.inl rfl)
    (R := R) (O := upperDomain)
    (fun w _ h p hp => Or.inr (show 0 < p.2 by linarith [(abs_le.1 (hball hp)).1, hTR.2.1]))
    (fun n => (hsol n).1)
    (fun _ w hw h => (Δ.eq_path_of_mem_ends (hK _) hw).2.2 (by linarith [hTR.1])
      (by linarith [hTR.2.1]))
    hCt (fun n => hgood _ (hu' n) norm_one) hA₁ hφ'' (hP₃.comp_subseq (hφ₁.comp hφ₂) le_rfl)
    (fun p hp => ⟨⟨⟨Or.inr (show 0 < p.2 by linarith [hp.1.out, hTR.2.1]),
      hfar (by
        rw [abs_of_pos (by linarith [hp.1.out, hTR.2.1])]
        linarith [hp.1.out, hTR.2.2.2.2])⟩,
      hp.2⟩, fun hB => by
        have := hM₁ p (Or.inr (Or.inr hB))
        rw [abs_of_pos (by linarith [hp.1.out, hTR.2.1])] at this
        linarith [hp.1.out, hTR.2.2.1]⟩)
    (x := v) (x' := v') (x₀ := v') (x₁ := v)
    (fun n a ha => (hu' n).choose.2.2.1 a (by rw [ha]; push_cast; ring))
    (fun a ha => hW.2.2.1 a (by rw [ha]; push_cast; ring))
    (Or.inl ⟨rfl, rfl, rfl⟩) z hρ' hη
  set Φ : ℕ → ℕ := fun k => φ (φ₁ (φ₂ (φ₃ k))) with hΦ
  refine ⟨fun k => ν (Φ k), x', y', v', c₀, U, B₀, (L₁.compSubseq hφ₂).compSubseq hφ₃,
    L₂.compSubseq hφ₃, L₃, hνm.comp (hφ''.comp hφ₃), hU,
    hcore.comp_subseq (hφ₁.comp (hφ₂.comp hφ₃)), ?_⟩
  · -- where the energy stays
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
          (ge_of_tendsto (hlim.dist tendsto_const_nhds)
            (Eventually.of_forall fun k => (hcase _).1))
        have hbig : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal η <
            squareIntegral (e ∘ cornerForm 1 (diskExtension (u' (φ n)))) (s, a) r :=
          fun r hr => eventually_lt_squareIntegral_of_tendsto (hρ'.comp hφ.tendsto_atTop) hlim
            (fun k => (hcase _).2) hr
        rcases mem_upperDomain_or_lowerDomain (p := (s, a)) ⟨hs, mem_univ _⟩ (hne0 hd)
          with hu₀ | hl₀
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

end FurtherProofs.FloerNaturality
