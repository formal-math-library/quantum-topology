/-
The windows with discs at a vertex where the translated structures have limits.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Bubbling
import Canon.Lemmas.FurtherProofs.FloerNaturality.AsymptoticEnds.EndChain

/-!
# Windows at a vertex with asymptotic structures

Near a vertex, maps of the disc of bounded Dirichlet integral that solve equations whose translates
towards the vertex subconverge have windows in which they converge, off points of concentration, to
discs of the limits; some of these discs join the corner of the limit of the maps to their own
corner, and the angles of given maps to the circle increase towards the vertex as along them.  The
windows are those of maps `f n` that are uniformly near the solutions: after a change of the data
of the diagram these are the solutions followed by a comparison.  For structures that equal a path
near the vertex this is `FloerAnalysis.MultiAnalyticData.exists_endWindows`.

## Main results

* `FurtherProofs.FloerNaturality.exists_strictMono_subchain`: the moving steps of a chain.
* `FurtherProofs.FloerNaturality.exists_endWindows`: the windows.
* `FurtherProofs.FloerNaturality.exists_endBreaking`: the windows for structures that tend to a
  path.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Leaving out steps of a chain that neither move nor carry anything keeps ends, order and sum. -/
theorem exists_strictMono_subchain {P M : Type*} [AddCommMonoid M] {k : ℕ} (p : Fin (k + 1) → P)
    (keep : Fin k → Prop) (f : Fin k → M)
    (h : ∀ j, ¬ keep j → p j.castSucc = p j.succ ∧ f j = 0) :
    ∃ (l : ℕ) (ι : Fin l → Fin k) (p' : Fin (l + 1) → P), StrictMono ι ∧ p' 0 = p 0 ∧
      p' (Fin.last l) = p (Fin.last k) ∧
      (∀ i, keep (ι i) ∧ p' i.castSucc = p (ι i).castSucc ∧ p' i.succ = p (ι i).succ) ∧
      (∀ j, keep j → j ∈ range ι) ∧ ∑ i, f (ι i) = ∑ j, f j := by
  induction k with
  | zero => exact ⟨0, id, p, strictMono_id, rfl, rfl, fun i => i.elim0, fun i => i.elim0, rfl⟩
  | succ k ih =>
    obtain ⟨l, ι, p', hmono, h0, h1, hι, hr, hsum⟩ := ih (p ∘ Fin.succ) (keep ∘ Fin.succ)
      (f ∘ Fin.succ) fun j hj => h j.succ hj
    have hstep : ∀ i, keep (ι i).succ ∧ p' i.castSucc = p (ι i).succ.castSucc ∧
        p' i.succ = p (ι i).succ.succ := fun i =>
      ⟨(hι i).1, by rw [← Fin.succ_castSucc]; exact (hι i).2.1, (hι i).2.2⟩
    have hmono' : StrictMono (Fin.succ ∘ ι) := (Fin.strictMono_succ).comp hmono
    by_cases hk : keep 0
    · refine ⟨l + 1, Fin.cons 0 (Fin.succ ∘ ι), Fin.cons (p 0) p', Fin.strictMono_cons.2
        ⟨fun i => Fin.succ_pos _, hmono'⟩, rfl, ?_, fun i => ?_, fun j hj => ?_, ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ, h1]
        rfl
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨hk, rfl, by rw [Fin.cons_zero, Fin.cons_succ, h0]; rfl⟩
        · simpa only [Fin.cons_succ, Fin.castSucc_succ, Function.comp_apply] using hstep i
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · exact ⟨0, rfl⟩
        · obtain ⟨i, rfl⟩ := hr j hj
          exact ⟨i.succ, rfl⟩
      · rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := f), ← Function.comp_def f Fin.succ, ← hsum]
        simp
    · refine ⟨l, Fin.succ ∘ ι, p', hmono', ?_, h1, hstep, fun j hj => ?_, ?_⟩
      · rw [h0]
        exact (h 0 hk).1.symm
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · exact absurd hj hk
        · obtain ⟨i, rfl⟩ := hr j hj
          exact ⟨i, rfl⟩
      · rw [Fin.sum_univ_succ (f := f), (h 0 hk).2, zero_add]
        exact hsum

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {a b : Fin N}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) e)
  {κ₀ : Type*} [Finite κ₀] (h : κ₀ → C(SymmetricProductSpace D.Surface D.d, Circle))
  {r : ℂ} (hr : ‖r‖ = 1) {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) {O : ℕ → Set (ℝ × ℝ)}
  (hwin : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ O n)
  {u f : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) (F n) (O n)
    (cornerForm r (diskExtension (u n))))
  {q : ℝ} (hq : 0 < q)
  (hbd : ∀ (k : ℕ), ∀ s > 0, ∃ C, ∀ n z, closedBall z s ⊆ O n →
    squareIntegral (e ∘ cornerForm r (diskExtension (u n))) z s < ENNReal.ofReal q →
      ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (s / 4),
        ‖iteratedFDerivWithin ℝ k (e ∘ cornerForm r (diskExtension (u n)))
          (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)
  {A : ℝ} (hA : ∀ n,
    dirichletIntegral (e ∘ cornerForm r (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
  (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (e (f n z)) (e (u n z)) < ε)
  (hmeet : ∀ (χ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono χ → Tendsto (fun n => σ * τ n) atTop atTop →
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ s > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤
      squareIntegral
        (fun y => e (Bubble.shiftTime (cornerForm r (diskExtension (u (χ n)))) (τ n) y)) z s) →
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ w₀ ∈ range D.w, Δ.MeetsNear w₀
      (fun n => Bubble.shiftTime (cornerForm r (diskExtension (f (χ (θ n))))) (τ (θ n))) z)
  {g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
  (hval : TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm r (diskExtension (u n))) (e ∘ g)
    atTop ({z | R < σ * z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ))
  {x x' x₀ x₁ : D.Generator a b}
  (hx : ∀ n, ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → u n V = x.1 ∧ f n V = x.1)
  (hgend : ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R', dist (e (g z)) (e x'.1) < ε)
  (hord : σ = 1 ∧ x₀ = x' ∧ x₁ = x ∨ σ = -1 ∧ x₀ = x ∧ x₁ = x')

include Tg hr hσ hwin hv hq hbd hA hf hmeet hval hx hgend hord in
/-- **The windows at a vertex.**  Let maps of the disc, whose forms in the chart turned by `r` solve
equations whose translates towards the vertex subconverge to members of `G`, have bounded Dirichlet
integral and the corner `x` and converge beyond `R` to a map with the corner `x'`, and let the maps
`f n` be uniformly near them.  Then a subsequence has windows at the vertex, in order of time, with
discs for members of `G` as limits.  The non-constant ones join the two corners in this order, and
angles of given maps to the circle increase towards the vertex as along them.  Far out the slices at
distance `R₁` from all windows are `ρ₀`-near the common end of the discs next to them.  If centres
of concentration move into the vertex, some window has a point of concentration. -/
theorem exists_endWindows {κ : Type*}
    {G : κ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hG : IsStructureFamily (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) G)
    (hGV : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ p ∈ Δ.nearDiagonal, ∀ v : Fin D.d → ℂ,
      G k z p v = Complex.I • v)
    (hF : HasTranslateLimits (atTop ×ˢ comap (σ * ·) atTop) F G)
    (zc : ℕ → ℝ × ℝ) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {η ρ₀ : ℝ} (hη : 0 < η)
    (hρ₀ : 0 < ρ₀) :
    ∃ (φ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ)) (k : Fin m → κ)
      (o : Fin (m + 1) → SymmetricProductSpace D.Surface D.d)
      (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (l : ℕ) (ι : Fin l → Fin m) (p : Fin (l + 1) → D.Generator a b) (R₁ : ℝ), StrictMono φ ∧
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) ∧
      (∀ i, IsTranslateLimit (fun n => F (φ n)) (fun n => c n i) (G (k i)) ∧
        IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) (G (k i)) univ
          (stripForm (w i))) ∧
      Δ.IsEndWindows (range D.w) e a b r σ (fun n => f (φ n)) c B (fun i => o i.castSucc)
        (fun i => o i.succ) w ∧
      (StrictMono ι ∧ p 0 = x₀ ∧ p (Fin.last l) = x₁ ∧ (∀ i, o (ι i).castSucc = (p i.castSucc).1 ∧
        o (ι i).succ = (p i.succ).1 ∧ ∃ z, w (ι i) z ≠ (p i.succ).1) ∧
        ∀ i, i ∉ range ι → ∀ z, w i z = o i.succ) ∧
      Bubble.HasEndTurns h r σ (fun n => f (φ n)) (w ∘ ι) ∧
      (o 0 = x₀.1 ∧ o (Fin.last m) = x₁.1 ∧ ∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ),
        R₁ ≤ σ * t → (∀ i, i.castSucc < j → c n i + R₁ ≤ t) →
          (∀ i, j ≤ i.castSucc → t ≤ c n i - R₁) → ∀ s ∈ Icc (0 : ℝ) 1,
            dist (e (cornerForm r (diskExtension (u (φ n))) (s, t))) (e (o j)) < ρ₀) ∧
      ((Tendsto (fun n => σ * (zc n).2) atTop atTop ∧ ∀ n, zc n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
          ENNReal.ofReal η <
            squareIntegral (e ∘ cornerForm r (diskExtension (u n))) (zc n) (ρ n)) →
        ∃ i, (B i).Nonempty) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set T₀ := torus (range ∘ D.curve b)
  set T₁ := torus (range ∘ D.curve a)
  set v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d :=
    fun n => cornerForm r (diskExtension (u n)) with hvdef
  obtain ⟨ε, hε, hturns⟩ := Bubble.exists_radius_end_turns Tg.isClosedEmbedding.isEmbedding h
  obtain ⟨ψ, m, c, B, k, g', pX, R₁, hψ, hdrift, hmoves, hsol, hpQ, hp0, hp1, hpends, hgaps,
      hquiet⟩ :=
    exists_end_chain Tg hG hσ hwin hv hF hA hq hbd hval ⟨x.2.2, x.2.1⟩ ⟨x'.2.2, x'.2.1⟩
      (fun n ε hε => exists_halfLine_dist_lt_of_vertex Tg.isClosedEmbedding.continuous _ hr hσ
        (fun V hV => (hx n V hV).1) hε) hgend (a := x₀.1) (b := x₁.1)
      (hord.imp (fun h => ⟨h.1, congrArg Subtype.val h.2.1, congrArg Subtype.val h.2.2⟩)
        fun h => ⟨h.1, congrArg Subtype.val h.2.1, congrArg Subtype.val h.2.2⟩)
      (lt_min (half_pos hε) hρ₀) hη
  -- the limits are discs
  have hdisc : ∀ i, ∃ d : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      IsWhitneyDisk T₁ T₀ (pX i.castSucc) (pX i.succ) d ∧ ∀ z ∈ S, stripForm d z = g' i z := by
    intro i
    have hcm := (hsol i).2.1.contMDiffOn
    rw [univ_inter] at hcm
    exact exists_whitneyDisk_of_strip Tg.isClosedEmbedding.isInducing
      ⟨(hpQ _).2, (hpQ _).1⟩ ⟨(hpQ _).2, (hpQ _).1⟩ hcm.continuousOn
      (fun t => (hsol i).2.1.edge_zero t trivial) (fun t => (hsol i).2.1.edge_one t trivial)
      (hpends i).1 (hpends i).2
  choose d hdW hdeq using hdisc
  -- the maps `f n` follow the solutions
  have hclose : ∀ ε' > 0, ∀ᶠ n in atTop, ∀ z ∈ S,
      dist (e (cornerForm r (diskExtension (f n)) z)) (e (v n z)) < ε' := fun ε' hε' => by
    filter_upwards [hf ε' hε'] with n hn z hz
    have hmem : discChart r (z.1 + z.2 * I) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (norm_discChart_le hr (re_coord_mem hz))
    simp only [hvdef, cornerForm, diskExtension, dif_pos hmem]
    exact hn _
  have hlim : ∀ i, TendstoLocallyUniformlyOn
      (fun n z => e (Bubble.shiftTime (cornerForm r (diskExtension (f (ψ n)))) (c n i) z))
      (fun z => e (stripForm (d i) z)) atTop (S \ B i) := fun i => by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε' hε' z hz
    obtain ⟨t, ht, hev⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 (hsol i).2.2.2.tendsto (ε' / 2)
      (half_pos hε') z hz
    refine ⟨t ∩ (S \ B i), inter_mem ht self_mem_nhdsWithin, ?_⟩
    filter_upwards [hev, hψ.tendsto_atTop.eventually (hclose (ε' / 2) (half_pos hε'))]
      with n hn hn' y hy
    have h1 := hn y hy.1
    have h2 := hn' (y.1, y.2 + c n i) ⟨hy.2.1.1, mem_univ _⟩
    rw [Function.comp_apply, ← hdeq i y hy.2.1] at h1
    exact (dist_triangle_right _ _ (e (v (ψ n) (y.1, y.2 + c n i)))).trans_lt
      (by simpa [Bubble.shiftTime] using add_lt_add h1 h2)
  -- a subsequence that labels the points of concentration by basepoints
  obtain ⟨χ, hχ, hmeets⟩ := Δ.exists_subseq_forall_meetsNear (fun i => (hsol i).2.2.2.finite)
    (h := fun i n => Bubble.shiftTime (cornerForm r (diskExtension (f (ψ n)))) (c n i))
    (S := range D.w) fun i z hz χ hχ =>
      hmeet (fun n => ψ (χ n)) (fun n => c (χ n) i) (hψ.comp hχ)
        ((hmoves i).comp hχ.tendsto_atTop) z ((hsol i).2.2.2.subset hz)
        fun s hs => hχ.tendsto_atTop.eventually ((hsol i).2.2.2.concentrates z hz s hs)
  -- the non-constant discs form a chain
  choose t ht using fun (i : Fin m) (k : κ₀) => Bubble.exists_forall_turn_eq ((h k).comp (d i))
  obtain ⟨l, ι, p, hι, hp0', hp1', hιp, hιr, hsum⟩ := exists_strictMono_subchain
    (fun i => (⟨pX i, (hpQ i).2, (hpQ i).1⟩ : D.Generator a b))
    (fun i => ∃ z z', d i z ≠ d i z') t fun i hi => by
    push Not at hi
    refine ⟨Subtype.ext (((hdW i).1 StripPath.bottomPoint rfl).symm.trans
      ((hi _ StripPath.topPoint).trans ((hdW i).2.1 _ rfl))), funext fun k => ?_⟩
    rw [← ht i k (ContinuousMap.const _ (Complex.arg (h k (d i StripPath.bottomPoint))))
      fun z => by simp [hi z StripPath.bottomPoint]]
    simp
  -- the turns towards the vertex
  have hturn : Bubble.HasEndTurns h r σ (fun n => f (ψ n)) d := hturns (p := pX) hσ hr hdrift
    hmoves (fun i => (hsol i).2.2.2.finite) hlim
    (fun n V hV => hord.imp (fun h => ⟨h.1, by rw [(hx _ V hV).2, hp1, h.2.2]⟩)
      fun h => ⟨h.1, by rw [(hx _ V hV).2, hp0, h.2.1]⟩)
    (fun i => ⟨(hdW i).1 _ rfl, (hdW i).2.1 _ rfl⟩) (by
      filter_upwards [hgaps, hψ.tendsto_atTop.eventually (hclose (ε / 2) (half_pos hε))]
        with n hn hn' j t h1 h2 h3 s hs
      exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hn' (s, t) ⟨hs, mem_univ _⟩)
        ((hn j t h1 h2 h3 s hs).trans_le (min_le_left _ _))).trans_eq (add_halves ε)))
  -- where centres that move to the vertex sit
  have hnonempty : (Tendsto (fun n => σ * (zc n).2) atTop atTop ∧ ∀ n, zc n ∈ S ∧
      ENNReal.ofReal η < squareIntegral (e ∘ v n) (zc n) (ρ n)) → ∃ i, (B i).Nonempty := by
    rintro ⟨hfar, hbig⟩
    obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ n in atTop, |(zc (ψ n)).2 - c n i| ≤ R₁ := by
      by_contra hno
      push Not at hno
      obtain ⟨n, hall, hq', hRn, hρn⟩ := ((eventually_all.2 hno).and (hquiet.and
        (((hfar.comp hψ.tendsto_atTop).eventually_ge_atTop R₁).and
          ((hρ.comp hψ.tendsto_atTop).eventually_lt_const zero_lt_one)))).exists
      simp only [Function.comp_apply] at hρn
      refine absurd (hbig (ψ n)).2 (not_lt.2 (le_trans ?_ (hq' _ hRn fun i => (hall i).le)))
      exact (squareIntegral_le_dirichletIntegral _ (a := (zc (ψ n)).2 - 1)
        (b := (zc (ψ n)).2 + 1) (by linarith) (by linarith)).trans (lintegral_mono_set
          (prod_mono subset_rfl fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    obtain ⟨χ, hχ, hbound⟩ := extraction_of_frequently_atTop hi
    obtain ⟨z', hz', θ, hθ, hz⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R₁) R₁)).tendsto_subseq
      (x := fun k => ((zc (ψ (χ k))).1, (zc (ψ (χ k))).2 - c (χ k) i))
      fun k => ⟨(hbig _).1.1, abs_le.1 (hbound k)⟩
    refine ⟨i, z', IsPuncturedLimit.mem_of_eventually ((hsol i).2.2.2.of_eventually_eq
        (f' := fun k z => e (v (ψ (χ (θ k))) (z.1, z.2 + c (χ (θ k)) i)))
        (hχ.comp hθ).tendsto_atTop (Eventually.of_forall fun k => rfl))
      (((hsol i).2.1.contDiffOn_embedding Tg.contMDiff).mono (fun z hz => ⟨hz, mem_univ _⟩)
        |>.of_le (WithTop.coe_le_coe.2 le_top)) ⟨hz'.1, mem_univ _⟩ hη fun s hs =>
      eventually_lt_squareIntegral_of_tendsto (hρ.comp (hψ.comp (hχ.comp hθ)).tendsto_atTop) hz
        (fun k => ?_) hs⟩
    rw [show (fun z : ℝ × ℝ => e (v (ψ (χ (θ k))) (z.1, z.2 + c (χ (θ k)) i))) =
      fun z => (e ∘ v (ψ (χ (θ k)))) (z.1, z.2 + c (χ (θ k)) i) from rfl, squareIntegral_shift]
    simpa using (hbig (ψ (χ (θ k)))).2
  have hχ' := hχ.tendsto_atTop
  refine ⟨fun n => ψ (χ n), m, fun n => c (χ n), B, k, pX, d, l, ι, p, R₁, hψ.comp hχ,
    fun i j hij => (hdrift i j hij).comp hχ',
    fun i => ⟨(hsol i).1.of_eventually_eq hχ' (Eventually.of_forall fun _ => ⟨rfl, rfl⟩), ?_⟩,
    ⟨fun i j hij => ?_, fun i => (hmoves i).comp hχ', hdW, fun i => ?_,
      fun i => (hsol i).2.2.2.finite, fun i => (hsol i).2.2.2.subset,
      fun i U hU z hz => (hlim i U hU z hz).imp fun _ ht => ⟨ht.1, hχ'.eventually ht.2⟩, hmeets⟩,
    ⟨hι, hp0'.trans (Subtype.ext hp0), hp1'.trans (Subtype.ext hp1), fun i =>
      ⟨congrArg Subtype.val (hιp i).2.1.symm, congrArg Subtype.val (hιp i).2.2.symm, ?_⟩,
      fun i hi z => ?_⟩,
    (hturn.comp_tendsto hχ').of_subfamily ι (fun i k Θ hΘ => ht i k Θ hΘ) hsum,
    ⟨hp0, hp1, (hχ'.eventually hgaps).mono fun n hn j t h1 h2 h3 s hs =>
      (hn j t h1 h2 h3 s hs).trans_le (min_le_right _ _)⟩, hnonempty⟩
  · exact (hsol i).2.1.congr_strip fun z hz => hdeq i z hz.2
  · rcases lt_or_gt_of_ne hij with h | h
    · exact ((tendsto_abs_atTop_atTop.comp (hdrift i j h)).comp hχ').congr
        fun n => abs_sub_comm _ _
    · exact (tendsto_abs_atTop_atTop.comp (hdrift j i h)).comp hχ'
  · exact Bubble.IsHolomorphicIn.of_strip (hG.sq_apply (k i)) (hGV (k i)) (hsol i).2.1 (hdeq i)
  · obtain ⟨z, z', hzz⟩ := (hιp i).1
    by_contra hno
    push Not at hno
    exact hzz ((hno z).trans (hno z').symm)
  · by_contra hne
    exact hi (hιr i ⟨z, StripPath.topPoint, fun h => hne (h.trans ((hdW i).2.1 _ rfl))⟩)

include Tg hr hσ hwin hv hq hbd hA hf hmeet hval hx hgend hord in
/-- **The windows for a path.**  Where the structures tend to the path `P` towards the vertex, the
limits are discs of `P`. -/
theorem exists_endBreaking {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} (hne : a ≠ b)
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hF : TendstoPath σ F P) (zc : ℕ → ℝ × ℝ) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {η : ℝ}
    (hη : 0 < η) :
    ∃ (φ : ℕ → ℕ) (L : Δ.EndBreaking (range D.w) h e P r σ (fun k => f (φ k)) x₀ x₁),
      StrictMono φ ∧
      ((Tendsto (fun n => σ * (zc n).2) atTop atTop ∧
          ∀ n, zc n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ ENNReal.ofReal η <
            squareIntegral (e ∘ cornerForm r (diskExtension (u n))) (zc n) (ρ n)) →
        ∃ i, (L.points i).Nonempty) := by
  obtain ⟨φ, m, c, B, k, o, w, l, ι, p, -, hφ, -, hsol, hwins, ⟨hι, hp0, hp1, hp, -⟩, hturns, -,
      hne'⟩ :=
    exists_endWindows Δ Tg h hr hσ hwin hv hq hbd hA hf hmeet hval hx hgend hord
      ((Δ.pairData a b hne).toNearlySymmetricData.isStructureFamily_const hP Unit)
      (fun _ z hz p hp v => hP.2.1 z.1 hz.1 p hp v) hF.hasTranslateLimits zc hρ hη one_pos
  refine ⟨φ, ⟨m, c, B, _, _, w, l, ι, p, hwins, ⟨hι.injective, hp0, hp1, fun i => (hp i).1,
    fun i => (hp i).2.1, fun i => ?_⟩, hturns⟩, hφ, hne'⟩
  have hW := hwins.whitney (ι i)
  rw [(hp i).1, (hp i).2.1] at hW
  have hcm := (hsol (ι i)).2.contMDiffOn
  rw [univ_inter] at hcm
  exact ⟨hW, ⟨hP.1, hW, rfl, isHolomorphicDisk_of_strip hP.1.1 (fun _ _ => rfl)
    (hcm.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
    fun z hz => (hsol (ι i)).2.equation z ⟨mem_univ _, hz⟩⟩, (hp i).2.2⟩

end FurtherProofs.FloerNaturality
