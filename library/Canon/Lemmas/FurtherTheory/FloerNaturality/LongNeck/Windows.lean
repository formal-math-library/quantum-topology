/-
The windows at a vertex where the structures are translates of a family that joins two paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Translates
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Bounds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckCharts
import Canon.Lemmas.FurtherProofs.FloerNaturality.AsymptoticEnds.Windows

/-!
# Windows in a translated family

Near a vertex let maps of the disc solve the equations of translates of a family `S` that joins two
paths.  A subsequence has windows at the vertex in which it converges, off points of concentration,
to discs of translates of `S`, the two paths included; the translate belongs to the limit of the
times.  The non-constant discs lead from the corner of the limit to the common corner of the maps,
and away from the windows the maps are as near as one likes to the points between the discs.

## Main definitions

* `FloerAnalysis.MultiAnalyticData.NeckWindows`: the windows.
* `FloerAnalysis.MultiAnalyticData.NeckWindows.compSubseq`: those of a subsequence.

## Main results

* `FloerAnalysis.MultiAnalyticData.nonempty_neckWindows`: they exist along a subsequence.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open Continuation (IsPathJoining translates)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- Windows of the maps `u` at a vertex near which these solve the equations of the translates of
the family `S` by `ρ n`. -/
structure NeckWindows {κ : Type*} (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {W : Type*} [NormedAddCommGroup W] (e : SymmetricProductSpace D.Surface D.d → W) {a b : Fin N}
    (r : ℂ) (σ : ℝ)
    (S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (ρ : ℕ → EReal) (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (x₀ x₁ : D.Generator a b) (δ : ℝ) where
  /-- The number of windows. -/
  size : ℕ
  /-- Their times. -/
  time : ℕ → Fin size → ℝ
  /-- Their points of concentration. -/
  points : Fin size → Set (ℝ × ℝ)
  /-- The translates that belong to them. -/
  param : Fin size → EReal
  /-- The points between them. -/
  node : Fin (size + 1) → SymmetricProductSpace D.Surface D.d
  /-- The limit discs. -/
  disc : Fin size → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  /-- The number of non-constant discs. -/
  length : ℕ
  /-- Their places. -/
  place : Fin length → Fin size
  /-- The generators that they join. -/
  corner : Fin (length + 1) → D.Generator a b
  /-- The distance from the windows where the maps are near the points between them. -/
  radius : ℝ
  /-- The windows are in order of time and drift apart. -/
  drift : ∀ i j, i < j → Tendsto (fun n => time n j - time n i) atTop atTop
  /-- The translates belong to the limits of the times. -/
  tendsto_param : ∀ i, Tendsto (fun n => ρ n + (time n i : EReal)) atTop (𝓝 (param i))
  /-- The limit discs solve the equations of these translates. -/
  sol : ∀ i, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
    (translates S J J' (param i)) univ (stripForm (disc i))
  /-- They are limits of the maps in the windows. -/
  windows : Δ.IsEndWindows (range D.w) e a b r σ u time points (fun i => node i.castSucc)
    (fun i => node i.succ) disc
  /-- The non-constant discs are in order of time. -/
  strictMono : StrictMono place
  /-- The first one leaves `x₀`. -/
  first : corner 0 = x₀
  /-- The last one arrives at `x₁`. -/
  last : corner (Fin.last length) = x₁
  /-- They are not constant and join the generators. -/
  moves : ∀ i, node (place i).castSucc = (corner i.castSucc).1 ∧
    node (place i).succ = (corner i.succ).1 ∧ ∃ z, disc (place i) z ≠ (corner i.succ).1
  /-- The other discs are constant. -/
  stays : ∀ i, i ∉ range place → ∀ z, disc i z = node i.succ
  /-- The maps `h` turn towards the vertex as along the non-constant discs. -/
  turns : Bubble.HasEndTurns h r σ u (disc ∘ place)
  /-- The points between the windows begin with `x₀`. -/
  node_zero : node 0 = x₀.1
  /-- They end with `x₁`. -/
  node_last : node (Fin.last size) = x₁.1
  /-- Away from the windows the maps are near the points between them. -/
  gaps : ∀ᶠ n in atTop, ∀ (j : Fin (size + 1)) (t : ℝ), radius ≤ σ * t →
    (∀ i, i.castSucc < j → time n i + radius ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ time n i - radius) →
      ∀ s ∈ Icc (0 : ℝ) 1, dist (e (cornerForm r (diskExtension (u n)) (s, t))) (e (node j)) < δ

variable {Δ} {κ : Type*} {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*}
  [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N} {r : ℂ}
  {σ : ℝ} {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {ρ : ℕ → EReal} {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {x₀ x₁ : D.Generator a b} {δ : ℝ}

/-- The windows of a subsequence. -/
def NeckWindows.compSubseq (L : Δ.NeckWindows h e r σ S J J' ρ u x₀ x₁ δ) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) :
    Δ.NeckWindows h e r σ S J J' (fun n => ρ (χ n)) (fun n => u (χ n)) x₀ x₁ δ :=
  { L with
    time := fun n => L.time (χ n)
    drift := fun i j hij => (L.drift i j hij).comp hχ.tendsto_atTop
    tendsto_param := fun i => (L.tendsto_param i).comp hχ.tendsto_atTop
    windows := L.windows.comp_subseq hχ
    turns := L.turns.comp_tendsto hχ.tendsto_atTop
    gaps := hχ.tendsto_atTop.eventually L.gaps }

variable (Δ) [NormedSpace ℝ W] [FiniteDimensional ℝ W] {T : ℝ}

/-- **The windows at a vertex of a translated family.**  Let maps of the disc solve near a vertex
the equations of translates of a family that joins two paths, with bounded Dirichlet integral, one
constant of taming and one corner, and let them converge beyond `R` to a map with a corner.  Then a
subsequence has windows at the vertex. -/
theorem nonempty_neckWindows [Finite κ] (hne : a ≠ b)
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      e)
    (hS : IsPathJoining S J J' T)
    (hSp : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (S t))
    (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)) (hr : ‖r‖ = 1)
    (hσ : σ = 1 ∨ σ = -1) {R : ℝ} {O : Set (ℝ × ℝ)}
    (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ O)
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      (translates S J J' (ρ n)) O (cornerForm r (diskExtension (u n))))
    {C : ℝ} (hC : 0 < C)
    (hgood : ∀ n, ∀ τ : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ w)).Nodup)
    {A : ℝ} (hA : ∀ n,
      dirichletIntegral (e ∘ cornerForm r (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    {g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hval : TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm r (diskExtension (u n))) (e ∘ g)
      atTop ({z | R < σ * z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    {x x' : D.Generator a b}
    (hx : ∀ n, ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → u n V = x.1)
    (hgend : ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R', dist (e (g z)) (e x'.1) < ε)
    (hord : σ = 1 ∧ x₀ = x' ∧ x₁ = x ∨ σ = -1 ∧ x₀ = x ∧ x₁ = x') (hδ : 0 < δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Nonempty (Δ.NeckWindows h e r σ S J J' (fun n => ρ (φ n)) (fun n => u (φ n)) x₀ x₁ δ) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hG := Continuation.isStructureFamily_translates (Δ.pairData a b hne) hS hSp
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound_on Tg hG
  obtain ⟨φ, m, c, B, k, o, w, l, ι, p, R₁, hφ, hdrift, hsol, hwins, ⟨hι, hp0, hp1, hp, hstay⟩,
      hturns, ⟨ho0, ho1, hgaps⟩, -⟩ :=
    FurtherProofs.FloerNaturality.exists_endWindows Δ Tg h hr hσ (O := fun _ => O)
      (fun _ => hwin) hv hq (fun k s hs => (hbd k s hs).imp fun C hC n z => hC _ _ _ (hv n) z) hA
      (f := u) (fun ε hε => Eventually.of_forall fun n z => by rwa [dist_self])
      (fun χ τ _ hτ z hz hconc => by
        -- concentration meets the region of a basepoint
        have hfun : ∀ n, (fun p : ℝ × ℝ => cornerForm r (diskExtension (u (χ n))) (p + (0, τ n))) =
            Bubble.shiftTime (cornerForm r (diskExtension (u (χ n)))) (τ n) := fun n =>
          funext fun p => congrArg (cornerForm r (diskExtension (u (χ n))))
            (Prod.ext (by simp) rfl)
        obtain ⟨θ, hθ, m, hm⟩ := Δ.exists_subseq_meetsNear_of_concentration hne Tg.contMDiff
          (fun n => hfun n ▸ (hv (χ n)).translate_preimage (τ n)) hC
          (fun n => hgood (χ n) (τ n)) hz one_pos (by
            filter_upwards [hτ.eventually_ge_atTop (R - σ * z.2)] with n hn y hy
            refine hwin (z + (0, τ n)) ⟨by simpa using hz.1, mem_univ _⟩ ?_ ?_
            · simp only [Prod.snd_add, mul_add]
              linarith
            · rwa [mem_closedBall, dist_add_right]) hq hconc
        exact ⟨θ, hθ, _, mem_range_self m, hm⟩)
      hval (fun n V hV => ⟨hx n V hV, hx n V hV⟩) hgend hord hG
      (fun k z hz p hp v => by
        obtain ⟨τ, -, hτ⟩ := hS.exists_translates_eq k z
        rw [hτ]
        exact (hSp τ).2.1 z.1 hz.1 p hp v)
      (hS.hasTranslateLimits ρ _) (fun _ => 0) (ρ := fun _ => 0) tendsto_const_nhds one_pos hδ
  -- the limits of the times
  obtain ⟨α, -, χ, hχ, hα⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => fun i : Fin m => ρ (φ n) + (c n i : EReal)) fun n => mem_univ _
  have hα' := fun i => (tendsto_pi_nhds.1 hα) i
  refine ⟨fun n => φ (χ n), hφ.comp hχ, ⟨
    { size := m, time := fun n => c (χ n), points := B, param := α, node := o, disc := w
      length := l, place := ι, corner := p, radius := R₁
      drift := fun i j hij => (hdrift i j hij).comp hχ.tendsto_atTop
      tendsto_param := hα'
      sol := fun i => (hsol i).2.congr_structure fun z hz =>
        eq_of_isTranslateLimit (hS.isTranslateLimit (hα' i))
          ((hsol i).1.of_eventually_eq hχ.tendsto_atTop (Eventually.of_forall fun _ => ⟨rfl, rfl⟩))
          ⟨Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
      windows := hwins.comp_subseq hχ
      strictMono := hι, first := hp0, last := hp1, moves := hp, stays := hstay
      turns := hturns.comp_tendsto hχ.tendsto_atTop
      node_zero := ho0, node_last := ho1
      gaps := hχ.tendsto_atTop.eventually hgaps }⟩⟩

end FloerAnalysis.MultiAnalyticData
