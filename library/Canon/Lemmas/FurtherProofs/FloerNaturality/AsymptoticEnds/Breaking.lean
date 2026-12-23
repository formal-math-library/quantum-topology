/-
The windows at a vertex with asymptotic structures, in a form to iterate.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Deficit
import Canon.Lemmas.FurtherProofs.FloerNaturality.AsymptoticEnds.Windows

/-!
# Breaking at a vertex with asymptotic structures

The windows of a sequence of maps at a vertex where the translated structures have limits, with
the chain of their non-constant limit discs and the slices between them, as one object.  Where the
chain is empty and there are no points of concentration, the maps are near their corner far out.

## Main definitions

* `FurtherProofs.FloerNaturality.AsymptoticBreaking`: the windows.
* `FurtherProofs.FloerNaturality.AsymptoticBreaking.compSubseq`: those of a subsequence.
* `FurtherProofs.FloerNaturality.AsymptoticBreaking.toVertexBreaking`: the windows of chains of
  discs of non-negative index.

## Main results

* `FurtherProofs.FloerNaturality.exists_asymptoticBreaking`: their existence.
* `FurtherProofs.FloerNaturality.AsymptoticBreaking.isDiscChain`: the chain for a path.
* `FurtherProofs.FloerNaturality.AsymptoticBreaking.eventually_dist_lt`: without discs and
  points of concentration.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal
open FurtherTheory.FloerNaturality (VertexBreaking IsNonnegChain)

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Subsequences of structures whose translates have limits have this property. -/
theorem HasTranslateLimits.comp_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {κ : Type*}
    {G : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {l : Filter ℝ}
    (h : HasTranslateLimits (atTop ×ˢ l) J G) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    HasTranslateLimits (atTop ×ˢ l) (fun n => J (φ n)) G := fun χ τ hτ =>
  h (fun n => φ (χ n)) τ ((hφ.comp (tendsto_prod_iff'.1 hτ).1).prodMk (tendsto_prod_iff'.1 hτ).2)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- Windows of the maps `u` at a vertex whose limits are discs for members of `G`, themselves limits
of translates of the structures `F`.  The non-constant discs form a chain from `x₀` to `x₁` along
which the maps `h` to the circle turn as towards the vertex, and slices at a distance from all
windows are `ρ₀`-near the common end of the discs next to them. -/
structure AsymptoticBreaking {κ₀ : Type*}
    (h : κ₀ → C(SymmetricProductSpace D.Surface D.d, Circle)) {W : Type*} [NormedAddCommGroup W]
    (e : SymmetricProductSpace D.Surface D.d → W) {κ : Type*}
    (G : κ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {a b : Fin N} (r : ℂ) (σ ρ₀ : ℝ)
    (F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (x₀ x₁ : D.Generator a b) where
  /-- The number of windows. -/
  size : ℕ
  /-- Their times. -/
  time : ℕ → Fin size → ℝ
  /-- Their points of concentration. -/
  points : Fin size → Set (ℝ × ℝ)
  /-- The limits of the structures. -/
  member : Fin size → κ
  /-- The ends of the limit discs. -/
  node : Fin (size + 1) → SymmetricProductSpace D.Surface D.d
  /-- The limit discs. -/
  disc : Fin size → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  /-- The length of the chain. -/
  length : ℕ
  /-- The places of the discs of the chain. -/
  place : Fin length → Fin size
  /-- The generators of the chain. -/
  corner : Fin (length + 1) → D.Generator a b
  /-- The distance from the windows. -/
  radius : ℝ
  /-- The windows drift apart in their order. -/
  increasing : ∀ i j, i < j → Tendsto (fun n => time n j - time n i) atTop atTop
  /-- The translated structures have limits. -/
  limit : ∀ i, IsTranslateLimit F (fun n => time n i) (G (member i))
  /-- The discs solve the equations of these limits. -/
  solution : ∀ i, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
    (G (member i)) univ (stripForm (disc i))
  /-- They are windows. -/
  windows : Δ.IsEndWindows (range D.w) e a b r σ u time points (fun i => node i.castSucc)
    (fun i => node i.succ) disc
  /-- The chain runs through them in their order. -/
  strictMono : StrictMono place
  /-- It starts at `x₀`. -/
  first : corner 0 = x₀
  /-- It ends at `x₁`. -/
  last : corner (Fin.last length) = x₁
  /-- Its discs are not constant and join its generators. -/
  chain : ∀ i, node (place i).castSucc = (corner i.castSucc).1 ∧
    node (place i).succ = (corner i.succ).1 ∧ ∃ z, disc (place i) z ≠ (corner i.succ).1
  /-- The other discs are constant. -/
  constant : ∀ i, i ∉ range place → ∀ z, disc i z = node i.succ
  /-- The maps `h` turn towards the vertex as along the chain. -/
  turns : Bubble.HasEndTurns h r σ u (disc ∘ place)
  /-- The first disc starts at `x₀`. -/
  node_zero : node 0 = x₀.1
  /-- The last disc ends at `x₁`. -/
  node_last : node (Fin.last size) = x₁.1
  /-- Far out the slices between the windows are near the ends of the discs. -/
  near : ∀ᶠ n in atTop, ∀ (j : Fin (size + 1)) (t : ℝ), radius ≤ σ * t →
    (∀ i, i.castSucc < j → time n i + radius ≤ t) →
      (∀ i, j ≤ i.castSucc → t ≤ time n i - radius) → ∀ s ∈ Icc (0 : ℝ) 1,
        dist (e (cornerForm r (diskExtension (u n)) (s, t))) (e (node j)) < ρ₀

namespace AsymptoticBreaking

variable {Δ} {κ₀ : Type*} {h : κ₀ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*}
  [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W} {κ : Type*}
  {G : κ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {a b : Fin N} {r : ℂ} {σ ρ₀ : ℝ}
  {F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {x₀ x₁ : D.Generator a b}

/-- The windows of a subsequence. -/
def compSubseq (L : AsymptoticBreaking Δ h e G r σ ρ₀ F u x₀ x₁) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    AsymptoticBreaking Δ h e G r σ ρ₀ (fun n => F (χ n)) (fun n => u (χ n)) x₀ x₁ :=
  { L with
    time := fun n => L.time (χ n)
    increasing := fun i j hij => (L.increasing i j hij).comp hχ.tendsto_atTop
    limit := fun i => (L.limit i).of_eventually_eq hχ.tendsto_atTop
      (Eventually.of_forall fun _ => ⟨rfl, rfl⟩)
    windows := L.windows.comp_subseq hχ
    turns := L.turns.comp_tendsto hχ.tendsto_atTop
    near := hχ.tendsto_atTop.eventually L.near }

/-- The windows with a chain of discs of non-negative index. -/
def toVertexBreaking (L : AsymptoticBreaking Δ h e G r σ ρ₀ F u x₀ x₁)
    (hL : IsNonnegChain x₀ x₁ L.disc L.place L.corner) : VertexBreaking Δ h e r σ u x₀ x₁ :=
  { L with
    source := fun i => L.node i.castSucc
    target := fun i => L.node i.succ
    chain := hL }

/-- The chain for a path consists of its discs. -/
theorem isDiscChain {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (L : AsymptoticBreaking Δ h e (fun (_ : κ) z => P z.1) r σ ρ₀ F u x₀ x₁) :
    D.IsDiscChain P x₀ x₁ (fun i => L.node i.castSucc) (fun i => L.node i.succ) L.disc L.place
      L.corner := by
  refine ⟨L.strictMono.injective, L.first, L.last, fun i => (L.chain i).1,
    fun i => (L.chain i).2.1, fun i => ?_⟩
  have hW := L.windows.whitney (L.place i)
  rw [(L.chain i).1, (L.chain i).2.1] at hW
  have hcm := (L.solution (L.place i)).contMDiffOn
  rw [univ_inter] at hcm
  exact ⟨hW, ⟨hP.1, hW, rfl, isHolomorphicDisk_of_strip hP.1.1 (fun _ _ => rfl)
    (hcm.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
    fun z hz => (L.solution (L.place i)).equation z ⟨mem_univ _, hz⟩⟩, (L.chain i).2.2⟩

/-- **Without discs and points of concentration** the maps are near their corner far out. -/
theorem eventually_dist_lt (hρ₀ : 0 < ρ₀) (L : AsymptoticBreaking Δ h e G r σ ρ₀ F u x₀ x₁)
    (hlen : L.length = 0) (hpts : ∀ i, L.points i = ∅) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ t, R ≤ σ * t → ∀ s ∈ Icc (0 : ℝ) 1,
      dist (e (cornerForm r (diskExtension (u n)) (s, t))) (e x₀.1) < ρ₀ := by
  have hconst : ∀ i z, L.disc i z = L.node i.succ := fun i => L.constant i fun ⟨k, _⟩ =>
    (Fin.cast hlen k).elim0
  have hnode : ∀ j, L.node j = x₀.1 := fun j => by
    induction j using Fin.induction with
    | zero => exact L.node_zero
    | succ i ih =>
      exact (hconst i StripPath.bottomPoint).symm.trans
        (((L.windows.whitney i).1 _ rfl).trans ih)
  have hwin : ∀ i, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-L.radius) L.radius,
      dist (e (Bubble.shiftTime (cornerForm r (diskExtension (u n))) (L.time n i) z))
        (e x₀.1) < ρ₀ := fun i => by
    have hlim := L.windows.tendsto i
    rw [hpts, sdiff_empty] at hlim
    have hK := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.prod isCompact_Icc)).1 (hlim.mono (prod_mono subset_rfl (subset_univ
        (Icc (-L.radius) L.radius))))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hK ρ₀ hρ₀] with n hn z hz
    have h := hn z hz
    rwa [stripForm, StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2
      (norm_stripMap_le (by simpa using hz.1.1) (by simpa using hz.1.2))), hconst, hnode,
      dist_comm] at h
  have hmono : ∀ᶠ n in atTop, ∀ i j, i < j → L.time n i ≤ L.time n j := eventually_all.2 fun i =>
    eventually_all.2 fun j => by
      by_cases hij : i < j
      · exact ((L.increasing i j hij).eventually_ge_atTop 0).mono fun n hn _ => sub_nonneg.1 hn
      · exact Eventually.of_forall fun n h => absurd h hij
  refine ⟨L.radius, ?_⟩
  filter_upwards [L.near, eventually_all.2 hwin, hmono] with n hn hn' hn'' t ht s hs
  by_cases hall : ∀ i, L.time n i + L.radius ≤ t
  · have h := hn (Fin.last _) t ht (fun i _ => hall i)
      (fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))) s hs
    rwa [hnode] at h
  push Not at hall
  obtain ⟨i, hi, hmin⟩ := WellFounded.has_min wellFounded_lt {i | t < L.time n i + L.radius} hall
  by_cases hti : t ≤ L.time n i - L.radius
  · have h := hn i.castSucc t ht (fun k hk => not_lt.1 fun h => hmin k h hk)
      (fun k hk => ?_) s hs
    · rwa [hnode] at h
    · rcases (Fin.castSucc_le_castSucc_iff.1 hk).eq_or_lt with rfl | hik
      · exact hti
      · exact hti.trans (sub_le_sub (hn'' i k hik) le_rfl)
  · have h := hn' i (s, t - L.time n i) ⟨hs, (lt_sub_iff_add_lt'.2 (not_le.1 hti)).le,
      sub_le_iff_le_add'.2 hi.out.le⟩
    simpa [Bubble.shiftTime] using h

end AsymptoticBreaking

/-- **Breaking at a vertex.**  Let maps of the disc solve, in the chart turned by `r`, equations
whose translates towards the vertex subconverge to members of `G`, with one taming constant and
bounded Dirichlet integral, and let a subsequence converge beyond `R` to a map with the corner
`x'`.  Then a further subsequence breaks at the vertex. -/
theorem exists_asymptoticBreaking {a b : Fin N} (hne : a ≠ b) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {κ₀ : Type*} [Finite κ₀] (h : κ₀ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {r : ℂ} (hr : ‖r‖ = 1) {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) {O O' : Set (ℝ × ℝ)}
    (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ O)
    {F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      (F n) O (cornerForm r (diskExtension (u n))))
    {q : ℝ} (hq : 0 < q)
    (hbd : ∀ (k : ℕ), ∀ s > 0, ∃ C, ∀ n z, closedBall z s ⊆ O →
      squareIntegral (e ∘ cornerForm r (diskExtension (u n))) z s < ENNReal.ofReal q →
        ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (s / 4),
          ‖iteratedFDerivWithin ℝ k (e ∘ cornerForm r (diskExtension (u n)))
            (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)
    {C : ℝ} (hC : 0 < C)
    (hgood : ∀ n, ∀ τ : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ w)).Nodup)
    {A : ℝ} (hA : ∀ n,
      dirichletIntegral (e ∘ cornerForm r (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    {κ : Type*} {G : κ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hG : IsStructureFamily (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) G)
    (hGV : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ p ∈ Δ.nearDiagonal, ∀ v : Fin D.d → ℂ,
      G k z p v = Complex.I • v)
    (hF : HasTranslateLimits (atTop ×ˢ comap (σ * ·) atTop) F G)
    {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀) {q' : ℝ} {B : Set (ℝ × ℝ)}
    (hlim : IsPartLimit (fun n => e ∘ cornerForm r (diskExtension (u (φ₀ n)))) O' q' B
      (e ∘ cornerForm r (diskExtension U)))
    (hRO : {z | R < σ * z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ (O' ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B)
    {x x' x₀ x₁ : D.Generator a b}
    (hx : ∀ n, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = r * (σ * I) → u n z = x.1)
    (hx' : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = r * (σ * I) → U z = x'.1)
    (hord : σ = 1 ∧ x₀ = x' ∧ x₁ = x ∨ σ = -1 ∧ x₀ = x ∧ x₁ = x') {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (AsymptoticBreaking Δ h e G r σ ρ₀
      (fun n => F (φ₀ (φ n))) (fun n => u (φ₀ (φ n))) x₀ x₁) := by
  -- near points of concentration the region of a basepoint is met
  have hmeet : ∀ (χ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono χ → Tendsto (fun n => σ * τ n) atTop atTop →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ s > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤
        squareIntegral (fun y => e (Bubble.shiftTime
          (cornerForm r (diskExtension (u (φ₀ (χ n))))) (τ n) y)) z s) →
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ w₀ ∈ range D.w, Δ.MeetsNear w₀ (fun n => Bubble.shiftTime
        (cornerForm r (diskExtension (u (φ₀ (χ (θ n)))))) (τ (θ n))) z := by
    intro χ τ hχ hτ z hz hconc
    have hsol : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
        (fun p => F (φ₀ (χ n)) (p + (0, τ n)))
        ((fun p : ℝ × ℝ => p + ((0 : ℝ), τ n)) ⁻¹' O)
        (Bubble.shiftTime (cornerForm r (diskExtension (u (φ₀ (χ n))))) (τ n)) := fun n => by
      have h := (hv (φ₀ (χ n))).translate_preimage (τ n)
      have hfun : (fun p : ℝ × ℝ => cornerForm r (diskExtension (u (φ₀ (χ n)))) (p + (0, τ n))) =
          Bubble.shiftTime (cornerForm r (diskExtension (u (φ₀ (χ n))))) (τ n) := funext fun p =>
        congrArg (cornerForm r (diskExtension (u (φ₀ (χ n))))) (Prod.ext (by simp) rfl)
      rwa [hfun] at h
    have hball : ∀ᶠ n in atTop, closedBall z 1 ⊆ (fun p : ℝ × ℝ => p + ((0 : ℝ), τ n)) ⁻¹' O := by
      filter_upwards [hτ.eventually_ge_atTop (R - σ * z.2)] with n hn y hy
      refine hwin (z + (0, τ n)) ⟨by simpa using hz.1, mem_univ _⟩ ?_ ?_
      · rw [Prod.snd_add, mul_add]
        exact sub_le_iff_le_add'.1 hn
      · simpa [mem_closedBall, dist_add_right] using hy
    obtain ⟨θ, hθ, m, hm⟩ := Δ.exists_subseq_meetsNear_of_concentration hne Tg.contMDiff hsol hC
      (fun n => hgood _ _) hz one_pos hball hq hconc
    exact ⟨θ, hθ, _, mem_range_self m, hm⟩
  obtain ⟨φ, m, c, B', k, o, w, l, ι, p, R₁, hφ, hdrift, hsol, hwins, ⟨hι, hp0, hp1, hp, hcon⟩,
      hturns, ⟨ho0, ho1, hnear⟩, -⟩ :=
    exists_endWindows Δ Tg h hr hσ (u := fun n => u (φ₀ n)) (f := fun n => u (φ₀ n))
      (F := fun n => F (φ₀ n)) (O := fun _ => O) (fun _ => hwin) (fun n => hv _) hq
      (fun k s hs => (hbd k s hs).imp fun C hC n z => hC _ z) (fun n => hA _)
      (fun ε hε => Eventually.of_forall fun n z => by simpa using hε) hmeet
      (hlim.tendsto.mono hRO) (fun n V hV => ⟨hx _ V hV, hx _ V hV⟩)
      (fun ε hε => exists_halfLine_dist_lt_of_vertex Tg.isClosedEmbedding.continuous _ hr hσ
        hx' hε) hord hG hGV (hF.comp_tendsto hφ₀.tendsto_atTop) (fun _ => 0) tendsto_const_nhds
      one_pos hρ₀
  exact ⟨φ, hφ, ⟨⟨m, c, B', k, o, w, l, ι, p, R₁, hdrift, fun i => (hsol i).1,
    fun i => (hsol i).2, hwins, hι, hp0, hp1, hp, hcon, hturns, ho0, ho1, hnear⟩⟩⟩

end FurtherProofs.FloerNaturality
