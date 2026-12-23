/-
The limit of triangles without bounded charts.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.CoreLimit
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.EndWindows

/-!
# Bubbling of triangles

Holomorphic triangles of bounded energy whose charts are not all bounded carry a fixed amount of
energy in shrinking squares.  A subsequence then converges off points of concentration to a
triangle and, in windows at the three vertices, to discs, some of which join the corners and
carry the turns of given maps to the circle; at one of these limits there is a point of
concentration, and near each the triangles meet every small open set in the region of one
basepoint.

## Main definitions

* `FloerAnalysis.MultiAnalyticData.EndBreaking`: windows at a vertex with a chain of discs.
* `FloerAnalysis.MultiAnalyticData.IsBubbledCore`: the limit triangle and its points of
  concentration.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_endBreaking`: the windows, in a form to iterate.
* `FloerAnalysis.MultiAnalyticData.exists_concentration_of_not_boundedCharts`: the centres.
* `FloerAnalysis.MultiAnalyticData.exists_bubbled_core`: the limit triangle with its points.
* `FloerAnalysis.MultiAnalyticData.exists_bubbling`: the limit.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- A bounded set of the plane lies below some time. -/
theorem exists_forall_abs_snd_lt {B : Set (ℝ × ℝ)} (hB : B.Finite) :
    ∃ M : ℝ, ∀ z ∈ B, |z.2| < M := by
  obtain ⟨M, hM⟩ := (hB.image fun z => |z.2|).bddAbove
  exact ⟨M + 1, fun z hz => lt_of_le_of_lt (hM (mem_image_of_mem _ hz)) (lt_add_one M)⟩

namespace MultiAnalyticData

open _root_.FloerAnalysis.MultiAnalyticData
open FloerAnalysis.FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- Windows at a vertex with limit discs, some of which form a chain from `x₀` to `x₁` along which
the maps `h` to the circle turn as towards the vertex. -/
structure EndBreaking (Q : Set D.Surface) {κ : Type*}
    (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)) {W : Type*} [NormedAddCommGroup W]
    (e : SymmetricProductSpace D.Surface D.d → W) {a b : Fin N}
    (P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) (r : ℂ) (σ : ℝ)
    (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (x₀ x₁ : D.Generator a b) where
  /-- The number of windows. -/
  size : ℕ
  /-- Their times. -/
  time : ℕ → Fin size → ℝ
  /-- Their points of concentration. -/
  points : Fin size → Set (ℝ × ℝ)
  /-- The sources of the limit discs. -/
  source : Fin size → SymmetricProductSpace D.Surface D.d
  /-- Their targets. -/
  target : Fin size → SymmetricProductSpace D.Surface D.d
  /-- The limit discs. -/
  disc : Fin size → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  /-- The length of the chain. -/
  length : ℕ
  /-- The places of the discs of the chain. -/
  place : Fin length → Fin size
  /-- The generators of the chain. -/
  corner : Fin (length + 1) → D.Generator a b
  /-- They are windows. -/
  windows : Δ.IsEndWindows Q e a b r σ u time points source target disc
  /-- The discs form a chain. -/
  chain : D.IsDiscChain P x₀ x₁ source target disc place corner
  /-- The maps `h` turn towards the vertex as along the chain. -/
  turns : Bubble.HasEndTurns h r σ u (disc ∘ place)

variable {Δ} in
/-- Windows of a sequence are those of its subsequences. -/
theorem IsEndWindows.comp_subseq {Q : Set D.Surface} {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N} {r : ℂ} {σ : ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {m : ℕ}
    {c : ℕ → Fin m → ℝ} {B : Fin m → Set (ℝ × ℝ)}
    {xs ys : Fin m → SymmetricProductSpace D.Surface D.d}
    {w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h : Δ.IsEndWindows Q e a b r σ u c B xs ys w) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    Δ.IsEndWindows Q e a b r σ (fun k => u (χ k)) (fun k => c (χ k)) B xs ys w where
  drift i j hne := (h.drift i j hne).comp hχ.tendsto_atTop
  moves i := (h.moves i).comp hχ.tendsto_atTop
  whitney := h.whitney
  holo := h.holo
  finite := h.finite
  subset := h.subset
  tendsto i U hU z hz := (h.tendsto i U hU z hz).imp fun _ ht =>
    ⟨ht.1, hχ.tendsto_atTop.eventually ht.2⟩
  meets i z hz := (h.meets i z hz).imp fun _ hm =>
    ⟨hm.1, MeetsNear.comp_tendsto Δ hm.2 hχ.tendsto_atTop⟩

variable {Δ} in
/-- The windows of a subsequence. -/
def EndBreaking.compSubseq {Q : Set D.Surface} {κ : Type*}
    {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N}
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} {r : ℂ} {σ : ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {x₀ x₁ : D.Generator a b} (L : Δ.EndBreaking Q h e P r σ u x₀ x₁) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) : Δ.EndBreaking Q h e P r σ (fun k => u (χ k)) x₀ x₁ :=
  { L with
    time := fun k => L.time (χ k)
    windows := L.windows.comp_subseq hχ
    turns := L.turns.comp_tendsto hχ.tendsto_atTop }

variable {Δ} in
/-- If the windows of a sequence have a point of concentration, so do those of a subsequence. -/
theorem EndBreaking.exists_nonempty_points {Q : Set D.Surface} {κ : Type*}
    {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N}
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} {r : ℂ} {σ : ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {x₀ x₁ : D.Generator a b} {L : Δ.EndBreaking Q h e P r σ u x₀ x₁} {χ : ℕ → ℕ}
    (hχ : StrictMono χ) (hL : ∃ i, (L.points i).Nonempty) :
    ∃ i, ((L.compSubseq hχ).points i).Nonempty :=
  hL

/-- The maps `u` converge, in the chart of the strip, off the puncture and the finite set `B` to
the triangle `U`, and near every point of `B` meet each small open set in the region of a point
of `Q`. -/
structure IsBubbledCore (Q : Set D.Surface) {W : Type*} [NormedAddCommGroup W]
    (e : SymmetricProductSpace D.Surface D.d → W)
    (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (B : Set (ℝ × ℝ)) :
    Prop where
  /-- There are finitely many points of concentration. -/
  finite : B.Finite
  /-- They lie on the strip off the puncture. -/
  subset : B ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ {0}
  /-- Off them the maps converge. -/
  tendsto : TendstoLocallyUniformlyOn (fun k z => e (cornerForm 1 (diskExtension (u k)) z))
    (fun z => e (cornerForm 1 (diskExtension U) z)) atTop
    (Icc (0 : ℝ) 1 ×ˢ univ \ (B ∪ {0}))
  /-- Near each of them every small open set of one of the regions is met. -/
  meets : ∀ z ∈ B, ∃ w₀ ∈ Q, Δ.MeetsNear w₀ (fun k => cornerForm 1 (diskExtension (u k))) z

/-- The windows at a vertex, in a form to iterate. -/
theorem exists_endBreaking {a b : Fin N} (hne : a ≠ b)
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {κ : Type*} [Finite κ] (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {r : ℂ} (hr : ‖r‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {R : ℝ} {O O' : Set (ℝ × ℝ)}
    (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ O)
    {S : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      (S n) O (cornerForm r (diskExtension (u n))))
    (hF : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → S n z = P z.1)
    {C : ℝ} (hC : 0 < C)
    (hgood : ∀ n, ∀ τ : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ w)).Nodup)
    {A : ℝ} (hA : ∀ n,
      dirichletIntegral (e ∘ cornerForm r (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀) {q : ℝ} {B : Set (ℝ × ℝ)}
    (hlim : IsPartLimit (fun n => e ∘ cornerForm r (diskExtension (u (φ₀ n)))) O' q B
      (e ∘ cornerForm r (diskExtension U)))
    (hRO : {z | R < σ * z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ (O' ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B)
    {x x' x₀ x₁ : D.Generator a b}
    (hx : ∀ n, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = r * (σ * I) → u n z = x.1)
    (hx' : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = r * (σ * I) → U z = x'.1)
    (hord : σ = 1 ∧ x₀ = x' ∧ x₁ = x ∨ σ = -1 ∧ x₀ = x ∧ x₁ = x')
    (zc : ℕ → ℝ × ℝ) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ (φ : ℕ → ℕ) (L : Δ.EndBreaking (range D.w) h e P r σ (fun k => u (φ₀ (φ k))) x₀ x₁),
      StrictMono φ ∧
      ((Tendsto (fun n => σ * (zc (φ₀ n)).2) atTop atTop ∧
          ∀ n, zc n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ ENNReal.ofReal η <
            squareIntegral (e ∘ cornerForm r (diskExtension (u n))) (zc n) (ρ n)) →
        ∃ i, (L.points i).Nonempty) := by
  obtain ⟨φ, m, c, Bw, xs, ys, w, l, ι, p, hφ, hwins, hch, hturns, hne'⟩ :=
    Δ.exists_endWindows hne hP Tg h hr hσ hwin (u := fun n => u (φ₀ n)) (fun n => hv _)
      (fun n => hF _) hC (fun n => hgood _) (fun n => hA _) (hlim.tendsto.mono hRO)
      (fun n => hx _)
      (fun ε hε => exists_halfLine_dist_lt_of_vertex Tg.isClosedEmbedding.continuous _ hr hσ
        hx' hε)
      hord (fun n => zc (φ₀ n)) (hρ.comp hφ₀.tendsto_atTop) hη
  exact ⟨φ, ⟨m, c, Bw, xs, ys, w, l, ι, p, hwins, hch, hturns⟩, hφ,
    fun h => hne' ⟨h.1, fun n => h.2 (φ₀ n)⟩⟩

variable {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {ψ : ℕ → D.TriClass x y v}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J (ψ n))

variable {Δ} in
/-- The bubbled core of a subsequence. -/
theorem IsBubbledCore.comp_subseq {Q : Set D.Surface} {W : Type*} [NormedAddCommGroup W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {B : Set (ℝ × ℝ)}
    (h : Δ.IsBubbledCore Q e u U B) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    Δ.IsBubbledCore Q e (fun k => u (χ k)) U B where
  finite := h.finite
  subset := h.subset
  tendsto V hV z hz := (h.tendsto V hV z hz).imp fun _ ht =>
    ⟨ht.1, hχ.tendsto_atTop.eventually ht.2⟩
  meets z hz := (h.meets z hz).imp fun _ hm =>
    ⟨hm.1, MeetsNear.comp_tendsto Δ hm.2 hχ.tendsto_atTop⟩

include hij hjl hil hfam he in
/-- **The bubbled core.**  Maps of the disc of bounded Dirichlet integral that are tamed and solve
the equations of the family on parts exhausting the regions have a subsequence that converges in
the three regions to a triangle and meets the regions of basepoints at the points of
concentration. -/
theorem exists_bubbled_core
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {E₁ E₂ : ℕ → Set (ℝ × ℝ)}
    (hsol : ∀ n, IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        (fun p => J (discChart 1 (p.1 + p.2 * I))) (upperDomain ∩ E₁ n)
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun p => J (discChart 1 (p.1 + p.2 * I))) (lowerDomain ∩ E₁ n)
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
        (fun p => J (discChart (-I) (p.1 + p.2 * I))) (cornerDomain ∩ E₂ n)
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
    Δ.exists_subseq_core_limit hij hjl hil hfam he hsol hexh₁ hexh₂ hA₁ hA₂ hc hε hε1 hεc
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
        (fun p => J (discChart r (p.1 + p.2 * I))) (O ∩ E n)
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

include hij hjl hil hab hbc hac hfam he hu in
/-- **Centres.**  Triangles of energy at most `A` without bounded charts have a subsequence with a
fixed amount of energy in shrinking squares about points at a distance from the punctures. -/
theorem exists_concentration_of_not_boundedCharts {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hnot : ¬ ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' (fun _ => J) J Jab u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' (fun _ => J) J Jbc u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' (fun _ => J) J Jac u) :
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
  refine hnot (Δ.exists_isBoundedChart_of_small hij hjl hil (fun _ => hfam) hfam
    tendsto_const_nhds G (fun _ => hab) (fun _ => hbc) (fun _ => hac) hab hbc hac hu he hA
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

include hij hjl hil hab hbc hac hfam he hu in
/-- **Bubbling.**  Triangles of energy at most `A` without bounded charts have a subsequence with
a limit triangle, windows with chains of discs at the three vertices and a point of
concentration. -/
theorem exists_bubbling {κ : Type*} [Finite κ]
    (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)) {A : ℝ≥0}
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hnot : ¬ ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' (fun _ => J) J Jab u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' (fun _ => J) J Jbc u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' (fun _ => J) J Jac u) :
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
    Δ.exists_concentration_of_not_boundedCharts hij hjl hil hab hbc hac hfam he G hu hA hnot
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨τ, hτ, htime⟩ := exists_subseq_tendsto_trichotomy fun k => (zc k).2
  obtain ⟨s, hs, θ, hθ, hspace⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    fun k => (hzS (τ k)).1
  set ν : ℕ → ℕ := fun k => σ₀ (τ (θ k)) with hν
  set u' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun k => u (ν k)
  set z : ℕ → ℝ × ℝ := fun k => zc (τ (θ k)) with hz
  set ρ' : ℕ → ℝ := fun k => ρ (τ (θ k))
  have hρ' : Tendsto ρ' atTop (𝓝 0) := hρ.comp (hτ.comp hθ).tendsto_atTop
  have hu' : ∀ n, u' n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J (ψ (ν n)) := fun n => hu _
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
  have hsol : ∀ n, _ := fun n => Δ.isStripSolution_triangle hfam (hu' n)
    (Δ.triangle_regularity hij hjl hil hab hbc hac hfam (hu' n)).1
  have hball₀ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∃ r > (0 : ℝ), ∀ᶠ _n : ℕ in atTop, closedBall z r ⊆ univ :=
    fun _ _ => ⟨1, one_pos, Eventually.of_forall fun _ => subset_univ _⟩
  obtain ⟨Ct, hCt, hgood⟩ :=
    Δ.exists_taming_cornerForm hij hjl hil hab hbc hac hfam
  obtain ⟨φ, x', y', v', c₀, U, q, B₁, B₂, B₃, hφ, hU, hP₁, hP₂, hP₃, hcore⟩ :=
    Δ.exists_bubbled_core hij hjl hil hfam he (E₁ := fun _ => univ) (E₂ := fun _ => univ)
      (fun n => by simpa only [inter_univ] using hsol n) (fun z hz _ => hball₀ z hz)
      (fun z hz _ => hball₀ z hz)
      hA₁ hA₂ hCt (fun n r hr => hgood (hu' n) (by rcases hr with rfl | rfl <;> simp))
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
      (Δ.eq_path_of_mem_ends hfam hw).1 (by linarith [hTR.1]) (by linarith [hTR.2.1]))
    hCt (fun n => hgood (hu' n) norm_one) hA₁ hφ hP₁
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
    (fun _ w hw h => (Δ.eq_path_of_mem_ends hfam hw).2.1 (by linarith [hTR.1])
      (by linarith [hTR.2.1]))
    hCt (fun n => hgood (hu' n) (by simp)) hA₂ hφ' (hP₂.comp_subseq hφ₁ le_rfl)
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
    (fun _ w hw h => (Δ.eq_path_of_mem_ends hfam hw).2.2 (by linarith [hTR.1])
      (by linarith [hTR.2.1]))
    hCt (fun n => hgood (hu' n) norm_one) hA₁ hφ'' (hP₃.comp_subseq (hφ₁.comp hφ₂) le_rfl)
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
    L₂.compSubseq hφ₃, L₃, (hσ₀.comp (hτ.comp hθ)).comp (hφ''.comp hφ₃), hU,
    hcore.comp_subseq (hφ₁.comp (hφ₂.comp hφ₃)), ?_⟩
  · -- where the energy stays
    have hlimz : ∀ {a : ℝ}, Tendsto (fun k => (zc (τ k)).2) atTop (𝓝 a) →
        Tendsto (fun k => z (φ k)) atTop (𝓝 (s, a)) := fun h =>
      (hspace.prodMk_nhds (h.comp hθ.tendsto_atTop)).comp hφ.tendsto_atTop
    rcases hcase with hcase | hcase
    · rcases htime with h | h | ⟨a, h⟩
      · refine Or.inr (Or.inr (Or.inr (hne₃ ⟨?_, fun n => ⟨hzS _, (hcase _).2⟩⟩)))
        simpa [one_mul, Function.comp_def, hz] using h.comp (hθ.comp hφ'').tendsto_atTop
      · refine Or.inr (Or.inl (EndBreaking.exists_nonempty_points hφ₃
          (EndBreaking.exists_nonempty_points hφ₂ (hne₁ ⟨?_, fun n => ⟨hzS _, (hcase _).2⟩⟩))))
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
      · refine Or.inr (Or.inr (Or.inl (EndBreaking.exists_nonempty_points hφ₃
          (hne₂ ⟨?_, fun n => ⟨hzS _, (hcase _).2⟩⟩))))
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

end MultiAnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis
