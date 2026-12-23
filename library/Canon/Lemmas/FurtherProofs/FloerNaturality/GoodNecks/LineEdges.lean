/-
The tangent vectors along a disc that move one point along a circle of the torus are real on the
edges of the strip.
-/
import Canon.Lemmas.FloerAnalysis.BP.GeneratorSplit
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.SheetReading

/-!
# The edges of a constant sheet

In a chart along a disc the tori are the real vectors over the edges of the strip.  So a tangent
vector that moves one point of a tuple along its circle is read there by a real vector.  In the
model of a stabilised diagram this holds for the crossing of the two coordinate circles of the
torus, which moves along the second one at the first edge and along the first one at the second.

## Main results

* `FurtherProofs.FloerNaturality.realVectors_of_constantLine`
-/

open Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR FloerAnalysis.Stab
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The velocity of a curve in the set that a chart along a disc makes real over a point of the
strip is read by a real vector. -/
theorem mem_realVectors_of_hasMFDerivAt {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {Tα Tβ T : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hT : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, Φ (q, v) ∈ T → v ∈ realVectors d) {v₀ v : Fin d → ℂ}
    (hv₀ : v₀ ∈ ball 0 ρ) {γ : ℝ → X} {L : ℝ →L[ℝ] (Fin d → ℂ)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) γ 0 L) (h0 : γ 0 = Φ (q, v₀))
    (hγT : ∀ r, γ r ∈ T) (hv : fibreDeriv Φ (q, v₀) v = L 1) : v ∈ realVectors d := by
  have hV : (q, v₀) ∈ V := hΦ.subset_source ⟨hq, hv₀⟩
  obtain ⟨hW, hΨ⟩ := hΦ.left_inv _ hV
  rw [← h0] at hW hΨ
  have hc : ContinuousAt (fun r => (q, γ r)) 0 := continuousAt_const.prodMk hγ.continuousAt
  -- the curve read in the chart
  set w : ℝ → Fin d → ℂ := fun r => Ψ (q, γ r)
  have hw0 : w 0 = v₀ := hΨ
  have hw : HasDerivAt w (deriv w 0) 0 := by
    have h1 := ((hΦ.contMDiffOn_inverse.contMDiffAt
      (hΦ.isOpen_target.mem_nhds hW)).mdifferentiableAt (by simp)).comp (0 : ℝ)
        ((mdifferentiableAt_const (c := q)).prodMk hγ.mdifferentiableAt)
    exact h1.differentiableAt.hasDerivAt
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), Φ (q, w r) = γ r ∧ w r ∈ realVectors d := by
    filter_upwards [hc.preimage_mem_nhds (hΦ.isOpen_target.mem_nhds hW),
      hw.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [hw0]))] with r hr hr'
    have h1 := (hΦ.right_inv _ hr).2
    exact ⟨h1, hT _ hr' (h1.symm ▸ hγT r)⟩
  have hreal : deriv w 0 ∈ realVectors d := fun k =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.1 hw k)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun r hr => hr.2 k))
  have hcomp : fibreDeriv Φ (q, v₀) (deriv w 0) = L 1 := by
    have h1 := ((hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds hV)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rw [← hw0] at h1 ⊢
    have h2 := HasMFDerivAt.comp (0 : ℝ) h1
      ((hasFDerivAt_const q (0 : ℝ)).prodMk hw.hasFDerivAt).hasMFDerivAt
    have h3 : flatDeriv Φ (q, w 0) (0, (1 : ℝ) • deriv w 0) = L 1 :=
      DFunLike.congr_fun (hasMFDerivAt_unique h2
        (hγ.congr_of_eventuallyEq (hev.mono fun r hr => hr.1))) (1 : ℝ)
    rwa [one_smul] at h3
  rwa [(hΦ.isInvertible _ hV).injective (hv.trans hcomp.symm)]

/-- A point of a tuple of a torus of disjoint circles can be moved along its circle. -/
theorem appendPoint_mem_torus_of_mem {S : Type*} [TopologicalSpace S] {d : ℕ}
    {γ : Fin (d + 1) → Set S} (hγ : Pairwise fun i j => Disjoint (γ i) (γ j)) {i : Fin (d + 1)}
    {x : SymmetricProductSpace S d} {e e' : S} (he : e ∈ γ i) (he' : e' ∈ γ i)
    (h : appendPoint (x, e) ∈ torus γ) : appendPoint (x, e') ∈ torus γ := by
  obtain ⟨z, -, t, ht, htz⟩ := BP.exists_mem_torus_appendPoint h i
  have hp := congrArg points htz
  rw [points_appendPoint, points_appendPoint] at hp
  obtain rfl : e = z := (Multiset.mem_cons.1 (hp ▸ Multiset.mem_cons_self e _)).resolve_right
    fun h' => by
      obtain ⟨l, hl⟩ := BP.mem_iUnion_of_mem_points ht h'
      exact disjoint_left.1 (hγ (Fin.succAbove_ne i l).symm) he hl
  obtain rfl : t = x := SymmetricProductSpace.ext ((Multiset.cons_inj_right e).1 hp)
  exact BP.appendPoint_mem_torus he' ht

/-- The curve of tuples one of whose points runs along a circle has the velocity of this circle. -/
theorem hasMFDerivAt_appendPoint_circle {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (x : SymmetricProductSpace S d) {γ : Circle → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ)) :
    ∃ L : ℝ →L[ℝ] (Fin (d + 1) → ℂ), L 1 = appendDeriv (x, γ 1) (0, velocity γ 1) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (fun θ : ℝ => appendPoint (x, γ (Circle.exp θ))) 0 L := by
  have h1 := CurveFamily.hasDerivAt_velocity hγ 0
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => γ (Circle.exp θ)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (velocity γ (Circle.exp 0))) :=
    ⟨hγ.continuous.continuousAt, h1.hasFDerivAt.hasFDerivWithinAt⟩
  rw [← Circle.exp_zero]
  refine ⟨_, ?_, HasMFDerivAt.comp (0 : ℝ) (g := appendPoint) ((contMDiffAt_appendPoint_real
    (S := S) (x, γ (Circle.exp 0))).mdifferentiableAt (by simp)).hasMFDerivAt
      ((hasMFDerivAt_const x (0 : ℝ)).prodMk h2)⟩
  exact congrArg (fun τ : ℂ => appendDeriv (x, γ (Circle.exp 0)) (0, τ)) (one_smul ℝ _)

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {x y : (modelDiagram D c hc hdis).Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin (D.d + 1) → ℂ) → SymmetricProductSpace (ModelSurface c) (D.d + 1)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1) → Fin (D.d + 1) → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin (D.d + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {ρ R : ℝ} {ξ : StripSections (D.d + 1) p}

/-- **The edges of a constant sheet.**  A tangent vector along a disc of the model that moves the
crossing of the two coordinate circles of the torus along the second circle is real at the edge
`s = 0`, and one that moves it along the first circle is real at the edge `s = 1`. -/
theorem realVectors_of_constantLine
    (hΦ : IsDiscChart (X := SymmetricProductSpace (ModelSurface c) (D.d + 1))
      (lowerTorus (modelDiagram D c hc hdis)) (upperTorus (modelDiagram D c hc hdis))
      x.1 y.1 Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u)
    (hu : IsWhitneyDisk (lowerTorus (modelDiagram D c hc hdis))
      (upperTorus (modelDiagram D c hc hdis)) x.1 y.1 u) (t : ℝ) (v : Fin (D.d + 1) → ℂ)
    (x' : SymmetricProductSpace (ModelSurface c) D.d) :
    (appendPoint (x', newMap c (AngleTorus.mk 1 1)) = stripForm u (0, t) →
      fibreDeriv Φ ((0, t), CR.rep ξ (0, t)) v =
        appendDeriv (x', newMap c (AngleTorus.mk 1 1)) (0, Complex.I) → v ∈ realVectors (D.d + 1)) ∧
    (appendPoint (x', newMap c (AngleTorus.mk 1 1)) = stripForm u (1, t) →
      fibreDeriv Φ ((1, t), CR.rep ξ (1, t)) v =
        appendDeriv (x', newMap c (AngleTorus.mk 1 1)) (0, 1) → v ∈ realVectors (D.d + 1)) := by
  have hball : ∀ q, CR.rep ξ q ∈ ball (0 : Fin (D.d + 1) → ℂ) ρ := fun q =>
    let ⟨_, hr, h⟩ := hsec.1
    mem_ball_zero_iff.2 ((h q).trans_lt hr)
  -- one point of a tuple in a torus of the model runs along the last circle
  have key : ∀ {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus} {s : ℝ} {τ : ℂ},
      (Pairwise fun i j => Disjoint (range (modelCircles D c γ δ i))
        (range (modelCircles D c γ δ j))) →
      (∀ t, δ t ∉ (torusCoordinates.coord 0).source) →
      (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => δ (Circle.exp θ)) → δ 1 = AngleTorus.mk 1 1 →
      velocity δ 1 = τ → (s, t) ∈ strip →
      (∀ v ∈ ball (0 : Fin (D.d + 1) → ℂ) ρ, Φ ((s, t), v) ∈ torus (range ∘ modelCircles D c γ δ) →
        v ∈ realVectors (D.d + 1)) →
      stripForm u (s, t) ∈ torus (range ∘ modelCircles D c γ δ) →
      appendPoint (x', newMap c (AngleTorus.mk 1 1)) = stripForm u (s, t) →
      fibreDeriv Φ ((s, t), CR.rep ξ (s, t)) v =
        appendDeriv (x', newMap c (AngleTorus.mk 1 1)) (0, τ) → v ∈ realVectors (D.d + 1) := by
    intro γ δ s τ hd hδ hδs hδ1 hτ hs hreal hmem hx hv
    have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => (newMap c ∘ δ) (Circle.exp θ) :=
      (contMDiffOn_real (contMDiffOn_newMap c).1).comp_contMDiff hδs fun θ => by
        rw [newMap_source c hc]
        exact notMem_small_disc torusCoordinates (hδ _)
    obtain ⟨L, hL, hLd⟩ := hasMFDerivAt_appendPoint_circle x' (hsm.of_le (by simp))
    rw [velocity_newMap_comp c hc hδ, hτ, Function.comp_apply, hδ1] at hL
    refine mem_realVectors_of_hasMFDerivAt hΦ hs hreal (hball _) hLd ?_ (fun r => ?_)
      (hv.trans hL.symm)
    · rw [← hsec.2 _ hs, ← hx, Circle.exp_zero, Function.comp_apply, hδ1]
    · have hlast : ∀ t, (newMap c ∘ δ) t ∈ (range ∘ modelCircles D c γ δ) (Fin.last D.d) :=
        fun t => ⟨t, by rw [modelCircles, Fin.snoc_last]⟩
      refine appendPoint_mem_torus_of_mem hd (hlast 1) (hlast _) ?_
      rwa [Function.comp_apply, hδ1, hx]
  exact ⟨key (modelDiagram D c hc hdis).upper_disjoint (fun t => (mk_notMem_torusCoord_source t).2)
      (AngleTorus.contMDiff_snd 1) rfl (AngleTorus.deriv_chartAt_snd 1 1) (by simp [strip])
      (fun v hv => (hΦ.edge_zero t v hv).1) (StripDisc.stripForm_mem_of_zero hu t),
    key (modelDiagram D c hc hdis).lower_disjoint (fun t => (mk_notMem_torusCoord_source t).1)
      (AngleTorus.contMDiff_fst 1) rfl (AngleTorus.deriv_chartAt_fst 1 1) (by simp [strip])
      (fun v hv => (hΦ.edge_one t v hv).1) (StripDisc.stripForm_mem_of_one hu t)⟩

end FurtherProofs.FloerNaturality

end
