/-
The maps of selected triangles at the basepoints of a pushed frame.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.SecondBasepoint
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple

/-!
# All basepoints of one pushed frame

In a thin quadruple of a pushed frame the pairs of the lower circles are diagrams of the
surgeries, so for rational homology spheres they have no periodic domain but zero.  Hence a chain
map of selected triangles that is onto on `HF^∞` at one basepoint of the annulus is one at every
other (Ozsváth and Szabó, Lemma 2.19).

## Main results

* `FloerTheory.NegativeDefinite.quadruple_periodicDomain_eq_zero`: no periodic domains.
* `FloerTheory.NegativeDefinite.onto_comm_at_pushPoint`: the maps at every basepoint.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.FlavourLevels FloerAnalysis.Surgery FloerAnalysis.Winding
  FloerAnalysis.Degeneration FloerAnalysis.MinusTriangle FloerAnalysis.BasepointChange

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {Q K' : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **A pair that is a diagram of a rational homology sphere has no periodic domain but zero.** -/
theorem quadruple_periodicDomain_eq_zero {F : TriangleFrame S t}
    (hs : F.IsSmall Q K' circ lo up ch q hε hε') (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) {i j : Fin 4}
    (hij : i ≠ j) (hD : ((F.quadruple hs hS hc).pair i j hij).IsDiagramOf o)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet (F.families hε hε' i))
      (circleSet (F.families hε hε' j)) {F.base} P) :
    ∀ x ∉ circleSet (F.families hε hε' i) ∪ circleSet (F.families hε hε' j), P x = 0 := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  refine hD.eq_zero_of_forall_isNull rfl (Diag.isNull_of_isRationalHomologySphere hY) ?_
  rw [show range ((F.quadruple hs hS hc).pair i j hij).w = {F.base} from
    range_const (ι := Fin 1)]
  exact hP

variable [CompactSpace S] {F : TriangleFrame S t} {a : ℕ} {w : ℝ}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}

/-- **A chain map of selected triangles onto on `HF^∞` at one basepoint of a pushed frame is one
at every other**, the manifold of the lower circles with the middle family being a rational
homology sphere. -/
theorem onto_comm_at_pushPoint (h : IsPush F a w) (ha : 0 < a) {m i : ℕ} (hm : m ≤ a) (hi : i ≤ a)
    (hεw : 4 * ε ≤ w) (hs : (h.frame ha hm).IsSmall Q K' circ lo up ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ)
    (hD : (((h.frame ha hm).quadruple hs hS hc).pair 0 2 (by decide)).IsDiagramOf o)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hm' : LevelEnds (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) Jab Jbc Jac K)
    (hi'' : LevelEnds (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) Jab Jbc Jac K)
    {θ : SymmetricProductSpace S (t + 1)}
    {Sel : ∀ x v, TriangleClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x θ v → Prop}
    {G G' : Type*} [Finite G] [Finite G']
    (e : G → Gen (h.frame ha hm).lower (h.frame ha hm).meridianSystem)
    (e' : G' → Gen (h.frame ha hm).lower ((h.frame ha hm).middleSystem hε hε'))
    (hjoin : ∀ y y' : G', Nonempty (WhitneyClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) (e' y).1 (e' y').1))
    (hrel : ∀ x₀ y₀ x y ψ₀ ψ, Sel (e x₀).1 (e' y₀).1 ψ₀ → Sel (e x).1 (e' y).1 ψ →
      DifferByDiscs (range ∘ (h.frame ha hm).lower) (range ∘ (h.frame ha hm).meridianSystem)
        (range ∘ (h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) (pushPoint F w a i)
        ψ₀ ψ)
    (fc : ∀ x y, {n | DiscLevels.count (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      (pushPoint F w a m) Jab (e x) (e y) n ≠ 0}.Finite)
    (fc' : ∀ x y, {n | DiscLevels.count (h.frame ha hm).lower
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) Jac (e' x) (e' y) n ≠ 0}.Finite)
    (ff : ∀ x y, {n | selectedLevelCount (range ∘ (h.frame ha hm).lower)
      (range ∘ (h.frame ha hm).meridianSystem) (range ∘ (h.frame ha hm).middleSystem hε hε')
      (pushPoint F w a m) Sel K (e x).1 (e' y).1 n ≠ 0}.Finite)
    (hcomm : ∀ v, levelDifferential (fun x y => DiscLevels.count (h.frame ha hm).lower
        ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) Jac (e' x) (e' y))
        Flavour.infinity.levels (levelMap (fun x y => selectedLevelCount
          (range ∘ (h.frame ha hm).lower) (range ∘ (h.frame ha hm).meridianSystem)
          (range ∘ (h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) Sel K
          (e x).1 (e' y).1) Flavour.infinity.levels v) =
      levelMap (fun x y => selectedLevelCount (range ∘ (h.frame ha hm).lower)
          (range ∘ (h.frame ha hm).meridianSystem) (range ∘ (h.frame ha hm).middleSystem hε hε')
          (pushPoint F w a m) Sel K (e x).1 (e' y).1) Flavour.infinity.levels
        (levelDifferential (fun x y => DiscLevels.count (h.frame ha hm).lower
          (h.frame ha hm).meridianSystem (pushPoint F w a m) Jab (e x) (e y))
          Flavour.infinity.levels v))
    (honto : ∀ v', levelDifferential (fun x y => DiscLevels.count (h.frame ha hm).lower
        ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) Jac (e' x) (e' y))
        Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential (fun x y => DiscLevels.count (h.frame ha hm).lower
          (h.frame ha hm).meridianSystem (pushPoint F w a m) Jab (e x) (e y))
          Flavour.infinity.levels v = 0 ∧
        levelMap (fun x y => selectedLevelCount (range ∘ (h.frame ha hm).lower)
            (range ∘ (h.frame ha hm).meridianSystem) (range ∘ (h.frame ha hm).middleSystem hε hε')
            (pushPoint F w a m) Sel K (e x).1 (e' y).1) Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential (fun x y => DiscLevels.count (h.frame ha hm).lower
            ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) Jac (e' x) (e' y))
            Flavour.infinity.levels))
    {G₁ G₁' : Type*} (σ : G₁ ≃ G) (σ' : G₁' ≃ G') {c₁ : G₁ → G₁ → ℤ → ZMod 2}
    {c₁' : G₁' → G₁' → ℤ → ZMod 2} {f₁ : G₁ → G₁' → ℤ → ZMod 2}
    (ec : ∀ x y n, c₁ x y n = DiscLevels.count (h.frame ha hm).lower
      (h.frame ha hm).meridianSystem (pushPoint F w a i) Jab (e (σ x)) (e (σ y)) n)
    (ec' : ∀ x y n, c₁' x y n = DiscLevels.count (h.frame ha hm).lower
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a i) Jac (e' (σ' x)) (e' (σ' y)) n)
    (ef : ∀ x y n, f₁ x y n = selectedLevelCount (range ∘ (h.frame ha hm).lower)
      (range ∘ (h.frame ha hm).meridianSystem) (range ∘ (h.frame ha hm).middleSystem hε hε')
      (pushPoint F w a i) Sel K (e (σ x)).1 (e' (σ' y)).1 n) :
    (∀ v, levelDifferential c₁' Flavour.infinity.levels (levelMap f₁ Flavour.infinity.levels v) =
      levelMap f₁ Flavour.infinity.levels (levelDifferential c₁ Flavour.infinity.levels v)) ∧
    ∀ v', levelDifferential c₁' Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential c₁ Flavour.infinity.levels v = 0 ∧
        levelMap f₁ Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential c₁' Flavour.infinity.levels) := by
  set M := (h.frame ha hm).quadruple hs hS hc
  refine onto_comm_at_second_basepoint
    (Diag.isCurveFamily_of_isSmoothEmbedding (M.curve_isSmoothEmbedding 0) (M.curve_disjoint 0))
    (Diag.isCurveFamily_of_isSmoothEmbedding (M.curve_isSmoothEmbedding 1) (M.curve_disjoint 1))
    (Diag.isCurveFamily_of_isSmoothEmbedding (M.curve_isSmoothEmbedding 2) (M.curve_disjoint 2))
    (hs.crosses 0 1 (by decide)) (hs.crosses 0 2 (by decide)) hm' hi''
    (pushPoint_mem_meridian_region h ha hm hm hi)
    (pushPoint_mem_middle_region h ha hm hε hε' hεw hm hi) (fun P hP => ?_) e e' hjoin hrel
    fc fc' ff hcomm honto σ σ' ec ec' ef
  refine quadruple_periodicDomain_eq_zero (P := P) hs hS hc (i := 0) (j := 2) (by decide) hD hY
    hP _ ?_
  rintro (hx | hx)
  · exact (mem_iUnion.1 hx).elim fun k hk => (hi''.off k).1 hk
  · exact (mem_iUnion.1 hx).elim fun k hk => (hi''.off k).2.2 hk

end FloerTheory.NegativeDefinite

end
