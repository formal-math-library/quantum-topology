/-
Integrals over the solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ExistsSheets
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.QuietPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SigmaMeasure

/-!
# Integrals over the solutions on long necks

On longer and longer necks the integrals over the solutions tend to a sum over the limits on the
neck.  The terms are integrals over the pairs of solutions on the halves with these limits.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.Orbits`: the classes of solutions with given
  limits.
* `FurtherProofs.InstantonKnot.LongNeck.PairOrbits`: pairs of classes of solutions on the halves.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_integral`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)
open Finset.HasAntidiagonal (antidiagonal)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

section Orbits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The solutions of dimension `k` with the limits `x`, up to gauge equivalence. -/
abbrev QuaternionBundle.Ends.Orbits (W : F.Ends N ε) (P : Perturbation F)
    (x : ∀ e, (N e).CriticalClass) (k : ℕ) : Type _ :=
  OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace (W.ofDimension P.problem x k))

/-- The volume on the classes of solutions of dimension `k` with the limits `x`. -/
abbrev QuaternionBundle.Ends.orbitVolume [SigmaCompactSpace M] (W : F.Ends N ε)
    (P : Perturbation F) (x : ∀ e, (N e).CriticalClass) (k : ℕ) : Measure (W.Orbits P x k) :=
  P.problem.volume (W.ofDimension P.problem x k) k

/-- Gauge equivalent solutions have the same limits and the same dimension. -/
theorem QuaternionBundle.Ends.eq_of_isGaugeEquivalent [J.Boundaryless] {W : F.Ends N ε}
    {P : Perturbation F} {x y : ∀ e, (N e).CriticalClass} {k j : ℕ}
    {a : P.problem.SolutionSpace (W.ofDimension P.problem x k)}
    {b : P.problem.SolutionSpace (W.ofDimension P.problem y j)}
    (h : F.IsGaugeEquivalent a.field b.field) : x = y ∧ k = j := by
  have h1 := (Problem.IsInvariant.mem_solutions a.2 b.isSolution.isField h).2
  exact ⟨Ends.eq_of_mem_withLimits h1.1 b.mem.1,
    by exact_mod_cast Ends.hasDimension_eq h1.2 b.mem.2⟩

end Orbits

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [I.Boundaryless]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ]
  [Finite κ'] {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass} {n : ℕ}

/-- The limits `u` on the necks and `x` at the other ends. -/
abbrev allLimits (u : ∀ k, (K k).CriticalClass) (x : ∀ k, (N k).CriticalClass) :
    ∀ k, (Sum.elim K N k).CriticalClass := Sum.rec u x

/-- The pairs of classes of solutions on the halves which have the same limits on the necks, and
dimensions with the sum `n`. -/
abbrev PairOrbits (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) (P' : Perturbation F')
    (P'' : Perturbation F'') (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass)
    (p : (∀ k, (K k).CriticalClass) × antidiagonal n) : Type _ :=
  W'.Orbits P' (allLimits p.1 x) p.2.1.1 × W''.Orbits P'' (allLimits p.1 y) p.2.1.2

/-- Different pairs of classes of solutions have no common near solutions. -/
theorem disjoint_nearOrbits_of_ne (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    {Q : ∀ i, Set (Unit × (M i → FormSpace))} [∀ i, (P i).problem.IsInvariant (Q i)]
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hP' : W'.IsRegularUpTo P' n) (hP'' : W''.IsRegularUpTo P'' n)
    (hj : ∀ (u : ∀ k, (K k).CriticalClass), ∀ p ∈ antidiagonal n,
      ∀ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
        (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)),
          W'.CanBeJoined W'' a.field b.field)
    (c c' : Σ p, PairOrbits (n := n) W' W'' P' P'' x y p) (hc : c ≠ c') :
    Disjoint (nearOrbits l P Q X W' W'' c.2) (nearOrbits l P Q X W' W'' c'.2) := by
  obtain ⟨⟨u, ⟨⟨k₁, k₂⟩, hk⟩⟩, q, q'⟩ := c
  obtain ⟨⟨v, ⟨⟨j₁, j₂⟩, hj'⟩⟩, t, t'⟩ := c'
  obtain ⟨a, rfl⟩ := q.exists_mk_eq
  obtain ⟨a', rfl⟩ := q'.exists_mk_eq
  obtain ⟨b, rfl⟩ := t.exists_mk_eq
  obtain ⟨b', rfl⟩ := t'.exists_mk_eq
  refine disjoint_nearOrbits hr hX (fun k => hP'.isMorse (.inl k)) (fun k => hP'.isMorse (.inr k))
    (fun k => hP''.isMorse (.inr k)) hL hR hP'.isCylindrical hP''.isCylindrical (hj u _ hk a a')
      (hj v _ hj' b b') fun h => hc ?_
  obtain ⟨h1, h2⟩ := Ends.eq_of_isGaugeEquivalent h.1
  obtain ⟨-, h3⟩ := Ends.eq_of_isGaugeEquivalent h.2
  obtain rfl : u = v := funext fun k => congrFun h1 (.inl k)
  dsimp only at h2 h3
  subst h2 h3
  have h4 : (OrbitSpace.mk a : OrbitSpace F'.boundedGaugeGroup _) = OrbitSpace.mk b :=
    OrbitSpace.mk_eq_iff.2 (Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, h.1⟩)
  have h5 : (OrbitSpace.mk a' : OrbitSpace F''.boundedGaugeGroup _) = OrbitSpace.mk b' :=
    OrbitSpace.mk_eq_iff.2 (Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, h.2⟩)
  dsimp only
  rw [h4, h5]

/-- Parametrisations near matched pairs. -/
private theorem exists_isGluedChart_of_nonempty
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hP' : W'.IsRegularUpTo P' n) (hP'' : W''.IsRegularUpTo P'' n)
    (hP : ∀ᶠ i in l, (W i).IsRegularUpTo (P i) n)
    (hne : ∀ (u : ∀ k, (K k).CriticalClass), ∀ p ∈ antidiagonal n,
      ∀ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
        (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)),
          W'.AreMatched W'' a.field b.field → ∀ i, Nonempty ((P i).problem.SolutionSpace
            ((W i).ofDimension (P i).problem (allLimits x y) n)))
    (u : ∀ k, (K k).CriticalClass) (p : ℕ × ℕ) (hp : p ∈ antidiagonal n) (r₀ : ℝ)
    (j' : EuclideanSpace ℝ (Fin p.1) → F'.imaginaryForms.jets)
    (j'' : EuclideanSpace ℝ (Fin p.2) → F''.imaginaryForms.jets)
    (γ' : EuclideanSpace ℝ (Fin p.1) →
      P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
    (γ'' : EuclideanSpace ℝ (Fin p.2) →
      P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)) (hr₀ : 0 < r₀)
    (hγ' : IsSliceChart r₀ j' γ') (hγ'' : IsSliceChart r₀ j'' γ'')
    (hab : W'.AreMatched W'' (γ' 0).field (γ'' 0).field) : ∃ ρ > 0, ρ < r₀ ∧
      ∃ (γ : ∀ i, EuclideanSpace ℝ (Fin p.1) × EuclideanSpace ℝ (Fin p.2) →
        (P i).problem.SolutionSpace ((W i).ofDimension (P i).problem (allLimits x y) n)) (g : _),
          IsGluedChart l X γ' γ'' ρ γ g := by
  have := hne u p hp _ _ hab
  obtain ⟨k, j⟩ := p
  obtain rfl : k + j = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  obtain ⟨ρ, hρ, hρr, h1⟩ := h.exists_isGluedChart (hP'.mono (by norm_cast; omega))
    (hP''.mono (by norm_cast; omega)) (half_pos hr₀) (hγ'.mono (half_le_self hr₀.le))
      (hγ''.mono (half_le_self hr₀.le)) hab hP hL hR
  exact ⟨ρ, hρ, hρr.trans_lt (half_lt_self hr₀), h1⟩

/-- The limit of the integrals if there are solutions on all necks. -/
private theorem tendsto_integral_of_nonempty [l.IsCountablyGenerated]
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hM : (∀ i, ∀ U : Set (M i), IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W i).time y) ∨
      IsEmpty κ ∧ IsEmpty κ' ∧ ∀ i, PreconnectedSpace (M i)) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) (hn : n ≤ 7)
    (hP' : W'.IsRegularUpTo P' n) (hP'' : W''.IsRegularUpTo P'' n)
    (hP : ∀ᶠ i in l, (W i).IsRegularUpTo (P i) n) (hs' : P'.IsSmoothTerm) (hs'' : P''.IsSmoothTerm)
    (hj : ∀ (u : ∀ k, (K k).CriticalClass), ∀ p ∈ antidiagonal n,
      ∀ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
        (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)),
          W'.CanBeJoined W'' a.field b.field)
    (hne : ∀ (u : ∀ k, (K k).CriticalClass), ∀ p ∈ antidiagonal n,
      ∀ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
        (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)),
          W'.AreMatched W'' a.field b.field → ∀ i, Nonempty ((P i).problem.SolutionSpace
            ((W i).ofDimension (P i).problem (allLimits x y) n)))
    {f : ∀ i, (W i).Orbits (P i) (allLimits x y) n → ℝ}
    (hf : ∀ᶠ i in l, Integrable (f i) ((W i).orbitVolume (P i) (allLimits x y) n))
    {f' : ∀ (u : ∀ k, (K k).CriticalClass) (p : ℕ × ℕ),
      W'.Orbits P' (allLimits u x) p.1 × W''.Orbits P'' (allLimits u y) p.2 → ℝ}
    (hf' : ∀ u, ∀ p ∈ antidiagonal n, Integrable (f' u p)
      ((W'.orbitVolume P' (allLimits u x) p.1).prod (W''.orbitVolume P'' (allLimits u y) p.2)))
    (hv : ∀ u, ∀ p ∈ antidiagonal n,
      ∀ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
        (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)),
          W'.AreMatched W'' a.field b.field →
            Tendsto (fun q : Σ i, (W i).Orbits (P i) (allLimits x y) n => f q.1 q.2)
              (nearClasses l P (fun i => (W i).ofDimension (P i).problem (allLimits x y) n) X
                (a.field, b.field))
              (𝓝 (f' u p (OrbitSpace.mk a, OrbitSpace.mk b))))
    (tail : ∀ e δ : ℝ≥0∞, 0 < e → 0 < δ → ∃ D : ℝ, ∀ᶠ i in l,
      ∫⁻ q in {q : (W i).Orbits (P i) (allLimits x y) n | ∃ U ∈ (X i).farWindows W' W'' D, e <
        ∫⁻ x in U, (F i).endDensity (fun _ => 1) q.exists_mk_eq.choose.field x ∂(T i).volume},
          ‖f i q‖ₑ ∂(W i).orbitVolume (P i) (allLimits x y) n ≤ δ) :
    Tendsto (fun i => ∫ q, f i q ∂(W i).orbitVolume (P i) (allLimits x y) n) l
      (𝓝 (Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u, ∑ p ∈ antidiagonal n,
        ∫ q, f' u p q ∂(W'.orbitVolume P' (allLimits u x) p.1).prod
          (W''.orbitVolume P'' (allLimits u y) p.2))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hr := h.tendsto
  have hX := h.joinsEnds
  have (k : η) : Finite (K k).CriticalClass := (hP'.isMorse (.inl k)).finite
  have := Fintype.ofFinite (∀ k, (K k).CriticalClass)
  have hd (p : antidiagonal n) : p.1.1 + p.1.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 p.2
  have hreg' (p : antidiagonal n) : W'.IsRegularUpTo P' p.1.1 := hP'.mono (by have := hd p; omega)
  have hreg'' (p : antidiagonal n) : W''.IsRegularUpTo P'' p.1.2 :=
    hP''.mono (by have := hd p; omega)
  -- parametrisations
  choose ρ hρ φ' g' φ g hφ' hg' hS using fun c : Σ p, PairOrbits (n := n) W' W'' P' P'' x y p =>
    exists_hasSheets_nhds (Q := fun i => (W i).ofDimension (P i).problem (allLimits x y) n) hr hX hL
      hR hE₁ hE₂ (hreg' c.1.2) (hreg'' c.1.2) hs' hs'' (hj c.1.1 _ c.1.2.2)
      (exists_isGluedChart_of_nonempty h hL hR hP' hP'' hP hne c.1.1 _ c.1.2.2) c.2
  have hH (k j : ℕ) : (volume : Measure (EuclideanSpace ℝ (Fin k) ×
      EuclideanSpace ℝ (Fin j))).IsAddHaarMeasure :=
    inferInstanceAs (volume.prod volume).IsAddHaarMeasure
  let μ (p : (∀ k, (K k).CriticalClass) × antidiagonal n) :
      Measure (PairOrbits W' W'' P' P'' x y p) := (W'.orbitVolume P' (allLimits p.1 x) p.2.1.1).prod
    (W''.orbitVolume P'' (allLimits p.1 y) p.2.1.2)
  have hi' (p) : Integrable (f' p.1 p.2) (μ p) := hf' p.1 p.2 p.2.2
  have chart' (c) : IsDensityChart (sigmaMeasure μ) volume (closedBall 0 (ρ c))
      (fun t => ⟨c.1, φ' c t⟩) (g' c) := (hg' c).sigmaMk (μ := μ)
  have chart (c d) : ∀ᶠ i in l, IsDensityChart ((W i).orbitVolume (P i) (allLimits x y) n) volume
      (closedBall 0 (ρ c)) (φ c d i) (g c d i) := by
    have h1 := (hS c).isDensityChart d
    rwa [hd] at h1
  have val (c : Σ p, PairOrbits (n := n) W' W'' P' P'' x y p) :
      Tendsto (fun q : Σ i, (W i).Orbits (P i) (allLimits x y) n => f q.1 q.2) (nearOrbits l P
        (fun i => (W i).ofDimension (P i).problem (allLimits x y) n) X W' W'' c.2)
          (𝓝 (f' c.1.1 c.1.2 c.2)) := by
    refine tendsto_iSup.2 fun p => tendsto_iSup.2 fun ⟨h1, h2, h3⟩ => ?_
    have h4 := hv c.1.1 c.1.2 c.1.2.2 p.1 p.2 h3
    rwa [h1, h2] at h4
  have cover : ∃ C : Set (Σ p, PairOrbits (n := n) W' W'' P' P'' x y p), C.Countable ∧
      ∀ q, ∃ c ∈ C, q ∈ (fun t => (⟨c.1, φ' c t⟩ : Σ p, PairOrbits (n := n) W' W'' P' P'' x y p)) ''
        ball 0 (ρ c) := by
    have h3 (u k) : LindelofSpace (W'.Orbits P' u k) := W'.lindelofSpace_orbitSpace fun z hz => hz.1
    have h4 (u k) : LindelofSpace (W''.Orbits P'' u k) :=
      W''.lindelofSpace_orbitSpace fun z hz => hz.1
    obtain ⟨C, hC, h1⟩ := TopologicalSpace.countable_cover_nhds
      fun c : Σ p, PairOrbits (n := n) W' W'' P' P'' x y p =>
        isOpenMap_sigmaMk.image_mem_nhds (hφ' c)
    refine ⟨C, hC, fun q => ?_⟩
    obtain ⟨c, hc, _, ⟨t, ht, rfl⟩, h2⟩ := mem_iUnion₂.1 (h1.ge (mem_univ q))
    exact ⟨c, hc, t, ht, h2⟩
  have key := tendsto_integral_of_charts (disjoint_nearOrbits_of_ne hr hX hL hR hP' hP'' hj)
    (φ' := fun c t => ⟨c.1, φ' c t⟩) (fun c => (hS c).tendsto) (fun c => (hS c).eventually_mem)
    hf (integrable_sigmaMeasure.2 hi') hρ (fun c => (hS c).eventually_disjoint) chart chart'
    (fun c => (hS c).tendsto_density) val cover fun δ hδ => ?_
  · rw [integral_sigmaMeasure hi', Fintype.sum_prod_type] at key
    rw [finsum_eq_sum_of_fintype]
    convert key using 4
    exact (Finset.sum_coe_sort _ _).symm
  · have hψ : Tendsto (Sigma.fst : (Σ i, (W i).Orbits (P i) (allLimits x y) n) → ι)
        (comap Sigma.fst l) l := tendsto_comap
    obtain ⟨e, he, h1⟩ := (h.comp hψ).exists_areMatched_of_isRegularUpTo hL hR
      (hM.imp (fun h i => h i.1) fun h => ⟨h.1, h.2.1, fun i => h.2.2 i.1⟩) hE hE₁ hE₂ hE'
        (hP'.mono (by positivity)) (hP''.mono (by positivity))
    obtain ⟨D, hD⟩ := tail e (ENNReal.ofReal δ) he (ENNReal.ofReal_pos.2 hδ)
    refine ⟨_, hD, fun l' hl' hfst hQ => ?_⟩
    have hle := Ultrafilter.of_le l'
    obtain ⟨u, d', d'', a, b, hdd, ha, hb, hab, hc⟩ := h1 x y n D (Ultrafilter.of l')
      (fun q => q.2.exists_mk_eq.choose.field) hn (hle.trans (tendsto_iff_comap.1 hfst))
        ((hQ.filter_mono hle).mono fun q hq =>
          ⟨q.2.exists_mk_eq.choose.2, fun U hU => not_lt.1 fun h => hq ⟨U, hU, h⟩⟩)
    refine ⟨⟨(u, ⟨(d', d''), Finset.HasAntidiagonal.mem_antidiagonal.2 hdd⟩),
      OrbitSpace.mk ⟨((), a), ha⟩, OrbitSpace.mk ⟨((), b), hb⟩⟩,
        (Ultrafilter.of l').neBot.mono (le_inf hle (le_trans ?_ (nearClasses_le_nearOrbits hab)))⟩
    exact tendsto_iff_comap.1 (tendsto_nearPair.2 ⟨hfst.mono_left hle,
      .of_forall fun q => q.2.exists_mk_eq.choose.isSolution.isField.1, hc⟩)

/-- **Integrals over the solutions on long necks** tend to sums of integrals over pairs of solutions
on the halves. -/
theorem IsStretching.tendsto_integral [l.IsCountablyGenerated]
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hM : (∀ i, ∀ U : Set (M i), IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W i).time y) ∨
      IsEmpty κ ∧ IsEmpty κ' ∧ ∀ i, PreconnectedSpace (M i)) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) (hn : n ≤ 7)
    (hP' : W'.IsRegularUpTo P' n) (hP'' : W''.IsRegularUpTo P'' n)
    (hP : ∀ᶠ i in l, (W i).IsRegularUpTo (P i) n) (hs' : P'.IsSmoothTerm) (hs'' : P''.IsSmoothTerm)
    (hj : ∀ (u : ∀ k, (K k).CriticalClass), ∀ p ∈ antidiagonal n,
      ∀ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
        (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)),
          W'.CanBeJoined W'' a.field b.field)
    {f : ∀ i, (W i).Orbits (P i) (allLimits x y) n → ℝ}
    (hf : ∀ᶠ i in l, Integrable (f i) ((W i).orbitVolume (P i) (allLimits x y) n))
    {f' : ∀ (u : ∀ k, (K k).CriticalClass) (p : ℕ × ℕ),
      W'.Orbits P' (allLimits u x) p.1 × W''.Orbits P'' (allLimits u y) p.2 → ℝ}
    (hf' : ∀ u, ∀ p ∈ antidiagonal n, Integrable (f' u p)
      ((W'.orbitVolume P' (allLimits u x) p.1).prod (W''.orbitVolume P'' (allLimits u y) p.2)))
    (hv : ∀ u, ∀ p ∈ antidiagonal n,
      ∀ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
        (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)),
          W'.AreMatched W'' a.field b.field →
            Tendsto (fun q : Σ i, (W i).Orbits (P i) (allLimits x y) n => f q.1 q.2)
              (nearClasses l P (fun i => (W i).ofDimension (P i).problem (allLimits x y) n) X
                (a.field, b.field))
              (𝓝 (f' u p (OrbitSpace.mk a, OrbitSpace.mk b))))
    (tail : ∀ e δ : ℝ≥0∞, 0 < e → 0 < δ → ∃ D : ℝ, ∀ᶠ i in l,
      ∫⁻ q in {q : (W i).Orbits (P i) (allLimits x y) n | ∃ U ∈ (X i).farWindows W' W'' D, e <
        ∫⁻ x in U, (F i).endDensity (fun _ => 1) q.exists_mk_eq.choose.field x ∂(T i).volume},
          ‖f i q‖ₑ ∂(W i).orbitVolume (P i) (allLimits x y) n ≤ δ) :
    Tendsto (fun i => ∫ q, f i q ∂(W i).orbitVolume (P i) (allLimits x y) n) l
      (𝓝 (Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') * ∑ᶠ u, ∑ p ∈ antidiagonal n,
        ∫ q, f' u p q ∂(W'.orbitVolume P' (allLimits u x) p.1).prod
          (W''.orbitVolume P'' (allLimits u y) p.2))) := by
  by_cases hm : ∃ (u : ∀ k, (K k).CriticalClass), ∃ p ∈ antidiagonal n,
      ∃ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (allLimits u x) p.1))
        (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (allLimits u y) p.2)),
          W'.AreMatched W'' a.field b.field
  · obtain ⟨u, ⟨k, j⟩, hkj, a, b, hab⟩ := hm
    let S : Set ι := {i | Nonempty ((P i).problem.SolutionSpace
      ((W i).ofDimension (P i).problem (allLimits x y) n))}
    have hS : S ∈ l := by
      obtain rfl : k + j = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hkj
      exact h.eventually_nonempty_of_areMatched hL hR hE₁ hE₂ (hP'.mono (by norm_cast; omega))
        (hP''.mono (by norm_cast; omega)) hs' hs'' hab
    have hψ : Tendsto ((↑) : S → ι) (comap (↑) l) l := tendsto_comap
    have h0 : IsStretching (comap (↑) l) (fun i : S => X i) W' W'' (fun i : S => W i)
      (P'.family Unit) (P''.family Unit) (fun i : S => (P i).family (Unit × Unit)) (fun _ _ => ())
        (fun _ _ => ()) fun _ _ _ => ((), ()) := h.comp hψ
    refine (tendsto_comap'_iff (i := ((↑) : S → ι)) (by rwa [Subtype.range_coe])).1 ?_
    exact tendsto_integral_of_nonempty h0 hL hR
      (hM.imp (fun h i => h i) fun h => ⟨h.1, h.2.1, fun i => h.2.2 i⟩) hE hE₁ hE₂ hE' hn hP' hP''
        (hψ.eventually hP) hs' hs'' hj (fun _ _ _ _ _ _ i => i.2) (hψ.eventually hf) hf'
          (fun u p hp a b hab => (hv u p hp a b hab).comp (tendsto_nearClasses_comp hψ))
            fun e δ he hδ => (tail e δ he hδ).imp fun D hD => hψ.eventually hD
  · exact tendsto_integral_of_nonempty h hL hR hM hE hE₁ hE₂ hE' hn hP' hP'' hP hs' hs'' hj
      (fun u p hp a b hab => (hm ⟨u, p, hp, a, b, hab⟩).elim) hf hf' hv tail

end LongNeck

end FurtherProofs.InstantonKnot
