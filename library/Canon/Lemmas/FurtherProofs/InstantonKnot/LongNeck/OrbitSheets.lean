/-
Sheets of solutions on long necks near pairs of classes.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearOrbits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Convergence

/-!
# Sheets of solutions on long necks

The solutions on long necks near a pair of parametrised classes of solutions on the halves lie in
finitely many sheets.  Each sheet has the parameters of the pair, and its volume tends to the
product of the volumes.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.HasSheets`: the sheets.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_hasSheets`: sheets from parametrisations near
  matched pairs.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {K' : Set (Unit × (L → FormSpace))} {K'' : Set (Unit × (R → FormSpace))}
  {Q : ∀ i, Set (Unit × (M i → FormSpace))} [P'.problem.IsInvariant K']
  [P''.problem.IsInvariant K'']
  [∀ i, (P i).problem.IsInvariant (Q i)] {k' k'' : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {D : Type*}

/-- The classes of solutions `φ' p` on the halves of a long neck have parameters `p` in a ball of
radius `ρ`.  On longer and longer necks the solutions near them lie in the sheets `φ d`, which have
the same parameters, and the densities `g d` of the volume tend to `g'`. -/
structure HasSheets (l : Filter ι) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) (ρ : ℝ)
    (φ' : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') →
      OrbitSpace F'.boundedGaugeGroup (P'.problem.SolutionSpace K') ×
        OrbitSpace F''.boundedGaugeGroup (P''.problem.SolutionSpace K''))
    (g' : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') → ℝ)
    (φ : D → ∀ i, EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') →
      OrbitSpace (F i).boundedGaugeGroup ((P i).problem.SolutionSpace (Q i)))
    (g : D → ι → EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') → ℝ) : Prop where
  tendsto (d : D) : ∀ p ∈ closedBall 0 ρ, Tendsto (fun q => (⟨q.1, φ d q.1 q.2⟩ :
    Σ i, OrbitSpace (F i).boundedGaugeGroup ((P i).problem.SolutionSpace (Q i)))) (l ×ˢ 𝓝 p)
      (nearOrbits l P Q X W' W'' (φ' p))
  eventually_mem : ∀ p ∈ ball 0 ρ, ∀ᶠ q in nearOrbits l P Q X W' W'' (φ' p),
    q.2 ∈ ⋃ d, φ d q.1 '' closedBall 0 ρ
  eventually_disjoint (d d' : D) : d ≠ d' → ∀ᶠ i in l,
    Disjoint (φ d i '' closedBall 0 ρ) (φ d' i '' closedBall 0 ρ)
  isDensityChart (d : D) : ∀ᶠ i in l, IsDensityChart ((P i).problem.volume (Q i) (k' + k'')) volume
    (closedBall 0 ρ) (φ d i) (g d i)
  tendsto_density (d : D) : ∀ p ∈ closedBall 0 ρ,
    Tendsto (fun q => g d q.1 q.2) (l ×ˢ 𝓝 p) (𝓝 (g' p))

variable [∀ i, SigmaCompactSpace (M i)] [Finite D] [Nonempty D]
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {γ' : EuclideanSpace ℝ (Fin k') → P'.problem.SolutionSpace K'}
  {γ'' : EuclideanSpace ℝ (Fin k'') → P''.problem.SolutionSpace K''}
  {g : D → F'.boundedGaugeGroup} {h : D → F''.boundedGaugeGroup} {r₀ : ℝ} {ρ : D → ℝ}
  {γ : D → ∀ i, EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') →
    (P i).problem.SolutionSpace (Q i)}
  {G : D → ι → EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') → ℝ}

/-- **Sheets** from parametrisations near matched pairs of transforms. -/
theorem exists_hasSheets (hF' : ∀ i, F'.IsIdentification (F i).toMetricBundle (X i).left)
    (hF'' : ∀ i, F''.IsIdentification (F i).toMetricBundle (X i).right)
    (hm : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'')) r₀, ∀ d,
      W'.AreMatched W'' (g d • γ' p.1).field (h d • γ'' p.2).field)
    (hd : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'')) r₀,
      ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'')) r₀, ∀ d d',
        (p = q → d ≠ d') → Disjoint (nearPair l F X ((g d • γ' p.1).field, (h d • γ'' p.2).field))
          (nearPair l F X ((g d' • γ' q.1).field, (h d' • γ'' q.2).field)))
    (hall : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'')) r₀, ∀ a b,
      (OrbitSpace.mk a : OrbitSpace F'.boundedGaugeGroup _) = OrbitSpace.mk (γ' p.1) →
      (OrbitSpace.mk b : OrbitSpace F''.boundedGaugeGroup _) = OrbitSpace.mk (γ'' p.2) →
      W'.AreMatched W'' a.field b.field → ∃ d, nearPair l F X (a.field, b.field) =
        nearPair l F X ((g d • γ' p.1).field, (h d • γ'' p.2).field))
    (hρ : ∀ d, 0 < ρ d ∧ ρ d < r₀)
    (hG : ∀ d, IsGluedChart l X (fun s => g d • γ' s) (fun s => h d • γ'' s) (ρ d) (γ d) (G d))
    (hω' : ∀ d, ∀ s ∈ ball 0 r₀, orbitDensity (Problem.coordinates k') (fun u => g d • γ' u) s =
      orbitDensity (Problem.coordinates k') γ' s)
    (hω'' : ∀ d, ∀ s ∈ ball 0 r₀, orbitDensity (Problem.coordinates k'') (fun u => h d • γ'' u) s =
      orbitDensity (Problem.coordinates k'') γ'' s) :
    ∃ ρ₀ > 0, ρ₀ < r₀ ∧ HasSheets l X W' W'' ρ₀
      (fun p => (OrbitSpace.mk (γ' p.1), OrbitSpace.mk (γ'' p.2)))
      (fun p => orbitDensity (Problem.coordinates k') γ' p.1 *
        orbitDensity (Problem.coordinates k'') γ'' p.2)
      (fun d i p => OrbitSpace.mk (γ d i p)) G := by
  -- the radius
  obtain ⟨e, he, h1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun d =>
    (hG d).eventually_mem_nearPair (hρ d).1 hF' hF'')
  obtain ⟨ρ₀, h2, h3⟩ := ((eventually_all.2 fun d => Ioc_mem_nhdsGT (hρ d).1).and
    (Ioc_mem_nhdsGT he)).exists
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have h4 (d : D) : closedBall (0 : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'')) ρ₀ ⊆
      closedBall 0 (ρ d) := closedBall_subset_closedBall (h2 d).2
  have h5 (d : D) : closedBall (0 : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'')) (ρ d) ⊆
      ball 0 r₀ := closedBall_subset_ball (hρ d).2
  have hmk (d : D) (p : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'')) :
      ((OrbitSpace.mk (g d • γ' p.1), OrbitSpace.mk (h d • γ'' p.2)) :
        OrbitSpace F'.boundedGaugeGroup (P'.problem.SolutionSpace K') ×
          OrbitSpace F''.boundedGaugeGroup (P''.problem.SolutionSpace K'')) =
        (OrbitSpace.mk (γ' p.1), OrbitSpace.mk (γ'' p.2)) :=
    Prod.ext (OrbitSpace.mk_eq_iff.2 ⟨(g d)⁻¹, inv_smul_smul _ _⟩)
      (OrbitSpace.mk_eq_iff.2 ⟨(h d)⁻¹, inv_smul_smul _ _⟩)
  have hlim (d : D) : ∀ p ∈ closedBall 0 (ρ d),
      Tendsto (fun q => (⟨q.1, OrbitSpace.mk (γ d q.1 q.2)⟩ :
        Σ i, OrbitSpace (F i).boundedGaugeGroup ((P i).problem.SolutionSpace (Q i)))) (l ×ˢ 𝓝 p)
          (nearClasses l P Q X ((g d • γ' p.1).field, (h d • γ'' p.2).field)) := fun p hp =>
    tendsto_nearClasses ((hG d).tendsto p hp)
  refine ⟨ρ₀, h3.1, (h2 d₀).2.trans_lt (hρ d₀).2, ⟨fun d p hp => ?_, fun p hp => ?_,
    fun d d' hdd => ?_, fun d => ?_, fun d p hp => ?_⟩⟩
  · exact hmk d p ▸ (hlim d p (h4 d hp)).mono_right
      (nearClasses_le_nearOrbits (hm p (h5 d (h4 d hp)) d))
  · simp only [nearOrbits, eventually_iSup]
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    have hp' := h5 d₀ (h4 d₀ (ball_subset_closedBall hp))
    obtain ⟨d, hd'⟩ := hall p hp' a b ha hb hab
    rw [nearClasses, hd', ← nearClasses]
    have h6 : ∀ᶠ q in nearClasses l P Q X ((g d • γ' p.1).field, (h d • γ'' p.2).field),
        q.2 ∈ (fun q' => OrbitSpace.mk (γ d q.1 q')) '' closedBall 0 (ρ d) := by
      refine eventually_nearClasses ((h1 p (ball_subset_ball h3.2 hp) d).mono fun A hA z hz => ?_)
      obtain ⟨q, hq, hqz⟩ := hA (hz ▸ z.2)
      exact ⟨q, hq, OrbitSpace.mk_eq_iff.2
        (Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, hz ▸ hqz⟩)⟩
    have h7 := eventually_notMem_image_of_isCompact (φ := fun i p => OrbitSpace.mk (γ d i p))
      ((isCompact_closedBall 0 (ρ d)).diff isOpen_ball) (fun s hs => hlim d s hs.1)
      tendsto_fst_nearClasses fun s hs => Filter.disjoint_comap
        (hd s (h5 d hs.1) p hp' d d fun h8 => (hs.2 (h8 ▸ hp)).elim)
    filter_upwards [h6, h7] with q h6 h7
    obtain ⟨q', hq', h8⟩ := h6
    exact mem_iUnion.2 ⟨d, q', ball_subset_closedBall
      (by_contra fun h9 => h7 ⟨q', ⟨hq', h9⟩, h8⟩), h8⟩
  · exact eventually_disjoint_image (isCompact_closedBall 0 ρ₀) (isCompact_closedBall 0 ρ₀)
      (fun s hs => hlim d s (h4 d hs)) (fun t ht => hlim d' t (h4 d' ht)) fun s hs t ht =>
        Filter.disjoint_comap (hd s (h5 d (h4 d hs)) t (h5 d' (h4 d' ht)) d d' fun _ => hdd)
  · exact (hG d).isDensityChart.mono fun i hi => hi.mono measurableSet_closedBall (h4 d)
  · have h6 := mem_ball_zero_iff.1 (h5 d (h4 d hp))
    have h7 := (hG d).tendsto_density p (h4 d hp)
    rwa [hω' d p.1 (mem_ball_zero_iff.2 ((norm_fst_le p).trans_lt h6)),
      hω'' d p.2 (mem_ball_zero_iff.2 ((norm_snd_le p).trans_lt h6))] at h7

end FurtherProofs.InstantonKnot.LongNeck
