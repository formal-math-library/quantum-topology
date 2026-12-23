/-
Solutions on long necks near pairs of orbits of solutions on the halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedChart

/-!
# Solutions on long necks near pairs of orbits

Solutions on longer and longer necks are near a pair of classes of solutions on the halves if they
are near a matched pair of representatives.

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.nearClasses`: solutions near a pair, up to gauge
  equivalence.
* `FurtherProofs.InstantonKnot.LongNeck.nearOrbits`: solutions near a pair of classes.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.tendsto_nearClasses`: families of solutions.
* `FurtherProofs.InstantonKnot.LongNeck.eventually_nearClasses`: statements about near solutions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {P : ∀ i, Perturbation (F i)} {Q : ∀ i, Set (Unit × (M i → FormSpace))}
  [∀ i, (P i).problem.IsInvariant (Q i)]

/-- The solutions on longer and longer necks near the pair `p`, up to gauge equivalence. -/
def nearClasses (l : Filter ι) (P : ∀ i, Perturbation (F i))
    (Q : ∀ i, Set (Unit × (M i → FormSpace))) [∀ i, (P i).problem.IsInvariant (Q i)]
    (X : ∀ i, LongNeck T' s T'' s' (T i) (r i)) (p : (L → FormSpace) × (R → FormSpace)) :
    Filter (Σ i, OrbitSpace (F i).boundedGaugeGroup ((P i).problem.SolutionSpace (Q i))) :=
  comap (fun q => (⟨q.1, q.2.exists_mk_eq.choose.field⟩ : Σ i, M i → FormSpace)) (nearPair l F X p)

variable {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {p : (L → FormSpace) × (R → FormSpace)}

theorem tendsto_fst_nearClasses : Tendsto Sigma.fst (nearClasses l P Q X p) l :=
  (tendsto_nearPair.1 tendsto_id).1.comp tendsto_comap

/-- Classes of solutions on some of the necks. -/
theorem tendsto_nearClasses_comp {ι' : Type*} {l' : Filter ι'} {ψ : ι' → ι} (hψ : Tendsto ψ l' l) :
    Tendsto (fun q : Σ i, OrbitSpace (F (ψ i)).boundedGaugeGroup
        ((P (ψ i)).problem.SolutionSpace (Q (ψ i))) =>
      (⟨ψ q.1, q.2⟩ : Σ i, OrbitSpace (F i).boundedGaugeGroup ((P i).problem.SolutionSpace (Q i))))
      (nearClasses l' (fun i => P (ψ i)) (fun i => Q (ψ i)) (fun i => X (ψ i)) p)
      (nearClasses l P Q X p) := by
  have h := tendsto_nearPair.1 (tendsto_comap (f := fun q : Σ i, OrbitSpace
    (F (ψ i)).boundedGaugeGroup ((P (ψ i)).problem.SolutionSpace (Q (ψ i))) =>
      (⟨q.1, q.2.exists_mk_eq.choose.field⟩ : Σ i, M (ψ i) → FormSpace))
    (x := nearPair l' (fun i => F (ψ i)) (fun i => X (ψ i)) p))
  exact tendsto_comap_iff.2 (tendsto_nearPair.2 ⟨hψ.comp h.1, h.2⟩)

/-- Transforms of connections which tend to a pair. -/
theorem tendsto_nearPair_of_isGaugeEquivalent {Z : Type*} {l' : Filter Z} {j : Z → ι}
    {A B : ∀ z, M (j z) → FormSpace}
    (h : Tendsto (fun z => (⟨j z, A z⟩ : Σ i, M i → FormSpace)) l' (nearPair l F X p))
    (hAB : ∀ z, (F (j z)).IsGaugeEquivalent (A z) (B z)) :
    Tendsto (fun z => (⟨j z, B z⟩ : Σ i, M i → FormSpace)) l' (nearPair l F X p) := by
  obtain ⟨h1, h2, h3⟩ := tendsto_nearPair.1 h
  refine tendsto_nearPair.2 ⟨h1, h2.mono fun z hz => ?_, fun δ hδ => (h3 δ hδ).mono fun z hz => ?_⟩
  · obtain ⟨u, hu, hB⟩ := hAB z
    exact hB ▸ hz.gaugeTransform hu
  · obtain ⟨g, hg, hz⟩ := hz
    obtain ⟨v, hv, hA⟩ := (hAB z).symm
    refine ⟨v * g, mul_mem hv hg, ?_⟩
    rw [gaugeTransform_mul hv hg, hA]
    exact hz

/-- **Classes of solutions** which tend to a pair. -/
theorem tendsto_nearClasses {Z : Type*} {l' : Filter Z} {j : Z → ι}
    {γ : ∀ z, (P (j z)).problem.SolutionSpace (Q (j z))}
    (h : Tendsto (fun z => (⟨j z, (γ z).field⟩ : Σ i, M i → FormSpace)) l' (nearPair l F X p)) :
    Tendsto (fun z => (⟨j z, OrbitSpace.mk (γ z)⟩ :
      Σ i, OrbitSpace (F i).boundedGaugeGroup ((P i).problem.SolutionSpace (Q i)))) l'
        (nearClasses l P Q X p) :=
  tendsto_comap_iff.2 (tendsto_nearPair_of_isGaugeEquivalent h fun z =>
    (Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1
      (OrbitSpace.exists_mk_eq (OrbitSpace.mk (γ z))).choose_spec.symm)).2)

/-- Statements about the classes of solutions near a pair. -/
theorem eventually_nearClasses
    {q : (Σ i, OrbitSpace (F i).boundedGaugeGroup ((P i).problem.SolutionSpace (Q i))) → Prop}
    (h : ∀ᶠ A in nearPair l F X p, ∀ z : (P A.1).problem.SolutionSpace (Q A.1),
      z.field = A.2 → q ⟨A.1, OrbitSpace.mk z⟩) : ∀ᶠ x in nearClasses l P Q X p, q x :=
  (h.comap _).mono fun x hx => by
    have h2 := hx _ rfl
    rwa [x.2.exists_mk_eq.choose_spec] at h2

variable [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I₁ L] [T2Space L] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [T2Space R] {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {P' : Perturbation F'} {P'' : Perturbation F''} {K' : Set (Unit × (L → FormSpace))}
  {K'' : Set (Unit × (R → FormSpace))} [P'.problem.IsInvariant K'] [P''.problem.IsInvariant K'']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- The solutions on longer and longer necks, up to gauge equivalence, near the matched pairs of
solutions of the classes `q'` and `q''` on the halves. -/
def nearOrbits (l : Filter ι) (P : ∀ i, Perturbation (F i))
    (Q : ∀ i, Set (Unit × (M i → FormSpace))) [∀ i, (P i).problem.IsInvariant (Q i)]
    (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε'))
    (q : OrbitSpace F'.boundedGaugeGroup (P'.problem.SolutionSpace K') ×
      OrbitSpace F''.boundedGaugeGroup (P''.problem.SolutionSpace K'')) :
    Filter (Σ i, OrbitSpace (F i).boundedGaugeGroup ((P i).problem.SolutionSpace (Q i))) :=
  ⨆ p ∈ {p : P'.problem.SolutionSpace K' × P''.problem.SolutionSpace K'' |
    OrbitSpace.mk p.1 = q.1 ∧ OrbitSpace.mk p.2 = q.2 ∧ W'.AreMatched W'' p.1.field p.2.field},
      nearClasses l P Q X (p.1.field, p.2.field)

variable {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

theorem nearClasses_le_nearOrbits {a : P'.problem.SolutionSpace K'}
    {b : P''.problem.SolutionSpace K''} (hab : W'.AreMatched W'' a.field b.field) :
    nearClasses l P Q X (a.field, b.field) ≤
      nearOrbits l P Q X W' W'' (OrbitSpace.mk a, OrbitSpace.mk b) :=
  le_iSup₂_of_le (a, b) ⟨rfl, rfl, hab⟩ le_rfl

end FurtherProofs.InstantonKnot.LongNeck
