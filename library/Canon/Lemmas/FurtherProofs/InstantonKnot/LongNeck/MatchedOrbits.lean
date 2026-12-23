/-
Solutions on long necks near matched pairs of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearOrbits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Sheets

/-!
# Solutions near matched pairs

A pair of classes of solutions on the halves of a long neck has finitely many classes of matched
pairs, one for each class of signs on the components of the neck.  The solutions near the pair of
classes are near one of these.  So different pairs of classes have no near solutions in common.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.exists_nearPair_eq`: the matched pairs.
* `FurtherProofs.InstantonKnot.LongNeck.disjoint_nearOrbits`: different pairs of classes.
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
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ]
  {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')

include hr hX

/-- **All pairs of transforms** are near one of the given ones, if there are as many of these as
signs. -/
theorem exists_nearPair_eq [∀ k, ConnectedSpace (K k).Slice] [l.NeBot] {a : L → FormSpace}
    {b : R → FormSpace} (ha : F'.IsConnection a) (hb : F''.IsConnection b)
    (h : W'.HaveMatchedPairs W'' a b)
    (hg : ∀ A, F'.IsGaugeEquivalent a A → ∀ B, W'.IsAsymptotic A B →
      ∀ k, ∃ C, (K k).bundle.HasGap (B (.inl k)) C)
    {σ : (η → ℤˣ) ⧸ W'.neckSigns W'' → (L → FormSpace) × (R → FormSpace)}
    (hσ : ∀ d, F'.IsGaugeEquivalent a (σ d).1 ∧ F''.IsGaugeEquivalent b (σ d).2 ∧
      W'.AreMatched W'' (σ d).1 (σ d).2)
    (hσ' : ∀ d d', W'.IsJointlyEquivalent W'' (σ d) (σ d') → d = d')
    {p : (L → FormSpace) × (R → FormSpace)} (hp : F'.IsGaugeEquivalent a p.1)
    (hp' : F''.IsGaugeEquivalent b p.2) (hpm : W'.AreMatched W'' p.1 p.2) :
    ∃ d, nearPair l F X p = nearPair l F X (σ d) := by
  obtain ⟨θ, h1, h2, h3⟩ := h
  have hc {q : (L → FormSpace) × (R → FormSpace)} (hq : F'.IsGaugeEquivalent a q.1)
      (hq' : F''.IsGaugeEquivalent b q.2) : F'.IsConnection q.1 ∧ F''.IsConnection q.2 := by
    obtain ⟨u, hu, h4⟩ := hq
    obtain ⟨v, hv, h5⟩ := hq'
    exact ⟨h4 ▸ ha.gaugeTransform hu, h5 ▸ hb.gaugeTransform hv⟩
  have hθ {q : (L → FormSpace) × (R → FormSpace)} (hq : F'.IsGaugeEquivalent a q.1)
      (hq' : F''.IsGaugeEquivalent b q.2) (hqm : W'.AreMatched W'' q.1 q.2) :
      ∃ d, nearPair l F X (θ d) = nearPair l F X q :=
    (h3 q hq hq' hqm).imp fun d hd =>
      nearPair_eq hr hX (hc (h1 d).1 (h1 d).2.1) (hc hq hq') (h1 d).2.2 hqm hd
  choose e he using fun d => hθ (hσ d).1 (hσ d).2.1 (hσ d).2.2
  have he' : Function.Injective e := fun d d' hdd => hσ' d d' <| by
    by_contra h4
    have h5 := disjoint_nearPair hr hX (hc (hσ d).1 (hσ d).2.1) (hc (hσ d').1 (hσ d').2.1)
      (hσ d).2.2 (hσ d').2.2 (hg _ (hσ d).1) h4
    rw [← he d, ← he d', hdd, disjoint_self] at h5
    have h6 := hc (h1 (e d')).1 (h1 (e d')).2.1
    have h7 : Tendsto (fun i => (⟨i, (X i).glue (θ (e d')).1 (θ (e d')).2⟩ : Σ i, M i → FormSpace))
        l (nearPair l F X (θ (e d'))) :=
      tendsto_nearPair.2 ⟨tendsto_id, .of_forall fun i => (X i).isConnection_glue
        (hX i).isIdentification_left (hX i).isIdentification_right h6.1 h6.2, fun δ hδ =>
          .of_forall fun i => ⟨1, one_mem _, by
            rw [gaugeTransform_one]
            exact .refl _ _ _⟩⟩
    exact h7.neBot.ne h5
  obtain ⟨q, hq⟩ := hθ hp hp' hpm
  obtain ⟨d, rfl⟩ := Finite.surjective_of_injective he' q
  exact ⟨d, hq.symm.trans (he d)⟩

variable {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {Q : ∀ i, Set (Unit × (M i → FormSpace))} [∀ i, (P i).problem.IsInvariant (Q i)] {k' k'' : ℕ}
  {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass} {u : ∀ k, (K k).CriticalClass}

/-- The solutions near a pair of classes are near finitely many pairs of solutions. -/
theorem exists_nearOrbits_le {K' : Set (Unit × (L → FormSpace))}
    {K'' : Set (Unit × (R → FormSpace))} [P'.problem.IsInvariant K'] [P''.problem.IsInvariant K'']
    {a : P'.problem.SolutionSpace K'} {b : P''.problem.SolutionSpace K''}
    (h : W'.HaveMatchedPairs W'' a.field b.field) :
    ∃ θ : (η → ℤˣ) ⧸ W'.neckSigns W'' → (L → FormSpace) × (R → FormSpace),
      (∀ d, F'.IsGaugeEquivalent a.field (θ d).1 ∧ F''.IsGaugeEquivalent b.field (θ d).2 ∧
        W'.AreMatched W'' (θ d).1 (θ d).2) ∧
      nearOrbits l P Q X W' W'' (OrbitSpace.mk a, OrbitSpace.mk b) ≤
        ⨆ d, nearClasses l P Q X (θ d) := by
  obtain ⟨θ, h1, -, h3⟩ := h
  refine ⟨θ, h1, iSup₂_le fun p hp => ?_⟩
  have h4 := (Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 hp.1.symm)).2
  have h5 := (Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 hp.2.1.symm)).2
  obtain ⟨d, hd⟩ := h3 (p.1.field, p.2.field) h4 h5 hp.2.2
  obtain ⟨v, hv, h6⟩ := (h1 d).1
  obtain ⟨w, hw, h7⟩ := (h1 d).2.1
  have h8 : F'.IsConnection (θ d).1 := by
    rw [← h6]
    exact a.isSolution.isField.1.gaugeTransform hv
  have h9 : F''.IsConnection (θ d).2 := by
    rw [← h7]
    exact b.isSolution.isField.1.gaugeTransform hw
  have h10 := nearPair_eq (l := l) hr hX (p := θ d) (q := (p.1.field, p.2.field)) ⟨h8, h9⟩
    ⟨p.1.isSolution.isField.1, p.2.isSolution.isField.1⟩ (h1 d).2.2 hp.2.2 hd
  exact le_iSup_of_le d (comap_mono h10.ge)

/-- **Different pairs of classes** have no common near solutions. -/
theorem disjoint_nearOrbits [Finite κ'] {u₁ : ∀ k, (K k).CriticalClass} {k₁ k₂ : ℕ}
    (hK : ∀ k, (K k).IsMorse) (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hP' : (P'.family Unit).IsCylindrical W') (hP'' : (P''.family Unit).IsCylindrical W'')
    {a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (Sum.rec u x) k')}
    {b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (Sum.rec u y) k'')}
    {a₁ : P'.problem.SolutionSpace (W'.ofDimension P'.problem (Sum.rec u₁ x) k₁)}
    {b₁ : P''.problem.SolutionSpace (W''.ofDimension P''.problem (Sum.rec u₁ y) k₂)}
    (hj : W'.CanBeJoined W'' a.field b.field) (hj₁ : W'.CanBeJoined W'' a₁.field b₁.field)
    (h : ¬(F'.IsGaugeEquivalent a.field a₁.field ∧ F''.IsGaugeEquivalent b.field b₁.field)) :
    Disjoint (nearOrbits l P Q X W' W'' (OrbitSpace.mk a, OrbitSpace.mk b))
      (nearOrbits l P Q X W' W'' (OrbitSpace.mk a₁, OrbitSpace.mk b₁)) := by
  have (k : η) : ConnectedSpace (K k).Slice := (hK k).connectedSpace
  obtain ⟨θ, h1, h2⟩ := exists_nearOrbits_le (l := l) (P := P) (Q := Q) hr hX
    (haveMatchedPairs hK hN hN' hL hR hP' hP'' a.isSolution a.mem.1 b.isSolution b.mem.1 hj)
  obtain ⟨θ₁, h3, h4⟩ := exists_nearOrbits_le (l := l) (P := P) (Q := Q) hr hX
    (haveMatchedPairs hK hN hN' hL hR hP' hP'' a₁.isSolution a₁.mem.1 b₁.isSolution b₁.mem.1 hj₁)
  have := Fintype.ofFinite ((η → ℤˣ) ⧸ W'.neckSigns W'')
  refine Disjoint.mono h2 h4 ?_
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  refine Finset.disjoint_sup_left.2 fun d _ => Finset.disjoint_sup_right.2 fun d₁ _ =>
    Filter.disjoint_comap ?_
  obtain ⟨v, hv, h6⟩ := (h1 d).1
  obtain ⟨w, hw, h7⟩ := (h1 d).2.1
  obtain ⟨v₁, hv₁, h8⟩ := (h3 d₁).1
  obtain ⟨w₁, hw₁, h9⟩ := (h3 d₁).2.1
  refine disjoint_nearPair hr hX ⟨h6 ▸ a.isSolution.isField.1.gaugeTransform hv,
    h7 ▸ b.isSolution.isField.1.gaugeTransform hw⟩
      ⟨h8 ▸ a₁.isSolution.isField.1.gaugeTransform hv₁,
        h9 ▸ b₁.isSolution.isField.1.gaugeTransform hw₁⟩ (h1 d).2.2 (h3 d₁).2.2
      (fun B hB k => exists_hasGap_of_isAsymptotic (Sum.rec hK hN) hP' a (h1 d).1 hB (.inl k))
        fun ⟨g, hg, g', hg', _, h10, h11⟩ => h ⟨?_, ?_⟩
  · exact ((h1 d).1.trans ⟨g, hg, h10⟩).trans (h3 d₁).1.symm
  · exact ((h1 d).2.1.trans ⟨g', hg', h11⟩).trans (h3 d₁).2.1.symm

end FurtherProofs.InstantonKnot.LongNeck
