/-
The sheets of solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedOrbits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OrbitSheets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsSliceChart

/-!
# The sheets of solutions on long necks

Near each pair of classes of solutions on the halves, the solutions on long necks lie in sheets, one
for each class of signs on the components of the neck.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_hasSheets_nhds`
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
  [Finite κ'] {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {Q : ∀ i, Set (Unit × (M i → FormSpace))} [∀ i, (P i).problem.IsInvariant (Q i)] {k' k'' : ℕ}
  {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass} {u : ∀ k, (K k).CriticalClass}
  (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')

include hr hX

/-- **Sheets near a pair of solutions.** -/
theorem exists_hasSheets_of_isSliceChart [l.NeBot]
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hP' : W'.IsRegularUpTo P' k') (hP'' : W''.IsRegularUpTo P'' k'') {r₀ : ℝ} (hr₀ : 0 < r₀)
    {j' : EuclideanSpace ℝ (Fin k') → F'.imaginaryForms.jets}
    {j'' : EuclideanSpace ℝ (Fin k'') → F''.imaginaryForms.jets}
    {γ' : EuclideanSpace ℝ (Fin k') →
      P'.problem.SolutionSpace (W'.ofDimension P'.problem (Sum.rec u x) k')}
    {γ'' : EuclideanSpace ℝ (Fin k'') →
      P''.problem.SolutionSpace (W''.ofDimension P''.problem (Sum.rec u y) k'')}
    (hγ' : IsSliceChart r₀ j' γ') (hγ'' : IsSliceChart r₀ j'' γ'')
    (ho' : IsOrbitChart F'.boundedGaugeGroup edist (Problem.coordinates k') (ball 0 r₀) γ')
    (ho'' : IsOrbitChart F''.boundedGaugeGroup edist (Problem.coordinates k'') (ball 0 r₀) γ'')
    (hj : ∀ s ∈ ball 0 r₀, ∀ t ∈ ball 0 r₀, W'.CanBeJoined W'' (γ' s).field (γ'' t).field)
    (hglue : ∀ (g' : F'.boundedGaugeGroup) (g'' : F''.boundedGaugeGroup),
      W'.AreMatched W'' (g' • γ' 0).field (g'' • γ'' 0).field → ∃ ρ > 0, ρ < r₀ ∧
        ∃ (γ : ∀ i, EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') →
          (P i).problem.SolutionSpace (Q i)) (g : _),
            IsGluedChart l X (fun s => g' • γ' s) (fun s => g'' • γ'' s) ρ γ g) :
    ∃ ρ > 0, ρ < r₀ ∧ ∃ (φ : (η → ℤˣ) ⧸ W'.neckSigns W'' → _) (g : _), HasSheets l X W' W'' ρ
      (fun p => (OrbitSpace.mk (γ' p.1), OrbitSpace.mk (γ'' p.2)))
      (fun p => orbitDensity (Problem.coordinates k') γ' p.1 *
        orbitDensity (Problem.coordinates k'') γ'' p.2) φ g (P := P) (Q := Q) := by
  have hK (k) : (K k).IsMorse := hP'.isMorse (.inl k)
  have hN (k) : (N k).IsMorse := hP'.isMorse (.inr k)
  have hN' (k) : (N' k).IsMorse := hP''.isMorse (.inr k)
  have (k : η) : ConnectedSpace (K k).Slice := (hK k).connectedSpace
  obtain ⟨g, h, hgh⟩ := exists_sheets hK hN hN' hL hR hP'.isCylindrical hP''.isCylindrical hγ' hγ''
    (hj 0 (mem_ball_self hr₀) 0 (mem_ball_self hr₀))
  choose ρ hρ hρr γ G hG using fun d => hglue (g d) (h d)
    ((hgh 0 (mem_ball_self hr₀) 0 (mem_ball_self hr₀)).1 d)
  have hfst {p : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'')} (hp : p ∈ ball 0 r₀) :
      p.1 ∈ ball 0 r₀ :=
    mem_ball_zero_iff.2 ((norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp))
  have hsnd {p : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'')} (hp : p ∈ ball 0 r₀) :
      p.2 ∈ ball 0 r₀ :=
    mem_ball_zero_iff.2 ((norm_snd_le p).trans_lt (mem_ball_zero_iff.1 hp))
  obtain ⟨D', hD'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨D'', hD''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  have hg' (z : P'.problem.SolutionSpace (W'.ofDimension P'.problem (Sum.rec u x) k'))
      (A : L → FormSpace) (hA : F'.IsGaugeEquivalent z.field A)
      (B : ∀ k, (Sum.elim K N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hB : W'.IsAsymptotic A B)
      (k : η) : ∃ C, (K k).bundle.HasGap (B (.inl k)) C :=
    exists_hasGap_of_isAsymptotic hP'.isMorse hP'.isCylindrical z hA hB (.inl k)
  refine (exists_hasSheets (W' := W') (W'' := W'')
    (fun i => (hX i).isIdentification_left) (fun i => (hX i).isIdentification_right)
    (fun p hp d => (hgh p.1 (hfst hp) p.2 (hsnd hp)).1 d) (fun p hp q hq d d' hpq => ?_)
    (fun p hp a b ha hb hab => ?_) (fun d => ⟨hρ d, hρr d⟩) hG
    (fun d s hs => Perturbation.orbitDensity_smul (fun z => hP'.isRegularPoint le_rfl z)
      (F'.imaginaryForms.isEmbedded hD') (g d)
        (ho'.continuousOn.continuousAt (isOpen_ball.mem_nhds hs)))
    (fun d s hs => Perturbation.orbitDensity_smul (fun z => hP''.isRegularPoint le_rfl z)
      (F''.imaginaryForms.isEmbedded hD'') (h d)
        (ho''.continuousOn.continuousAt (isOpen_ball.mem_nhds hs)))).imp
          fun ρ₀ h2 => ⟨h2.1, h2.2.1, _, _, h2.2.2⟩
  · refine disjoint_nearPair hr hX ⟨(g d • γ' p.1).isSolution.isField.1,
      (h d • γ'' p.2).isSolution.isField.1⟩ ⟨(g d' • γ' q.1).isSolution.isField.1,
        (h d' • γ'' q.2).isSolution.isField.1⟩ ((hgh p.1 (hfst hp) p.2 (hsnd hp)).1 d)
      ((hgh q.1 (hfst hq) q.2 (hsnd hq)).1 d') (hg' (g d • γ' p.1) _ (.refl _)) fun hJ => ?_
    obtain ⟨v, hv, w, hw, -, h3, h4⟩ := id hJ
    obtain ⟨a, ha⟩ := (Problem.SolutionSpace.exists_smul_eq_iff (z := g d • γ' p.1)
      (w := g d' • γ' q.1)).2 ⟨Subsingleton.elim _ _, v, hv, h3⟩
    obtain ⟨b, hb⟩ := (Problem.SolutionSpace.exists_smul_eq_iff (z := h d • γ'' p.2)
      (w := h d' • γ'' q.2)).2 ⟨Subsingleton.elim _ _, w, hw, h4⟩
    have h5 := ho'.injective p.1 (hfst hp) q.1 (hfst hq)
      ⟨(g d')⁻¹ * (a * g d), by rw [mul_smul, mul_smul, ha, inv_smul_smul]⟩
    have h6 := ho''.injective p.2 (hsnd hp) q.2 (hsnd hq)
      ⟨(h d')⁻¹ * (b * h d), by rw [mul_smul, mul_smul, hb, inv_smul_smul]⟩
    obtain rfl : p = q := Prod.ext h5 h6
    exact hpq rfl ((hgh p.1 (hfst hp) p.2 (hsnd hp)).2 d d' hJ)
  · have hc := haveMatchedPairs hK hN hN' hL hR hP'.isCylindrical hP''.isCylindrical
      (γ' p.1).isSolution (γ' p.1).mem.1 (γ'' p.2).isSolution (γ'' p.2).mem.1
      (hj p.1 (hfst hp) p.2 (hsnd hp))
    have hsmul (d) : F'.IsGaugeEquivalent (γ' p.1).field (g d • γ' p.1).field ∧
        F''.IsGaugeEquivalent (γ'' p.2).field (h d • γ'' p.2).field :=
      ⟨⟨_, (g d)⁻¹.1.2, rfl⟩, ⟨_, (h d)⁻¹.1.2, rfl⟩⟩
    exact exists_nearPair_eq hr hX (γ' p.1).isSolution.isField.1 (γ'' p.2).isSolution.isField.1 hc
      (hg' (γ' p.1)) (fun d => ⟨(hsmul d).1, (hsmul d).2, (hgh p.1 (hfst hp) p.2 (hsnd hp)).1 d⟩)
      (hgh p.1 (hfst hp) p.2 (hsnd hp)).2
      (Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 ha.symm)).2
      (Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 hb.symm)).2 hab

/-- **Sheets near each pair of classes of solutions.** -/
theorem exists_hasSheets_nhds [l.NeBot]
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hP' : W'.IsRegularUpTo P' k')
    (hP'' : W''.IsRegularUpTo P'' k'') (hs' : P'.IsSmoothTerm) (hs'' : P''.IsSmoothTerm)
    (hj : ∀ (a : P'.problem.SolutionSpace (W'.ofDimension P'.problem (Sum.rec u x) k'))
      (b : P''.problem.SolutionSpace (W''.ofDimension P''.problem (Sum.rec u y) k'')),
        W'.CanBeJoined W'' a.field b.field)
    (hglue : ∀ (r₀ : ℝ) (j' : EuclideanSpace ℝ (Fin k') → F'.imaginaryForms.jets)
      (j'' : EuclideanSpace ℝ (Fin k'') → F''.imaginaryForms.jets)
      (γ' : EuclideanSpace ℝ (Fin k') →
        P'.problem.SolutionSpace (W'.ofDimension P'.problem (Sum.rec u x) k'))
      (γ'' : EuclideanSpace ℝ (Fin k'') →
        P''.problem.SolutionSpace (W''.ofDimension P''.problem (Sum.rec u y) k'')), 0 < r₀ →
      IsSliceChart r₀ j' γ' → IsSliceChart r₀ j'' γ'' →
      W'.AreMatched W'' (γ' 0).field (γ'' 0).field → ∃ ρ > 0, ρ < r₀ ∧
        ∃ (γ : ∀ i, EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') →
          (P i).problem.SolutionSpace (Q i)) (g : _), IsGluedChart l X γ' γ'' ρ γ g)
    (c : OrbitSpace F'.boundedGaugeGroup
        (P'.problem.SolutionSpace (W'.ofDimension P'.problem (Sum.rec u x) k')) ×
      OrbitSpace F''.boundedGaugeGroup
        (P''.problem.SolutionSpace (W''.ofDimension P''.problem (Sum.rec u y) k''))) :
    ∃ ρ > 0, ∃ (φ' : EuclideanSpace ℝ (Fin k') × EuclideanSpace ℝ (Fin k'') → _) (g' : _)
      (φ : (η → ℤˣ) ⧸ W'.neckSigns W'' → _) (g : _), φ' '' ball 0 ρ ∈ 𝓝 c ∧
      IsDensityChart ((P'.problem.volume (W'.ofDimension P'.problem (Sum.rec u x) k') k').prod
        (P''.problem.volume (W''.ofDimension P''.problem (Sum.rec u y) k'') k'')) volume
          (closedBall 0 ρ) φ' g' ∧ HasSheets l X W' W'' ρ φ' g' φ g (P := P) (Q := Q) := by
  obtain ⟨c', c''⟩ := c
  obtain ⟨z', rfl⟩ := c'.exists_mk_eq
  obtain ⟨z'', rfl⟩ := c''.exists_mk_eq
  obtain ⟨r₁, hr₁, j', γ', hz', hγ', hγ's⟩ := hP'.exists_isSliceChart hs' hE₁ hL z'
  obtain ⟨r₂, hr₂, j'', γ'', hz'', hγ'', hγ''s⟩ := hP''.exists_isSliceChart hs'' hE₂ hR z''
  have hr₀ : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hγ' := hγ'.mono (min_le_left r₁ r₂)
  have hγ'' := hγ''.mono (min_le_right r₁ r₂)
  have ho' := hγ's.toIsOrbitChart.mono isOpen_ball (ball_subset_ball (min_le_left r₁ r₂))
  have ho'' := hγ''s.toIsOrbitChart.mono isOpen_ball (ball_subset_ball (min_le_right r₁ r₂))
  obtain ⟨ρ, hρ, hρr, φ, g, h⟩ := exists_hasSheets_of_isSliceChart hr hX hL hR hP' hP'' hr₀
    hγ' hγ'' ho' ho'' (fun s _ t _ => hj _ _) fun g' g'' hm =>
      hglue _ _ _ _ _ hr₀ (hγ'.smul g') (hγ''.smul g'') hm
  refine ⟨ρ, hρ, _, _, φ, g, ?_, ?_, h⟩
  · have h1 : (fun s => (OrbitSpace.mk (γ' s) : OrbitSpace F'.boundedGaugeGroup _)) '' ball 0 ρ ∈
        𝓝 (OrbitSpace.mk z') := by
      rw [← hz', ← OrbitSpace.map_mk_nhds, mem_map]
      filter_upwards [ho'.absorbing 0 (mem_ball_self hr₀) _ (ball_mem_nhds 0 hρ)]
        with w ⟨t, ht, hw⟩
      exact ⟨t, ht, OrbitSpace.mk_eq_iff.2 hw⟩
    have h2 : (fun s => (OrbitSpace.mk (γ'' s) : OrbitSpace F''.boundedGaugeGroup _)) '' ball 0 ρ ∈
        𝓝 (OrbitSpace.mk z'') := by
      rw [← hz'', ← OrbitSpace.map_mk_nhds, mem_map]
      filter_upwards [ho''.absorbing 0 (mem_ball_self hr₀) _ (ball_mem_nhds 0 hρ)]
        with w ⟨t, ht, hw⟩
      exact ⟨t, ht, OrbitSpace.mk_eq_iff.2 hw⟩
    refine Filter.mem_of_superset (prod_mem_nhds h1 h2) ?_
    rw [← Set.prodMap_image_prod, ball_prod_same]
    exact subset_rfl
  · obtain ⟨h1, h2⟩ := hP'.isVolume_volume
      (x := (Sum.rec u x : ∀ k, (Sum.elim K N k).CriticalClass)) (k := k') le_rfl
    obtain ⟨h3, h4⟩ := hP''.isVolume_volume
      (x := (Sum.rec u y : ∀ k, (Sum.elim K N' k).CriticalClass)) (k := k'') le_rfl
    refine ((h2 _ _ ho').prod (h4 _ _ ho'')).mono measurableSet_closedBall ?_
    rw [ball_prod_same]
    exact closedBall_subset_ball hρr

end FurtherProofs.InstantonKnot.LongNeck
